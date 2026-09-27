//! Failure-domain fault composition (#62, margin case). Design-stage ENGINE CORE; the deployment INPUT SURFACE
//! is human-owned and deferred, so this takes a plain data structure, not a spec keyword.
//!
//! Ratified model (DECISIONS 2026-09-27): a safety margin (e.g. in-sync replicas) is a shared aggregate, a
//! failure domain is a footprint (an arbitrary set of components it takes out), and configuration bounds how many
//! domain events can co-occur. This raises the MINIMAL sets of co-occurring domain events that breach the floor:
//! each proper subset safe, the whole set breaching. That is exactly the invariant-confluence pattern (each
//! action preserves the invariant alone, the merge breaks it), min_isr playing the role of within_house.
//!
//! Correlation falls out of the footprints: two domains that overlap on a component (a broker hit by both its AZ
//! loss and its upgrade) count that component once under union, so a correlated pair is correctly LESS dangerous,
//! not more, than two disjoint domains.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// A failure domain: its loss removes `footprint` (a set of component ids).
#[derive(Debug, Clone, Deserialize)]
pub struct Domain {
    pub name: String,
    pub footprint: Vec<String>,
}

/// A deployment: the components carrying the margin, the failure domains over them, the floor the margin must
/// hold, and the co-occurrence budget (how many domain events configuration permits at once).
#[derive(Debug, Clone, Deserialize)]
pub struct Deployment {
    pub components: Vec<String>,
    pub domains: Vec<Domain>,
    pub floor: i64,
    #[serde(default = "one")]
    pub max_concurrent: usize,
}
fn one() -> usize {
    1
}

/// A minimal co-occurring domain-event set that breaches the floor (a coordination-required fault).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RaisedFault {
    pub domains: Vec<String>,
    pub surviving: i64,
    pub floor: i64,
}

/// Components still live after losing every domain in `set` (footprints unioned, so correlation counts once).
fn survives(d: &Deployment, set: &[usize]) -> i64 {
    let live: BTreeSet<&str> = d.components.iter().map(|s| s.as_str()).collect();
    let mut lost: BTreeSet<&str> = BTreeSet::new();
    for &i in set {
        for c in &d.domains[i].footprint {
            if live.contains(c.as_str()) {
                lost.insert(c.as_str());
            }
        }
    }
    d.components.len() as i64 - lost.len() as i64
}

/// Raise the minimal co-occurring domain-event sets that breach the floor. A set is emitted iff it breaches and
/// no proper subset already did; enumerating by increasing size guarantees every emitted set is minimal.
pub fn raise_faults(d: &Deployment) -> Vec<RaisedFault> {
    let n = d.domains.len();
    let budget = d.max_concurrent.clamp(1, n.max(1));
    // all non-empty subsets up to the budget, ordered by size
    let mut sets: Vec<Vec<usize>> = Vec::new();
    for mask in 1u64..(1u64 << n.min(31)) {
        let pop = mask.count_ones() as usize;
        if pop > budget {
            continue;
        }
        sets.push((0..n).filter(|i| mask & (1 << i) != 0).collect());
    }
    sets.sort_by_key(|s| s.len());

    let mut minimal: Vec<Vec<usize>> = Vec::new();
    let mut out = Vec::new();
    for set in sets {
        // not minimal if some already-found minimal breaching set is a subset of it
        if minimal.iter().any(|m| m.iter().all(|x| set.contains(x))) {
            continue;
        }
        if survives(d, &set) < d.floor {
            minimal.push(set.clone());
            out.push(RaisedFault {
                domains: set.iter().map(|&i| d.domains[i].name.clone()).collect(),
                surviving: survives(d, &set),
                floor: d.floor,
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Config-seam detection (#67): a cross-layer placement disagreement. An upper layer believes its components are
// spread across distinct failure groups (Kafka's broker.rack), but a lower layer actually placed several of them
// into the same real failure domain (k8s put two "racks" in one AZ), so the believed redundancy is illusory.
// This is a partition-cardinality comparison over the two placement mappings, surface-independent, and it is
// sound only relative to the declared actual domains (the leaky-abstraction limit: an undeclared correlation is
// still invisible).

/// Two placements of the same components: what an upper layer BELIEVES (its own labels) versus the ACTUAL
/// failure-domain each component sits in.
#[derive(Debug, Clone, Deserialize)]
pub struct Placement {
    pub believed: BTreeMap<String, String>,
    pub actual: BTreeMap<String, String>,
}

/// A seam: over `components`, the believed spread is wider than the real spread.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Seam {
    pub believed_domains: usize,
    pub actual_domains: usize,
    /// component pairs the upper layer believes are in different groups but actually share a domain
    pub collapsed: Vec<(String, String)>,
}

/// Detect a config seam over `components`: `Some` iff the actual failure-domain spread is narrower than the
/// believed one (the redundancy the upper layer trusts is not really there).
pub fn config_seam(components: &[String], p: &Placement) -> Option<Seam> {
    let believed: BTreeSet<&str> =
        components.iter().filter_map(|c| p.believed.get(c)).map(|s| s.as_str()).collect();
    let actual: BTreeSet<&str> =
        components.iter().filter_map(|c| p.actual.get(c)).map(|s| s.as_str()).collect();
    if actual.len() >= believed.len() {
        return None; // the spread is at least as wide as believed — no seam
    }
    // witness: pairs believed-distinct but actually-same
    let mut collapsed = Vec::new();
    for (i, a) in components.iter().enumerate() {
        for b in components.iter().skip(i + 1) {
            let (ba, bb) = (p.believed.get(a), p.believed.get(b));
            let (aa, ab) = (p.actual.get(a), p.actual.get(b));
            if ba.is_some() && ba != bb && aa.is_some() && aa == ab {
                collapsed.push((a.clone(), b.clone()));
            }
        }
    }
    Some(Seam { believed_domains: believed.len(), actual_domains: actual.len(), collapsed })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dom(name: &str, fp: &[&str]) -> Domain {
        Domain { name: name.into(), footprint: fp.iter().map(|s| s.to_string()).collect() }
    }

    // one broker per zone, floor 2, mid rolling-upgrade of r1. This is gallery 45 as a deployment.
    fn az_deploy() -> Deployment {
        Deployment {
            components: vec!["r1".into(), "r2".into(), "r3".into()],
            domains: vec![
                dom("az1", &["r1"]),
                dom("az2", &["r2"]),
                dom("az3", &["r3"]),
                dom("upgrade", &["r1"]),
            ],
            floor: 2,
            max_concurrent: 2,
        }
    }

    #[test]
    fn az_loss_during_deploy_is_a_minimal_pair_fault() {
        let faults = raise_faults(&az_deploy());
        // no single domain breaches (each takes one broker, 2 survive >= floor 2)
        assert!(faults.iter().all(|f| f.domains.len() == 2), "expected only pair faults, got {faults:?}");
        // az2 ∥ upgrade breaches (loses r2 and r1, 1 survives < 2)
        assert!(
            faults.iter().any(|f| f.domains.contains(&"az2".to_string()) && f.domains.contains(&"upgrade".to_string())),
            "az2 ∥ upgrade must be raised: {faults:?}"
        );
    }

    #[test]
    fn correlated_pair_is_safe_footprints_union() {
        // az1 and upgrade both hit r1, so together they still only take r1 → 2 survive → NOT a fault
        let faults = raise_faults(&az_deploy());
        assert!(
            !faults.iter().any(|f| f.domains.contains(&"az1".to_string()) && f.domains.contains(&"upgrade".to_string())),
            "az1 ∥ upgrade share r1, should be safe (correlation counts once): {faults:?}"
        );
    }

    #[test]
    fn concentrated_zone_is_a_single_domain_fault() {
        // two brokers in one zone: losing that zone alone drops below the floor
        let d = Deployment {
            components: vec!["r1".into(), "r2".into(), "r3".into()],
            domains: vec![dom("az_big", &["r1", "r2"]), dom("az_small", &["r3"])],
            floor: 2,
            max_concurrent: 2,
        };
        let faults = raise_faults(&d);
        assert!(
            faults.iter().any(|f| f.domains == vec!["az_big".to_string()]),
            "losing the 2-broker zone alone must be a single-domain fault: {faults:?}"
        );
    }

    fn placement(believed: &[(&str, &str)], actual: &[(&str, &str)]) -> Placement {
        Placement {
            believed: believed.iter().map(|(c, g)| (c.to_string(), g.to_string())).collect(),
            actual: actual.iter().map(|(c, g)| (c.to_string(), g.to_string())).collect(),
        }
    }

    #[test]
    fn seam_when_racks_collapse_into_one_zone() {
        // Kafka believes 3 racks; k8s put all three brokers in az1 → spread is illusory
        let comps = vec!["b1".to_string(), "b2".to_string(), "b3".to_string()];
        let p = placement(
            &[("b1", "rack1"), ("b2", "rack2"), ("b3", "rack3")],
            &[("b1", "az1"), ("b2", "az1"), ("b3", "az1")],
        );
        let seam = config_seam(&comps, &p).expect("a seam must be detected");
        assert_eq!(seam.believed_domains, 3);
        assert_eq!(seam.actual_domains, 1);
        assert!(!seam.collapsed.is_empty(), "must witness collapsed pairs");
    }

    #[test]
    fn no_seam_when_placement_honours_the_spread() {
        let comps = vec!["b1".to_string(), "b2".to_string(), "b3".to_string()];
        let p = placement(
            &[("b1", "rack1"), ("b2", "rack2"), ("b3", "rack3")],
            &[("b1", "az1"), ("b2", "az2"), ("b3", "az3")],
        );
        assert!(config_seam(&comps, &p).is_none(), "3 racks across 3 zones is a real spread");
    }

    #[test]
    fn well_spread_deployment_raises_nothing_within_budget() {
        // RF high enough that no single-or-pair loss breaches
        let d = Deployment {
            components: (1..=5).map(|i| format!("r{i}")).collect(),
            domains: vec![dom("az1", &["r1"]), dom("az2", &["r2"]), dom("az3", &["r3"])],
            floor: 2,
            max_concurrent: 2,
        };
        assert!(raise_faults(&d).is_empty(), "5 replicas, floor 2, single-broker zones: no pair breaches");
    }
}
