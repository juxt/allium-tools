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
use std::collections::BTreeSet;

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
