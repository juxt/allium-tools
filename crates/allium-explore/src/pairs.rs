//! Claims across two runs (PRIN-13; `every r1, r2 : Run(Self). ...`, 2026-12-14), checked by
//! self-composition: every pair of runs within the scope, of one instance under one choice of
//! settings (the world is the same in both runs: two runs of one system).
//!
//! The composition keeps, for each parameter such a claim reads, the state holding its view in
//! the first run and a copy standing for it in the second, which no step writes. A run's end
//! state holds everything the claim reads of the run, so a pair of runs is a pair of reachable
//! states: the claim is evaluated on the first state with the copies taken from the second. States
//! that agree on everything the claim reads are one class, and one pair of classes is evaluated
//! once, its shortest representatives shown. The search is without symmetry, since a renaming
//! of one run alone is not a renaming of the pair.
//!
//! Where the claim has a condition, each part of it and its conclusion are read too, so the
//! ledger can show pairs the claim does not cover and what happens in them ("not promised",
//! PRIN-11): one shortest pair per part, where that part fails and the others hold if one exists.

use crate::exec::{Machine, R, V};
use crate::explore::Trace;
use crate::instance::Instance;
use crate::liveness::{build, Graph};
use crate::model::Model;
use crate::render;
use crate::state::Codec;
use std::collections::{BTreeSet, HashMap};

/// What the search of pairs found in one exploration.
#[derive(Clone, Debug, Default)]
pub struct PairOutcome {
    /// Per claim of the model (by index): the shortest pair breaking it, where it is a two-run
    /// claim and one was found.
    pub violation: HashMap<usize, Trace>,
    /// Per two-run claim with a condition: the shortest pair where every part of it holds (the
    /// claim is exercised there).
    pub exercised: HashMap<usize, Trace>,
    /// Per two-run claim: per part of its condition, the shortest pair where that part fails,
    /// with whether the conclusion held there.
    pub not_promised: HashMap<usize, Vec<(String, Trace, bool)>>,
    /// Per two-run claim with a condition: how many of the pairs evaluated met every part of it
    /// (cold review H8: a premise that is almost never true shows as such).
    pub met: HashMap<usize, u64>,
    /// States reached, classes of them the claims tell apart, pairs evaluated.
    pub states: usize,
    pub classes: usize,
    pub pairs: u64,
    pub capped: bool,
}

/// For one part of a condition: whether it fails alone, the pair's length, its two end states,
/// and whether the conclusion held.
type PartPair = (bool, usize, u32, u32, bool);

#[allow(clippy::too_many_arguments)]
pub fn search(m: &Model, mach: &mut Machine, codec: &mut Codec, inst: &Instance, cfg: &V, settings: &str, instance: &str, steps: u32, cap: usize, budget: Option<&crate::budget::Budget>, deadline: std::time::Instant) -> R<PairOutcome> {
    if claims(m).is_empty() {
        return Ok(PairOutcome::default());
    }
    let graph = (|| {
        let step_choices: Vec<Vec<crate::explore::Choice>> = m
            .steps
            .iter()
            .map(|s| crate::explore::choices(mach, &m.prog.type_code(s.ctor).unwrap(), s.n_params + s.n_hidden, s.n_params, cfg))
            .collect::<R<_>>()?;
        let g = build(m, mach, codec, &step_choices, cfg, steps, cap, &BTreeSet::new(), budget, deadline)?;
        Ok((step_choices, g))
    })();
    search_in(m, mach, codec, inst, cfg, settings, instance, &graph, deadline)
}

/// The two-run claims that read something of each run.
fn claims(m: &Model) -> Vec<usize> {
    m.claims.iter().enumerate().filter(|(_, c)| c.role == allium_elab::ClaimRole::TwoRun && !c.pairs.is_empty()).map(|(i, _)| i).collect()
}

/// [`search`] over a graph already built (by [`crate::liveness::reachable`], shared with the
/// search for loops: which actions are fair changes no state or edge, only how they are grouped).
#[allow(clippy::too_many_arguments)]
pub(crate) fn search_in(m: &Model, mach: &mut Machine, codec: &mut Codec, inst: &Instance, cfg: &V, settings: &str, instance: &str, graph: &R<(Vec<Vec<crate::explore::Choice>>, Graph)>, deadline: std::time::Instant) -> R<PairOutcome> {
    let mut out = PairOutcome::default();
    let claims = claims(m);
    if claims.is_empty() {
        return Ok(out);
    }
    let (step_choices, g) = graph.as_ref().map_err(Clone::clone)?;
    let (step_choices, g) = (step_choices.as_slice(), g);
    out.states = g.rows.len();
    out.capped = g.capped;
    let keys = render::business_keys(m, inst);
    for &ci in &claims {
        let c = &m.claims[ci];
        let originals: Vec<usize> = c.pairs.iter().map(|(a, _)| *a).collect();
        // One state per class (the first reached, so a shortest run), in order of depth.
        // A class is the atoms at the positions of those fields: equal exactly where the
        // values are.
        let ranges: Vec<std::ops::Range<usize>> = originals.iter().map(|f| codec.field_range(*f)).collect();
        let mut seen: crate::fx::FxHashMap<Vec<u32>, u32> = Default::default();
        let mut reps: Vec<u32> = Vec::new();
        let mut key: Vec<u32> = Vec::new();
        for (id, row) in g.rows.iter().enumerate() {
            key.clear();
            for r in &ranges {
                key.extend_from_slice(&row[r.clone()]);
            }
            if seen.contains_key(&key) {
                continue;
            }
            if let std::collections::hash_map::Entry::Vacant(v) = seen.entry(key.clone()) {
                v.insert(id as u32);
                reps.push(id as u32);
            }
        }
        out.classes = out.classes.max(reps.len());
        // The claim and its parts, applied to the settings.
        let apply = |mach: &mut Machine, k: usize| {
            let f = mach.constant(m.claims[k].cid);
            mach.apply(f, cfg.clone())
        };
        let whole = apply(mach, ci);
        let prefix = format!("{}.$", c.name);
        let parts: Vec<usize> = m.claims.iter().enumerate().filter(|(_, k)| k.name.starts_with(&prefix)).map(|(k, _)| k).collect();
        let conds: Vec<usize> = parts.iter().copied().filter(|k| m.claims[*k].name.contains(".$if-")).collect();
        let then = parts.iter().copied().find(|k| m.claims[*k].name.ends_with(".$then"));
        let part_vals: Vec<V> = conds.iter().map(|k| apply(mach, *k)).collect();
        let then_val = then.map(|k| apply(mach, k));
        let mut best: Option<(usize, u32, u32)> = None;
        let mut covered: Option<(usize, u32, u32)> = None;
        // Per condition part: (only this part fails?, length, a, b).
        let mut np: Vec<Option<PartPair>> = vec![None; conds.len()];
        let decoded: Vec<(V, Vec<V>)> = reps.iter().map(|id| codec.decode(g.rows.row(*id))).collect();
        for (ia, a) in reps.iter().enumerate() {
            for (ib, b) in reps.iter().enumerate() {
                if ia == ib {
                    continue;
                }
                if out.pairs % 4096 == 0 && std::time::Instant::now() > deadline {
                    out.capped = true;
                    break;
                }
                out.pairs += 1;
                let mut fields = decoded[ia].1.clone();
                for (orig, copy) in &c.pairs {
                    fields[*copy] = decoded[ib].1[*orig].clone();
                }
                let sv = V::Head(m.state_mk, std::rc::Rc::new(fields));
                let len = (g.depth[*a as usize] + g.depth[*b as usize]) as usize;
                let p = mach.apply(whole.clone(), sv.clone());
                if !mach.decide(&p)? && best.is_none_or(|(l, _, _)| len < l) {
                    best = Some((len, *a, *b));
                }
                if conds.is_empty() {
                    continue;
                }
                let mut held = Vec::with_capacity(conds.len());
                for v in &part_vals {
                    let p = mach.apply(v.clone(), sv.clone());
                    held.push(mach.decide(&p)?);
                }
                if held.iter().all(|h| *h) {
                    *out.met.entry(ci).or_default() += 1;
                    if covered.is_none_or(|(l, _, _)| len < l) {
                        covered = Some((len, *a, *b));
                    }
                }
                for k in 0..conds.len() {
                    if held[k] {
                        continue;
                    }
                    let alone = held.iter().enumerate().all(|(j, h)| j == k || *h);
                    let better = match &np[k] {
                        None => true,
                        Some((was_alone, l, _, _, _)) => (alone && !was_alone) || (alone == *was_alone && len < *l),
                    };
                    if better {
                        let concl = match &then_val {
                            Some(t) => {
                                let p = mach.apply(t.clone(), sv.clone());
                                mach.decide(&p)?
                            }
                            None => true,
                        };
                        np[k] = Some((alone, len, *a, *b, concl));
                    }
                }
            }
        }
        if let Some((_, a, b)) = best {
            let mut t = pair_trace(m, g, codec, step_choices, a, b, settings, instance, &keys);
            t.note = format!("run A ({} steps) and run B ({} steps) are two runs of the same system; the claim fails on the pair", g.depth[a as usize], g.depth[b as usize]);
            out.violation.insert(ci, t);
        }
        if let Some((_, a, b)) = covered {
            let mut t = pair_trace(m, g, codec, step_choices, a, b, settings, instance, &keys);
            t.note = format!("run A ({} steps) and run B ({} steps): every part of the condition holds", g.depth[a as usize], g.depth[b as usize]);
            out.exercised.insert(ci, t);
        }
        let mut shown = Vec::new();
        for (k, found) in conds.iter().zip(np) {
            let Some((alone, _, a, b, concl)) = found else { continue };
            let mut t = pair_trace(m, g, codec, step_choices, a, b, settings, instance, &keys);
            t.note = format!(
                "run A ({} steps) and run B ({} steps): this part of the condition fails{}, so the claim says nothing about the pair; its conclusion {} there",
                g.depth[a as usize],
                g.depth[b as usize],
                if alone { " and the other parts hold" } else { " (no pair in the scope fails it alone)" },
                if concl { "holds" } else { "does not hold" }
            );
            shown.push((m.claims[*k].text.clone(), t, concl));
        }
        out.not_promised.insert(ci, shown);
    }
    Ok(out)
}

/// The two runs leading to states `a` and `b`, one after the other, as one trace.
#[allow(clippy::too_many_arguments)]
fn pair_trace(m: &Model, g: &Graph, codec: &Codec, step_choices: &[Vec<crate::explore::Choice>], a: u32, b: u32, settings: &str, instance: &str, keys: &[(String, String)]) -> Trace {
    let mut steps = Vec::new();
    let mut summary = Vec::new();
    let mut step_ids = Vec::new();
    let mut assumed = BTreeSet::new();
    for (run, end) in [("A", a), ("B", b)] {
        let mut path = Vec::new();
        let mut at = end;
        while at != 0 {
            let (p, si, ch) = g.parent[at as usize];
            path.push((p, si, ch, at));
            at = p;
        }
        path.reverse();
        let mut words = Vec::new();
        if path.is_empty() {
            steps.push(format!("run {run}: no steps"));
        }
        for (k, (from, si, ch, to)) in path.iter().enumerate() {
            let si = *si as usize;
            let args = step_choices[si][*ch as usize].params_data.clone().unwrap_or_default();
            let lbl = render::label(m, si, &args);
            let changes = render::diff(m, &codec.data(g.rows.row(*from)), &codec.data(g.rows.row(*to)), false);
            let ch = if changes.is_empty() { "nothing changes".to_string() } else { changes.join(", ") };
            let head = if k == 0 { format!("run {run}: ") } else { "        ".to_string() };
            steps.push(render::with_keys(&format!("{head}{lbl:<20} {ch}"), keys));
            words.push(render::with_keys(&lbl, keys));
            step_ids.push(si);
            for x in &m.steps[si].assumed {
                assumed.insert(x.clone());
            }
        }
        summary.push(format!("run {run}: {}", if words.is_empty() { "no steps".to_string() } else { words.join(", ") }));
    }
    Trace {
        settings: settings.to_string(),
        instance: instance.to_string(),
        len: (g.depth[a as usize] + g.depth[b as usize]) as usize,
        summary: summary.join("; "),
        steps,
        note: String::new(),
        coincidences: 0,
        assumed,
        step_ids,
        last_changed: Vec::new(),
        at_least: None,
    }
}
