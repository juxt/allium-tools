//! Liveness as a run ending in a loop (SCOPE-2 as amended; decided 2026-12-13).
//!
//! A liveness promise `every x. P implies eventually(Q)` fails on an infinite run that reaches a
//! state where `P(x)` holds and `Q(x)` does not, and never reaches `Q(x)` afterwards. In a model
//! such a run can be shown as a finite prefix followed by a loop (as TLC, SPIN and Alloy 6 show
//! it). The search builds every state reachable within the scope's steps (no symmetry, no
//! partial-order reduction: both would need their own argument for loops), then, for each value
//! of the binders:
//!
//! * the region where `Q(x)` does not hold, entered at a state where `P(x)` holds;
//! * its strongly connected parts. Every state may also repeat itself (stuttering: a run may stop
//!   anywhere unless fairness makes it go on), so each state alone is a candidate loop;
//! * a candidate is kept only if it keeps every promise relied on (`every y. A implies
//!   eventually(B)` of a component checked before this one, with no violation there): a loop
//!   that passes through `A(y)` must pass through `B(y)`. Where it does not, the states with
//!   `A(y)` are taken out and the rest searched again (the Emerson-Lei refinement);
//! * and is fair to the promising component's own actions (each action, for each choice of its
//!   arguments), of the kind its fairness promise names (2026-12-13): weak, one enabled in every
//!   state of the loop must be taken in it (so a part that fails this is dropped, with every loop
//!   inside it); strong, one enabled in some state of the loop must be taken in it (the states
//!   enabling one that is not are taken out and the rest searched again). With no fairness
//!   promise written, weak is assumed, and the verdict says so.
//!
//! A part that survives gives a run ending in a loop: the shortest run from the start to a state
//! where `P(x)` holds, on within the region to the loop, and a loop through the part that takes or
//! disables every action fairness asks for. Where none survives and the region reaches a state
//! the bound left unexpanded, the search could not close a loop (states did not repeat: rising
//! counters, growing logs, fresh identities): the verdict is inconclusive, never "no violation".

use crate::exec::{Data, Machine, Purpose, R, V};
use crate::explore::{choices, Choice, Trace};
use crate::fx::FxHashMap;
use crate::instance::Instance;
use crate::model::Model;
use crate::render;
use crate::seen::States;
use crate::budget::Budget;
use crate::state::Codec;
use std::collections::{BTreeSet, VecDeque};

/// What the search found for one liveness promise in one exploration.
#[derive(Clone, Debug)]
pub enum Found {
    /// A run ending in a loop in which the promise never comes true.
    Loop(Trace),
    /// No loop was found, and the search could not close one; why.
    Inconclusive(String),
    /// Every run explored to its end, and none ends in such a loop.
    None,
}

/// One edge of the graph: the state reached, the step, its choice, and the fair action it is.
#[derive(Clone, Copy)]
pub(crate) struct Edge {
    pub(crate) to: u32,
    pub(crate) step: u16,
    pub(crate) choice: u32,
}

/// Every state reachable within the bound, with its edges and the fair actions enabled in it.
///
/// States are expanded in the order they are numbered (breadth first), so the edges of every
/// state, and the fair actions enabled in it, are kept end to end: those of state `s` run from
/// `succ_at[s]` to `succ_at[s + 1]` (none where `s` was not expanded).
pub(crate) struct Graph {
    pub(crate) rows: States,
    /// The shortest way to each state from the start: parent, step, choice.
    pub(crate) parent: Vec<(u32, u16, u32)>,
    pub(crate) depth: Vec<u32>,
    expanded: Vec<bool>,
    edges: Vec<Edge>,
    succ_at: Vec<u64>,
    /// The fair actions (groups) enabled in each state, sorted.
    enabled_all: Vec<u32>,
    enabled_at: Vec<u64>,
    /// Per group: the instance whose action it is, and how it reads.
    groups: Vec<(String, String)>,
    /// Per step, per choice: the fair action (group) it is, if any (kept here, not on every
    /// edge: it depends on the step and choice alone).
    group_at: Vec<Vec<Option<u32>>>,
    /// Guard conditions that failed where the step's trailing condition says why (a send that
    /// waits for a take, a write beyond the scope's numbers): state, step, choice, condition, in the
    /// order the states were expanded. The safety search reads them for deadlocks and cut runs
    /// when it walks this graph ([`crate::explore`]).
    pub(crate) fails: Vec<(u32, u16, u32, u16)>,
    pub(crate) capped: bool,
    /// The time cap was hit (the graph stops where it was).
    pub(crate) timed_out: bool,
    /// Where the memory budget first left a new state out: the state expanded, the step and choice,
    /// and the row left out. The safety search walking this graph stops there, as it would on its
    /// own.
    pub(crate) first_drop: Option<(u32, u16, u32, Box<[u32]>)>,
}

impl Graph {
    fn new(start: &[u32]) -> Graph {
        let mut rows = States::new(start.len());
        rows.insert(start);
        Graph {
            rows,
            parent: vec![(0, 0, 0)],
            depth: vec![0],
            expanded: vec![false],
            edges: Vec::new(),
            succ_at: vec![0],
            enabled_all: Vec::new(),
            enabled_at: vec![0],
            groups: Vec::new(),
            group_at: Vec::new(),
            fails: Vec::new(),
            capped: false,
            timed_out: false,
            first_drop: None,
        }
    }

    /// The edges out of state `s`, in the order of steps and their choices.
    pub(crate) fn succ(&self, s: usize) -> &[Edge] {
        match (self.succ_at.get(s), self.succ_at.get(s + 1)) {
            (Some(a), Some(b)) => &self.edges[*a as usize..*b as usize],
            _ => &[],
        }
    }

    /// The fair action an edge takes, if any.
    fn group(&self, e: &Edge) -> Option<u32> {
        self.group_at.get(e.step as usize).and_then(|g| g.get(e.choice as usize)).copied().flatten()
    }

    /// The failed guard conditions with a trailing reason at state `s` (see [`Graph::fails`]).
    pub(crate) fn fails_of(&self, s: u32) -> &[(u32, u16, u32, u16)] {
        let a = self.fails.partition_point(|f| f.0 < s);
        let b = self.fails.partition_point(|f| f.0 <= s);
        &self.fails[a..b]
    }

    /// The fair actions enabled in state `s`, sorted.
    fn enabled(&self, s: usize) -> &[u32] {
        match (self.enabled_at.get(s), self.enabled_at.get(s + 1)) {
            (Some(a), Some(b)) => &self.enabled_all[*a as usize..*b as usize],
            _ => &[],
        }
    }

    /// Record the expansion of state `s`, the next in order: its edges, the fair actions
    /// enabled in it, and whether its future is known (a step cut by the number bound leaves it
    /// unknown).
    fn expand(&mut self, s: u32, edges: &[Edge], enabled: impl IntoIterator<Item = u32>, known: bool) {
        // States passed over (at the bound) have no edges.
        while self.succ_at.len() <= s as usize {
            self.succ_at.push(self.edges.len() as u64);
            self.enabled_at.push(self.enabled_all.len() as u64);
        }
        debug_assert_eq!(self.succ_at.len(), s as usize + 1, "states expanded out of order");
        self.edges.extend_from_slice(edges);
        self.enabled_all.extend(enabled);
        self.succ_at.push(self.edges.len() as u64);
        self.enabled_at.push(self.enabled_all.len() as u64);
        self.expanded[s as usize] = known;
    }

    /// Keep a new state reached from `parent` by step `si`, choice `ci`.
    fn add(&mut self, row: &[u32], parent: u32, si: u16, ci: u32) -> u32 {
        let (t, _) = self.rows.insert(row);
        self.parent.push((parent, si, ci));
        self.depth.push(self.depth[parent as usize] + 1);
        self.expanded.push(false);
        t
    }
}

/// The truth of one liveness promise's premise and goal in every state, for one value of its
/// binders.
struct Bits {
    premise: Vec<bool>,
    goal: Vec<bool>,
}

/// One liveness promise in one exploration: its values per binder value, and what was found.
struct Live {
    tuples: Vec<Vec<V>>,
    tuple_text: Vec<String>,
    bits: Vec<Bits>,
    found: Found,
    /// The promises relied on, and those that could not be (with why).
    relied: Vec<String>,
    not_relied: Vec<String>,
}

/// The outcome of the search for every liveness promise of the model in one exploration.
#[derive(Clone, Debug)]
pub struct Outcome {
    pub found: Vec<Found>,
    pub relied: Vec<Vec<String>>,
    pub not_relied: Vec<Vec<String>>,
    pub states: usize,
}

/// Search one instance under one value of the settings for runs ending in a loop that break
/// the model's liveness promises, in the order the model lists them (each after those it relies
/// on).
#[allow(clippy::too_many_arguments)]
pub fn search(m: &Model, mach: &mut Machine, codec: &mut Codec, inst: &Instance, cfg: &V, settings: &str, instance: &str, steps: u32, cap: usize, budget: Option<&Budget>, deadline: std::time::Instant) -> R<Outcome> {
    let graph = reachable(m, mach, codec, cfg, steps, cap, budget, deadline);
    search_in(m, mach, codec, inst, cfg, settings, instance, cap, &graph)
}

/// Every step's choices under the settings `cfg`, and every state reachable within `steps` with
/// every edge, the actions the liveness promises are fair to grouped ([`build`]). The search for
/// loops and the search of pairs of runs read the same graph.
#[allow(clippy::too_many_arguments)]
pub(crate) fn reachable(m: &Model, mach: &mut Machine, codec: &mut Codec, cfg: &V, steps: u32, cap: usize, budget: Option<&Budget>, deadline: std::time::Instant) -> R<(Vec<Vec<Choice>>, Graph)> {
    let step_choices: Vec<Vec<Choice>> = m
        .steps
        .iter()
        .map(|s| choices(mach, &m.prog.type_code(s.ctor).unwrap(), s.n_params + s.n_hidden, s.n_params, cfg))
        .collect::<R<_>>()?;
    let fair_owners: BTreeSet<&str> = m.live.iter().flat_map(|l| l.fair.iter().map(String::as_str)).collect();
    let g = build(m, mach, codec, &step_choices, cfg, steps, cap, &fair_owners, budget, deadline)?;
    Ok((step_choices, g))
}

/// [`search`] over a graph already built ([`reachable`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn search_in(m: &Model, mach: &mut Machine, codec: &mut Codec, inst: &Instance, cfg: &V, settings: &str, instance: &str, cap: usize, graph: &R<(Vec<Vec<Choice>>, Graph)>) -> R<Outcome> {
    let (step_choices, g) = graph.as_ref().map_err(Clone::clone)?;
    let (step_choices, g) = (step_choices.as_slice(), g);
    let keys = render::business_keys(m, inst);
    let mut lives: Vec<Live> = Vec::new();
    for (li, l) in m.live.iter().enumerate() {
        let (tuples, tuple_text, bits) = values(m, mach, codec, g, cfg, l.premise, l.goal)?;

        let mut live = Live { tuples, tuple_text, bits, found: Found::None, relied: Vec::new(), not_relied: Vec::new() };
        // The promises relied on: those of the components it relies on, checked before it, with
        // no violation in this exploration.
        let mut relied: Vec<usize> = Vec::new();
        for (r, (earlier, checked)) in m.live[..li].iter().zip(&lives).enumerate() {
            if !l.relies.contains(&earlier.owner) {
                continue;
            }
            match &checked.found {
                Found::None => {
                    relied.push(r);
                    live.relied.push(earlier.name.clone());
                }
                Found::Loop(_) => live.not_relied.push(format!("`{}`, which fails here", earlier.name)),
                Found::Inconclusive(_) => live.not_relied.push(format!("`{}`, which is inconclusive here", earlier.name)),
            }
        }
        let fair: Vec<bool> = g.groups.iter().map(|(o, _)| l.fair.contains(o)).collect();
        let strong = l.fairness == "strong";
        let mut best: Option<Trace> = None;
        let mut inconclusive: Option<String> = None;
        for t in 0..live.tuples.len() {
            match analyse(m, g, &live.bits[t], &relied, &lives, &fair, strong, codec, step_choices, settings, instance, &keys)? {
                Found::Loop(mut tr) => {
                    if !live.tuple_text[t].is_empty() {
                        tr.note = format!("{}; fails for {}", tr.note, live.tuple_text[t]);
                    }
                    if best.as_ref().is_none_or(|b| tr.len < b.len) {
                        best = Some(tr);
                    }
                }
                Found::Inconclusive(why) => {
                    inconclusive.get_or_insert(if live.tuple_text[t].is_empty() { why } else { format!("{why} (for {})", live.tuple_text[t]) });
                }
                Found::None => {}
            }
        }
        live.found = match (best, inconclusive) {
            (Some(t), _) => Found::Loop(t),
            (None, Some(w)) => Found::Inconclusive(w),
            (None, None) if g.capped => Found::Inconclusive(format!("the memory budget ({cap} states of this width) or the time budget stopped the search before every state was reached")),
            (None, None) => Found::None,
        };
        lives.push(live);
    }
    Ok(Outcome {
        found: lives.iter().map(|l| l.found.clone()).collect(),
        relied: lives.iter().map(|l| l.relied.clone()).collect(),
        not_relied: lives.iter().map(|l| l.not_relied.clone()).collect(),
        states: g.rows.len(),
    })
}

/// Every state reachable within `steps`, breadth first, with every edge.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build(m: &Model, mach: &mut Machine, codec: &mut Codec, step_choices: &[Vec<Choice>], _cfg: &V, steps: u32, cap: usize, fair_owners: &BTreeSet<&str>, budget: Option<&Budget>, deadline: std::time::Instant) -> R<Graph> {
    let start_v = mach.named(&format!("{}.start", m.component));
    let mut start = codec.encode(mach, &start_v, None)?;
    // A budget: the run's counts of budgeted actions, kept after the row's own positions.
    let width = codec.width();
    if let Some(b) = budget {
        start = b.start(&start).into();
    }
    let mut g = Graph::new(&start);
    let mut group_of: FxHashMap<(u16, Vec<Data>), u32> = FxHashMap::default();
    // Per step and choice, its fair action, once known (the outer `None`: not yet met).
    let mut group_at: Vec<Vec<Option<Option<u32>>>> = step_choices.iter().map(|cs| vec![None; cs.len()]).collect();
    let mut row: Vec<u32> = Vec::with_capacity(start.len());
    let mut dec = crate::memo::Decoded::default();
    let mut edges = Vec::new();
    let mut enabled = BTreeSet::new();
    let mut fs = Vec::new();
    let mut next: Vec<u32> = Vec::with_capacity(start.len());
    // Arms of one action are one fair action: each step's first step of the same action.
    let key_step: Vec<u16> = m
        .steps
        .iter()
        .enumerate()
        .map(|(si, s)| s.owner.as_ref().and_then(|o| m.steps.iter().position(|x| x.owner.as_ref() == Some(o))).unwrap_or(si) as u16)
        .collect();
    let mut queue: VecDeque<u32> = VecDeque::from([0]);
    while let Some(id) = queue.pop_front() {
        if g.depth[id as usize] >= steps {
            continue;
        }
        // The time cap: what is left unexpanded keeps every verdict from "no violation". Checked
        // every 16 states: a state can take long to expand, and a re-check's cap must hold.
        if id % 16 == 0 && std::time::Instant::now() > deadline {
            g.capped = true;
            g.timed_out = true;
            break;
        }
        row.clear();
        row.extend_from_slice(g.rows.row(id));
        dec.clear();
        edges.clear();
        enabled.clear();
        // A step cut by the number bound leaves this state's future unknown: it is treated as
        // unexpanded, never as a state the run may stay in.
        let mut cut = false;
        for (si, step) in m.steps.iter().enumerate() {
            // A step the budget holds back here leads nowhere, but a fair action it would be
            // still counts as enabled: a run that stays where only the budget holds it back is
            // not a fair run of the system ([`crate::budget`]).
            let held_back = budget.is_some_and(|b| !b.allows(&row, width, si));
            crate::memo::fire(mach, codec, si, &step_choices[si], step.n_hyps, &row, &mut dec, &mut fs).map_err(|e| format!("cannot run `{}`: {e}", step.signature))?;
            for (ci, post) in fs.drain(..).enumerate() {
                let post = match post {
                    Ok(p) => p,
                    Err(h) => {
                        if let Some((from, ts)) = &step.trailing {
                            if (h as usize) >= *from {
                                match ts.get(h as usize - from) {
                                    Some(allium_elab::compose::Trailing::WithinNumbers(_)) => {
                                        cut = true;
                                        g.fails.push((id, si as u16, ci as u32, h));
                                    }
                                    Some(allium_elab::compose::Trailing::Wait(_)) => g.fails.push((id, si as u16, ci as u32, h)),
                                    _ => {}
                                }
                            }
                        }
                        continue;
                    }
                };
                let known = group_at[si][ci];
                let group = match &step.owner {
                    _ if known.is_some() => {
                        let gid = known.flatten();
                        if let Some(gid) = gid {
                            enabled.insert(gid);
                        }
                        gid
                    }
                    Some((o, _)) if fair_owners.contains(o.as_str()) => {
                        let params = step_choices[si][ci].params_data.clone()?;
                        // One fair action per component action and choice of its arguments,
                        // whichever arm of it fires.
                        let n = g.groups.len() as u32;
                        let gid = *group_of.entry((key_step[si], params.clone())).or_insert_with(|| {
                            let shown = render::label(m, si, &params);
                            let head = shown.split(" / ").next().unwrap_or(&shown).split(" [").next().unwrap_or(&shown).to_string();
                            let args = if params.is_empty() { String::new() } else { format!("({})", params.iter().map(|d| render::data(m, d)).collect::<Vec<_>>().join(", ")) };
                            g.groups.push((o.clone(), format!("{head}{args}")));
                            n
                        });
                        enabled.insert(gid);
                        Some(gid)
                    }
                    _ => None,
                };
                group_at[si][ci] = Some(group);
                if held_back {
                    continue;
                }
                post.write(mach, codec, &row, &mut dec, &mut next).map_err(|e| format!("cannot run `{}`: {e}", step.signature))?;
                if let Some(b) = budget {
                    b.carry(&row, width, si, &mut next);
                }
                let to = match g.rows.find(&next) {
                    Some(t) => t,
                    None => {
                        if g.rows.len() >= cap {
                            g.capped = true;
                            if g.first_drop.is_none() {
                                g.first_drop = Some((id, si as u16, ci as u32, next.as_slice().into()));
                            }
                            continue;
                        }
                        let t = g.add(&next, id, si as u16, ci as u32);
                        queue.push_back(t);
                        t
                    }
                };
                edges.push(Edge { to, step: si as u16, choice: ci as u32 });
            }
        }
        g.expand(id, &edges, enabled.iter().copied(), !cut);
    }
    g.group_at = group_at.into_iter().map(|cs| cs.into_iter().map(Option::flatten).collect()).collect();
    Ok(g)
}

/// Every value of a promise's binders, and its premise and goal in every state for each.
#[allow(clippy::type_complexity)]
fn values(m: &Model, mach: &mut Machine, codec: &mut Codec, g: &Graph, cfg: &V, premise: usize, goal: usize) -> R<(Vec<Vec<V>>, Vec<String>, Vec<Bits>)> {
    let pc = &m.claims[premise];
    let p_cfg = {
        let f = mach.constant(pc.cid);
        mach.apply(f, cfg.clone())
    };
    let q_cfg = {
        let f = mach.constant(m.claims[goal].cid);
        mach.apply(f, cfg.clone())
    };
    // The binders' values: they range over the instance's carriers, the same in every state.
    let (sv0, _) = codec.decode(g.rows.row(0));
    let mut tuples: Vec<Vec<V>> = vec![Vec::new()];
    {
        let mut v = mach.apply(p_cfg.clone(), sv0);
        for _ in 0..pc.binders.len() {
            let V::Pi(dom, clo) = v else { return Err("a liveness promise's binders (an explorer bug)".into()) };
            let xs = mach.values_of(&dom, Purpose::Quantifier)?;
            let Some(x0) = xs.first().cloned() else {
                return Ok((Vec::new(), Vec::new(), Vec::new()));
            };
            tuples = tuples.into_iter().flat_map(|t| xs.iter().map(move |x| { let mut t = t.clone(); t.push(x.clone()); t })).collect();
            v = mach.inst(&clo, x0);
        }
    }
    let tuple_text: Vec<String> = tuples
        .iter()
        .map(|t| {
            t.iter()
                .zip(&pc.binders)
                .filter_map(|(x, n)| mach.to_data_untyped(x).ok().map(|d| format!("{n} = {}", render::data(m, &d))))
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect();
    let mut bits: Vec<Bits> = tuples.iter().map(|_| Bits { premise: Vec::with_capacity(g.rows.len()), goal: Vec::with_capacity(g.rows.len()) }).collect();
    let mut dec = crate::memo::Decoded::default();
    for row in g.rows.iter() {
        // Decoded, and applied to the state, only where some value of the binders is not
        // remembered ([`crate::memo`]; without it, always).
        dec.clear();
        let mut p: Option<V> = None;
        let mut q: Option<V> = None;
        for (ti, (t, b)) in tuples.iter().zip(bits.iter_mut()).enumerate() {
            let pb = crate::memo::claim_holds(mach, codec, premise, ti as u32, row, &mut |mach, codec| {
                let pv = p.get_or_insert_with(|| mach.apply(p_cfg.clone(), dec.get(codec, row).0.clone())).clone();
                holds(mach, &pv, t)
            })??;
            let qb = crate::memo::claim_holds(mach, codec, goal, ti as u32, row, &mut |mach, codec| {
                let qv = q.get_or_insert_with(|| mach.apply(q_cfg.clone(), dec.get(codec, row).0.clone())).clone();
                holds(mach, &qv, t)
            })??;
            b.premise.push(pb);
            b.goal.push(qb);
        }
    }
    Ok((tuples, tuple_text, bits))
}

/// A claim's value in a state, at one value of its leading binders.
fn holds(mach: &mut Machine, v: &V, tuple: &[V]) -> R<bool> {
    let mut v = v.clone();
    for x in tuple {
        let V::Pi(_, clo) = v else { return Err("a liveness promise's binders (an explorer bug)".into()) };
        v = mach.inst(&clo, x.clone());
    }
    mach.decide(&v)
}

/// The search for one value of the binders.
#[allow(clippy::too_many_arguments)]
fn analyse(
    m: &Model,
    g: &Graph,
    bits: &Bits,
    relied: &[usize],
    lives: &[Live],
    fair: &[bool],
    strong: bool,
    codec: &Codec,
    step_choices: &[Vec<Choice>],
    settings: &str,
    instance: &str,
    keys: &[(String, String)],
) -> R<Found> {
    let n = g.rows.len();
    let in_region = |s: usize| !bits.goal[s];
    // The region entered where the premise holds and the goal does not.
    let mut reach: Vec<bool> = (0..n).map(|s| bits.premise[s] && in_region(s)).collect();
    let mut queue: VecDeque<u32> = (0..n as u32).filter(|s| reach[*s as usize]).collect();
    if queue.is_empty() {
        return Ok(Found::None);
    }
    while let Some(s) = queue.pop_front() {
        for e in g.succ(s as usize) {
            if in_region(e.to as usize) && !reach[e.to as usize] {
                reach[e.to as usize] = true;
                queue.push_back(e.to);
            }
        }
    }
    let open: Vec<usize> = (0..n).filter(|s| reach[*s] && !g.expanded[*s]).collect();
    let nodes: Vec<bool> = (0..n).map(|s| reach[s] && g.expanded[s]).collect();
    // Promises relied on, each value of their binders: (A, B) in every state.
    let constraints: Vec<(&Bits, usize, usize)> = relied.iter().flat_map(|r| lives[*r].bits.iter().enumerate().map(move |(t, b)| (b, *r, t))).collect();
    // Fair parts: strongly connected parts that keep every promise relied on and are fair.
    let mut fair_parts: Vec<Vec<u32>> = Vec::new();
    let mut work: Vec<Vec<u32>> = sccs(g, &nodes);
    while let Some(c) = work.pop() {
        // A loop through A(y) must pass through B(y).
        let mut drop = vec![false; c.len()];
        let mut any = false;
        for (b, _, _) in &constraints {
            if c.iter().any(|s| b.goal[*s as usize]) {
                continue;
            }
            for (i, s) in c.iter().enumerate() {
                if b.premise[*s as usize] {
                    drop[i] = true;
                    any = true;
                }
            }
        }
        if any {
            let mut keep = vec![false; n];
            for (i, s) in c.iter().enumerate() {
                if !drop[i] {
                    keep[*s as usize] = true;
                }
            }
            work.extend(sccs(g, &keep));
            continue;
        }
        // Strong fairness (2026-12-13): an action enabled in some state of the part must be taken
        // in it; where one is not, the states enabling it cannot be on a fair loop, and the rest
        // is searched again (the Emerson-Lei refinement, as for promises relied on).
        if strong {
            let inside: BTreeSet<u32> = c.iter().copied().collect();
            let taken: BTreeSet<u32> = c.iter().flat_map(|s| g.succ(*s as usize).iter().filter(|e| inside.contains(&e.to)).filter_map(|e| g.group(e))).collect();
            let starved: BTreeSet<u32> = c.iter().flat_map(|s| g.enabled(*s as usize).iter().copied()).filter(|x| fair[*x as usize] && !taken.contains(x)).collect();
            if !starved.is_empty() {
                let mut keep = vec![false; n];
                for s in &c {
                    if !g.enabled(*s as usize).iter().any(|x| starved.contains(x)) {
                        keep[*s as usize] = true;
                    }
                }
                work.extend(sccs(g, &keep));
                continue;
            }
            fair_parts.push(c);
            continue;
        }
        // Weak fairness: an action enabled in every state of the part is taken in it.
        if unfair_action(g, &c, fair).is_none() {
            fair_parts.push(c);
        }
    }
    if fair_parts.is_empty() {
        if open.is_empty() {
            return Ok(Found::None);
        }
        return Ok(Found::Inconclusive(rising(m, g, codec, &open)));
    }
    // The shortest prefix: a state where the premise holds from which a fair part is reached.
    let mut part_of = vec![usize::MAX; n];
    for (i, c) in fair_parts.iter().enumerate() {
        for s in c {
            part_of[*s as usize] = i;
        }
    }
    let mut preds: Vec<Vec<u32>> = vec![Vec::new(); n];
    for s in 0..n {
        if nodes[s] {
            for e in g.succ(s) {
                if nodes[e.to as usize] {
                    preds[e.to as usize].push(s as u32);
                }
            }
        }
    }
    let mut reaches = vec![false; n];
    let mut queue: VecDeque<u32> = (0..n as u32).filter(|s| part_of[*s as usize] != usize::MAX).collect();
    for s in &queue {
        reaches[*s as usize] = true;
    }
    while let Some(s) = queue.pop_front() {
        for p in &preds[s as usize] {
            if !reaches[*p as usize] {
                reaches[*p as usize] = true;
                queue.push_back(*p);
            }
        }
    }
    let Some(s0) = (0..n).filter(|s| nodes[*s] && bits.premise[*s] && reaches[*s]).min_by_key(|s| g.depth[*s]) else {
        return Ok(Found::None);
    };
    // From the start to s0, then within the region to the nearest state of a fair part.
    let mut path: Vec<(u32, u16, u32)> = Vec::new();
    let mut at = s0 as u32;
    while at != 0 {
        let (p, st, ch) = g.parent[at as usize];
        path.push((p, st, ch));
        at = p;
    }
    path.reverse();
    let to_part = bfs_path(g, s0 as u32, &nodes, |s| part_of[s as usize] != usize::MAX).ok_or("a fair part was not reached (an explorer bug)")?;
    let entry = to_part.last().map(|e| e.to).unwrap_or(s0 as u32);
    let prefix: Vec<(u32, Edge)> = {
        let mut v: Vec<(u32, Edge)> = path.iter().map(|(p, st, ch)| (*p, *g.succ(*p as usize).iter().find(|e| e.step == *st && e.choice == *ch).unwrap())).collect();
        let mut from = s0 as u32;
        for e in &to_part {
            v.push((from, *e));
            from = e.to;
        }
        v
    };
    let part = &fair_parts[part_of[entry as usize]];
    let cycle = fair_cycle(g, part, entry, fair, strong, &constraints);
    // The run up to the loop keeps the promises relied on too: one that becomes due before the
    // loop must come true by the end of it.
    let states_before: Vec<u32> = std::iter::once(0).chain(prefix.iter().map(|(_, e)| e.to)).collect();
    let on_cycle: Vec<u32> = std::iter::once(entry).chain(cycle.iter().map(|(_, e)| e.to)).collect();
    for (b, r, _) in &constraints {
        for (i, s) in states_before.iter().enumerate() {
            if b.premise[*s as usize] && !b.goal[*s as usize] {
                let later = states_before[i..].iter().chain(&on_cycle).any(|x| b.goal[*x as usize]);
                if !later {
                    return Ok(Found::Inconclusive(format!(
                        "a run ending in a loop was found, but the run to the loop breaks `{}`, which this promise relies on, before the loop begins; the tool does not yet look for another run to the loop",
                        m.live[*r].name
                    )));
                }
            }
        }
    }
    Ok(Found::Loop(lasso(m, g, codec, step_choices, &prefix, &cycle, entry, fair, settings, instance, keys)))
}

/// The strongly connected parts of the graph restricted to `keep` (Tarjan, without recursion).
fn sccs(g: &Graph, keep: &[bool]) -> Vec<Vec<u32>> {
    let n = g.rows.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on = vec![false; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut out = Vec::new();
    let mut next = 0u32;
    for root in 0..n {
        if !keep[root] || index[root] != u32::MAX {
            continue;
        }
        let mut call: Vec<(u32, usize)> = vec![(root as u32, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root as u32);
        on[root] = true;
        while let Some(&mut (v, ref mut i)) = call.last_mut() {
            let vs = v as usize;
            if *i < g.succ(vs).len() {
                let w = g.succ(vs)[*i].to as usize;
                *i += 1;
                if !keep[w] {
                    continue;
                }
                if index[w] == u32::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w as u32);
                    on[w] = true;
                    call.push((w as u32, 0));
                } else if on[w] {
                    low[vs] = low[vs].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(u, _)) = call.last() {
                    low[u as usize] = low[u as usize].min(low[vs]);
                }
                if low[vs] == index[vs] {
                    let mut c = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        on[w as usize] = false;
                        c.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(c);
                }
            }
        }
    }
    out
}

/// A fair action enabled in every state of `part` and taken by no step inside it, if any.
fn unfair_action(g: &Graph, part: &[u32], fair: &[bool]) -> Option<u32> {
    let inside: BTreeSet<u32> = part.iter().copied().collect();
    let mut always: Vec<u32> = g.enabled(part[0] as usize).iter().copied().filter(|x| fair[*x as usize]).collect();
    for s in &part[1..] {
        let here = &g.enabled(*s as usize);
        always.retain(|x| here.binary_search(x).is_ok());
    }
    let taken: BTreeSet<u32> = part.iter().flat_map(|s| g.succ(*s as usize).iter().filter(|e| inside.contains(&e.to)).filter_map(|e| g.group(e))).collect();
    always.into_iter().find(|x| !taken.contains(x))
}

/// A shortest path of edges from `from` within `keep` to a state `goal` accepts (empty if `from`
/// is one).
fn bfs_path(g: &Graph, from: u32, keep: &[bool], goal: impl Fn(u32) -> bool) -> Option<Vec<Edge>> {
    if goal(from) {
        return Some(Vec::new());
    }
    let mut back: FxHashMap<u32, (u32, Edge)> = FxHashMap::default();
    let mut queue: VecDeque<u32> = VecDeque::from([from]);
    let mut seen: BTreeSet<u32> = BTreeSet::from([from]);
    while let Some(s) = queue.pop_front() {
        for e in g.succ(s as usize) {
            if !keep[e.to as usize] || !seen.insert(e.to) {
                continue;
            }
            back.insert(e.to, (s, *e));
            if goal(e.to) {
                let mut out = vec![*e];
                let mut at = s;
                while at != from {
                    let (p, pe) = back[&at];
                    out.push(pe);
                    at = p;
                }
                out.reverse();
                return Some(out);
            }
            queue.push_back(e.to);
        }
    }
    None
}

/// A loop from `entry` within a fair part that is itself fair and keeps the promises relied on:
/// it starts as the state repeating itself, and grows, through the part, to a state where an
/// action fairness asks for is disabled or to a step that takes it, and to a state where a
/// promise relied on comes true, until nothing is missing. Empty: the run stays at `entry`.
fn fair_cycle(g: &Graph, part: &[u32], entry: u32, fair: &[bool], strong: bool, constraints: &[(&Bits, usize, usize)]) -> Vec<(u32, Edge)> {
    let n = g.rows.len();
    let mut keep = vec![false; n];
    for s in part {
        keep[*s as usize] = true;
    }
    let mut cycle: Vec<(u32, Edge)> = Vec::new();
    for _ in 0..(fair.len() + constraints.len() + 2) {
        let visited: BTreeSet<u32> = std::iter::once(entry).chain(cycle.iter().map(|(_, e)| e.to)).collect();
        let taken: BTreeSet<u32> = cycle.iter().filter_map(|(_, e)| g.group(e)).collect();
        let vis: Vec<u32> = visited.iter().copied().collect();
        // An action fairness asks for: enabled in every state visited, not taken.
        let mut always: Vec<u32> = g.enabled(vis[0] as usize).iter().copied().filter(|x| fair[*x as usize]).collect();
        for s in &vis[1..] {
            if strong {
                // Strong: enabled in some state visited.
                for x in g.enabled(*s as usize) {
                    if fair[*x as usize] && !always.contains(x) {
                        always.push(*x);
                    }
                }
            } else {
                always.retain(|x| g.enabled(*s as usize).binary_search(x).is_ok());
            }
        }
        let missing_action = always.into_iter().find(|x| !taken.contains(x));
        let missing_promise = constraints.iter().find(|(b, _, _)| vis.iter().any(|s| b.premise[*s as usize]) && !vis.iter().any(|s| b.goal[*s as usize]));
        let out_and_back = |goal: &dyn Fn(u32) -> bool, take: Option<u32>| -> Option<Vec<(u32, Edge)>> {
            let there = match take {
                // To a step that takes the action, and over it.
                Some(gid) => {
                    let mut p = bfs_path(g, entry, &keep, |s| g.succ(s as usize).iter().any(|e| g.group(e) == Some(gid) && keep[e.to as usize]))?;
                    let at = p.last().map(|e| e.to).unwrap_or(entry);
                    p.push(*g.succ(at as usize).iter().find(|e| g.group(e) == Some(gid) && keep[e.to as usize])?);
                    p
                }
                None => bfs_path(g, entry, &keep, goal)?,
            };
            let at = there.last().map(|e| e.to).unwrap_or(entry);
            let back = bfs_path(g, at, &keep, |s| s == entry)?;
            let mut from = entry;
            let mut out = Vec::new();
            for e in there.into_iter().chain(back) {
                out.push((from, e));
                from = e.to;
            }
            Some(out)
        };
        let extra = match (missing_action, missing_promise) {
            (Some(gid), _) if strong => out_and_back(&|_| false, Some(gid)),
            (Some(gid), _) => out_and_back(&|s| g.enabled(s as usize).binary_search(&gid).is_err(), None).or_else(|| out_and_back(&|_| false, Some(gid))),
            (None, Some((b, _, _))) => out_and_back(&|s| b.goal[s as usize], None),
            (None, None) => return cycle,
        };
        match extra {
            Some(x) if !x.is_empty() => cycle.extend(x),
            _ => return cycle,
        }
    }
    cycle
}

/// The run: the prefix, then the loop, in the spec's terms.
#[allow(clippy::too_many_arguments)]
fn lasso(
    m: &Model,
    g: &Graph,
    codec: &Codec,
    step_choices: &[Vec<Choice>],
    prefix: &[(u32, Edge)],
    cycle: &[(u32, Edge)],
    entry: u32,
    fair: &[bool],
    settings: &str,
    instance: &str,
    keys: &[(String, String)],
) -> Trace {
    let mut steps = Vec::new();
    let mut summary = Vec::new();
    let mut step_ids = Vec::new();
    let mut assumed = BTreeSet::new();
    for (k, (from, e)) in prefix.iter().chain(cycle).enumerate() {
        let si = e.step as usize;
        let args = step_choices[si][e.choice as usize].params_data.clone().unwrap_or_default();
        let lbl = render::label(m, si, &args);
        let before = codec.data(g.rows.row(*from));
        let after = codec.data(g.rows.row(e.to));
        let changes = render::diff(m, &before, &after, false);
        let ch = if changes.is_empty() { "nothing changes".to_string() } else { changes.join(", ") };
        let mark = if k == prefix.len() { "(the loop begins) " } else { "" };
        steps.push(render::with_keys(&format!("{mark}{lbl:<20} {ch}"), keys));
        summary.push(render::with_keys(&lbl, keys));
        step_ids.push(si);
        for a in &m.steps[si].assumed {
            assumed.insert(a.clone());
        }
    }
    let note = if cycle.is_empty() {
        let waiting: Vec<String> = g.enabled(entry as usize).iter().filter(|x| !fair[**x as usize]).map(|x| g.groups[*x as usize].1.clone()).collect();
        let others = if g.succ(entry as usize).is_empty() { "nothing at all can happen there".to_string() } else { "the steps that could happen there belong to other components or providers, which no fairness makes take them".to_string() };
        format!(
            "the run then stays in this state for ever (the loop is the state repeating itself): no action of the promising component is enabled there, and {others}{}",
            if waiting.is_empty() { String::new() } else { format!(" ({})", waiting.join(", ")) }
        )
    } else {
        format!("the loop: steps {} to {} repeat for ever", prefix.len() + 1, prefix.len() + cycle.len())
    };
    Trace {
        settings: settings.to_string(),
        instance: instance.to_string(),
        len: prefix.len() + cycle.len(),
        summary: summary.join(", "),
        steps,
        note,
        coincidences: 0,
        assumed,
        step_ids,
        last_changed: Vec::new(),
        at_least: None,
    }
}

/// Why no loop could close: the fields that keep changing on the way to the bound.
fn rising(m: &Model, g: &Graph, codec: &Codec, open: &[usize]) -> String {
    let o = *open.iter().min_by_key(|s| g.depth[**s]).unwrap();
    let mut path = vec![o as u32];
    let mut at = o as u32;
    while at != 0 {
        at = g.parent[at as usize].0;
        path.push(at);
    }
    path.reverse();
    let datas: Vec<Vec<Data>> = path.iter().map(|s| codec.data(g.rows.row(*s))).collect();
    // A field keeps changing where it takes three or more values on the way (more than a
    // toggle): a counter, a growing log, a fresh identity.
    let mut fields = Vec::new();
    for (f, name) in m.fields.iter().enumerate() {
        if m.hidden_fields.get(f).copied().unwrap_or(false) {
            continue;
        }
        let mut seen: Vec<&Data> = Vec::new();
        for d in &datas {
            if !seen.contains(&&d[f]) {
                seen.push(&d[f]);
            }
        }
        if seen.len() >= 3 {
            fields.push(format!("`{name}`"));
        }
    }
    let what = if fields.is_empty() {
        "no state repeats along the run to it".to_string()
    } else {
        format!("{} keep changing (rising counters, growing logs or fresh identities)", fields.into_iter().take(6).collect::<Vec<_>>().join(", "))
    };
    format!(
        "no run ending in a loop was found, and the search could not close one: a run of {} steps in which the promise has not yet come true reaches the bound, and {what}. A loop may lie beyond the bound; a wider `--steps`, or a measure that shows progress, would settle it",
        g.depth[o]
    )
}

/// The fairness a verdict assumes, in words.
pub fn fairness_words(fair: &[String], kind: &str, why: &[String]) -> String {
    let who = fair.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(" and ");
    let what = if kind == "strong" {
        "strong fairness on the actions of {who} only: each of its actions, for each choice of its arguments, that is enabled again and again is eventually taken"
    } else {
        "weak fairness on the actions of {who} only: each of its actions, for each choice of its arguments, that stays enabled is eventually taken"
    };
    let why = if why.is_empty() { String::new() } else { format!(" ({})", why.join("; ")) };
    format!("{}{why}; every other component, and every provider, may stop for ever", what.replace("{who}", &who))
}
