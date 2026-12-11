//! Explicit-state search of every instance within a scope, for every choice of settings.
//!
//! For each instance (up to renaming) and each value of the settings record, the search runs
//! breadth first from `start`, so the first violation it meets is a shortest one for that
//! instance. A step is a case of `fires` or `happens` whose guard holds; an environment step
//! counts only where `relies cfg s t` holds, exactly as the verification library's `step`
//! says. Every state reached is checked against every guarantee. Along the way the search
//! records, per choice of the spec's settings (a cell): the shortest violation of each
//! guarantee, the shortest run that exercises it, how often each step fired, and for each
//! hazard whether it ever changed the state while the rely held (inert since the claim semantics
//! of 2026-12-08: no step is a hazard and the rely is `True`).
//!
//! **Proved claims.** Where a stored proof, checked by the kernel, covers a claim in a cell for
//! every size, the search does not look for a violation of it there: it checks the claim only
//! until it finds a run that exercises it (the ledger's non-vacuity line), and not in any state
//! after. A violation met before then is still recorded, and the ledger reports it as a
//! disagreement between the proof and the search.
//!
//! What does not depend on the state is worked out once per exploration, not once per state:
//! each step's choices of arguments ([`Choice`]), and the claims and the relies applied to the
//! settings. States are kept as rows of small integers in the layout of the instance
//! ([`crate::state`]); the set of states seen hashes those rows with [`crate::fx`].

use crate::exec::{Clo, Code, Data, Machine, Purpose, R, V};
use crate::fx::FxHashMap;
use crate::instance::{install, instances, Census, Instance, Scope};
use crate::model::Model;
use crate::render;
use crate::state::{Codec, Row};
use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct Trace {
    pub settings: String,
    pub instance: String,
    /// One line per step: the step and what it changed.
    pub steps: Vec<String>,
    /// The run in one line, in the spec's terms.
    pub summary: String,
    pub note: String,
    pub len: usize,
    /// How degenerate the instance is (see [`crate::instance::coincidences`]); among runs of one
    /// length, the least degenerate is shown.
    pub coincidences: u32,
    /// Assumptions the elaborator made where the spec is silent, on steps this run takes.
    pub assumed: BTreeSet<String>,
    /// The steps taken, by index into the model's steps.
    pub step_ids: Vec<usize>,
    /// What the last step changed: each field, and whether every change emptied it (set to
    /// false or zero).
    pub last_changed: Vec<(String, bool)>,
}

#[derive(Clone, Debug, Default)]
pub struct ClaimOutcome {
    /// Explorations in which the claim was made (its `assuming` held).
    pub claimed: u64,
    pub not_claimed: u64,
    pub violation: Option<Trace>,
    pub exercised: Option<Trace>,
    pub errors: BTreeSet<String>,
}

#[derive(Clone, Debug, Default)]
pub struct HazardOutcome {
    /// Firings the rely permitted that changed the state.
    pub changing: u64,
    /// Firings the rely permitted that changed nothing.
    pub unchanged: u64,
    /// Firings that would have changed the state, refused by the rely.
    pub refused: u64,
    pub example_unchanged: Option<Trace>,
    /// A firing that changed nothing, in a state where the rely refused a firing of the same
    /// hazard that would have changed something: the rely at work.
    pub example_kept: Option<Trace>,
    pub example_changing: Option<Trace>,
    pub example_refused: Option<Trace>,
}

#[derive(Clone, Debug)]
pub struct CellOutcome {
    /// The alternative chosen for each setting, by name.
    pub alts: Vec<String>,
    pub claims: Vec<ClaimOutcome>,
    pub fired: Vec<u64>,
    pub hazards: Vec<HazardOutcome>,
    pub explorations: u64,
    pub states: u64,
    pub transitions: u64,
    /// States explored again for guarantees claimed only for runs without some hazard.
    pub restricted_states: u64,
    /// The longest run explored hit the step bound with states still unexplored.
    pub bounded: bool,
    pub capped: Vec<String>,
    pub errors: BTreeSet<String>,
    pub elapsed: Duration,
    pub not_run: u64,
}

impl CellOutcome {
    pub fn complete(&self) -> bool {
        self.capped.is_empty() && self.errors.is_empty() && self.not_run == 0
    }
}

pub struct Exploration {
    pub cells: Vec<CellOutcome>,
    pub census: Census,
    pub instances: usize,
    pub timed_out: Option<String>,
    pub elapsed: Duration,
    pub errors: Vec<String>,
}

struct Ctx<'a> {
    m: &'a Model,
    step_codes: Vec<Rc<Code>>,
}

/// One way a step can fire under the current settings, whatever the state: a value for each of
/// its parameters and hidden choices. The step's type, instantiated with the settings and these
/// values, is left waiting for the state (`rest`). The choices do not depend on the state, so
/// they are listed once per exploration rather than once per state.
struct Choice {
    /// The step's parameters (not its hidden choices), as data.
    params_data: R<Vec<Data>>,
    /// `Π s. guard1 -> ... -> fires cfg label s after`.
    rest: Clo,
}

/// Every choice for a step under settings `cfg`.
fn choices(mach: &mut Machine, code: &Rc<Code>, n_choices: usize, n_params: usize, cfg: &V) -> R<Vec<Choice>> {
    let ty = mach.eval_in(code, &[]);
    let V::Pi(_, clo) = ty else { return Err("a step that is not a rule (an explorer bug)".into()) };
    let ty = mach.inst(&clo, cfg.clone());
    let mut partial: Vec<(Vec<V>, V)> = vec![(Vec::new(), ty)];
    for _ in 0..n_choices {
        let mut next = Vec::new();
        for (args, t) in partial {
            let V::Pi(dom, clo) = t else { return Err("a step with fewer choices than expected".into()) };
            for x in mach.values_of(&dom, Purpose::Choice)? {
                let mut a = args.clone();
                a.push(x.clone());
                next.push((a, mach.inst(&clo, x)));
            }
        }
        partial = next;
    }
    let mut out = Vec::new();
    for (args, t) in partial {
        let V::Pi(_, rest) = t else { return Err("a step without a state".into()) };
        let args = &args[..n_params];
        let params_data = args.iter().map(|a| mach.to_data_untyped(a)).collect();
        out.push(Choice { params_data, rest });
    }
    Ok(out)
}

/// Every firing of a step from state `s`: the choice it takes and the state after.
fn firings(mach: &mut Machine, choices: &[Choice], n_hyps: usize, s: &V) -> R<Vec<(usize, V)>> {
    let mut out = Vec::new();
    'each: for (ci, c) in choices.iter().enumerate() {
        let mut t = mach.inst(&c.rest, s.clone());
        for _ in 0..n_hyps {
            let V::Pi(dom, clo) = t else { return Err("a step with fewer guard conditions than expected".into()) };
            if !mach.decide(&dom)? {
                continue 'each;
            }
            t = mach.inst(&clo, V::Proof);
        }
        let V::Head(_, sp) = &t else { return Err("a step whose result is not a transition".into()) };
        if sp.len() != 4 {
            return Err("a step whose result is not a transition".into());
        }
        out.push((ci, sp[3].clone()));
    }
    Ok(out)
}

/// Is the claim exercised in this state: does it hold for a reason other than an empty premise?
/// An `every` needs some element that exercises it; an implication, a true premise; an
/// agreement of two truth values, both true; a bound `x <= n`, the bound reached.
///
/// It reads the claim's code, which runs in `frame` (at first `[cfg, s]`); under a binder, the
/// body runs in the frame of the Π's body.
fn exercised(mach: &mut Machine, code: &Rc<Code>, frame: &[V]) -> R<bool> {
    match &**code {
        Code::Pi(d, b) => {
            let dv = mach.eval_in(d, frame);
            if mach.is_prop(&dv)? {
                if !mach.decide(&dv)? {
                    return Ok(false);
                }
                exercised(mach, &b.body, &b.frame(vec![V::Proof], frame))
            } else {
                for x in mach.values_of(&dv, Purpose::Quantifier)? {
                    if exercised(mach, &b.body, &b.frame(vec![x], frame))? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
        _ => {
            let (name, args): (&str, &[Rc<Code>]) = match &**code {
                Code::App(f, args) => match &**f {
                    Code::Const(k) => (mach.prog.name(*k), args),
                    _ => ("", args),
                },
                Code::Native { def, args, .. } => (mach.prog.name(*def), args),
                _ => ("", &[]),
            };
            match (name, args.len()) {
                ("Iff", 2) => {
                    let a = mach.eval_in(&args[0], frame);
                    let b = mach.eval_in(&args[1], frame);
                    Ok(mach.decide(&a)? && mach.decide(&b)?)
                }
                ("Nat.le", 2) => {
                    let a = mach.eval_in(&args[0], frame);
                    let b = mach.eval_in(&args[1], frame);
                    mach.equal(&a, &b)
                }
                ("Nat.lt", 2) => {
                    let a = mach.eval_in(&args[0], frame);
                    let b = mach.eval_in(&args[1], frame);
                    match (a, b) {
                        (V::Nat(x), V::Nat(y)) => Ok(x + 1 == y),
                        _ => Err("a comparison of values that are not numbers".into()),
                    }
                }
                ("And", 2) => Ok(exercised(mach, &args[0], frame)? && exercised(mach, &args[1], frame)?),
                ("Or", 2) => Ok(exercised(mach, &args[0], frame)? || exercised(mach, &args[1], frame)?),
                _ => {
                    let p = mach.eval_in(code, frame);
                    mach.decide(&p)
                }
            }
        }
    }
}

/// Is any value of this (possibly nested) truth-valued function true?
fn any_true(d: &Data) -> bool {
    match d {
        Data::Truth(b) => *b,
        Data::Fun(ps) => ps.iter().any(|(_, v)| any_true(v)),
        _ => false,
    }
}

/// The elements for which a failing `every` claim fails: `t = t1`.
fn witness(m: &Model, mach: &mut Machine, mut v: V, binders: &[String]) -> String {
    let mut out = Vec::new();
    let mut i = 0;
    while let V::Pi(dom, clo) = v.clone() {
        if mach.is_prop(&dom).unwrap_or(true) {
            break;
        }
        let Ok(xs) = mach.values_of(&dom, Purpose::Quantifier) else { break };
        let mut found = None;
        for x in xs {
            let body = mach.inst(&clo, x.clone());
            if mach.decide(&body) == Ok(false) {
                found = Some((x, body));
                break;
            }
        }
        let Some((x, body)) = found else { break };
        let name = binders.get(i).cloned().unwrap_or_else(|| "x".into());
        let d = mach.to_data_untyped(&x).map(|d| render::data(m, &d)).unwrap_or_default();
        out.push(format!("{name} = {d}"));
        v = body;
        i += 1;
    }
    if out.is_empty() {
        String::new()
    } else {
        format!("fails for {}", out.join(", "))
    }
}

struct Node {
    parent: u32,
    step: u16,
    args: Vec<Data>,
    depth: u32,
}

#[allow(clippy::too_many_arguments)]
fn trace_to(
    m: &Model,
    codec: &Codec,
    states: &[Row],
    nodes: &[Node],
    mut at: u32,
    extra: Option<(usize, Vec<Data>, Vec<Data>)>,
    settings: &str,
    instance: &str,
) -> Trace {
    let mut path = Vec::new();
    while at != 0 {
        path.push(at);
        at = nodes[at as usize].parent;
    }
    path.reverse();
    let mut steps = Vec::new();
    let mut summary = Vec::new();
    let mut assumed = BTreeSet::new();
    let mut step_ids = Vec::new();
    let mut last_changed = Vec::new();
    let mut prev = codec.data(&states[0]);
    let mut push = |step: usize, args: &[Data], before: &[Data], after: &[Data]| {
        let s = &m.steps[step];
        step_ids.push(step);
        last_changed = render::changed_fields(m, before, after);
        let lbl = render::label(m, step, args);
        let changes = render::diff(m, before, after, s.hazard);
        let ch = if !changes.is_empty() {
            changes.join(", ")
        } else if s.label.is_some() {
            // A store landing a write: what it changes is what survives a restart.
            "the write lands: it now survives a restart".to_string()
        } else {
            "nothing changes".to_string()
        };
        steps.push(format!("{:<20} {ch}", lbl));
        summary.push(if s.hazard {
            let lost: Vec<&String> = changes.iter().filter(|c| c.ends_with(" lost")).collect();
            if lost.is_empty() {
                format!("{lbl} (loses nothing)")
            } else {
                format!(
                    "{lbl} loses {}",
                    lost.iter().map(|c| c.trim_end_matches(" lost")).collect::<Vec<_>>().join(", ")
                )
            }
        } else {
            lbl
        });
        for a in &s.assumed {
            assumed.insert(a.clone());
        }
    };
    for id in &path {
        let n = &nodes[*id as usize];
        let cur = codec.data(&states[*id as usize]);
        push(n.step as usize, &n.args, &prev, &cur);
        prev = cur;
    }
    if let Some((step, args, after)) = &extra {
        push(*step, args, &prev, after);
    }
    let len = steps.len();
    Trace {
        settings: settings.to_string(),
        instance: instance.to_string(),
        steps,
        summary: summary.join(", "),
        note: String::new(),
        len,
        coincidences: 0,
        assumed,
        step_ids,
        last_changed,
    }
}

/// Shorter first; among equally short runs, the instance with fewer coincidences.
fn better(old: &Option<Trace>, len: usize, rank: u32) -> bool {
    old.as_ref().is_none_or(|t| (len, rank) < (t.len, t.coincidences))
}

/// Per cell (its alternatives, as in [`CellOutcome::alts`]), which claims a kernel-checked proof
/// covers for every size. Cells not listed have none.
pub type Proved = Vec<(Vec<String>, Vec<bool>)>;

/// Explore every instance in scope, every value of the settings, and fold the results into one
/// outcome per cell (a choice of alternative for each setting). Claims `proved` covers are
/// searched only for a run that exercises them.
pub fn explore(m: &Model, scope: &Scope, proved: &Proved) -> Exploration {
    let started = Instant::now();
    let deadline = started + scope.time_cap;
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, census) = instances(m, &mut mach, scope);
    let mut errors = Vec::new();
    // Every value of the settings record.
    let settings_vals = {
        mach.reset_definitions();
        let ty = mach.named(&format!("{}.Settings", m.component));
        match mach.values_of(&ty, Purpose::Choice) {
            Ok(v) => v,
            Err(e) => {
                errors.push(format!("cannot list the settings: {e}"));
                Vec::new()
            }
        }
    };
    let alt_name = |d: &Data| -> String {
        match d {
            Data::Ctor(c, _) => {
                let n = m.prog.name(*c);
                n.rsplit('.').next().unwrap_or(n).to_string()
            }
            _ => "?".into(),
        }
    };
    let mut cfgs: Vec<(Data, Vec<String>)> = Vec::new();
    for v in &settings_vals {
        let Ok(d) = mach.to_data_untyped(v) else { continue };
        // Only the values the deployment fixes.
        if let Data::Ctor(_, args) = &d {
            if m.pinned.iter().any(|(i, k)| !matches!(args.get(*i), Some(Data::Ctor(c, _)) if c == k)) {
                continue;
            }
        }
        let alts = match &d {
            Data::Ctor(_, args) => args.iter().map(&alt_name).collect(),
            _ => vec![],
        };
        cfgs.push((d, alts));
    }
    let mut cells: Vec<CellOutcome> = Vec::new();
    for (_, alts) in &cfgs {
        if !cells.iter().any(|c| &c.alts == alts) {
            cells.push(CellOutcome {
                alts: alts.clone(),
                claims: vec![ClaimOutcome::default(); m.claims.len()],
                fired: vec![0; m.steps.len()],
                hazards: vec![HazardOutcome::default(); m.steps.len()],
                explorations: 0,
                states: 0,
                transitions: 0,
                restricted_states: 0,
                bounded: false,
                capped: Vec::new(),
                errors: BTreeSet::new(),
                elapsed: Duration::ZERO,
                not_run: 0,
            });
        }
    }
    let step_codes: Vec<Rc<Code>> = m.steps.iter().map(|s| m.prog.type_code(s.ctor).unwrap()).collect();
    // The runs each guarantee is claimed for (decision 6, provisional): the whole system, and
    // once more for each set of hazards some guarantee does not tolerate, without them. The
    // first pass also counts the steps and the hazards' effects.
    let mut passes: Vec<(Vec<bool>, Vec<bool>)> = vec![(vec![false; m.steps.len()], vec![false; m.claims.len()])];
    for (i, c) in m.claims.iter().enumerate() {
        match passes.iter_mut().find(|(x, _)| *x == c.excluded) {
            Some((_, check)) => check[i] = true,
            None => {
                let mut check = vec![false; m.claims.len()];
                check[i] = true;
                passes.push((c.excluded.clone(), check));
            }
        }
    }
    let mut timed_out = None;
    for (ii, inst) in insts.iter().enumerate() {
        if Instant::now() > deadline {
            timed_out = Some(format!(
                "the time cap ({} s) was hit after {ii} of {} instances",
                scope.time_cap.as_secs(),
                insts.len()
            ));
            for (_, alts) in &cfgs {
                let cell = cells.iter_mut().find(|c| &c.alts == alts).unwrap();
                cell.not_run += (insts.len() - ii) as u64;
            }
            break;
        }
        install(m, &mut mach, inst);
        // The layout of this instance's states, from the types of the fields.
        let field_tys = {
            let code = m.prog.type_code(m.state_mk).unwrap();
            let mut t = mach.eval_in(&code, &[]);
            let mut tys = Vec::new();
            while let V::Pi(d, clo) = t {
                tys.push((*d).clone());
                t = mach.inst(&clo, V::stuck("a field"));
            }
            tys
        };
        let mut codec = Codec::new(&mut mach, m.state_mk, &field_tys);
        let cx = Ctx { m, step_codes: step_codes.clone() };
        let inst_text = render::instance(m, inst);
        for (cfg_d, alts) in &cfgs {
            let cell = cells.iter_mut().find(|c| &c.alts == alts).unwrap();
            let none = vec![false; m.claims.len()];
            let proved_here = proved.iter().find(|(a, _)| a == alts).map_or(&none, |(_, p)| p);
            let t0 = Instant::now();
            let cfg = mach.from_data(cfg_d);
            let settings_text = render::settings(m, cfg_d);
            for (k, (excluded, check)) in passes.iter().enumerate() {
                let pass = Pass { excluded, check, proved: proved_here, stats: k == 0 };
                if let Err(e) = bfs(&cx, &mut mach, &mut codec, inst, &cfg, &settings_text, &inst_text, scope, cell, &pass) {
                    cell.errors.insert(e);
                }
            }
            cell.explorations += 1;
            cell.elapsed += t0.elapsed();
        }
    }
    Exploration {
        cells,
        census,
        instances: insts.len(),
        timed_out,
        elapsed: started.elapsed(),
        errors,
    }
}

/// One search of an instance: the steps left out, the guarantees checked, those a proof covers
/// (checked only until exercised), and whether to count steps and hazards (only on the search of
/// the whole system).
struct Pass<'a> {
    excluded: &'a [bool],
    check: &'a [bool],
    proved: &'a [bool],
    stats: bool,
}

#[allow(clippy::too_many_arguments)]
fn bfs(
    cx: &Ctx,
    mach: &mut Machine,
    codec: &mut Codec,
    inst: &Instance,
    cfg: &V,
    settings: &str,
    instance: &str,
    scope: &Scope,
    cell: &mut CellOutcome,
    pass: &Pass,
) -> R<()> {
    let m = cx.m;
    let rank = crate::instance::coincidences(inst);
    let trace_to = |codec: &Codec, states: &[Row], nodes: &[Node], at: u32, extra: Option<(usize, Vec<Data>, Vec<Data>)>| {
        let mut t = trace_to(m, codec, states, nodes, at, extra, settings, instance);
        t.coincidences = rank;
        t
    };
    let start_v = mach.named(&format!("{}.start", m.component));
    let start = codec.encode(mach, &start_v, None)?;
    // The relies and every claim, applied to the settings once for the whole exploration.
    let relies_cfg = {
        let r = mach.named(&format!("{}.relies", m.component));
        mach.apply(r, cfg.clone())
    };
    // Which guarantees are claimed under these settings.
    let mut claimed = vec![false; m.claims.len()];
    for (i, c) in m.claims.iter().enumerate() {
        if !pass.check[i] {
            continue;
        }
        let mut ok = true;
        for (_, a) in &c.assuming {
            let p = mach.eval_in(a, std::slice::from_ref(cfg));
            match mach.decide(&p) {
                Ok(b) => ok &= b,
                Err(e) => {
                    cell.claims[i].errors.insert(format!("cannot read its `assuming`: {e}"));
                    ok = false;
                }
            }
        }
        claimed[i] = ok;
        if ok {
            cell.claims[i].claimed += 1;
        } else {
            cell.claims[i].not_claimed += 1;
        }
    }
    let claims_cfg: Vec<V> = m
        .claims
        .iter()
        .map(|c| {
            let f = mach.constant(c.cid);
            mach.apply(f, cfg.clone())
        })
        .collect();
    // Every step's choices under these settings (an error is reported where the step is first
    // tried, as it would be if they were listed there).
    let step_choices: Vec<R<Vec<Choice>>> = m
        .steps
        .iter()
        .enumerate()
        .map(|(si, step)| choices(mach, &cx.step_codes[si], step.n_params + step.n_hidden, step.n_params, cfg))
        .collect();
    let mut states: Vec<Row> = vec![start.clone()];
    let mut index: FxHashMap<Row, u32> = FxHashMap::default();
    index.insert(start, 0);
    let mut nodes = vec![Node { parent: 0, step: 0, args: vec![], depth: 0 }];
    let mut queue = VecDeque::from([0u32]);
    let mut found = vec![false; m.claims.len()];
    let mut exer = vec![false; m.claims.len()];
    // Done with a claim: violated and exercised, or proved and exercised.
    let done = |i: usize, found: &[bool], exer: &[bool]| exer[i] && (found[i] || pass.proved[i]);
    let mut hazard_seen = vec![(false, false, false); m.steps.len()];
    while let Some(id) = queue.pop_front() {
        let row = states[id as usize].clone();
        let depth = nodes[id as usize].depth;
        let (sv, fields) = codec.decode(&row);
        // The guarantees, in this state.
        for (i, c) in m.claims.iter().enumerate() {
            if !claimed[i] || done(i, &found, &exer) || c.after.is_some() {
                continue;
            }
            let p = mach.apply(claims_cfg[i].clone(), sv.clone());
            match mach.decide(&p) {
                Ok(false) if !found[i] => {
                    found[i] = true;
                    if better(&cell.claims[i].violation, depth as usize, rank) {
                        let mut t = trace_to(codec, &states, &nodes, id, None);
                        t.note = witness(m, mach, p, &c.binders);
                        cell.claims[i].violation = Some(t);
                    }
                }
                Ok(true) if !exer[i] => {
                    let ex = match c.witness {
                        Some(w) => Ok(any_true(&codec.field_data(&row, w))),
                        None => exercised(mach, &c.body, &[cfg.clone(), sv.clone()]),
                    };
                    match ex {
                        Ok(true) => {
                            exer[i] = true;
                            if better(&cell.claims[i].exercised, depth as usize, rank) {
                                cell.claims[i].exercised = Some(trace_to(codec, &states, &nodes, id, None));
                            }
                        }
                        Ok(false) => {}
                        Err(e) => {
                            cell.claims[i].errors.insert(e);
                            exer[i] = true;
                        }
                    }
                }
                Ok(_) => {}
                Err(e) => {
                    cell.claims[i].errors.insert(format!("cannot run it: {e}"));
                    found[i] = true;
                    exer[i] = true;
                }
            }
        }
        if depth >= scope.steps {
            cell.bounded = true;
            continue;
        }
        for (si, step) in m.steps.iter().enumerate() {
            if pass.excluded[si] {
                continue;
            }
            let cannot = |e: &String| format!("cannot run `{}`: {e}", step.signature);
            let mut refused_here = false;
            let mut kept_here: Option<(Vec<Data>, Vec<Data>)> = None;
            let step_choices = step_choices[si].as_ref().map_err(cannot)?;
            let fs = firings(mach, step_choices, step.n_hyps, &sv).map_err(|e| cannot(&e))?;
            for (ci, post) in fs {
                let choice = &step_choices[ci];
                let pd = codec.encode(mach, &post, Some((&row, &fields))).map_err(|e| cannot(&e))?;
                let args_d = choice.params_data.clone()?;
                let changed = pd != row;
                if !step.is_action {
                    let pv = codec.decode(&pd).0;
                    let r = {
                        let f = mach.apply(relies_cfg.clone(), sv.clone());
                        mach.apply(f, pv)
                    };
                    let permitted = mach.decide(&r).map_err(|e| format!("cannot run the relies: {e}"))?;
                    if step.hazard && pass.stats {
                        let h = &mut cell.hazards[si];
                        let seen = &mut hazard_seen[si];
                        let len = depth as usize + 1;
                        let extra = || Some((si, args_d.clone(), codec.data(&pd)));
                        if !permitted && changed {
                            refused_here = true;
                            h.refused += 1;
                            if !seen.2 && better(&h.example_refused, len, rank) {
                                seen.2 = true;
                                h.example_refused = Some(trace_to(codec, &states, &nodes, id, extra()));
                            }
                        } else if permitted && changed {
                            h.changing += 1;
                            if !seen.1 && better(&h.example_changing, len, rank) {
                                seen.1 = true;
                                h.example_changing = Some(trace_to(codec, &states, &nodes, id, extra()));
                            }
                        } else if permitted {
                            if kept_here.is_none() {
                                kept_here = Some((args_d.clone(), codec.data(&pd)));
                            }
                            h.unchanged += 1;
                            if !seen.0 && better(&h.example_unchanged, len, rank) {
                                seen.0 = true;
                                h.example_unchanged = Some(trace_to(codec, &states, &nodes, id, extra()));
                            }
                        }
                    }
                    if !permitted {
                        continue;
                    }
                }
                if pass.stats {
                    cell.fired[si] += 1;
                    cell.transitions += 1;
                }
                // Claims about the state just after this step.
                for (i, c) in m.claims.iter().enumerate() {
                    if c.after != Some(si) || !claimed[i] || done(i, &found, &exer) {
                        continue;
                    }
                    let pv = codec.decode(&pd).0;
                    let p = mach.apply(claims_cfg[i].clone(), pv.clone());
                    let len = depth as usize + 1;
                    match mach.decide(&p) {
                        Ok(false) if !found[i] => {
                            found[i] = true;
                            if better(&cell.claims[i].violation, len, rank) {
                                let mut t = trace_to(codec, &states, &nodes, id, Some((si, args_d.clone(), codec.data(&pd))));
                                t.note = witness(m, mach, p, &c.binders);
                                cell.claims[i].violation = Some(t);
                            }
                        }
                        Ok(true) if !exer[i] => {
                            if let Ok(true) = exercised(mach, &c.body, &[cfg.clone(), pv]) {
                                exer[i] = true;
                                if better(&cell.claims[i].exercised, len, rank) {
                                    cell.claims[i].exercised = Some(trace_to(codec, &states, &nodes, id, Some((si, args_d.clone(), codec.data(&pd)))));
                                }
                            }
                        }
                        Ok(_) => {}
                        Err(e) => {
                            cell.claims[i].errors.insert(format!("cannot run it: {e}"));
                            found[i] = true;
                            exer[i] = true;
                        }
                    }
                }
                if index.contains_key(&pd) {
                    continue;
                }
                if states.len() >= scope.state_cap {
                    let msg = format!("the state cap ({}) was hit in an exploration", scope.state_cap);
                    if !cell.capped.contains(&msg) {
                        cell.capped.push(msg);
                    }
                    count_states(cell, pass, states.len());
                    return Ok(());
                }
                let nid = states.len() as u32;
                states.push(pd.clone());
                index.insert(pd, nid);
                nodes.push(Node { parent: id, step: si as u16, args: args_d, depth: depth + 1 });
                queue.push_back(nid);
            }
            if let (true, true, Some((args, after))) = (pass.stats, refused_here, kept_here) {
                let h = &mut cell.hazards[si];
                if better(&h.example_kept, depth as usize + 1, rank) {
                    h.example_kept = Some(trace_to(codec, &states, &nodes, id, Some((si, args, after))));
                }
            }
        }
    }
    count_states(cell, pass, states.len());
    Ok(())
}

fn count_states(cell: &mut CellOutcome, pass: &Pass, n: usize) {
    if pass.stats {
        cell.states += n as u64;
    } else {
        cell.restricted_states += n as u64;
    }
}
