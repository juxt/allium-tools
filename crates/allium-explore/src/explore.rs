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
//! **Reductions** (each can be turned off, to check it: `--no-por`, `--no-symmetry`).
//! * Symmetry within an instance ([`crate::symmetry`]): each state is replaced by the least of
//!   its renamings under the instance's automorphisms, so renamings of a state are explored once.
//!   Shortest runs keep their length (a renaming of a run is a run of the same length); traces are
//!   shown in the instance's own names, the renamings undone step by step.
//! * Partial-order reduction ([`crate::por`]): a state is expanded through a stubborn set of
//!   transitions none of which is visible to the claims checked, where one smaller than all of
//!   them exists. The search is then best-first on (counted steps, uncounted steps in a row): a
//!   step fired by a reduced expansion does not count against the step bound. *Why no violation
//!   within the bound is lost.* Take a state s the search expands with c counted steps, and a
//!   run w of n steps from s to a violation, c + n within the bound. If s is expanded in full,
//!   w's first step is fired and counts, leaving n − 1. Otherwise s's stubborn set T has no
//!   visible enabled transition. If w uses a transition of T, the first such commutes to the
//!   front (nothing before it in w depends on it, nor can enable it), so a fired transition
//!   leaves a run of n − 1. If w uses none, w must still change something a claim reads, so it
//!   has a visible step; take any enabled k in T: k is invisible and independent of all of w, so
//!   from k(s) the run w reaches k(the violation), which is a violation, and k does not count.
//!   Each such k leads to a state not seen before (else s is expanded in full: the cycle
//!   proviso), and a state reached by [`crate::por::RUN`] uncounted steps in a row is expanded
//!   in full; only finitely many states are reachable with at most c counted steps and at most
//!   that many uncounted in a row, so this case cannot repeat forever. By induction, a violation is found with
//!   at most c + n counted steps. The same holds for the runs that exercise a claim (they read
//!   what the claim reads) and for claims checked `@ after` a step (that step is visible).
//!   Combined with symmetry, every argument above holds up to renaming, since footprints,
//!   claims and steps are all unchanged by an automorphism.
//!
//! What does not depend on the state is worked out once per exploration, not once per state:
//! each step's choices of arguments ([`Choice`]), and the claims and the relies applied to the
//! settings. States are kept as rows of small integers in the layout of the instance
//! ([`crate::state`]); the set of states seen hashes those rows with [`crate::fx`].

use crate::exec::{Clo, Code, Data, Entry, Machine, Purpose, R, V};
use crate::footprint::{concrete, Analyser, Loc, StepFootprint, SymLoc};
use crate::instance::{install, instances, rename, Census, Instance, Scope};
use crate::model::Model;
use crate::por::Transitions;
use crate::render;
use crate::seen::States;
use crate::state::{Codec, Row};
use crate::symmetry::{compose, identity, inverse, Perm, Symmetry};
use allium_elab::compose::Trailing;
use allium_kernel::TermKind;
use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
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
    /// Found by partial-order reduction, which may fire steps a run does not need: the shortest
    /// run has at least this many steps (fewer than `len`). `None`: this run is a shortest.
    pub at_least: Option<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct ClaimOutcome {
    /// Explorations in which the claim was made (its `assuming` held).
    pub claimed: u64,
    pub not_claimed: u64,
    pub violation: Option<Trace>,
    pub exercised: Option<Trace>,
    /// How far a bounded response's count got in the deepest run explored: the most frame
    /// advances an obligation used, and its bound (Q8).
    pub reach: Option<(u64, u64)>,
    pub errors: BTreeSet<String>,
    /// A violation found by a random run (never a bounded verdict; see [`random_runs`]).
    pub random: Option<Trace>,
    /// A violation partial-order reduction found in a run longer than the bound (its uncounted
    /// steps): a real run, but not a verdict within the scope.
    pub beyond: Option<Trace>,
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

/// What the reductions did in one cell.
#[derive(Clone, Debug, Default)]
pub struct ReductionStats {
    /// States expanded through a stubborn set smaller than all enabled transitions.
    pub reduced: u64,
    /// States expanded in full (partial-order reduction on, but no smaller set was found, or the
    /// cycle proviso or the run bound asked for all).
    pub full: u64,
    /// Explorations whose instance has renamings that fix it, and the largest such group.
    pub symmetric_explorations: u64,
    pub largest_group: usize,
    /// The renamings used, in the spec's terms (a few).
    pub renamings: BTreeSet<String>,
    /// Successor states replaced by a renaming of themselves.
    pub renamed: u64,
    /// Explorations where partial-order reduction was not applied, and why.
    pub por_off: BTreeSet<String>,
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
    /// States explored again for guarantees claimed only for runs without some hazard, or for
    /// a group of claims searched on its own under partial-order reduction.
    pub restricted_states: u64,
    /// The longest run explored hit the step bound with states still unexplored.
    pub bounded: bool,
    pub capped: Vec<String>,
    /// Where a budget stopped some exploration: how far it got, summed over the explorations it stopped.
    pub cut: Option<Cut>,
    pub errors: BTreeSet<String>,
    pub elapsed: Duration,
    pub not_run: u64,
    pub reductions: ReductionStats,
    /// Random runs made, and the steps they took.
    pub random_runs: u64,
    pub random_steps: u64,
    /// A shortest run to a deadlock (PRIN-12, CSP): a state where some send waits for a take
    /// that has not been made, and no step of the design can happen (a provider's fault on its
    /// own is not progress). Its note names the sends waiting.
    pub deadlock: Option<Trace>,
    /// Per liveness promise of the model ([`crate::liveness`]): what the search for a run ending
    /// in a loop found, folded over the explorations.
    pub liveness: Vec<LiveCell>,
    /// Per probability claim of the model ([`crate::prob`]): the least and greatest probability
    /// over schedulers, folded over the explorations (instances and settings).
    pub probability: Vec<ProbCell>,
    /// Claims across two runs (2026-12-14, [`crate::pairs`]): states reached without symmetry,
    /// classes the claims tell apart, pairs evaluated, and whether a cap cut the search.
    pub pairs: PairStats,
    /// Per two-run claim (by index): pairs its condition does not cover, and what happens there
    /// (the text of the part that fails, the pair, whether the conclusion held).
    pub not_promised: std::collections::HashMap<usize, Vec<(String, Trace, bool)>>,
}

/// How far explorations a budget stopped got ([`CellOutcome::cut`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cut {
    /// States expanded, and states found but not expanded.
    pub expanded: u64,
    pub waiting: u64,
    /// Every run up to this many steps was checked in full, in every exploration stopped.
    pub checked: u32,
}

/// The search of pairs of runs, folded over the explorations.
#[derive(Clone, Debug, Default)]
pub struct PairStats {
    pub states: u64,
    pub classes: u64,
    pub pairs: u64,
    pub capped: bool,
    /// Per two-run claim with a condition (by index): pairs evaluated that met all of it.
    pub met: std::collections::HashMap<usize, u64>,
}

/// What the exact computation of probabilities found for one claim in one cell.
#[derive(Clone, Debug, Default)]
pub struct ProbCell {
    pub min: Option<crate::prob::Exact>,
    pub max: Option<crate::prob::Exact>,
    /// By instance size (`1 Payment, 2 Account`): the least and greatest over schedulers, and the
    /// least and greatest of the figure under a uniformly random scheduler over the instances of
    /// that size (decided 2026-12-19, B3 and T7: one line per instance size).
    pub by_size: std::collections::BTreeMap<String, SizeFigures>,
    pub explorations: u64,
    pub states: u64,
    pub errors: BTreeSet<String>,
}

/// The figures for one instance size ([`ProbCell::by_size`]).
#[derive(Clone, Debug)]
pub struct SizeFigures {
    pub min: crate::prob::Exact,
    pub max: crate::prob::Exact,
    pub uniform_min: crate::prob::Uniform,
    pub uniform_max: crate::prob::Uniform,
    pub instances: u64,
}

/// What the search for a run ending in a loop found for one liveness promise in one cell.
#[derive(Clone, Debug, Default)]
pub struct LiveCell {
    /// A shortest run ending in a loop (prefix and loop together) over every exploration.
    pub lasso: Option<Trace>,
    /// Why some exploration could not close a loop, where none was found.
    pub inconclusive: Option<String>,
    pub explorations: u64,
    pub states: u64,
    /// The promises relied on in some exploration, and those not relied on (with why).
    pub relied: BTreeSet<String>,
    pub not_relied: BTreeSet<String>,
    pub errors: BTreeSet<String>,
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
    /// The first instance within the scope, in words: a world in which the assumptions, givens
    /// and filters all hold together (decided 2026-12-18, cold review Q6), shown before any
    /// verdict counts. None where there is none.
    pub example: Option<String>,
    pub timed_out: Option<String>,
    pub elapsed: Duration,
    pub errors: Vec<String>,
    /// How the search ran (threads, instances merged, the memo): the ledger's run details.
    pub run: RunInfo,
}

struct Ctx<'a> {
    m: &'a Model,
    step_codes: Vec<Rc<Code>>,
    /// What each step reads and writes, and what each claim reads ([`crate::footprint`]).
    footprints: Vec<StepFootprint>,
    claim_reads: Vec<Vec<SymLoc>>,
    /// Why partial-order reduction cannot be used with this model, if it cannot.
    por_unusable: Option<String>,
}

/// One way a step can fire under the current settings, whatever the state: a value for each of
/// its parameters and hidden choices. The step's type, instantiated with the settings and these
/// values, is left waiting for the state (`rest`). The choices do not depend on the state, so
/// they are listed once per exploration rather than once per state.
pub(crate) struct Choice {
    /// The step's parameters (not its hidden choices), as data.
    pub(crate) params_data: R<Vec<Data>>,
    /// The settings, then every parameter and hidden choice: what a footprint's keys are
    /// computed from.
    pub(crate) args: Vec<V>,
    /// `Π s. guard1 -> ... -> fires cfg label s after`.
    pub(crate) rest: Clo,
    /// Whether this choice fails at the same guard condition in every state: its first conditions read no state, and
    /// one of them is false under these settings and values (a power cut's "these two racks are one", 2026-12-21).
    /// Worked out at the choice's first firing.
    pub(crate) fixed: std::cell::OnceCell<Option<u16>>,
}

/// Does `c` read slot `at` of its frame?
fn reads_slot(c: &Code, at: u32) -> bool {
    match c {
        Code::Var(i) => *i == at,
        Code::Const(_) | Code::Sort(_) | Code::Lit(_) => false,
        Code::App(f, args) => reads_slot(f, at) || args.iter().any(|a| reads_slot(a, at)),
        Code::Lam(f) => f.captures.contains(&at),
        Code::Pi(d, f) => reads_slot(d, at) || f.captures.contains(&at),
        Code::Proj { major, rest, general, .. } => reads_slot(major, at) || rest.iter().any(|a| reads_slot(a, at)) || reads_slot(general, at),
        Code::Native { args, .. } => args.iter().any(|a| reads_slot(a, at)),
    }
}

/// The guard condition `c` fails at in every state, if its conditions up to that one read no state: then the state
/// `s` stands for any. `None` where a condition before the failing one reads the state, or none fails.
fn fixed_failure(mach: &mut Machine, c: &Choice, n_hyps: usize, s: &V) -> R<Option<u16>> {
    let mut fun = c.rest.fun.clone();
    // The state is the rule's argument: slot 0 of its body's frame; under each guard, where that body captured it.
    let mut state_slot = Some(0u32);
    let mut t = mach.inst(&c.rest, s.clone());
    for h in 0..n_hyps {
        let Code::Pi(d, f) = &*fun.body else { return Ok(None) };
        if state_slot.is_some_and(|at| reads_slot(d, at)) {
            return Ok(None);
        }
        let V::Pi(dom, clo) = t else { return Ok(None) };
        if !mach.decide(&dom)? {
            return Ok(Some(h as u16));
        }
        state_slot = state_slot.and_then(|at| f.captures.iter().position(|x| *x == at).map(|i| (f.arity + i) as u32));
        let f = f.clone();
        t = mach.inst(&clo, V::Proof);
        fun = f;
    }
    Ok(None)
}

/// Where `c` fails in every state, worked out once from `s`.
pub(crate) fn fixed(mach: &mut Machine, c: &Choice, n_hyps: usize, s: &V) -> R<Option<u16>> {
    if let Some(f) = c.fixed.get() {
        return Ok(*f);
    }
    let f = fixed_failure(mach, c, n_hyps, s)?;
    let _ = c.fixed.set(f);
    Ok(f)
}

/// Every choice for a step under settings `cfg`.
pub(crate) fn choices(mach: &mut Machine, code: &Rc<Code>, n_choices: usize, n_params: usize, cfg: &V) -> R<Vec<Choice>> {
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
        let params_data = args[..n_params].iter().map(|a| mach.to_data_untyped(a)).collect();
        let mut all = Vec::with_capacity(args.len() + 1);
        all.push(cfg.clone());
        all.extend(args);
        out.push(Choice { params_data, args: all, rest, fixed: std::cell::OnceCell::new() });
    }
    Ok(out)
}

/// Every choice of a step from state `s`: the state after where its guard holds, or the first
/// guard condition that fails.
pub(crate) fn firings(mach: &mut Machine, choices: &[Choice], n_hyps: usize, s: &V) -> R<Vec<Result<V, u16>>> {
    let mut out = Vec::with_capacity(choices.len());
    'each: for c in choices.iter() {
        if let Some(h) = fixed(mach, c, n_hyps, s)? {
            out.push(Err(h));
            continue;
        }
        let mut t = mach.inst(&c.rest, s.clone());
        for h in 0..n_hyps {
            let V::Pi(dom, clo) = t else { return Err("a step with fewer guard conditions than expected".into()) };
            if !mach.decide(&dom)? {
                out.push(Err(h as u16));
                continue 'each;
            }
            t = mach.inst(&clo, V::Proof);
        }
        let V::Head(_, sp) = &t else { return Err("a step whose result is not a transition".into()) };
        if sp.len() != 4 {
            return Err("a step whose result is not a transition".into());
        }
        out.push(Ok(sp[3].clone()));
    }
    Ok(out)
}

/// Is the claim exercised in this state: does it hold for a reason other than an empty premise?
/// An `every` needs some element that exercises it; an implication, a true premise; an
/// agreement of two truth values, both true; a bound `x <= n`, the bound reached above zero; a
/// sequence claim, an event; a response, its trigger; a conjunction, either part; a disjunction,
/// a part that is the reason it holds.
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
                // The bound reached, and above nothing: `0 <= 0` (two empty counts) is no case.
                ("Nat.le", 2) => {
                    let a = mach.eval_in(&args[0], frame);
                    let b = mach.eval_in(&args[1], frame);
                    Ok(mach.equal(&a, &b)? && !matches!(a, V::Nat(0)))
                }
                // `s |> all(e -> ... take-before(e) ...)`: exercised where `s` has an event and
                // the claim holds.
                ("List.all-prefix", 3) => {
                    let l = mach.eval_in(&args[2], frame);
                    if list_elements(mach, &l)?.is_empty() {
                        return Ok(false);
                    }
                    let p = mach.eval_in(code, frame);
                    mach.decide(&p)
                }
                ("Nat.lt", 2) => {
                    let a = mach.eval_in(&args[0], frame);
                    let b = mach.eval_in(&args[1], frame);
                    match (a, b) {
                        (V::Nat(x), V::Nat(y)) => Ok(x + 1 == y),
                        _ => Err("a comparison of values that are not numbers".into()),
                    }
                }
                // `s |> all(e -> P)`: exercised where some event of `s` exercises `P`. Over an
                // empty sequence it holds only because nothing happened (the cold review of 14:
                // such a claim read "exercised in the start state").
                ("List.all", 3) => {
                    let l = mach.eval_in(&args[2], frame);
                    let xs = list_elements(mach, &l)?;
                    match &*args[1] {
                        Code::Lam(f) if f.arity == 1 => {
                            for x in xs {
                                if exercised(mach, &f.body, &f.frame(vec![x], frame))? {
                                    return Ok(true);
                                }
                            }
                            Ok(false)
                        }
                        _ => {
                            if xs.is_empty() {
                                return Ok(false);
                            }
                            let p = mach.eval_in(code, frame);
                            mach.decide(&p)
                        }
                    }
                }
                // `s |> responds(trigger, outcome, within(f, n))`: exercised where the trigger
                // occurred.
                ("List.responds", 6) => {
                    let l = mach.eval_in(&args[5], frame);
                    let t = mach.eval_in(&args[1], frame);
                    for x in list_elements(mach, &l)? {
                        let b = mach.apply(t.clone(), x);
                        if is_true(mach, &b)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                // `a and b`, the claim holding: exercised where either part is (three histories
                // checked side by side are exercised by the one that filled).
                ("And", 2) => Ok(exercised(mach, &args[0], frame)? || exercised(mach, &args[1], frame)?),
                // `a or b`: exercised by a disjunct that is exercised and is the reason it holds
                // (the other fails), or by both. `route(p) == cross-border or R` is not exercised
                // by a cross-border payment while `R` holds only because nothing happened.
                ("Or", 2) => {
                    let (ea, eb) = (exercised(mach, &args[0], frame)?, exercised(mach, &args[1], frame)?);
                    if ea && eb {
                        return Ok(true);
                    }
                    let pa = mach.eval_in(&args[0], frame);
                    let pb = mach.eval_in(&args[1], frame);
                    Ok((ea && !mach.decide(&pb)?) || (eb && !mach.decide(&pa)?))
                }
                _ => {
                    let p = mach.eval_in(code, frame);
                    mach.decide(&p)
                }
            }
        }
    }
}

/// How far a bounded response's count got in this state (decided 2026-12-19, Q8): the most
/// frame advances any obligation has used, read as the kernel's `Response.step` reads them (an
/// obligation waiting with `k` advances left has used `n - k`; one whose bound passed has used
/// `n`), with its bound `n`. The greatest over every value of a binder and every response in the
/// claim; none where the claim has no response or no obligation was ever started.
fn reach(mach: &mut Machine, code: &Rc<Code>, frame: &[V]) -> R<Option<(u64, u64)>> {
    fn more(a: Option<(u64, u64)>, b: Option<(u64, u64)>) -> Option<(u64, u64)> {
        match (a, b) {
            (Some(x), Some(y)) => Some(if y.0 > x.0 { y } else { x }),
            (x, None) => x,
            (None, y) => y,
        }
    }
    match &**code {
        Code::Pi(d, b) => {
            let dv = mach.eval_in(d, frame);
            if mach.is_prop(&dv)? {
                if !mach.decide(&dv)? {
                    return Ok(None);
                }
                reach(mach, &b.body, &b.frame(vec![V::Proof], frame))
            } else {
                let mut best = None;
                for x in mach.values_of(&dv, Purpose::Quantifier)? {
                    best = more(best, reach(mach, &b.body, &b.frame(vec![x], frame))?);
                }
                Ok(best)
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
                ("List.responds", 6) => {
                    let t = mach.eval_in(&args[1], frame);
                    let o = mach.eval_in(&args[2], frame);
                    let f = mach.eval_in(&args[3], frame);
                    let V::Nat(n) = mach.eval_in(&args[4], frame) else { return Ok(None) };
                    let n = n as u64;
                    let l = mach.eval_in(&args[5], frame);
                    // `None`: no obligation waiting; `Some(k)`: `k` more of the frame's events may come,
                    // the response among them (B1: counted from the trigger, the trigger included if
                    // it is one of them; the response must come before the (n+1)-th).
                    let mut waiting: Option<u64> = None;
                    let mut best: Option<u64> = None;
                    let mut broken = false;
                    for x in list_elements(mach, &l)? {
                        let is = |mach: &mut Machine, g: &V| -> R<bool> { let b = mach.apply(g.clone(), x.clone()); is_true(mach, &b) };
                        let frame = is(mach, &f)?;
                        let start = |mach: &mut Machine| -> R<Option<Option<u64>>> {
                            if !is(mach, &t)? {
                                return Ok(Some(None));
                            }
                            Ok(match (frame, n) {
                                (true, 0) => None,
                                (true, n) => Some(Some(n - 1)),
                                (false, n) => Some(Some(n)),
                            })
                        };
                        let next = match waiting {
                            None => start(mach)?,
                            Some(k) => {
                                if is(mach, &o)? {
                                    if frame && k == 0 { None } else { start(mach)? }
                                } else if frame {
                                    if k == 0 { None } else { Some(Some(k - 1)) }
                                } else {
                                    Some(Some(k))
                                }
                            }
                        };
                        match next {
                            None => {
                                broken = true;
                                break;
                            }
                            Some(w) => waiting = w,
                        }
                        if let Some(k) = waiting {
                            best = Some(best.unwrap_or(0).max(n - k));
                        }
                    }
                    if broken {
                        best = Some(n + 1);
                    }
                    Ok(best.map(|b| (b, n)))
                }
                ("And", 2) | ("Or", 2) => {
                    let a = reach(mach, &args[0], frame)?;
                    Ok(more(a, reach(mach, &args[1], frame)?))
                }
                ("List.all", 3) => {
                    let l = mach.eval_in(&args[2], frame);
                    let xs = list_elements(mach, &l)?;
                    let mut best = None;
                    if let Code::Lam(f) = &*args[1] {
                        if f.arity == 1 {
                            for x in xs {
                                best = more(best, reach(mach, &f.body, &f.frame(vec![x], frame))?);
                            }
                        }
                    }
                    Ok(best)
                }
                _ => Ok(None),
            }
        }
    }
}

/// The elements of a list value, first to last: a list built by `cons` (head first) or by
/// `snoc` (the kernel's sequences: the earlier part first, then the last element).
fn list_elements(mach: &mut Machine, l: &V) -> R<Vec<V>> {
    let mut rev: Vec<Data> = Vec::new();
    let mut fwd: Vec<Data> = Vec::new();
    let mut d = mach.to_data_untyped(l)?;
    loop {
        match d {
            Data::Ctor(c, mut fs) if fs.len() >= 2 && mach.prog.name(c).ends_with("cons") => {
                let rest = fs.pop().unwrap();
                fwd.push(fs.pop().unwrap());
                d = rest;
            }
            Data::Ctor(c, mut fs) if fs.len() >= 2 && mach.prog.name(c).ends_with("snoc") => {
                rev.push(fs.pop().unwrap());
                d = fs.pop().unwrap();
            }
            Data::Ctor(c, _) if mach.prog.name(c).ends_with("nil") => break,
            Data::Ctor(c, _) => return Err(format!("a sequence that is not a list (`{}`)", mach.prog.name(c))),
            _ => return Err("a sequence that is not a list".into()),
        }
    }
    rev.reverse();
    fwd.extend(rev);
    Ok(fwd.iter().map(|x| mach.from_data(x)).collect())
}

/// Is a truth value (`Bool`) or a proposition true?
fn is_true(mach: &mut Machine, b: &V) -> R<bool> {
    match mach.to_data_untyped(b) {
        Ok(Data::Ctor(c, _)) if mach.prog.name(c) == "Bool.true" => Ok(true),
        Ok(Data::Ctor(c, _)) if mach.prog.name(c) == "Bool.false" => Ok(false),
        Ok(Data::Truth(t)) => Ok(t),
        _ => mach.decide(b),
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

/// The elements for which a failing `every` claim fails: each binder's name and its element.
fn witness(mach: &mut Machine, mut v: V, binders: &[String]) -> Vec<(String, Data)> {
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
        if let Ok(d) = mach.to_data_untyped(&x) {
            out.push((name, d));
        }
        v = body;
        i += 1;
    }
    out
}

/// `fails for t = t1`, in the names of the run shown.
fn witness_note(m: &Model, w: &[(String, Data)], perm: Option<&Perm>) -> String {
    if w.is_empty() {
        return String::new();
    }
    let shown: Vec<String> = w
        .iter()
        .map(|(n, d)| {
            let d = perm.map_or_else(|| d.clone(), |p| rename(d, p));
            format!("{n} = {}", render::data(m, &d))
        })
        .collect();
    format!("fails for {}", shown.join(", "))
}

struct Node {
    parent: u32,
    step: u16,
    /// The step's choice of arguments (its index in the step's choices).
    choice: u32,
    /// Steps from the start along the parent chain.
    depth: u32,
    /// Steps that count against the bound: all of them, unless partial-order reduction fired
    /// some ([`crate::por`]).
    counted: u32,
    /// Uncounted steps in a row at the end of the path.
    run: u8,
    /// The renaming that made this state's row canonical (0: none).
    perm: u32,
    expanded: bool,
}

impl Node {
    fn label(&self) -> usize {
        self.counted as usize * (crate::por::RUN as usize + 1) + self.run as usize
    }
}

/// A run to node `at` (and one step further, `extra`, relative to `at`'s state), in the
/// instance's own names: where symmetry replaced a state by a renaming of itself, the renamings
/// are undone along the run. Also gives the renaming from `at`'s stored state to the state the
/// run shown ends in.
#[allow(clippy::too_many_arguments)]
fn trace_to(
    m: &Model,
    codec: &Codec,
    sym: &Symmetry,
    sizes: &[u32],
    step_choices: &[R<Vec<Choice>>],
    states: &States,
    nodes: &[Node],
    mut at: u32,
    extra: Option<(usize, Vec<Data>, Vec<Data>)>,
    settings: &str,
    instance: &str,
) -> (Trace, Option<Perm>) {
    let end = at;
    let mut path = Vec::new();
    while at != 0 {
        path.push(at);
        at = nodes[at as usize].parent;
    }
    path.reverse();
    // `pi` takes a stored state to the state of the run shown.
    let undo = |g: u32| sym.perm(g).map(inverse);
    let mut pi: Option<Perm> = undo(nodes[0].perm);
    let shown = |pi: &Option<Perm>, d: Vec<Data>| -> Vec<Data> {
        match pi {
            Some(p) => d.iter().map(|x| rename(x, p)).collect(),
            None => d,
        }
    };
    let mut steps = Vec::new();
    let mut summary = Vec::new();
    let mut assumed = BTreeSet::new();
    let mut step_ids = Vec::new();
    let mut last_changed = Vec::new();
    let mut prev = shown(&pi, codec.data(states.row(0)));
    let mut push = |step: usize, args: &[Data], before: &[Data], after: &[Data]| {
        let s = &m.steps[step];
        step_ids.push(step);
        last_changed = render::changed_fields(m, before, after);
        let lbl = render::label(m, step, args);
        let changes = render::diff(m, before, after, s.hazard);
        let ch = if !changes.is_empty() {
            changes.join(", ")
        } else if s.label.is_some() {
            // A generated step that reads as another (a store landing one write): its own label
            // names it; no meaning is read into it here (layering audit B17).
            "no state shown here changes".to_string()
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
        // The step's arguments are relative to the stored state before it.
        let args = step_choices[n.step as usize].as_ref().ok().and_then(|cs| cs[n.choice as usize].params_data.clone().ok()).unwrap_or_default();
        let args = shown(&pi, args);
        // Stored = g · computed, so computed = g⁻¹ · stored, and shown = pi · computed.
        if let Some(g) = sym.perm(n.perm) {
            let base = pi.clone().unwrap_or_else(|| identity(sizes));
            pi = Some(compose(&base, &inverse(g)));
        }
        let cur = shown(&pi, codec.data(states.row(*id)));
        push(n.step as usize, &args, &prev, &cur);
        prev = cur;
    }
    if let Some((step, args, after)) = &extra {
        let args = shown(&pi, args.clone());
        let after = shown(&pi, after.clone());
        push(*step, &args, &prev, &after);
    }
    let len = steps.len();
    let counted = nodes[end as usize].counted as usize + usize::from(extra.is_some());
    (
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
            at_least: (counted < len).then_some(counted),
        },
        pi,
    )
}

/// A successor: step, choice, the state after as computed and as a row, its canonical row and
/// the renaming that gives it.
type Successor = (usize, usize, crate::memo::Post, Row, Row, u32);

/// Shorter first; among equally short runs, the instance with fewer coincidences.
fn better(old: &Option<Trace>, len: usize, rank: u32) -> bool {
    old.as_ref().is_none_or(|t| (len, rank) < (t.len, t.coincidences))
}

/// Per cell (its alternatives, as in [`CellOutcome::alts`]), which claims a kernel-checked proof
/// covers for every size. Cells not listed have none.
pub type Proved = Vec<(Vec<String>, Vec<bool>)>;

/// Is the rely `True` whatever the states (`λ cfg s t. True`)? Partial-order reduction reads only
/// the steps' own footprints, so it is used only where the rely refuses nothing.
fn rely_is_true(m: &Model) -> bool {
    let Some(id) = m.prog.id(&format!("{}.relies", m.component)) else { return true };
    let Entry::Def { term, .. } = &m.prog.entries[id as usize] else { return false };
    let mut t = term;
    for _ in 0..3 {
        let TermKind::Lam(_, _, b) = t.kind() else { return false };
        t = b;
    }
    matches!(t.kind(), TermKind::Const(n, _) if m.prog.ids.get(n) == Some(&m.prog.true_))
}

/// Explore every instance in scope, every value of the settings, and fold the results into one
/// outcome per cell (a choice of alternative for each setting). Claims `proved` covers are
/// searched only for a run that exercises them. On this thread alone; [`explore_with`] uses
/// helper threads.
pub fn explore(m: &Model, scope: &Scope, proved: &Proved) -> Exploration {
    explore_with(m, scope, proved, None)
}

/// Threads that help explore, each with a model of its own. The machine's values and the
/// kernel's terms are reference-counted without atomics (`Rc`), so a model cannot be shared
/// between threads: each helper rebuilds it from the spec (`rebuild`), and its fingerprint must
/// match ([`Model::fingerprint`]) before it explores anything. `cost` is about what a rebuild
/// takes (the run's elaboration): helpers start rebuilding only once the search has run that
/// long with instances still waiting, so a small search never waits for them.
pub struct Helpers<'a> {
    pub rebuild: &'a (dyn Fn() -> Result<Model, String> + Sync),
    pub cost: Duration,
}

/// How a search ran, for the ledger's run details: never what it found.
#[derive(Clone, Debug, Default)]
pub struct RunInfo {
    /// Threads allowed (asked for with `--jobs`, or one per core), and those that explored at
    /// least one instance.
    pub jobs: usize,
    pub jobs_asked: bool,
    pub threads: usize,
    /// Instances explored, and instances whose results are an explored one's because they differ
    /// from it only in givens nothing run reads (named in `unread`).
    pub explored: usize,
    pub merged: usize,
    pub unread: Vec<String>,
    pub memo: crate::memo::MemoMode,
    pub memo_stats: crate::memo::MemoStats,
}

/// What the explorations of one instance found, one per value of the settings, before they are
/// folded into the cells.
#[derive(Clone)]
struct InstanceResult {
    per_cfg: Vec<CfgResult>,
}

#[derive(Clone)]
struct CfgResult {
    /// What the safety search and the random runs found, as a cell of its own.
    found: CellOutcome,
    /// The renamings used within the instance: how many, and a few in the spec's terms.
    symmetry: Option<(usize, Vec<String>)>,
    live: Option<R<crate::liveness::Outcome>>,
    pairs: Option<R<crate::pairs::PairOutcome>>,
    prob: Option<R<(Vec<crate::prob::Range>, usize)>>,
    /// The instance's size, in words (`1 Payment, 2 Account`), for the probability lines.
    size: String,
    memo: crate::memo::MemoStats,
    elapsed: Duration,
}

/// What every thread reads and none writes.
struct Plan<'a> {
    scope: &'a Scope,
    proved: &'a Proved,
    insts: &'a [Instance],
    cfgs: &'a [(Data, Vec<String>)],
    passes: &'a [(Vec<bool>, Vec<bool>)],
    deadline: Instant,
    /// Per value of the settings: the values before it that fold into the same cell, and how many
    /// fold there in all (the random runs' seeds count the cell's explorations before them).
    seeds: Vec<(u64, u64)>,
}

/// One thread's machine and what it read off its own model.
struct Worker<'m> {
    cx: Ctx<'m>,
    mach: Machine<'m>,
    /// Steps the memo was turned off for in an exploration this thread made: run directly in
    /// its later ones too ([`crate::memo`]; how a step runs, never what it does).
    memo_off: Vec<bool>,
}

impl<'m> Worker<'m> {
    fn new(m: &'m Model, scope: &Scope) -> Worker<'m> {
        Worker { cx: Ctx::new(m), mach: Machine::new(&m.prog, scope.numbers), memo_off: vec![false; m.steps.len()] }
    }
}

impl<'a> Ctx<'a> {
    fn new(m: &'a Model) -> Ctx<'a> {
        let step_codes: Vec<Rc<Code>> = m.steps.iter().map(|s| m.prog.type_code(s.ctor).unwrap()).collect();
        // What each step reads and writes, and each claim reads, read off the kernel terms once.
        let analyser = Analyser::new(&m.prog, m.state_mk, m.fields.len());
        let footprints: Vec<StepFootprint> = m
            .steps
            .iter()
            .map(|s| match &m.prog.entries[s.ctor as usize] {
                Entry::Ctor { ty, .. } => analyser.step(ty, 1 + s.n_params + s.n_hidden, s.n_hyps),
                _ => StepFootprint::default(),
            })
            .collect();
        let claim_reads: Vec<Vec<SymLoc>> = m
            .claims
            .iter()
            .map(|c| match &m.prog.entries[c.cid as usize] {
                Entry::Def { term, .. } => analyser.claim(term),
                _ => Vec::new(),
            })
            .collect();
        let por_unusable = if !rely_is_true(m) {
            Some("the rely is not `True`, and partial-order reduction does not read it".to_string())
        } else if m.steps.iter().any(|s| s.hazard) {
            Some("a step is a hazard".to_string())
        } else {
            None
        };
        Ctx { m, step_codes, footprints, claim_reads, por_unusable }
    }
}

impl CellOutcome {
    fn empty(m: &Model, alts: &[String]) -> CellOutcome {
        CellOutcome {
            alts: alts.to_vec(),
            claims: vec![ClaimOutcome::default(); m.claims.len()],
            fired: vec![0; m.steps.len()],
            hazards: vec![HazardOutcome::default(); m.steps.len()],
            explorations: 0,
            states: 0,
            transitions: 0,
            restricted_states: 0,
            bounded: false,
            capped: Vec::new(),
            cut: None,
            errors: BTreeSet::new(),
            elapsed: Duration::ZERO,
            not_run: 0,
            reductions: ReductionStats::default(),
            random_runs: 0,
            random_steps: 0,
            deadlock: None,
            liveness: vec![LiveCell::default(); m.live.len()],
            probability: vec![ProbCell::default(); m.probs.len()],
            pairs: PairStats::default(),
            not_promised: std::collections::HashMap::new(),
        }
    }
}

/// [`explore`], with helper threads where `helpers` gives a way to rebuild the model and the scope
/// allows more than one job. The ledger is the same whatever the number of threads: every
/// instance's result is folded in the order of the instances, as one thread would.
pub fn explore_with(m: &Model, scope: &Scope, proved: &Proved, helpers: Option<&Helpers>) -> Exploration {
    let started = Instant::now();
    let deadline = started + scope.time_cap;
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, census) = instances(m, &mut mach, scope);
    let mut errors = Vec::new();
    // Every value of the settings record.
    let settings_vals = {
        mach.reset_definitions();
        let ty = mach.constant(m.settings_ty);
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
            if m.pinned.iter().chain(&m.restricted).any(|(i, k)| !matches!(args.get(*i), Some(Data::Ctor(c, _)) if c == k)) {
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
            cells.push(CellOutcome::empty(m, alts));
        }
    }
    let mut main = Worker { cx: Ctx::new(m), mach, memo_off: vec![false; m.steps.len()] };
    let passes = passes(&main.cx, scope);
    let seeds = cfgs
        .iter()
        .enumerate()
        .map(|(k, (_, alts))| {
            let same = |c: &&(Data, Vec<String>)| &c.1 == alts;
            (cfgs[..k].iter().filter(same).count() as u64, cfgs.iter().filter(same).count() as u64)
        })
        .collect();
    // Instances that differ only in givens nothing run reads are explored once. Random runs are
    // seeded by the instance's place, so with them every instance is explored.
    let classes = if scope.merge_unread && scope.random_runs == 0 {
        // State symmetry is off under a budget ([`crate::budget`]).
        let symmetry = scope.state_symmetry && scope.budget.resolve(m).is_none();
        crate::instance::unread_classes(m, &insts, &cfgs.iter().map(|(d, _)| d.clone()).collect::<Vec<_>>(), symmetry)
    } else {
        crate::instance::UnreadClasses::none(insts.len())
    };
    let firsts: Vec<usize> = (0..insts.len()).filter(|i| classes.first_of[*i] == *i).collect();
    let plan = Plan { scope, proved, insts: &insts, cfgs: &cfgs, passes: &passes, deadline, seeds };
    let memo = scope.memo.effective();
    let (results, threads) = run_all(&mut main, &plan, &firsts, helpers, &mut errors);
    // Fold every instance's result into its cells, in the order of the instances.
    let mut slot = vec![usize::MAX; insts.len()];
    for (k, f) in firsts.iter().enumerate() {
        slot[*f] = k;
    }
    let mut memo_stats = crate::memo::MemoStats::default();
    let mut explored = 0;
    for (ii, inst) in insts.iter().enumerate() {
        let first = classes.first_of[ii];
        let Some(res) = &results[slot[first]] else {
            for (_, alts) in &cfgs {
                cells.iter_mut().find(|c| &c.alts == alts).unwrap().not_run += 1;
            }
            continue;
        };
        explored += 1;
        for ((_, alts), r) in cfgs.iter().zip(&res.per_cfg) {
            let cell = cells.iter_mut().find(|c| &c.alts == alts).unwrap();
            let mut r = r.clone();
            if ii == first {
                memo_stats.add(&r.memo);
            } else {
                // Explored as the first of its class: the same runs, shown in this instance.
                relabel(&mut r, &render::instance(m, inst), crate::instance::coincidences(inst));
                r.elapsed = Duration::ZERO;
            }
            fold(m, cell, r);
        }
    }
    let timed_out = (explored < insts.len()).then(|| format!("the time budget ({} s) stopped the search after {explored} of {} instances", scope.time_cap.as_secs(), insts.len()));
    let run = RunInfo {
        jobs: if helpers.is_some() { scope.jobs() } else { 1 },
        jobs_asked: scope.jobs.is_some(),
        threads,
        explored: firsts.iter().filter(|f| results[slot[**f]].is_some()).count(),
        merged: classes.merged(),
        unread: classes.unread,
        memo,
        memo_stats,
    };
    let example = insts.first().map(|i| render::instance(m, i));
    Exploration { cells, census, instances: insts.len(), example, timed_out, elapsed: started.elapsed(), errors, run }
}

/// The runs each guarantee is claimed for (decision 6, provisional): the whole system, and once
/// more for each set of hazards some guarantee does not tolerate, without them. The first pass
/// also counts the steps and the hazards' effects.
fn passes(cx: &Ctx, scope: &Scope) -> Vec<(Vec<bool>, Vec<bool>)> {
    let m = cx.m;
    let mut passes: Vec<(Vec<bool>, Vec<bool>)> = vec![(vec![false; m.steps.len()], vec![false; m.claims.len()])];
    for (i, c) in m.claims.iter().enumerate() {
        // The parts of a liveness promise are read by the search for a loop, never checked alone.
        if matches!(c.role, allium_elab::ClaimRole::Liveness | allium_elab::ClaimRole::TwoRun) {
            continue;
        }
        // `--only`: a claim not named is not searched, so it adds nothing visible.
        if scope.only.as_ref().is_some_and(|o| !o.contains(&c.name)) {
            continue;
        }
        match passes.iter_mut().find(|(x, _)| *x == c.excluded) {
            Some((_, check)) => check[i] = true,
            None => {
                let mut check = vec![false; m.claims.len()];
                check[i] = true;
                passes.push((c.excluded.clone(), check));
            }
        }
    }
    // Under partial-order reduction, what is visible decides how much can be reduced: a step
    // that changes what any claim checked reads is never put off. So claims that read different
    // fields are searched apart, each group with only its own reads visible (a claim about the
    // published log is not held back by steps that only move the source's consumer position).
    if scope.por && cx.por_unusable.is_none() {
        let fields_of = |i: usize| -> BTreeSet<usize> {
            let c = &m.claims[i];
            let mut f: BTreeSet<usize> = cx.claim_reads[i].iter().map(|l| l.field).collect();
            f.extend(c.witness);
            if let Some(a) = c.after {
                // A claim checked after a step is grouped by that step too.
                f.insert(usize::MAX - a);
            }
            f
        };
        let mut split = Vec::new();
        for (excluded, check) in passes {
            let mut groups: Vec<(BTreeSet<usize>, Vec<bool>)> = Vec::new();
            for i in (0..m.claims.len()).filter(|i| check[*i]) {
                let f = fields_of(i);
                match groups.iter_mut().find(|(g, _)| *g == f) {
                    Some((_, c)) => c[i] = true,
                    None => {
                        let mut c = vec![false; m.claims.len()];
                        c[i] = true;
                        groups.push((f, c));
                    }
                }
            }
            if groups.is_empty() {
                split.push((excluded.clone(), check));
            }
            for (_, c) in groups {
                split.push((excluded.clone(), c));
            }
        }
        passes = split;
    }
    passes
}

/// The instances `items` (by index), explored by this thread and, where there are helpers, by
/// others: each result in its instance's place (none where the time cap passed before it was
/// started), and how many threads explored at least one.
fn run_all(main: &mut Worker, plan: &Plan, items: &[usize], helpers: Option<&Helpers>, errors: &mut Vec<String>) -> (Vec<Option<InstanceResult>>, usize) {
    let jobs = plan.scope.jobs();
    let Some(helpers) = helpers.filter(|_| jobs > 1 && items.len() > 1) else {
        return (items.iter().map(|ii| explore_instance(main, plan, *ii)).collect(), 1);
    };
    let next = AtomicUsize::new(0);
    let take = || Some(next.fetch_add(1, Ordering::Relaxed)).filter(|k| *k < items.len());
    let slots: Mutex<Vec<Option<InstanceResult>>> = Mutex::new((0..items.len()).map(|_| None).collect());
    // Set once this thread has taken the last instance: a helper still waiting gives up.
    let done = (Mutex::new(false), Condvar::new());
    let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let fingerprint = main.cx.m.fingerprint();
    let threads = AtomicUsize::new(1);
    std::thread::scope(|s| {
        for _ in 1..jobs {
            s.spawn(|| {
                let (lock, cv) = &done;
                let waited = cv.wait_timeout_while(lock.lock().unwrap(), helpers.cost, |d| !*d).unwrap().0;
                if *waited {
                    return;
                }
                drop(waited);
                // A rebuild cannot be cut short, and the run waits for it: start one only where
                // an instance is left to take and it can finish before the time cap (a re-check's
                // cap was overrun by a whole rebuild, 2026-12-19).
                if next.load(Ordering::Relaxed) >= items.len() || Instant::now() + helpers.cost >= plan.deadline {
                    return;
                }
                let model = match (helpers.rebuild)() {
                    Ok(model) if model.fingerprint() == fingerprint => model,
                    Ok(_) => {
                        failures.lock().unwrap().push("a helper thread built a different model from the spec (an explorer bug); the other threads explored its share".into());
                        return;
                    }
                    Err(e) => {
                        failures.lock().unwrap().push(format!("a helper thread could not build the model ({e}); the other threads explored its share"));
                        return;
                    }
                };
                let mut w = Worker::new(&model, plan.scope);
                let mut joined = false;
                while let Some(k) = take() {
                    if !joined {
                        joined = true;
                        threads.fetch_add(1, Ordering::Relaxed);
                    }
                    let r = explore_instance(&mut w, plan, items[k]);
                    slots.lock().unwrap()[k] = r;
                }
            });
        }
        while let Some(k) = take() {
            let r = explore_instance(main, plan, items[k]);
            slots.lock().unwrap()[k] = r;
        }
        *done.0.lock().unwrap() = true;
        done.1.notify_all();
    });
    errors.extend(failures.into_inner().unwrap());
    (slots.into_inner().unwrap(), threads.into_inner())
}

/// Every value of the settings in one instance, on one thread: none where the time cap has passed.
fn explore_instance(w: &mut Worker, plan: &Plan, ii: usize) -> Option<InstanceResult> {
    if Instant::now() > plan.deadline {
        return None;
    }
    let (cx, mach, memo_off) = (&w.cx, &mut w.mach, &mut w.memo_off);
    let m = cx.m;
    let scope = plan.scope;
    let inst = &plan.insts[ii];
    install(m, mach, inst);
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
    let mut codec = Codec::new(mach, m.state_mk, &field_tys);
    let inst_text = render::instance(m, inst);
    let mut per_cfg = Vec::with_capacity(plan.cfgs.len());
    for (k, (cfg_d, alts)) in plan.cfgs.iter().enumerate() {
        let mut found = CellOutcome::empty(m, alts);
        let none = vec![false; m.claims.len()];
        let proved_here = plan.proved.iter().find(|(a, _)| a == alts).map_or(&none, |(_, p)| p);
        let t0 = Instant::now();
        let cfg = mach.from_data(cfg_d);
        let settings_text = render::settings(m, cfg_d);
        let budget = scope.budget.resolve(m);
        let mut sym = if scope.state_symmetry && budget.is_none() { Symmetry::of(&codec, inst, cfg_d) } else { Symmetry::none() };
        let symmetry = (!sym.is_trivial()).then(|| (sym.order(), sym.describe(m)));
        let memo_mode = scope.memo.effective();
        if memo_mode != crate::memo::MemoMode::Off {
            let all: Vec<R<Vec<Choice>>> = m.steps.iter().enumerate().map(|(si, s)| choices(mach, &cx.step_codes[si], s.n_params + s.n_hidden, s.n_params, &cfg)).collect();
            codec.memo = Some(crate::memo::Memo::new(m, mach, &codec, &cx.footprints, &all, &cx.claim_reads, &cfg, memo_mode == crate::memo::MemoMode::Check, memo_off));
        }
        // [safety, graph of reachable states, loops, pairs]
        let mut spent = [Duration::ZERO; 4];
        // Liveness promises: a run ending in a loop (2026-12-13), and claims across two runs
        // (2026-12-14): pairs of runs. Both searched without symmetry, over one graph of every
        // reachable state, built once. Where nothing tells it apart from the safety search's
        // (2026-12-15: no symmetry, no partial-order reduction, no relies), the graph is built
        // first and the safety search walks it. Otherwise the safety search runs first, as
        // before: under symmetry the state kept for each class is the least by the numbering of
        // values, which follows the order values are met, so it must meet them in the same order.
        let two_run = m.claims.iter().any(|c| c.role == allium_elab::ClaimRole::TwoRun);
        let needs_graph = !m.live.is_empty() || two_run;
        let could_walk = scope.walk_graph && needs_graph && sym.is_trivial() && !scope.por && cx.por_unusable.is_none();
        let safety = |graph: Option<&crate::liveness::Graph>, mach: &mut Machine, codec: &mut Codec, sym: &mut Symmetry, found: &mut CellOutcome| {
            let lap = Instant::now();
            for (k, (excluded, check)) in plan.passes.iter().enumerate() {
                let pass = Pass { deadline: plan.deadline, excluded, check, proved: proved_here, stats: k == 0, por: scope.por };
                if let Err(e) = bfs(cx, mach, codec, sym, inst, &cfg, &settings_text, &inst_text, scope, found, &pass, graph.filter(|_| k == 0)) {
                    found.errors.insert(e);
                }
            }
            lap.elapsed()
        };
        if !could_walk {
            spent[0] = safety(None, mach, &mut codec, &mut sym, &mut found);
        }
        let mut lap = Instant::now();
        // The states an exploration may keep within the memory budget, for rows of this codec's width.
        let room = scope.states_within(codec.width());
        let graph = needs_graph.then(|| crate::liveness::reachable(m, mach, &mut codec, &cfg, scope.steps, room, budget.as_ref(), plan.deadline));
        spent[1] = lap.elapsed();
        // Walked where the time cap did not cut the graph short.
        let walked = could_walk && matches!(&graph, Some(Ok((_, g))) if !g.timed_out);
        if could_walk {
            let g = graph.as_ref().and_then(|g| g.as_ref().ok()).map(|(_, g)| g).filter(|_| walked);
            spent[0] = safety(g, mach, &mut codec, &mut sym, &mut found);
        }
        lap = Instant::now();
        let live = (!m.live.is_empty()).then(|| crate::liveness::search_in(m, mach, &mut codec, inst, &cfg, &settings_text, &inst_text, room, graph.as_ref().expect("the graph, built for loops")));
        spent[2] = lap.elapsed();
        lap = Instant::now();
        let pairs = two_run.then(|| crate::pairs::search_in(m, mach, &mut codec, inst, &cfg, &settings_text, &inst_text, graph.as_ref().expect("the graph, built for pairs"), plan.deadline));
        spent[3] = lap.elapsed();
        drop(graph);
        let memo = codec
            .memo
            .take()
            .map(|mm| {
                mm.learn(memo_off);
                mm.stats
            })
            .unwrap_or_default();
        if scope.spike.stats {
            eprintln!(
                "spike: instance {ii} [{inst_text}]: safety {:.3} s{}, graph {:.3} s, loops {:.3} s, pairs {:.3} s; row width {}, atoms {}; memo {memo:?}",
                spent[0].as_secs_f64(),
                if walked { " (walking the graph)" } else { "" },
                spent[1].as_secs_f64(),
                spent[2].as_secs_f64(),
                spent[3].as_secs_f64(),
                codec.width(),
                codec.atom_count()
            );
        }
        // Exact probabilities over schedulers (2026-12-13), searched without symmetry.
        let prob = (!m.probs.is_empty()).then(|| crate::prob::compute(m, mach, &mut codec, &cfg, scope.steps, room, plan.deadline));
        if scope.random_runs > 0 {
            let (before, per) = plan.seeds[k];
            let seed = (ii as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (ii as u64 * per + before);
            if let Err(e) = random_runs(cx, mach, &mut codec, inst, &cfg, &settings_text, &inst_text, scope, &mut found, proved_here, seed) {
                found.errors.insert(e);
            }
        }
        let size = m.carriers.iter().zip(&inst.sizes).map(|(c, n)| format!("{n} {}", c.name)).collect::<Vec<_>>().join(", ");
        per_cfg.push(CfgResult { found, symmetry, live, pairs, prob, size, memo, elapsed: t0.elapsed() });
    }
    Some(InstanceResult { per_cfg })
}

/// A result explored for another instance of the same class, shown in this one: its own instance
/// line, and its own rank among runs of equal length.
fn relabel(r: &mut CfgResult, instance: &str, rank: u32) {
    let bfs_trace = |t: &mut Option<Trace>| {
        if let Some(t) = t {
            t.instance = instance.to_string();
            t.coincidences = rank;
        }
    };
    let f = &mut r.found;
    for c in &mut f.claims {
        for t in [&mut c.violation, &mut c.exercised, &mut c.random, &mut c.beyond] {
            bfs_trace(t);
        }
    }
    for h in &mut f.hazards {
        for t in [&mut h.example_unchanged, &mut h.example_kept, &mut h.example_changing, &mut h.example_refused] {
            bfs_trace(t);
        }
    }
    bfs_trace(&mut f.deadlock);
    // The search for loops and of pairs rank no instance.
    if let Some(Ok(o)) = &mut r.live {
        for found in &mut o.found {
            if let crate::liveness::Found::Loop(t) = found {
                t.instance = instance.to_string();
            }
        }
    }
    if let Some(Ok(o)) = &mut r.pairs {
        for t in o.violation.values_mut().chain(o.exercised.values_mut()).chain(o.not_promised.values_mut().flat_map(|v| v.iter_mut().map(|x| &mut x.1))) {
            t.instance = instance.to_string();
        }
    }
}

/// `new` where it is better than `old` ([`better`]): of equally good runs, the one met first is
/// kept, as when one search runs after another.
fn keep_better(old: &mut Option<Trace>, new: Option<Trace>) {
    if let Some(t) = new {
        if better(old, t.len, t.coincidences) {
            *old = Some(t);
        }
    }
}

/// What a cap message is about (one found where a step's write was cut keeps its first run).
fn capped_key(msg: &str) -> &str {
    msg.split(" (first after ").next().unwrap_or(msg)
}

/// Fold one exploration's result into its cell, as if it had been searched into the cell
/// directly after every exploration before it.
fn fold(m: &Model, cell: &mut CellOutcome, r: CfgResult) {
    if let Some((order, described)) = r.symmetry {
        let red = &mut cell.reductions;
        red.symmetric_explorations += 1;
        red.largest_group = red.largest_group.max(order);
        for d in described {
            if red.renamings.len() < 6 {
                red.renamings.insert(d);
            }
        }
    }
    // The safety search and the random runs.
    let f = r.found;
    for (c, n) in cell.claims.iter_mut().zip(f.claims) {
        c.claimed += n.claimed;
        c.not_claimed += n.not_claimed;
        c.errors.extend(n.errors);
        keep_better(&mut c.violation, n.violation);
        keep_better(&mut c.exercised, n.exercised);
        c.reach = match (c.reach, n.reach) {
            (Some(a), Some(b)) => Some(if b.0 > a.0 { b } else { a }),
            (a, b) => a.or(b),
        };
        keep_better(&mut c.random, n.random);
        keep_better(&mut c.beyond, n.beyond);
    }
    for (a, b) in cell.fired.iter_mut().zip(f.fired) {
        *a += b;
    }
    for (h, n) in cell.hazards.iter_mut().zip(f.hazards) {
        h.changing += n.changing;
        h.unchanged += n.unchanged;
        h.refused += n.refused;
        keep_better(&mut h.example_unchanged, n.example_unchanged);
        keep_better(&mut h.example_kept, n.example_kept);
        keep_better(&mut h.example_changing, n.example_changing);
        keep_better(&mut h.example_refused, n.example_refused);
    }
    cell.states += f.states;
    cell.transitions += f.transitions;
    cell.restricted_states += f.restricted_states;
    cell.bounded |= f.bounded;
    for c in f.capped {
        if !cell.capped.iter().any(|x| capped_key(x) == capped_key(&c)) {
            cell.capped.push(c);
        }
    }
    if let Some(n) = f.cut {
        let c = cell.cut.get_or_insert(Cut { expanded: 0, waiting: 0, checked: u32::MAX });
        c.expanded += n.expanded;
        c.waiting += n.waiting;
        c.checked = c.checked.min(n.checked);
    }
    cell.errors.extend(f.errors);
    let (red, n) = (&mut cell.reductions, f.reductions);
    red.reduced += n.reduced;
    red.full += n.full;
    red.renamed += n.renamed;
    red.por_off.extend(n.por_off);
    cell.random_runs += f.random_runs;
    cell.random_steps += f.random_steps;
    keep_better(&mut cell.deadlock, f.deadlock);
    // The search for loops.
    if let Some(ls) = r.live {
        for (li, lc) in cell.liveness.iter_mut().enumerate() {
            lc.explorations += 1;
            match &ls {
                Err(e) => {
                    lc.errors.insert(e.clone());
                }
                Ok(o) => {
                    lc.states += o.states as u64;
                    lc.relied.extend(o.relied[li].iter().cloned());
                    lc.not_relied.extend(o.not_relied[li].iter().cloned());
                    match &o.found[li] {
                        crate::liveness::Found::Loop(t) => {
                            if lc.lasso.as_ref().is_none_or(|b| t.len < b.len) {
                                lc.lasso = Some(t.clone());
                            }
                        }
                        crate::liveness::Found::Inconclusive(w) => {
                            lc.inconclusive.get_or_insert(w.clone());
                        }
                        crate::liveness::Found::None => {}
                    }
                }
            }
        }
    }
    // The search of pairs of runs.
    match r.pairs {
        None => {}
        Some(Err(e)) => {
            cell.errors.insert(e);
        }
        Some(Ok(o)) => {
            cell.pairs.states += o.states as u64;
            cell.pairs.classes = cell.pairs.classes.max(o.classes as u64);
            cell.pairs.pairs += o.pairs;
            cell.pairs.capped |= o.capped;
            for (i, n) in &o.met {
                *cell.pairs.met.entry(*i).or_default() += n;
            }
            for (i, c) in m.claims.iter().enumerate() {
                if c.role == allium_elab::ClaimRole::TwoRun {
                    cell.claims[i].claimed += 1;
                }
            }
            for (i, t) in o.exercised {
                if cell.claims[i].exercised.as_ref().is_none_or(|v| t.len < v.len) {
                    cell.claims[i].exercised = Some(t);
                }
            }
            for (i, t) in o.violation {
                if cell.claims[i].violation.as_ref().is_none_or(|v| t.len < v.len) {
                    cell.claims[i].violation = Some(t.clone());
                }
                cell.claims[i].exercised.get_or_insert(t);
            }
            for (i, ts) in o.not_promised {
                let e = cell.not_promised.entry(i).or_default();
                for (part, t, concl) in ts {
                    match e.iter_mut().find(|(p, _, _)| p == &part) {
                        Some(x) if t.len < x.1.len => *x = (part, t, concl),
                        Some(_) => {}
                        None => e.push((part, t, concl)),
                    }
                }
            }
        }
    }
    // Exact probabilities over schedulers.
    let r_size = r.size.clone();
    match r.prob {
        None => {}
        Some(Err(e)) => {
            for pc in cell.probability.iter_mut() {
                pc.errors.insert(e.clone());
            }
        }
        Some(Ok((ranges, n))) => {
            for (pc, r) in cell.probability.iter_mut().zip(ranges) {
                pc.explorations += 1;
                pc.states += n as u64;
                pc.min = Some(match pc.min.take() {
                    None => r.min.clone(),
                    Some(x) => x.min(r.min.clone()),
                });
                pc.max = Some(match pc.max.take() {
                    None => r.max.clone(),
                    Some(x) => x.max(r.max.clone()),
                });
                let size = if r_size.is_empty() { "no open types".to_string() } else { r_size.clone() };
                match pc.by_size.get_mut(&size) {
                    None => {
                        pc.by_size.insert(size, SizeFigures { min: r.min.clone(), max: r.max.clone(), uniform_min: r.uniform.clone(), uniform_max: r.uniform.clone(), instances: 1 });
                    }
                    Some(f) => {
                        f.min = f.min.clone().min(r.min.clone());
                        f.max = f.max.clone().max(r.max.clone());
                        f.uniform_min = f.uniform_min.clone().min(r.uniform.clone());
                        f.uniform_max = f.uniform_max.clone().max(r.uniform.clone());
                        f.instances += 1;
                    }
                }
            }
        }
    }
    cell.explorations += 1;
    cell.elapsed += r.elapsed;
}

/// One search of an instance: the steps left out, the guarantees checked, those a proof covers
/// (checked only until exercised), whether to count steps and hazards (only on the search of the
/// whole system), and whether to use partial-order reduction.
struct Pass<'a> {
    /// When the search of this design must stop (the time cap), checked within an exploration
    /// too, so one large instance cannot run past it.
    deadline: Instant,
    excluded: &'a [bool],
    check: &'a [bool],
    proved: &'a [bool],
    stats: bool,
    por: bool,
}

/// The frontier: one queue per label (counted steps, uncounted steps in a row), taken in order.
/// Without partial-order reduction every step counts, so this is breadth first.
#[derive(Default)]
struct Frontier {
    buckets: Vec<VecDeque<u32>>,
    at: usize,
}

impl Frontier {
    fn push(&mut self, label: usize, id: u32) {
        if self.buckets.len() <= label {
            self.buckets.resize_with(label + 1, VecDeque::new);
        }
        self.buckets[label].push_back(id);
    }

    fn pop(&mut self) -> Option<(usize, u32)> {
        while self.at < self.buckets.len() {
            if let Some(id) = self.buckets[self.at].pop_front() {
                return Some((self.at, id));
            }
            self.at += 1;
        }
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn bfs(
    cx: &Ctx,
    mach: &mut Machine,
    codec: &mut Codec,
    sym: &mut Symmetry,
    inst: &Instance,
    cfg: &V,
    settings: &str,
    instance: &str,
    scope: &Scope,
    cell: &mut CellOutcome,
    pass: &Pass,
    graph: Option<&crate::liveness::Graph>,
) -> R<()> {
    let m = cx.m;
    let rank = crate::instance::coincidences(inst);
    let sizes = inst.sizes.clone();
    let keys = render::business_keys(m, inst);
    let start_v = mach.named(&format!("{}.start", m.component));
    let mut start = codec.encode(mach, &start_v, None)?;
    // A budget: the run's counts of budgeted actions, kept after the row's own positions.
    let budget = scope.budget.resolve(m);
    let width = codec.width();
    if let Some(b) = &budget {
        start = b.start(&start).into();
    }
    let (start, start_perm) = sym.canon(codec, mach, start);
    // The relies and every claim, applied to the settings once for the whole exploration.
    let relies_cfg = {
        let r = mach.named(&format!("{}.relies", m.component));
        mach.apply(r, cfg.clone())
    };
    let rely_true = cx.por_unusable.is_none();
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
    let trace_to = |codec: &Codec, sym: &Symmetry, states: &States, nodes: &[Node], at: u32, extra: Option<(usize, Vec<Data>, Vec<Data>)>| {
        let (mut t, pi) = trace_to(m, codec, sym, &sizes, &step_choices, states, nodes, at, extra, settings, instance);
        t.coincidences = rank;
        // An entity that declares its business identity is named by it too (`p1 (key k1)`),
        // as production telemetry would name it (decided 2026-12-12).
        if !keys.is_empty() {
            t.summary = render::with_keys(&t.summary, &keys);
            t.steps = t.steps.iter().map(|x| render::with_keys(x, &keys)).collect();
        }
        (t, pi)
    };
    // Partial-order reduction: every transition with its footprint; what the claims checked
    // read is visible, and so is every step a claim is checked just after.
    let mut por = None;
    if pass.por {
        match &cx.por_unusable {
            Some(why) => {
                cell.reductions.por_off.insert(why.clone());
            }
            None if budget.is_some() => {
                cell.reductions.por_off.insert("a budget is set: a budgeted step depends on every other step of its action through its count".into());
            }
            None if step_choices.iter().any(|c| c.is_err()) => {
                cell.reductions.por_off.insert("a step's choices could not be listed".into());
            }
            None => {
                let mut visible_locs = Vec::new();
                let mut visible_steps = vec![false; m.steps.len()];
                let cfg_args = std::slice::from_ref(cfg);
                for (i, c) in m.claims.iter().enumerate() {
                    if !claimed[i] {
                        continue;
                    }
                    visible_locs.extend(concrete(mach, &cx.claim_reads[i], cfg_args));
                    if let Some(w) = c.witness {
                        visible_locs.push(Loc { field: w as u16, keys: vec![] });
                    }
                    if let Some(a) = c.after {
                        visible_steps[a] = true;
                    }
                }
                let args: Vec<Option<Vec<Vec<V>>>> = step_choices
                    .iter()
                    .enumerate()
                    .map(|(si, cs)| if pass.excluded[si] { None } else { cs.as_ref().ok().map(|cs| cs.iter().map(|c| c.args.clone()).collect()) })
                    .collect();
                por = Some(Transitions::new(mach, m.fields.len(), &cx.footprints, &args, &visible_locs, &visible_steps));
            }
        }
    }
    // Walking a graph of every reachable state built already (for the search for loops and of
    // pairs of runs), the safety search takes each state's successors from it instead of running
    // the steps: the same states in the same order, so the same verdicts and traces. Only where
    // nothing here would make the two differ: no symmetry, no partial-order reduction, no relies
    // to check, no step left out, and a graph not cut short by the time cap. A graph cut by the
    // memory budget holds the first state it left out, where this search stops too.
    let graph = graph.filter(|g| !g.timed_out && sym.is_trivial() && !pass.por && rely_true && !pass.excluded.iter().any(|x| *x));
    let mut own = States::new(start.len());
    if graph.is_none() {
        own.insert(&start);
    }
    macro_rules! rows {
        () => {
            match graph {
                Some(g) => &g.rows,
                None => &own,
            }
        };
    }
    let mut nodes = vec![Node { parent: 0, step: 0, choice: 0, depth: 0, counted: 0, run: 0, perm: start_perm, expanded: false }];
    // The state being expanded: its row, and its value where something must run.
    let mut row: Vec<u32> = Vec::with_capacity(start.len());
    let mut dec = crate::memo::Decoded::default();
    let mut popped: u32 = 0;
    let mut fs: Vec<(usize, Vec<Result<crate::memo::Post, u16>>)> = Vec::new();
    let mut frontier = Frontier::default();
    frontier.push(0, 0);
    let mut found = vec![false; m.claims.len()];
    let mut exer = vec![false; m.claims.len()];
    let responds: Vec<bool> = m.claims.iter().map(|c| c.text.contains("responds(") && c.text.contains("within(")).collect();
    // Done with a claim: violated and exercised, or proved and exercised.
    let done = |i: usize, found: &[bool], exer: &[bool]| exer[i] && (found[i] || pass.proved[i]);
    let mut hazard_seen = vec![(false, false, false); m.steps.len()];
    let run_limit = crate::por::RUN as u8;
    while let Some((label, id)) = frontier.pop() {
        popped = popped.wrapping_add(1);
        // A hunt for one breaking run (R1): every claim checked here has one.
        if scope.stop_when_found && claimed.iter().any(|c| *c) && claimed.iter().zip(&found).all(|(c, f)| !*c || *f) {
            count_states(cell, pass, nodes.len());
            return Ok(());
        }
        if popped.is_multiple_of(16) && Instant::now() > pass.deadline {
            let msg = format!("the time budget ({} s) stopped an exploration", scope.time_cap.as_secs());
            if !cell.capped.contains(&msg) {
                cell.capped.push(msg);
            }
            cut_at(cell, &nodes, nodes[id as usize].depth);
            count_states(cell, pass, nodes.len());
            return Ok(());
        }
        {
            let n = &nodes[id as usize];
            // A node reached again by a better path was queued again; this entry is stale.
            if n.expanded || n.label() != label {
                continue;
            }
        }
        nodes[id as usize].expanded = true;
        row.clear();
        row.extend_from_slice(rows!().row(id));
        dec.clear();
        let depth = nodes[id as usize].depth;
        let counted = nodes[id as usize].counted;
        let run = nodes[id as usize].run;
        // The guarantees, in this state.
        for (i, c) in m.claims.iter().enumerate() {
            // How far each bounded response's count got (Q8), in every state, whatever else is
            // known of the claim: the greatest over the search is the deepest run's.
            if claimed[i] && c.after.is_none() && responds[i] && cell.claims[i].reach.is_none_or(|(k, n)| k < n) {
                let sv = dec.get(codec, &row).0.clone();
                if let Ok(Some(r)) = reach(mach, &c.body, &[cfg.clone(), sv]) {
                    if cell.claims[i].reach.is_none_or(|(k, _)| r.0 > k) {
                        cell.claims[i].reach = Some(r);
                    }
                }
            }
            if !claimed[i] || done(i, &found, &exer) || c.after.is_some() {
                continue;
            }
            // Where the memo knows the claim holds and it is exercised already, or knows it is not
            // exercised here, there is nothing to do. Whether it is exercised reads the claim's
            // own terms, so it is remembered by the claim's footprint too (2026-12-15); a witness
            // field is read directly.
            if codec.memo.is_some() {
                let f = claims_cfg[i].clone();
                let holds = crate::memo::claim_holds(mach, codec, i, crate::memo::WHOLE, &row, &mut |mach, codec| {
                    let sv = dec.get(codec, &row).0.clone();
                    let p = mach.apply(f.clone(), sv);
                    mach.decide(&p)
                })?;
                // Where the machine cannot decide it, the claim's error is reported below.
                if holds == Ok(true) && exer[i] {
                    continue;
                }
                if holds == Ok(true) && c.witness.is_none() {
                    let ex = crate::memo::claim_holds(mach, codec, i, crate::memo::EXERCISED, &row, &mut |mach, codec| {
                        let sv = dec.get(codec, &row).0.clone();
                        exercised(mach, &c.body, &[cfg.clone(), sv])
                    })?;
                    // Exercised here, or an error: the machine below records it.
                    if ex == Ok(false) {
                        continue;
                    }
                }
            }
            let sv = dec.get(codec, &row).0.clone();
            let p = mach.apply(claims_cfg[i].clone(), sv.clone());
            match mach.decide(&p) {
                // A run longer than the bound (partial-order reduction's uncounted steps) is a real
                // violation, but not one within the scope: kept apart, and the search goes on.
                Ok(false) if !found[i] && depth > scope.steps => {
                    if better(&cell.claims[i].beyond, depth as usize, rank) {
                        let (mut t, pi) = trace_to(codec, sym, rows!(), &nodes, id, None);
                        t.note = witness_note(m, &witness(mach, p, &c.binders), pi.as_ref());
                        cell.claims[i].beyond = Some(t);
                    }
                }
                Ok(false) if !found[i] => {
                    found[i] = true;
                    if better(&cell.claims[i].violation, depth as usize, rank) {
                        let (mut t, pi) = trace_to(codec, sym, rows!(), &nodes, id, None);
                        let w = witness(mach, p, &c.binders);
                        t.note = witness_note(m, &w, pi.as_ref());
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
                                cell.claims[i].exercised = Some(trace_to(codec, sym, rows!(), &nodes, id, None).0);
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
        if counted >= scope.steps {
            cell.bounded = true;
            continue;
        }
        // Every choice of every step: the state after, or the guard that fails.
        // Kept from one state to the next, with their buffers.
        let mut spare = std::mem::take(&mut fs).into_iter().map(|(_, mut f)| {
            f.clear();
            f
        });
        let mut edges = graph.map(|g| g.succ(id as usize).iter().peekable());
        for (si, step) in m.steps.iter().enumerate() {
            if pass.excluded[si] {
                continue;
            }
            let cannot = |e: &String| format!("cannot run `{}`: {e}", step.signature);
            let step_choices = step_choices[si].as_ref().map_err(cannot)?;
            // A step the budget holds back here has no edge in the graph; it is run, so that what
            // it would do is known (a deadlock is only where no step of the design can happen,
            // a budgeted one included), and left out below.
            let held_back = budget.as_ref().is_some_and(|b| !b.allows(&row, width, si));
            match (graph, &mut edges) {
                // From the graph: the state after each choice that fires; a guard condition that
                // fails, where the graph kept why; otherwise a failure no search reads.
                (Some(g), Some(edges)) if !held_back => {
                    let mut f = spare.next().unwrap_or_default();
                    f.extend((0..step_choices.len()).map(|_| Err(u16::MAX)));
                    while let Some(e) = edges.next_if(|e| e.step as usize == si) {
                        f[e.choice as usize] = Ok(crate::memo::Post::Row(Rc::from(g.rows.row(e.to))));
                    }
                    for (_, fsi, ci, h) in g.fails_of(id) {
                        if *fsi as usize == si {
                            f[*ci as usize] = Err(*h);
                        }
                    }
                    if let Some((_, _, ci, r)) = g.first_drop.as_ref().filter(|(s, dsi, ..)| *s == id && *dsi as usize == si) {
                        f[*ci as usize] = Ok(crate::memo::Post::Row(Rc::from(&r[..])));
                    }
                    fs.push((si, f));
                }
                _ => {
                    let mut f = spare.next().unwrap_or_default();
                    crate::memo::fire(mach, codec, si, step_choices, step.n_hyps, &row, &mut dec, &mut f).map_err(|e| cannot(&e))?;
                    fs.push((si, f));
                }
            }
        }
        drop(spare);
        // A queue holding a value with a number beyond the scope's numbers (V1, 2026-12-21): the
        // step that takes it chooses its message among the scope's values, so it can never take
        // this one, and the queue is stuck there. The run is cut, silently until now: say so.
        if pass.stats {
            fn above(d: &Data, n: u64) -> bool {
                match d {
                    Data::Nat(k) => *k > n,
                    Data::Ctor(_, xs) => xs.iter().any(|x| above(x, n)),
                    Data::Fun(kv) => kv.iter().any(|(k, v)| above(k, n) || above(v, n)),
                    _ => false,
                }
            }
            for (fi, name) in m.fields.iter().enumerate() {
                let Some(q) = name.strip_suffix(".held") else { continue };
                if !above(&codec.field_data(&row, fi), scope.numbers) {
                    continue;
                }
                let msg = format!(
                    "`{q}` holds a message with a number beyond the scope's numbers (up to {}): the step that takes it chooses among the scope's values, so it can never take this one, and the run is cut there; the search is incomplete; a larger `--numbers` reaches further",
                    scope.numbers
                );
                if !cell.capped.iter().any(|c| c.starts_with(&msg)) {
                    let (t, _) = trace_to(codec, sym, rows!(), &nodes, id, None);
                    cell.capped.push(format!("{msg} (first after {} steps: {})", t.len, if t.summary.is_empty() { "at the start".to_string() } else { t.summary }));
                }
            }
        }
        // A deadlock (PRIN-12): some send waits for a take, and nothing of the design can happen.
        if pass.stats {
            let mut waiting: BTreeSet<String> = BTreeSet::new();
            let mut moves = false;
            for (si, f) in &fs {
                let step = &m.steps[*si];
                for r in f {
                    match (r, &step.trailing) {
                        (Ok(_), _) if !step.quiet => moves = true,
                        (Err(h), Some((from, ts))) if (*h as usize) >= *from => match ts.get(*h as usize - from) {
                            Some(Trailing::Wait(q)) => {
                                waiting.insert(format!("`{}` waits for a take on `{q}`", step.name.split(" / ").next().unwrap_or(&step.name)));
                            }
                            // A write beyond the scope's numbers: the run is cut here, and the
                            // search is no longer complete (reported, never dropped silently).
                            Some(Trailing::WithinNumbers(st)) => {
                                let msg = format!(
                                    "`{}` writes `{st}` at a key beyond the scope's numbers (up to {}), where the explorer keeps no slot: the run is cut there, so the search is incomplete; a larger `--numbers` reaches further",
                                    step.name.split(" / ").next().unwrap_or(&step.name),
                                    scope.numbers
                                );
                                if !cell.capped.iter().any(|c| c.starts_with(&msg)) {
                                    let (t, _) = trace_to(codec, sym, rows!(), &nodes, id, None);
                                    cell.capped.push(format!("{msg} (first after {} steps: {})", t.len, if t.summary.is_empty() { "at the start".to_string() } else { t.summary }));
                                }
                            }
                            None => {}
                        },
                        _ => {}
                    }
                }
            }
            if !moves && !waiting.is_empty() && better(&cell.deadlock, depth as usize, rank) {
                let (mut t, _) = trace_to(codec, sym, rows!(), &nodes, id, None);
                t.note = format!("deadlocked: {}; no step of the design can happen", waiting.into_iter().collect::<Vec<_>>().join("; "));
                cell.deadlock = Some(t);
            }
        }
        // Partial-order reduction: the enabled transitions of a stubborn set, where a smaller
        // one than all of them exists and the run of uncounted steps may grow.
        let reduced: Option<Vec<u32>> = match &mut por {
            Some(tr) if run < run_limit => {
                let mut failed = Vec::with_capacity(tr.len());
                for (_, f) in &fs {
                    failed.extend(f.iter().map(|r| r.as_ref().err().copied()));
                }
                tr.stubborn(&failed)
            }
            _ => None,
        };
        // The successors to fire: (step, choice, state after, its row, renaming).
        let in_set = |si: usize, ci: usize| -> bool {
            match (&reduced, &por) {
                (Some(set), Some(tr)) => tr.first[si].is_some_and(|f| set.contains(&(f + ci as u32))),
                _ => true,
            }
        };
        let mut succ: Vec<Successor> = Vec::new();
        let mut take = |pick: &dyn Fn(usize, usize) -> bool, succ: &mut Vec<Successor>, codec: &mut Codec, sym: &mut Symmetry| -> R<()> {
            for (si, f) in &fs {
                let step = &m.steps[*si];
                for (ci, post) in f.iter().enumerate() {
                    let Ok(post) = post else { continue };
                    if !pick(*si, ci) {
                        continue;
                    }
                    let cannot = |e: &String| format!("cannot run `{}`: {e}", step.signature);
                    let mut raw = post.row(mach, codec, &row, &mut dec).map_err(|e| cannot(&e))?;
                    if let Some(b) = &budget {
                        if !b.allows(&row, width, *si) {
                            continue;
                        }
                        let mut with_counts = raw.to_vec();
                        b.carry(&row, width, *si, &mut with_counts);
                        raw = with_counts.into();
                    }
                    let (pd, g) = sym.canon(codec, mach, raw.clone());
                    succ.push((*si, ci, post.clone(), raw, pd, g));
                }
            }
            Ok(())
        };
        take(&|si, ci| in_set(si, ci), &mut succ, codec, sym)?;
        // The cycle proviso: a reduced expansion that reaches a state already seen is redone in
        // full, so no transition is put off forever.
        let mut full = reduced.is_none();
        if !full && succ.iter().any(|(_, _, _, _, pd, _)| own.find(pd).is_some()) {
            full = true;
            take(&|si, ci| !in_set(si, ci), &mut succ, codec, sym)?;
            succ.sort_by_key(|(si, ci, ..)| (*si, *ci));
        }
        if por.is_some() {
            if full {
                cell.reductions.full += 1;
            } else {
                cell.reductions.reduced += 1;
            }
        }
        let (n_counted, n_run) = if full { (counted + 1, 0) } else { (counted, run + 1) };
        let mut kept_here: Option<(usize, Vec<Data>, Vec<Data>)> = None;
        let mut refused_here = false;
        let mut last_si = usize::MAX;
        for (si, ci, post, raw, pd, g) in succ {
            let step = &m.steps[si];
            if si != last_si {
                if let (true, true, Some((hs, args, after))) = (pass.stats, refused_here, kept_here.take()) {
                    let h = &mut cell.hazards[hs];
                    if better(&h.example_kept, depth as usize + 1, rank) {
                        h.example_kept = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((hs, args, after))).0);
                    }
                }
                refused_here = false;
                last_si = si;
            }
            let choice = &step_choices[si].as_ref().map_err(|e| e.clone())?[ci];
            let args_d: &Vec<Data> = choice.params_data.as_ref().map_err(Clone::clone)?;
            if g != 0 {
                cell.reductions.renamed += 1;
            }
            if !step.is_action && !rely_true {
                let changed = raw[..] != row[..];
                let r = {
                    let sv = dec.get(codec, &row).0.clone();
                    let f = mach.apply(relies_cfg.clone(), sv);
                    mach.apply(f, post.value(codec, &row))
                };
                let permitted = mach.decide(&r).map_err(|e| format!("cannot run the relies: {e}"))?;
                if step.hazard && pass.stats {
                    let h = &mut cell.hazards[si];
                    let seen = &mut hazard_seen[si];
                    let len = depth as usize + 1;
                    let after = codec.data(&raw);
                    if !permitted && changed {
                        refused_here = true;
                        h.refused += 1;
                        if !seen.2 && better(&h.example_refused, len, rank) {
                            seen.2 = true;
                            h.example_refused = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), after))).0);
                        }
                    } else if permitted && changed {
                        h.changing += 1;
                        if !seen.1 && better(&h.example_changing, len, rank) {
                            seen.1 = true;
                            h.example_changing = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), after))).0);
                        }
                    } else if permitted {
                        if kept_here.is_none() {
                            kept_here = Some((si, args_d.clone(), after.clone()));
                        }
                        h.unchanged += 1;
                        if !seen.0 && better(&h.example_unchanged, len, rank) {
                            seen.0 = true;
                            h.example_unchanged = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), after))).0);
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
            // Claims about the state just after this step (on the state as computed, before
            // any renaming).
            for (i, c) in m.claims.iter().enumerate() {
                if c.after != Some(si) || !claimed[i] || done(i, &found, &exer) {
                    continue;
                }
                let post = post.value(codec, &row);
                let p = mach.apply(claims_cfg[i].clone(), post.clone());
                let len = depth as usize + 1;
                match mach.decide(&p) {
                    Ok(false) if !found[i] && len > scope.steps as usize => {
                        if better(&cell.claims[i].beyond, len, rank) {
                            let (mut t, pi) = trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), codec.data(&raw))));
                            t.note = witness_note(m, &witness(mach, p, &c.binders), pi.as_ref());
                            cell.claims[i].beyond = Some(t);
                        }
                    }
                    Ok(false) if !found[i] => {
                        found[i] = true;
                        if better(&cell.claims[i].violation, len, rank) {
                            let (mut t, pi) = trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), codec.data(&raw))));
                            let w = witness(mach, p, &c.binders);
                            t.note = witness_note(m, &w, pi.as_ref());
                            cell.claims[i].violation = Some(t);
                        }
                    }
                    Ok(true) if !exer[i] => {
                        if let Ok(true) = exercised(mach, &c.body, &[cfg.clone(), post.clone()]) {
                            exer[i] = true;
                            if better(&cell.claims[i].exercised, len, rank) {
                                cell.claims[i].exercised = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((si, args_d.clone(), codec.data(&raw)))).0);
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
            let fresh = Node { parent: id, step: si as u16, choice: ci as u32, depth: depth + 1, counted: n_counted, run: n_run, perm: g, expanded: false };
            let seen = match graph {
                Some(g) => g.rows.find(&pd).filter(|t| (*t as usize) < nodes.len()),
                None => own.find(&pd),
            };
            if let Some(old) = seen {
                // Seen before: kept unless this path is better and the state is still waiting.
                let o = &mut nodes[old as usize];
                if !o.expanded && fresh.label() < o.label() {
                    let l = fresh.label();
                    *o = fresh;
                    frontier.push(l, old);
                }
                continue;
            }
            if nodes.len() >= scope.states_within(codec.width()) {
                let msg = format!("the memory budget ({} an exploration) stopped an exploration", scope.memory_text());
                if !cell.capped.contains(&msg) {
                    cell.capped.push(msg);
                }
                cut_at(cell, &nodes, depth + 1);
                count_states(cell, pass, nodes.len());
                return Ok(());
            }
            let nid = match graph {
                Some(g) => match g.rows.find(&pd) {
                    Some(t) if t as usize == nodes.len() => t,
                    _ => return Err("the safety search and the graph of reachable states disagree on the order of states (an explorer bug)".into()),
                },
                None => own.insert(&pd).0,
            };
            let l = fresh.label();
            nodes.push(fresh);
            frontier.push(l, nid);
        }
        if let (true, true, Some((hs, args, after))) = (pass.stats, refused_here, kept_here) {
            let h = &mut cell.hazards[hs];
            if better(&h.example_kept, depth as usize + 1, rank) {
                h.example_kept = Some(trace_to(codec, sym, rows!(), &nodes, id, Some((hs, args, after))).0);
            }
        }
    }
    count_states(cell, pass, nodes.len());
    Ok(())
}

/// How far an exploration got where a budget stopped it (O1, 2026-12-21): states expanded, states found but not
/// expanded, and the length of runs checked in full: every state up to that many steps was reached and its claims
/// checked, as every state before it was expanded. `at` is the depth of the state being expanded when it stopped.
fn cut_at(cell: &mut CellOutcome, nodes: &[Node], at: u32) {
    let expanded = nodes.iter().filter(|n| n.expanded).count() as u64;
    let waiting = nodes.len() as u64 - expanded;
    let first_waiting = nodes.iter().filter(|n| !n.expanded).map(|n| n.depth).min().unwrap_or(at).min(at);
    let c = cell.cut.get_or_insert(Cut { expanded: 0, waiting: 0, checked: u32::MAX });
    c.expanded += expanded;
    c.waiting += waiting;
    c.checked = c.checked.min(first_waiting);
}

fn count_states(cell: &mut CellOutcome, pass: &Pass, n: usize) {
    if pass.stats {
        cell.states += n as u64;
    } else {
        cell.restricted_states += n as u64;
    }
}

/// A small, fixed pseudo-random generator (xorshift64*, Vigna 2016): random runs are
/// reproducible from the scope alone.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed ^ 0x2545_F491_4F6C_DD1D | 1)
    }

    fn below(&mut self, n: usize) -> usize {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        (x.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) as usize % n.max(1)
    }
}

/// Random runs: `scope.random_runs` runs from the start of up to `scope.random_depth` steps,
/// each step chosen uniformly among the enabled transitions, every claim checked in every state.
/// A violation found is a real run, reported as found by a random run; finding none says
/// nothing about the runs not taken, so it never becomes a bounded verdict.
#[allow(clippy::too_many_arguments)]
fn random_runs(
    cx: &Ctx,
    mach: &mut Machine,
    codec: &mut Codec,
    inst: &Instance,
    cfg: &V,
    settings: &str,
    instance: &str,
    scope: &Scope,
    cell: &mut CellOutcome,
    proved: &[bool],
    seed: u64,
) -> R<()> {
    let m = cx.m;
    let rank = crate::instance::coincidences(inst);
    let rely_true = cx.por_unusable.is_none();
    let relies_cfg = {
        let r = mach.named(&format!("{}.relies", m.component));
        mach.apply(r, cfg.clone())
    };
    let mut claimed = vec![false; m.claims.len()];
    for (i, c) in m.claims.iter().enumerate() {
        claimed[i] = !proved[i]
            && !matches!(c.role, allium_elab::ClaimRole::Liveness | allium_elab::ClaimRole::TwoRun)
            && c.assuming.iter().all(|(_, a)| {
                let p = mach.eval_in(a, std::slice::from_ref(cfg));
                mach.decide(&p).unwrap_or(false)
            });
    }
    let claims_cfg: Vec<V> = m
        .claims
        .iter()
        .map(|c| {
            let f = mach.constant(c.cid);
            mach.apply(f, cfg.clone())
        })
        .collect();
    let step_choices: Vec<R<Vec<Choice>>> = m
        .steps
        .iter()
        .enumerate()
        .map(|(si, step)| choices(mach, &cx.step_codes[si], step.n_params + step.n_hidden, step.n_params, cfg))
        .collect();
    let start_v = mach.named(&format!("{}.start", m.component));
    let start = codec.encode(mach, &start_v, None)?;
    let none = Symmetry::none();
    let mut rng = Rng::new(seed);
    for _ in 0..scope.random_runs {
        let mut states = States::new(start.len());
        states.push(&start);
        let mut nodes = vec![Node { parent: 0, step: 0, choice: 0, depth: 0, counted: 0, run: 0, perm: 0, expanded: true }];
        let mut found = vec![false; m.claims.len()];
        loop {
            let id = (states.len() - 1) as u32;
            let row = states.row(id).to_vec();
            let (sv, fields) = codec.decode(&row);
            let depth = nodes[id as usize].depth;
            for (i, c) in m.claims.iter().enumerate() {
                if !claimed[i] || found[i] || c.after.is_some() {
                    continue;
                }
                let p = mach.apply(claims_cfg[i].clone(), sv.clone());
                if mach.decide(&p) == Ok(false) {
                    found[i] = true;
                    if better(&cell.claims[i].random, depth as usize, rank) {
                        let (mut t, _) = trace_to(m, codec, &none, &inst.sizes, &step_choices, &states, &nodes, id, None, settings, instance);
                        t.coincidences = rank;
                        t.note = witness_note(m, &witness(mach, p, &c.binders), None);
                        cell.claims[i].random = Some(t);
                    }
                }
            }
            if depth >= scope.random_depth {
                break;
            }
            let mut enabled: Vec<(usize, usize, V)> = Vec::new();
            for (si, step) in m.steps.iter().enumerate() {
                let Ok(cs) = &step_choices[si] else { continue };
                for (ci, post) in firings(mach, cs, step.n_hyps, &sv)?.into_iter().enumerate() {
                    let Ok(post) = post else { continue };
                    if !step.is_action && !rely_true {
                        let f = mach.apply(relies_cfg.clone(), sv.clone());
                        let r = mach.apply(f, post.clone());
                        if !mach.decide(&r).unwrap_or(false) {
                            continue;
                        }
                    }
                    enabled.push((si, ci, post));
                }
            }
            if enabled.is_empty() {
                break;
            }
            let (si, ci, post) = enabled.swap_remove(rng.below(enabled.len()));
            let next = codec.encode(mach, &post, Some((&row, &fields)))?;
            step_choices[si].as_ref().map_err(|e| e.clone())?[ci].params_data.as_ref().map_err(Clone::clone)?;
            states.push(&next);
            nodes.push(Node { parent: id, step: si as u16, choice: ci as u32, depth: depth + 1, counted: depth + 1, run: 0, perm: 0, expanded: true });
            cell.random_steps += 1;
        }
        cell.random_runs += 1;
    }
    Ok(())
}
