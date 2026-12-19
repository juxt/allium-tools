//! What the explorer reads from an elaborated spec: the kernel declarations themselves.
//!
//! * The world: every axiom the elaborator declared in the component, classified by its kernel
//!   type. An axiom whose type is a type universe is an open type (a finite carrier in an
//!   instance); `X.where` is a refinement an instance must satisfy; `T.decide` decides
//!   equality; every other axiom (a `given`, an opening value) is interpreted by the instance.
//! * The state: the fields of the generated record `State.mk`.
//! * The steps: the constructors of the generated transition relations `fires` and `happens`.
//!   Each constructor's type is the step: its parameters and hidden choices, the state before,
//!   the guard conditions as hypotheses, and the state after (`X.after ...`).
//! * The claims: the generated predicates (`lockstep cfg s`), the relies (`relies cfg s t`) and
//!   the start state (`start`).

use crate::exec::{Cid, Code, Entry, Program};
use allium_elab::{ClaimRole, Elaborated, NoteKind, Origin};
use allium_kernel::{Term, TermKind};
use std::collections::BTreeSet;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct Carrier {
    pub cid: Cid,
    /// The type as the spec names it: `Account`.
    pub name: String,
    /// The prefix of its elements' names in traces: `a` (a1, a2).
    pub prefix: String,
}

#[derive(Clone, Debug)]
pub struct Interpreted {
    pub cid: Cid,
    /// As the spec reads: `key`, `balance.opening`.
    pub name: String,
    /// As traces show it: `key`, `balance at start`.
    pub shown: String,
}

#[derive(Clone, Debug)]
pub struct Refinement {
    pub cid: Cid,
    pub name: String,
    pub deps: BTreeSet<Cid>,
}

#[derive(Clone, Debug)]
pub struct StepInfo {
    pub ctor: Cid,
    pub is_action: bool,
    pub name: String,
    pub signature: String,
    /// Always false since the claim semantics of 2026-12-08 (no hazards); kept for the search's
    /// counting of a step's effects.
    pub hazard: bool,
    /// Where the step comes from, in the spec's words.
    pub origin: String,
    /// A generated step that reads as another: `db.write-lands(balance(a1))`.
    pub label: Option<(String, String)>,
    pub n_params: usize,
    pub n_hidden: usize,
    pub n_hyps: usize,
    /// Assumptions the elaborator made where the spec is silent, about this step.
    pub assumed: Vec<String>,
    /// Where the step's trailing conditions begin among its guard conditions, and what each is:
    /// a send on a pull rendezvous waiting for the consumer's take (PRIN-12, 2026-12-13), or a
    /// write to state keyed by a number within the scope's numbers. A step whose first false
    /// condition is one of these is waiting, or cut by the bound, not disabled by its own guard.
    pub trailing: Option<(usize, Vec<allium_elab::compose::Trailing>)>,
    /// Only providers take part, on their own (a restart, a fault): not progress of the design.
    pub quiet: bool,
    /// A component's own `action`: the instance and the action (for fairness on its actions).
    pub owner: Option<(String, String)>,
    /// A provider's own `action`, by its qualified name (`requests.lose`): what a budget may
    /// bound ([`crate::budget`]). Never an input or an action of the spec's own components.
    pub provided: Option<String>,
    /// The guard conditions (by position) that weigh a drawn value, `Drawn w` (2026-12-13), and
    /// the positions of the drawn values among the step's parameters and hidden choices.
    pub draws: Vec<usize>,
    pub draw_params: Vec<usize>,
}

/// A claim about the probability of reaching an event within the scope (2026-12-13):
/// `probability(C) <= r`, and the claim holding `C`.
#[derive(Clone, Debug)]
pub struct ProbModel {
    pub name: String,
    pub text: String,
    pub owner: String,
    pub contract: Option<String>,
    /// Index into [`Model::claims`] of the event `C`.
    pub event: usize,
    /// `<=`, `<`, `>=`, `>`, `=`, and the bound as a fraction.
    pub op: String,
    pub bound: (u64, u64),
}

#[derive(Clone, Debug)]
pub struct ClaimModel {
    pub name: String,
    pub role: ClaimRole,
    pub text: String,
    pub cid: Cid,
    /// The body, under `[cfg, s]`.
    pub body: Rc<Code>,
    /// Leading `every` binders, by name.
    pub binders: Vec<String>,
    /// The type of each leading binder, as the spec names it (`Transfer`).
    pub binder_types: Vec<String>,
    pub by: Vec<String>,
    /// Conditions on settings stated in the body, each under `[cfg]`.
    pub assuming: Vec<(String, Rc<Code>)>,
    /// `(...) @ after X`: checked just after each occurrence of this step only.
    pub after: Option<usize>,
    /// A field that witnesses the claim is exercised (some value true), where it has one.
    pub witness: Option<usize>,
    /// Per step: left out of the runs the claim is made for (a hazard it does not tolerate).
    pub excluded: Vec<bool>,
    /// A claim across two runs (2026-12-14): each field it reads of the first run, with the field
    /// standing for the same in the second run, by position in the state.
    pub pairs: Vec<(usize, usize)>,
}

/// A liveness promise (2026-12-13): its premise and goal claims, and whose actions are fair and
/// whose promises it relies on while it is checked ([`crate::liveness`]).
#[derive(Clone, Debug)]
pub struct LiveModel {
    pub name: String,
    pub contract: Option<String>,
    pub text: String,
    pub owner: String,
    pub fair: Vec<String>,
    pub relies: Vec<String>,
    pub of_composition: bool,
    /// The bounded response whose frame this search checks advances (2026-12-13).
    pub response: Option<String>,
    /// `weak` or `strong` (2026-12-13), and what it rests on, in words.
    pub fairness: String,
    pub fairness_text: Vec<String>,
    /// Indices into [`Model::claims`].
    pub premise: usize,
    pub goal: usize,
}

pub struct Model {
    pub component: String,
    pub prog: Program,
    pub carriers: Vec<Carrier>,
    pub interpreted: Vec<Interpreted>,
    pub refinements: Vec<Refinement>,
    pub deciders: Vec<Cid>,
    /// `$numbers`, the scope's largest number, where a write to state keyed by a number needs it:
    /// read as the explorer's number bound in every instance (2026-12-13).
    pub numbers: Option<Cid>,
    /// Axioms the explorer cannot interpret, by name (reported).
    pub unread: Vec<String>,
    pub fields: Vec<String>,
    /// Per field: kept by a contract for its own behaviour; not shown in traces.
    pub hidden_fields: Vec<bool>,
    pub state_mk: Cid,
    pub settings_ty: Cid,
    pub settings: Vec<(String, Vec<(String, Cid)>)>,
    pub steps: Vec<StepInfo>,
    pub claims: Vec<ClaimModel>,
    /// The liveness promises, each after those it relies on.
    pub live: Vec<LiveModel>,
    /// Claims about the probability of reaching an event (2026-12-13).
    pub probs: Vec<ProbModel>,
    /// Settings the deployment fixes: (setting index, the alternative's constructor).
    pub pinned: Vec<(usize, Cid)>,
    /// Settings a run restricts to one alternative (`--cell`), without the deployment fixing them:
    /// explored at that value only, still shown as a dimension.
    pub restricted: Vec<(usize, Cid)>,
}

fn strip_lams(t: &Term, n: usize) -> Option<Term> {
    let mut t = t.clone();
    for _ in 0..n {
        let TermKind::Lam(_, _, b) = t.kind() else { return None };
        t = b.clone();
    }
    Some(t)
}

/// The leading `every` binders: each name, with the constant naming its type.
fn leading_binders(t: &Term) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut t = t.clone();
    while let TermKind::Pi(x, d, b) = t.kind() {
        if let TermKind::Const(ty, _) = d.kind() {
            out.push((x.as_str().to_string(), ty.as_str().to_string()));
            t = b.clone();
        } else {
            break;
        }
    }
    out
}

/// `IdempotencyKey` → `k`: the initial of the last word, lower case. `source.Record` → `r`.
fn prefix_of(name: &str) -> String {
    let last = name
        .char_indices()
        .filter(|(_, c)| c.is_uppercase())
        .map(|(i, _)| i)
        .next_back()
        .unwrap_or(0);
    name[last..].chars().next().unwrap_or('x').to_lowercase().collect()
}

impl Model {
    /// A hash of everything the explorer reads: every constant's name and kernel term, and the
    /// model's own lists. Two models built from one spec must agree on it before one stands in
    /// for the other (a helper thread's, [`crate::explore::Helpers`]).
    pub fn fingerprint(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::hash::DefaultHasher::new();
        self.prog.names.hash(&mut h);
        for e in &self.prog.entries {
            match e {
                Entry::Def { term, .. } => term.hash(&mut h),
                Entry::Ind { ty, ctors, .. } => (ty, ctors).hash(&mut h),
                Entry::Ctor { ind, ty, .. } => (ind, ty).hash(&mut h),
                Entry::Rec { ind, rules, .. } => (ind, rules).hash(&mut h),
                Entry::Axiom { ty } => ty.hash(&mut h),
            }
        }
        self.component.hash(&mut h);
        self.fields.hash(&mut h);
        for s in &self.steps {
            (s.ctor, &s.name, &s.signature, s.n_params, s.n_hidden, s.n_hyps).hash(&mut h);
        }
        for c in &self.claims {
            (c.cid, &c.name, &c.binders, c.after, c.witness, &c.excluded, &c.pairs).hash(&mut h);
        }
        for a in &self.interpreted {
            (a.cid, &a.name).hash(&mut h);
        }
        for c in &self.carriers {
            (c.cid, &c.name).hash(&mut h);
        }
        (&self.pinned, &self.restricted, &self.deciders, self.numbers, self.state_mk, self.settings_ty).hash(&mut h);
        h.finish()
    }

    pub fn new(e: &Elaborated) -> Result<Model, String> {
        let prog = Program::new(&e.core.env);
        let comp = e.component.clone();
        let pre = format!("{comp}.");
        let short = |n: &str| n.strip_prefix(&pre).unwrap_or(n).to_string();
        let mut carriers = Vec::new();
        let mut interpreted = Vec::new();
        let mut refinements = Vec::new();
        let mut deciders = Vec::new();
        let mut unread = Vec::new();
        let mut numbers = None;
        for (i, n) in prog.names.iter().enumerate() {
            let n = n.as_str();
            // Equality of numbers decided (a write to state keyed by a number, 2026-12-13).
            if !n.starts_with(&pre) && matches!(n, "Nat.decide" | "Int.decide") && matches!(prog.entries[i], Entry::Axiom { .. }) {
                deciders.push(i as Cid);
                continue;
            }
            if !n.starts_with(&pre) {
                continue;
            }
            // A decision of equality the elaborator defined by cases and the kernel checked
            // (2026-12-13): decided by equality, as its type guarantees.
            if n.ends_with(".decide-by-cases") && matches!(prog.entries[i], Entry::Def { .. }) {
                deciders.push(i as Cid);
                continue;
            }
            let Entry::Axiom { ty } = &prog.entries[i] else { continue };
            let cid = i as Cid;
            let s = short(n);
            if let TermKind::Sort(l) = ty.kind() {
                if !l.is_zero().unwrap_or(true) {
                    carriers.push(Carrier { cid, prefix: prefix_of(&s), name: s });
                    continue;
                }
            }
            if s.ends_with(".where") || s.ends_with(".filter") || s.ends_with(".identity") || s.ends_with(".assumption") {
                let mut cs = BTreeSet::new();
                ty.constants(&mut cs);
                let deps = cs.iter().filter_map(|c| prog.ids.get(c).copied()).collect();
                refinements.push(Refinement { cid, name: s, deps });
            } else if s == allium_elab::compose::system::NUMBERS {
                numbers = Some(cid);
            } else if s.ends_with(".decide") {
                deciders.push(cid);
            } else if s.starts_with('$') || s.contains("$") {
                unread.push(s);
            } else {
                // A generated name (`$start`, renamed away from one the elaborator uses) reads
                // as the spec's.
                let shown = match s.strip_suffix(".opening") {
                    Some(x) => format!("{x} at start"),
                    None => s.trim_start_matches('$').to_string(),
                };
                interpreted.push(Interpreted { cid, name: s, shown });
            }
        }
        // Element prefixes must differ: where two types share an initial, each takes as many
        // letters of its last word as it needs (`currency` and `consumer`: `cu`, `co`).
        let last_word = |n: &str| -> String {
            let n = n.rsplit('.').next().unwrap_or(n);
            let i = n.char_indices().filter(|(_, c)| c.is_uppercase()).map(|(i, _)| i).next_back().unwrap_or(0);
            n[i..].to_lowercase()
        };
        let words: Vec<String> = carriers.iter().map(|c| last_word(&c.name)).collect();
        for i in 0..carriers.len() {
            let mut len = 1;
            while (0..carriers.len()).any(|j| {
                j != i && words[j].chars().take(len).collect::<String>() == words[i].chars().take(len).collect::<String>()
            }) && len < words[i].chars().count()
            {
                len += 1;
            }
            if len > 1 {
                carriers[i].prefix = words[i].chars().take(len).collect();
            }
        }
        let id = |n: &str| prog.id(&format!("{comp}.{n}")).ok_or_else(|| format!("the elaboration has no `{n}`"));
        let state_mk = id("State.mk")?;
        let settings_ty = id(&e.settings_name)?;
        let mut steps = Vec::new();
        for (rel, list, is_action) in [("fires", &e.actions, true), ("happens", &e.environment, false)] {
            let rid = id(rel)?;
            let Entry::Ind { ctors, .. } = &prog.entries[rid as usize] else {
                return Err(format!("`{rel}` is not a relation"));
            };
            if ctors.len() != list.len() {
                return Err(format!("`{rel}` has {} cases for {} steps", ctors.len(), list.len()));
            }
            for (c, t) in ctors.iter().zip(list.iter()) {
                let origin = match &t.origin {
                    Origin::Action => "action".to_string(),
                    Origin::With(w) => format!("action, {w}"),
                    Origin::Environment(d) => d.clone(),
                };
                let what = if is_action { format!("action `{}`", t.name) } else { format!("`{}`", t.name) };
                let assumed = e
                    .notes
                    .iter()
                    .filter(|n| n.kind == NoteKind::Assumed && n.text.contains(&format!("in {what}")))
                    .map(|n| n.text.clone())
                    .collect();
                steps.push(StepInfo {
                    ctor: *c,
                    is_action,
                    name: t.name.clone(),
                    signature: t.signature.clone(),
                    hazard: false,
                    origin,
                    label: t.label.clone(),
                    n_params: t.params.len(),
                    n_hidden: t.hidden.len(),
                    n_hyps: t.hyps.len(),
                    assumed,
                    trailing: e.composition.as_ref().and_then(|c| c.basis.trailing.get(&t.name).cloned()),
                    quiet: e.composition.as_ref().is_some_and(|c| c.basis.quiet.contains(&t.name)),
                    owner: e.composition.as_ref().and_then(|c| c.basis.owned.get(&t.name).cloned()),
                    provided: e.composition.as_ref().and_then(|c| c.basis.provided.get(&t.name).cloned()),
                    draws: e.composition.as_ref().and_then(|c| c.basis.draws.get(&t.name)).map(|d| d.iter().map(|(h, _)| *h).collect()).unwrap_or_default(),
                    draw_params: e.composition.as_ref().and_then(|c| c.basis.draws.get(&t.name)).map(|d| {
                        let names: Vec<String> = t.params.iter().chain(&t.hidden).map(|x| e.core.local_info(*x).name.clone()).collect();
                        d.iter().filter_map(|(_, p)| names.iter().position(|n| n == p)).collect()
                    }).unwrap_or_default(),
                });
            }
        }
        let mut claims = Vec::new();
        for c in &e.claims {
            let cid = id(&c.name)?;
            let Entry::Def { term, .. } = &prog.entries[cid as usize] else {
                return Err(format!("`{}` is not a definition", c.name));
            };
            let body_t = strip_lams(term, 2).ok_or_else(|| format!("`{}` is not a predicate of a state", c.name))?;
            let assuming = c
                .assuming
                .iter()
                .zip(&c.assuming_text)
                .map(|(a, txt)| (txt.clone(), prog.compile_under(&e.core.to_kernel_under(a, &[c.cfg]), 1)))
                .collect();
            let excluded = steps.iter().map(|_| false).collect();
            let after = c.after.as_ref().and_then(|x| steps.iter().position(|s| &s.name == x));
            let (binders, binder_types): (Vec<String>, Vec<String>) = leading_binders(&body_t).into_iter().map(|(x, ty)| (x, short(&ty))).unzip();
            claims.push(ClaimModel {
                name: c.name.clone(),
                role: c.role,
                text: c.text.clone(),
                cid,
                body: prog.compile_under(&body_t, 2),
                binders,
                binder_types,
                by: c.by.clone(),
                assuming,
                after,
                witness: c.witness.as_ref().and_then(|w| e.state.iter().position(|x| x == w)),
                excluded,
                pairs: e
                    .composition
                    .as_ref()
                    .and_then(|k| k.basis.two_run.get(&c.name))
                    .map(|ps| ps.iter().filter_map(|(a, b)| Some((e.state.iter().position(|x| x == a)?, e.state.iter().position(|x| x == b)?))).collect())
                    .unwrap_or_default(),
            });
        }
        let settings = e
            .settings
            .iter()
            .map(|s| {
                let alts = s
                    .alternatives
                    .iter()
                    .map(|(a, k)| (a.clone(), prog.id(k).unwrap_or(0)))
                    .collect();
                (s.name.clone(), alts)
            })
            .collect();
        let mut pinned = Vec::new();
        for (setting, alt) in &e.pinned {
            let Some(i) = e.settings.iter().position(|s| &s.name == setting) else {
                return Err(format!("the deployment fixes `{setting}`, which is not a setting"));
            };
            let Some((_, k)) = e.settings[i].alternatives.iter().find(|(a, _)| a == alt) else {
                return Err(format!("`{alt}` is not an alternative of `{setting}`"));
            };
            pinned.push((i, prog.id(k).ok_or("an alternative was not declared")?));
        }
        let live = e
            .composition
            .iter()
            .flat_map(|c| c.basis.liveness.iter())
            .filter_map(|l| {
                let premise = claims.iter().position(|c| c.name == l.premise)?;
                let goal = claims.iter().position(|c| c.name == l.goal)?;
                Some(LiveModel {
                    name: l.name.clone(),
                    contract: l.contract.clone(),
                    text: l.text.clone(),
                    owner: l.owner.clone(),
                    fair: l.fair.clone(),
                    relies: l.relies.clone(),
                    of_composition: l.of_composition,
                    response: l.response.clone(),
                    fairness: l.fairness.clone(),
                    fairness_text: l.fairness_text.clone(),
                    premise,
                    goal,
                })
            })
            .collect();
        let probs = e
            .composition
            .iter()
            .flat_map(|c| c.basis.probabilities.iter())
            .filter_map(|p| {
                let event = claims.iter().position(|c| c.name == p.event)?;
                Some(ProbModel { name: p.name.clone(), text: p.text.clone(), owner: p.owner.clone(), contract: p.contract.clone(), event, op: p.op.clone(), bound: p.bound })
            })
            .collect();
        Ok(Model {
            component: comp,
            live,
            probs,
            carriers,
            interpreted,
            refinements,
            deciders,
            numbers,
            unread,
            fields: e.state.clone(),
            hidden_fields: e.internal_state.clone(),
            state_mk,
            settings_ty,
            settings,
            steps,
            claims,
            pinned,
            restricted: Vec::new(),
            prog,
        })
    }

    pub fn carrier_index(&self, cid: Cid) -> Option<usize> {
        self.carriers.iter().position(|c| c.cid == cid)
    }
}
