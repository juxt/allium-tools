//! Composition by flattening: a component, the providers its deployment binds, where its state
//! is placed and what restarts together become ONE flat component, which the elaborator and the
//! explorer then read exactly as they read any component (one term language for proof and
//! execution).
//!
//! The rules, each from the principle sweep of 2026-12-10 or the deployment shape of
//! 2026-12-10 (`frontier/increments/`):
//!
//! * **Providers.** A provider bound to a boundary (`source = Kafka-3-7-1(...)`) contributes its
//!   contract's declarations and its own, named `source.X`. Its actions are environment steps.
//!   Its settings are fixed by the binding's arguments where given, explored otherwise. Its
//!   guarantees become claims checked against the flat component (`source.kept`).
//! * **Shared actions** (I/O automata, Lynch and Tuttle). `action take(t) with
//!   source.hand(me, carried-by(t))` is one event: the component's guard and the provider's,
//!   the component's effects and the provider's. The provider then takes the shared action
//!   alone only where the component has no part in it.
//! * **A provider's state changes only through its own actions.** A component action that
//!   writes provider state is an error.
//! * **Placement.** `balance, seen = db` puts state in a store. What the store does to it comes
//!   from the store's own actions: a restart that empties every record empties every value
//!   placed there; a restart that drops queued writes keeps only what had landed, and the
//!   store's landing action becomes one generated action per placed state; a restart that
//!   changes nothing keeps everything. `memory` is process memory, which behaves as
//!   `VolatileStore`. Ghost (bookkeeping) state is never placed and survives every restart.
//!   Unplaced state is reported, and kept across restarts.
//! * **Processes.** `intake = process(waiting, db, source.consumer(me))` restarts everything
//!   in it in ONE action: each store's restart and the provider part's `consumer-restarts`.
//! * **Design space.** A binding with alternatives (`db = A | B | C`) gives one flat component
//!   per alternative.
//! * **Reopening** (provisional). A team's additions to a provider are carried as asserted
//!   claims, checked against the flat component where that provider holds the state they
//!   mention, and recorded with the provider's name and library version.

pub mod call;
mod contracts;
mod reading;
pub mod system;

use crate::elab::NoteKind;
use crate::error::ElabError;
use crate::subst::Substitution;
use allium_surface::ast::*;
use allium_surface::printer;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// A library file, read.
#[derive(Clone, Debug)]
pub struct LibraryFile {
    pub path: String,
    pub spec: Spec,
}

/// Where a step of the flat component comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepRole {
    /// The component's own action, perhaps together with a provider's action.
    Action { with: Option<ProviderAction> },
    /// A provider's action, taken by the environment.
    Provider(ProviderAction),
    /// A store lands one queued write of a placed state.
    Lands { action: ProviderAction, field: String },
    /// A process restarts, and with it everything placed in it.
    Restart { process: String, parts: Vec<String> },
}

impl StepRole {
    pub fn is_environment(&self) -> bool {
        !matches!(self, StepRole::Action { .. })
    }
}

/// A provider's action: the binding, the provider bound there, and the action's own name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderAction {
    pub binding: String,
    pub provider: String,
    pub action: String,
}

impl ProviderAction {
    pub fn describe(&self) -> String {
        format!("{} `{}` (bound to `{}`)", self.provider, self.action, self.binding)
    }
}

/// What a state component of the flat component is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StateRole {
    /// The binding that owns it (a provider's state), or none for the component's own.
    pub owner: Option<String>,
    pub ghost: bool,
    /// Kept for the composition's own working (what a store has landed); the spec cannot name it
    /// and traces do not show it.
    pub internal: bool,
    /// Starts as the named state starts (a store's landed copy starts as the value itself).
    pub start_from: Option<String>,
    /// The store binding it is placed in.
    pub placed: Option<String>,
}

/// Who makes a claim of the flat component.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClaimOwner {
    Component,
    /// A guarantee of the provider bound to `binding`.
    Provider { binding: String, provider: String },
    /// Asserted by this team about `provider` (a reopening), made against library `version`.
    Asserted { provider: String, version: u32, binding: String, loaded: Option<u32> },
    /// A guarantee of a contract the component satisfies: part of its public API (2026-12-11).
    Contract { contract: String },
    /// The `holds` a proof supplies (2026-12-12): checked as a private claim, so the search can
    /// look for a counterexample to induction.
    Proof { proof: String },
    /// One half of a liveness promise `every x. P implies eventually(Q)` (2026-12-13): its premise
    /// `P` or its goal `Q`, each a state predicate under the same binders. Never checked on its
    /// own; the search for a run ending in a loop reads both ([`LivenessClaim`]).
    Liveness { claim: String },
}

/// A liveness promise, `every x. P implies eventually(Q)`, checked as a search for a run ending in
/// a loop (SCOPE-2 as amended; decided 2026-12-13): a run that reaches a state where `P(x)` holds
/// and `Q(x)` does not, and from there never reaches `Q(x)`, its infinite part a loop that is fair
/// to the promising component's own actions and keeps every promise relied on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivenessClaim {
    pub name: String,
    /// The contract that publishes it, where one does.
    pub contract: Option<String>,
    /// As the spec writes it.
    pub text: String,
    /// The instance that promises it (a component, or the composition itself).
    pub owner: String,
    /// The instances whose own actions are taken to be weakly fair while it is checked: the
    /// promising component, or the components a composition holds (decided 2026-12-13: fairness
    /// on the promising component's own actions only).
    pub fair: Vec<String>,
    /// The instances whose liveness promises it may rely on (each checked before it, in an order
    /// with no cycles): the components bound to its parameters.
    pub relies: Vec<String>,
    /// The flat claims holding its premise and its goal.
    pub premise: String,
    pub goal: String,
    /// Promised by the composition itself (its contract), not by a component it holds.
    pub of_composition: bool,
    /// The bounded response whose frame it checks advances (2026-12-13: every such search is one).
    pub response: Option<String>,
    /// The kind of fairness the search assumes of the fair instances' own actions (2026-12-13):
    /// `weak` or `strong`, from their fairness promises, or `weak` where none is written (said so).
    pub fairness: String,
    /// What the fairness rests on, in words: each fair instance's fairness promise, or that it
    /// wrote none.
    pub fairness_text: Vec<String>,
}

/// `probability(C) <= r` (one argument; provisional, 2026-12-13): the probability that a run
/// within the scope reaches a state where `C` holds, computed exactly by the explorer as the least
/// and the greatest over schedulers, against the bound `r`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProbabilityClaim {
    pub name: String,
    pub text: String,
    pub owner: String,
    pub contract: Option<String>,
    /// The flat claim holding `C`.
    pub event: String,
    pub op: String,
    pub bound: (u64, u64),
}

/// A provider bound in this design.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderUse {
    pub binding: String,
    pub provider: String,
    /// The library it comes from: name and integer version.
    pub library: Option<(String, u32)>,
    pub contract: Option<String>,
    /// What the binding is: a requirement, a store, process memory.
    pub role: String,
    /// Written in the spec itself, not taken from a library.
    pub local: bool,
    /// It holds state a component placed in it (a store, process memory): passed as a kind so the
    /// explorer never reads it from the role's words (layering audit B17).
    pub holds_state: bool,
}

impl ProviderUse {
    pub fn describe(&self) -> String {
        if self.local {
            return format!("{} (written in this spec)", self.provider);
        }
        match &self.library {
            None if self.provider == CORE_QUEUE => "queue (the core queue: perfect, first in first out)".to_string(),
            Some((l, v)) => format!("{} (library {l}, version {v})", self.provider),
            None => format!("{} (no library version declared)", self.provider),
        }
    }
}

/// The result type of the given a named assumption of the world is read into (`asserts
/// partners-are-mutual : ...` at the top level, decided 2026-12-16, core forms Q10): a fact
/// taken as given that the proofs may use and the explorer checks on every instance, as a
/// `where` was, and that every verdict resting on it names (PRIN-11).
pub const ASSUMPTION: &str = "$assumption";

/// A top-level `asserts name : body` as the given that carries it.
pub(crate) fn assumption_given(k: &Claim) -> Option<Member> {
    let body = k.body.clone()?;
    Some(Member::Given(Given {
        name: k.name.clone(),
        params: None,
        result: TypeExpr::named(nm(ASSUMPTION, k.name.span)),
        narrowed: Vec::new(),
        where_clause: None,
        fact: Some(body),
        span: k.span,
    }))
}

/// One point of the design space, flattened.
#[derive(Clone, Debug)]
pub struct Composition {
    pub component: String,
    pub flat: Spec,
    /// The alternative chosen at each binding that has several: `db = DurableStore`.
    pub choice: Vec<(String, String)>,
    pub steps: HashMap<String, StepRole>,
    pub states: HashMap<String, StateRole>,
    pub claims: HashMap<String, ClaimOwner>,
    /// Settings fixed by the deployment: `source.acks = all`.
    pub pinned: Vec<(String, String)>,
    pub notes: Vec<(NoteKind, Span, String)>,
    pub providers: Vec<ProviderUse>,
    /// How a generated step reads: `db.write-lands-balance` reads `db.write-lands(balance(a1))`.
    pub labels: HashMap<String, (String, String)>,
    /// An undeclared type is an error (the form of 2026-12-11; PRIN-1), not assumed open.
    pub strict_types: bool,
    /// The logs of this design, with what the elaborator needs to keep their contents.
    pub logs: Vec<call::LogInstance>,
    /// Claims as the spec writes them, where the flattening rewrote them (a log's contents in
    /// place of the view the spec names).
    pub claim_texts: HashMap<String, String>,
    /// The contracts the component satisfies (its public API, 2026-12-11); every claim of its own
    /// not in one of them is private.
    pub contracts: Vec<String>,
    /// The proofs that satisfy `Invariant` for this component (2026-12-12), and the promises
    /// linked to them (`promise by proof`).
    pub proofs: Vec<crate::invariant::ProofSpec>,
    pub links: Vec<crate::invariant::LinkSpec>,
    /// What every verdict rests on besides its run (PRIN-11), kept per step and per claim.
    pub basis: Basis,
}

/// A condition the composition puts last in a step's guard, so the explorer can tell why the
/// step cannot happen where it is the first that fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trailing {
    /// A send on this pull rendezvous waits for the consumer's take.
    Wait(String),
    /// A write to this state, keyed by a number, at a key within the scope's numbers (`$numbers`,
    /// which the explorer reads as its number bound): beyond it the state has no slot, and the run
    /// is cut there and reported, never silently dropped.
    WithinNumbers(String),
}

/// A guarantee of a contract that a library's own component satisfies, held in a spec (E1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryClaim {
    pub claim: String,
    pub instance: String,
    pub component: String,
    pub contract: String,
    pub library: String,
}

/// What the verdicts on one design rest on (PRIN-11): placeholders read as no effect (never as
/// code), the providers' models, declared simplifications, and what the tool left out.
#[derive(Clone, Debug, Default)]
pub struct Basis {
    /// Per step: the placeholders read as no effect in it. A verdict whose run takes the step,
    /// or whose search or proof covers it, rests on them.
    pub step_placeholders: HashMap<String, Vec<String>>,
    /// Placeholders every verdict on the design rests on (read as no effect where no step is
    /// left to carry them).
    pub design_placeholders: Vec<String>,
    /// Per claim: placeholders its own statement involves (a contract parameter bound to one).
    pub claim_placeholders: HashMap<String, Vec<String>>,
    /// Declared simplifications bound in the deployment (`extends ... asserts`), in words.
    pub simplifications: Vec<String>,
    /// Models the design binds but does not run, and why (in words).
    pub not_run: Vec<String>,
    /// Steps where an input the receiver's guard turns away is ignored (PRIN-10): the step and
    /// the receiver, in words.
    pub ignored: HashMap<String, String>,
    /// Per step: the instances taking part in it (its owner, receivers, and providers its
    /// outputs reach). Empty where the composition does not record it.
    pub participants: HashMap<String, Vec<String>>,
    /// Per provider binding: the simplifications declared about it (METHOD-6), in words: its own
    /// `asserts` items, those of an extension bound in its place (`extends ... asserts`), and an
    /// unbounded queue. Every verdict whose run or search depends on the provider lists them.
    pub provider_asserts: HashMap<String, Vec<String>>,
    /// Per provider binding: the written `asserts` that narrow its model (`never(a)`: runs that
    /// take `a` are not explored), in words (decided 2026-12-13). Every verdict whose run or
    /// search depends on the provider lists them as assumptions.
    pub narrowings: HashMap<String, Vec<String>>,
    /// Assumptions the ledger re-checks each claim without (decided 2026-12-18, R1): each as
    /// what a verdict rests on words it, and how the composition drops it.
    pub droppable: Vec<(String, system::Dropped)>,
    /// Opt-in restart bounds (2026-12-18), per member, in words: what every verdict of a search,
    /// and every proof, rests on.
    pub restart_bounds: Vec<(String, String)>,
    /// Per step: where its trailing conditions begin among its guard conditions, and what each
    /// is: a send on a pull rendezvous waiting for the consumer's take (PRIN-12, decided
    /// 2026-12-13), or a write to state keyed by a number staying within the scope's numbers.
    pub trailing: HashMap<String, (usize, Vec<Trailing>)>,
    /// Steps only providers take part in, on their own (a store's restart, a fault): not progress
    /// of the design, for the deadlock check (quiescence, as in I/O automata).
    pub quiet: std::collections::BTreeSet<String>,
    /// Combinations of arms never built because their conditions contradict each other on their
    /// face (one value equal to two different constructors).
    pub impossible: usize,
    /// The liveness promises of this design, in the order they are checked: every promise a
    /// promise relies on comes before it.
    pub liveness: Vec<LivenessClaim>,
    /// Per bounded response (2026-12-13): its frame, bound and how an obligation starts, in words
    /// (every verdict on it states the frame).
    pub responses: HashMap<String, String>,
    /// Per bounded response whose frame is the promiser's own events (decided 2026-12-18, cold
    /// review Q3): that the frame advances, in words, as a named assumption of the claim ("these
    /// events keep coming"), not a line of its own.
    pub own_frames: HashMap<String, String>,
    /// Per contract a component satisfies: each parameter mapped to a published view, and whose
    /// events the view holds, in words (cold review H6), shown beside the contract's claims.
    pub view_owners: Vec<(String, String)>,
    /// Per guarantee of a contract that a library's own component satisfies, where a spec holds
    /// an instance of that component (decided 2026-12-20, E1): the claim's name, the instance,
    /// the component, the contract and the library (`ledger 3`, or the file it came from). A
    /// failure of one is a failure of the library's own check, which the run leads with.
    pub library_claims: Vec<LibraryClaim>,
    /// Per guarantee of a contract a held component satisfies: the claim's name, the instance and
    /// the component (2026-12-22: the report names the component that satisfies the contract, not
    /// the composition holding it).
    pub contract_claims: Vec<(String, String, String)>,
    /// Per step that draws (2026-12-13): the guard conditions (by position) that weigh a drawn
    /// value, `Drawn (probability d x)`, and the drawn parameter. The explorer reads the step's
    /// choices of those parameters as a probabilistic choice.
    pub draws: HashMap<String, Vec<(usize, String)>>,
    /// Claims about the probability of reaching an event within the scope (2026-12-13).
    pub probabilities: Vec<ProbabilityClaim>,
    /// Per instance: its fairness promise (2026-12-13: a fairness promise names its kind), the
    /// kind and the promise's name.
    pub fairness: HashMap<String, (String, String)>,
    /// Per step that is a component's own `action`: the instance and the action's name (for
    /// fairness on that component's actions, in the liveness check).
    pub owned: HashMap<String, (String, String)>,
    /// Per step that is a provider's own action (taken by the environment, not by one of the
    /// spec's components): the action, qualified (`requests.lose`). What a budget may bound
    /// (2026-12-15); inputs and the spec's components' actions are never among them.
    pub provided: HashMap<String, String>,
    /// Arguments the language declares inferred, supplied where a call leaves them out (S-12:
    /// today only an `Order`, the order of the logs it is given), in words. The ledger reports
    /// each, so no argument is silent.
    pub inferred: Vec<String>,
    /// Durability promises a verdict's claim was carried over by (a claim over what readers get
    /// computed from what was emitted), per claim, in words.
    pub durability: HashMap<String, Vec<String>>,
    /// The failure domains (hosts and what fails with each) and what fails alone, in words
    /// (2026-12-14): every verdict rests on them.
    pub failure_domains: Vec<String>,
    /// Per host things are placed on, the default's simplification in words (decided 2026-12-17,
    /// question 2): every verdict whose run takes the host's model lists it.
    pub fail_stop: BTreeMap<String, (Vec<String>, String)>,
    /// Two-run claims (PRIN-13, 2026-12-14): per claim, each state the second run's copy stands
    /// for (`requests.delivered` and `$r2.requests.delivered`). Checked on pairs of runs only.
    pub two_run: HashMap<String, Vec<(String, String)>>,
}

impl Composition {
    pub fn choice_text(&self) -> String {
        self.choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ")
    }
}

type Errs = Vec<ElabError>;

fn err(span: Span, decl: &str, msg: impl Into<String>) -> ElabError {
    ElabError::at(span, Some(decl), msg)
}

fn nm(text: &str, span: Span) -> Name {
    Name { text: text.to_string(), span }
}

fn ex(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn name_e(text: &str, span: Span) -> Expr {
    ex(ExprKind::Name(text.to_string()), span)
}

fn apply_e(f: &str, args: Vec<Expr>, span: Span) -> Expr {
    if args.is_empty() {
        return name_e(f, span);
    }
    ex(
        ExprKind::Apply {
            function: Box::new(name_e(f, span)),
            args: args.into_iter().map(|value| Arg { label: None, value }).collect(),
        },
        span,
    )
}

fn bin(op: BinaryOp, l: Expr, r: Expr) -> Expr {
    let span = l.span;
    ex(ExprKind::Binary { op, left: Box::new(l), right: Box::new(r) }, span)
}

/// The provider a binding's right-hand side names: `Kafka-3-7-1(acks: all)` → `Kafka-3-7-1`.
fn head_name(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Name(n) => Some(n),
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Name(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

fn call_args(e: &Expr) -> Vec<&Arg> {
    match &e.kind {
        ExprKind::Apply { args, .. } => args.iter().collect(),
        _ => Vec::new(),
    }
}

// ---- Renaming and substitution ----------------------------------------------------------------

/// A message type as the composition keeps it (`Custody`, or applied, `Answer(Custody)`), as an
/// expression a type's argument can hold (2026-12-19: a queue may carry a generic sum).
pub(crate) fn msg_e(t: &str, span: Span) -> Expr {
    fn parse(cs: &[char], at: &mut usize, span: Span) -> Expr {
        while *at < cs.len() && cs[*at].is_whitespace() {
            *at += 1;
        }
        let start = *at;
        while *at < cs.len() && !matches!(cs[*at], '(' | ')' | ',') && !cs[*at].is_whitespace() {
            *at += 1;
        }
        let head: String = cs[start..*at].iter().collect();
        while *at < cs.len() && cs[*at].is_whitespace() {
            *at += 1;
        }
        if *at < cs.len() && cs[*at] == '(' {
            *at += 1;
            let mut args = Vec::new();
            loop {
                args.push(Arg { label: None, value: parse(cs, at, span) });
                while *at < cs.len() && cs[*at].is_whitespace() {
                    *at += 1;
                }
                match cs.get(*at) {
                    Some(',') => *at += 1,
                    Some(')') => {
                        *at += 1;
                        break;
                    }
                    _ => break,
                }
            }
            return Expr { kind: ExprKind::Apply { function: Box::new(name_e(&head, span)), args }, span };
        }
        name_e(&head, span)
    }
    let cs: Vec<char> = t.chars().collect();
    parse(&cs, &mut 0, span)
}

/// A message type as a type: `Answer(Custody)` is `Answer` applied to `Custody`.
pub(crate) fn msg_ty(t: &str, span: Span) -> TypeExpr {
    match msg_e(t, span).kind {
        ExprKind::Apply { function, args } => match function.kind {
            ExprKind::Name(n) => TypeExpr { name: Name { text: n, span }, args: args.into_iter().map(|a| a.value).collect(), labelled: Vec::new(), maybe: false, to: None, span },
            _ => TypeExpr::named(Name { text: t.to_string(), span }),
        },
        _ => TypeExpr::named(Name { text: t.to_string(), span }),
    }
}

/// Rewrite every free occurrence of a name by `f`, without capture (`crate::subst`); the
/// patterns' constants are only the built-in ones.
fn map_names(e: &Expr, bound: &mut Vec<String>, f: &dyn Fn(&str) -> Option<Expr>) -> Expr {
    Substitution::new(f).expr(e, bound)
}

/// Rewrite the names inside a type's arguments.
fn map_type(t: &TypeExpr, bound: &mut Vec<String>, f: &dyn Fn(&str) -> Option<Expr>) -> TypeExpr {
    Substitution::new(f).type_expr(t, bound)
}

fn map_effect(e: &Effect, bound: &mut Vec<String>, f: &dyn Fn(&str) -> Option<Expr>) -> Effect {
    Substitution::new(f).effect(e, bound)
}

/// `source.hand` (a field of a boundary) → the flat name `source.hand`.
fn qualify_fields(e: &Expr, boundaries: &HashSet<String>) -> Expr {
    let span = e.span;
    let kind = match &e.kind {
        ExprKind::Field { target, field } => {
            if let ExprKind::Name(b) = &target.kind {
                if boundaries.contains(b) {
                    return name_e(&format!("{b}.{field}"), span);
                }
            }
            ExprKind::Field { target: Box::new(qualify_fields(target, boundaries)), field: field.clone() }
        }
        ExprKind::Apply { function, args } => ExprKind::Apply {
            function: Box::new(qualify_fields(function, boundaries)),
            args: args.iter().map(|a| Arg { label: a.label.clone(), value: qualify_fields(&a.value, boundaries) }).collect(),
        },
        ExprKind::At { expr, context } => ExprKind::At { expr: Box::new(qualify_fields(expr, boundaries)), context: context.clone() },
        ExprKind::Not(x) => ExprKind::Not(Box::new(qualify_fields(x, boundaries))),
        ExprKind::Binary { op, left, right } => ExprKind::Binary {
            op: *op,
            left: Box::new(qualify_fields(left, boundaries)),
            right: Box::new(qualify_fields(right, boundaries)),
        },
        ExprKind::Quantified { quantifier, binders, body } => ExprKind::Quantified {
            quantifier: *quantifier,
            binders: binders.clone(),
            body: Box::new(qualify_fields(body, boundaries)),
        },
        ExprKind::Before { answer, frame, bound } => ExprKind::Before {
            answer: Box::new(qualify_fields(answer, boundaries)),
            frame: Box::new(qualify_fields(frame, boundaries)),
            bound: Box::new(qualify_fields(bound, boundaries)),
        },
        _ => return e.map_children(&mut |c| qualify_fields(c, boundaries)),
    };
    ex(kind, span)
}

fn qualify_effect(e: &Effect, boundaries: &HashSet<String>) -> Effect {
    match e {
        Effect::Becomes { target, value } => Effect::Becomes { target: qualify_fields(target, boundaries), value: qualify_fields(value, boundaries) },
        Effect::Assign { target, value } => Effect::Assign { target: qualify_fields(target, boundaries), value: qualify_fields(value, boundaries) },
        Effect::Match(m) => Effect::Match(Match {
            scrutinee: qualify_fields(&m.scrutinee, boundaries),
            arms: m.arms.iter().map(|a| Arm { pattern: a.pattern.clone(), effects: a.effects.iter().map(|e| qualify_effect(e, boundaries)).collect() }).collect(),
            span: m.span,
        }),
        Effect::Bare(x) => Effect::Bare(qualify_fields(x, boundaries)),
        Effect::Nothing(s) => Effect::Nothing(*s),
        Effect::Every { binders, effect } => Effect::Every { binders: binders.clone(), effect: Box::new(qualify_effect(effect, boundaries)) },
    }
}

/// The state an effect writes: `balance(from(t)) becomes ...` → `balance`.
fn effect_target(e: &Effect) -> Option<String> {
    match e {
        Effect::Becomes { target, .. } | Effect::Assign { target, .. } => head_name(target).map(str::to_string),
        Effect::Match(_) | Effect::Nothing(_) => None,
        Effect::Bare(x) => match &x.kind {
            ExprKind::Not(inner) => head_name(inner).map(str::to_string),
            _ => head_name(x).map(str::to_string),
        },
        Effect::Every { effect, .. } => effect_target(effect),
    }
}

/// The names an expression mentions (for the elaborator's checks on what a claim reads).
pub fn names_of(e: &Expr) -> HashSet<String> {
    names_in(e)
}

fn names_in(e: &Expr) -> HashSet<String> {
    let mut s = HashSet::new();
    crate::elab::expr_mentions(e, &mut s);
    s
}

// ---- The library ------------------------------------------------------------------------------

struct Lib<'a> {
    specs: Vec<&'a Spec>,
    contracts: HashMap<String, (&'a Component, usize)>,
    providers: HashMap<String, (&'a Component, usize)>,
    /// A library's top-level definitions (`def fails-with(host : Host, member : Crashable) = ...`),
    /// read where a deployment applies one (2026-12-17).
    defs: HashMap<String, &'a Definition>,
    versions: Vec<Option<(String, u32)>>,
    paths: Vec<String>,
    /// The core queue (2026-12-17), as a header the tool reads arguments by: `queue(T,
    /// capacity := ...)` (`delivery` withdrawn 2026-12-18). It has no body: the tool runs it.
    core_queue: Component,
}

/// The core queue's name (decided 2026-12-17, evening: the core construct `queue`).
pub const CORE_QUEUE: &str = "queue";
/// The types of a component's slots on a queue, and of a whole queue (decided 2026-12-18: a
/// slot's direction is its type, the queue seen through one of two contracts; `Outgoing(T)` and
/// `Incoming(T)` provisional; `SendingEnd`/`ReceivingEnd` gone).
pub const SENDING_END: &str = "Outgoing";
pub const RECEIVING_END: &str = "Incoming";
/// The look (decided 2026-12-18: one step returning a maybe, `some(item)`, which takes it, or
/// `none`). `try-receive` is the working name, not chosen (`LEXICON.md`, take and look).
pub const LOOK: &str = "try-receive";
/// The withdrawn slot types (2026-12-18), reported with their replacements.
pub const WITHDRAWN_ENDS: &[(&str, &str)] = &[("SendingEnd", "Outgoing"), ("ReceivingEnd", "Incoming")];
pub const WHOLE_QUEUE: &str = "Queue";

fn core_queue() -> Component {
    let span = Span::default();
    let name = |t: &str| Name { text: t.to_string(), span };
    let param = |n: &str, t: &str| Param { name: name(n), ty: Some(TypeExpr::named(name(t))) };
    Component {
        kind: ComponentKind::Component,
        name: name(CORE_QUEUE),
        params: Some(vec![param("T", "Type"), param("capacity", "Capacity")]),
        satisfies: Vec::new(),
        extends: Vec::new(),
        extends_args: Vec::new(),
        extends_as: Vec::new(),
        members: Vec::new(),
        span,
    }
}

impl<'a> Lib<'a> {
    fn new(spec: &'a Spec, libs: &'a [LibraryFile], errors: &mut Errs) -> Lib<'a> {
        let mut lib = Lib { specs: Vec::new(), contracts: HashMap::new(), providers: HashMap::new(), defs: HashMap::new(), versions: Vec::new(), paths: Vec::new(), core_queue: core_queue() };
        let files: Vec<(&str, &Spec)> = std::iter::once(("the spec", spec)).chain(libs.iter().map(|l| (l.path.as_str(), &l.spec))).collect();
        for (i, (path, s)) in files.iter().enumerate() {
            let mut version = None;
            for item in &s.items {
                match item {
                    Item::Library(l) => version = l.version.map(|v| (l.name.text.clone(), v)),
                    Item::Component(c) if i > 0 || c.kind == ComponentKind::Contract => {
                        let table = if c.kind == ComponentKind::Contract { &mut lib.contracts } else { &mut lib.providers };
                        if let Some((_, j)) = table.get(&c.name.text) {
                            errors.push(err(
                                c.name.span,
                                &format!("{} `{}`", c.kind.keyword(), c.name.text),
                                format!("`{}` is declared in both {} and {path}", c.name.text, files[*j].0),
                            ));
                        } else {
                            table.insert(c.name.text.clone(), (c, i));
                        }
                    }
                    Item::Member(Member::Definition(d)) if i > 0 => {
                        lib.defs.entry(d.name.text.clone()).or_insert(d);
                    }
                    _ => {}
                }
            }
            lib.versions.push(version);
            lib.specs.push(s);
            lib.paths.push(path.to_string());
        }
        lib.wire_described_contracts();
        lib
    }

    /// A library contract that describes its runs (state below its guarantees) can be wired in by
    /// name: `kafka = Kafka-3-7-1(...)` runs the contract's description, never the author's model
    /// (decided 2026-12-18, Kafka sketch question 2; the description is how the contract's runs are
    /// produced, not part of the promise, 2026-12-17). The instance takes on the contract itself, so
    /// its guarantees are checked in the user's runs like any provider's, each over the histories the
    /// wiring gives it. Only where no provider has the name; a contract with no state has nothing to
    /// run and stays a contract only, and so does one with no queue slots (the older `DurableLog`
    /// and `RecordStore` drafts, read as types a component requires).
    fn wire_described_contracts(&mut self) {
        let described: Vec<(&'a Component, usize)> = self
            .contracts
            .values()
            .filter(|(c, i)| {
                *i > 0
                    && c.members.iter().any(|m| matches!(m, Member::State(_)))
                    && c.header().iter().any(|p| p.ty.as_ref().is_some_and(|t| matches!(t.name.text.as_str(), "Incoming" | "Outgoing")))
                    && !self.providers.contains_key(&c.name.text)
            })
            .copied()
            .collect();
        for (c, i) in described {
            let mut run = c.clone();
            let span = c.name.span;
            let args = c.header().iter().map(|p| Expr { kind: ExprKind::Name(p.name.text.clone()), span }).collect();
            run.satisfies = vec![TypeExpr { name: c.name.clone(), args, labelled: Vec::new(), maybe: false, to: None, span }];
            // Its guarantees are checked through that `satisfies`, over the histories the wiring gives it.
            run.members.retain(|m| !matches!(m, Member::Claim(_)));
            // One small copy per elaboration, for the whole run: the tables hold references.
            let run: &'a Component = Box::leak(Box::new(run));
            self.providers.insert(c.name.text.clone(), (run, i));
        }
    }

    fn version_of(&self, provider: &str) -> Option<(String, u32)> {
        self.providers.get(provider).and_then(|(_, i)| self.versions[*i].clone())
    }

    fn known(&self) -> String {
        let mut v: Vec<&String> = self.providers.keys().collect();
        v.sort();
        v.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
    }
}

// ---- The deployment ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum BindKind {
    /// `source = Kafka-3-7-1(...)`: a boundary the component requires.
    Required { contract: TypeExpr },
    /// `db = VolatileStore | DurableStore`: a store (or any provider not required).
    Store,
    /// `balance, seen = db`: state placed in a store binding (or in `memory`).
    Place,
    /// `intake = process(...)`.
    Process,
}

struct Bind<'a> {
    names: Vec<Name>,
    alternatives: &'a [Expr],
    kind: BindKind,
    span: Span,
}

/// Flatten every point of the design space.
pub fn compose(spec: &Spec, libs: &[LibraryFile]) -> Result<Vec<Composition>, Errs> {
    // Instances decided by the value's type (decided 2026-12-17), in the spec and its libraries.
    let mut typed = spec.clone();
    crate::scope::instances_by_type(&mut typed, libs);
    let typed_libs: Vec<LibraryFile> = libs
        .iter()
        .map(|l| {
            let mut l = l.clone();
            crate::scope::instances_by_type(&mut l.spec, libs);
            l
        })
        .collect();
    let (spec, libs) = (&typed, &typed_libs[..]);
    // The scoping rules (2026-12-16), on the spec as written, and on each library it loads (a
    // library is a file like any other: scoping stock-take SC-6).
    let mut errs = crate::scope::check(spec, libs);
    errs.extend(crate::check_libraries(libs));
    if !errs.is_empty() {
        return Err(errs);
    }
    let mut qualified = spec.clone();
    crate::scope::qualified_core(&mut qualified);
    // `extends K as k` (S-11): `k.x` checked, then read as the bare `x`, in the spec and libraries.
    let mut read_libs: Vec<LibraryFile> = libs.to_vec();
    let errs = crate::scope::extension_aliases(&mut qualified, &mut read_libs);
    if !errs.is_empty() {
        return Err(errs);
    }
    let libs: &[LibraryFile] = &read_libs;
    let spec = &qualified;
    // The forms of 2026-12-14, read into the forms flattened below.
    let providers: HashSet<String> = libs
        .iter()
        .flat_map(|l| l.spec.items.iter())
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component => Some(c.name.text.clone()),
            _ => None,
        })
        .collect();
    let read = reading::read(spec, &providers);
    if !read.errors.is_empty() {
        return Err(read.errors);
    }
    let spec = &read.spec;
    if system::is_system_form(spec) {
        let mut comps = system::compose(spec, libs)?;
        for c in comps.iter_mut() {
            c.notes.extend(read.notes.iter().cloned());
        }
        return Ok(comps);
    }
    if call::is_call_form(spec) {
        return call::compose(spec, libs);
    }
    let mut errors = Vec::new();
    let lib = Lib::new(spec, libs, &mut errors);
    let comps: Vec<&Component> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component => Some(c),
            _ => None,
        })
        .collect();
    let [comp] = comps.as_slice() else {
        return Err(vec![ElabError::at(Span::default(), None, "the spec must hold exactly one component (the one being designed); providers come from library files")]);
    };
    let cdecl = format!("component `{}`", comp.name.text);
    let deploys: Vec<&Deploy> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Deploy(d) if d.name.as_ref().is_some_and(|n| n.text == comp.name.text) => Some(d),
            _ => None,
        })
        .collect();
    let requires: Vec<&Requires> = comp.members.iter().filter_map(|m| match m { Member::Requires(r) => Some(r), _ => None }).collect();
    let state_names: HashSet<String> = comp.members.iter().filter_map(|m| match m { Member::State(s) => Some(s.name.text.clone()), _ => None }).collect();
    if deploys.len() > 1 {
        errors.push(err(deploys[1].span, &format!("deploy `{}`", comp.name.text), "the component is deployed twice"));
    }
    let deploy = deploys.first().copied();
    if deploy.is_none() && !requires.is_empty() {
        errors.push(err(comp.span, &cdecl, "the component requires providers but has no `deploy` binding them"));
    }
    // Classify the bindings.
    let mut binds: Vec<Bind> = Vec::new();
    let ddecl = format!("deploy `{}`", comp.name.text);
    let mut placeholder_notes = Vec::new();
    if let Some(d) = deploy {
        for m in &d.members {
            let b = match m {
                DeployMember::Binding(b) => b,
                DeployMember::Placeholder(p) => {
                    placeholder_notes.push((NoteKind::NotYetExpressible, p.span, format!("<placeholder: {}>", p.text)));
                    continue;
                }
                DeployMember::Claim(c) => {
                    placeholder_notes.push((NoteKind::NotElaborated, c.span, format!("guarantee `{}` at the deployment: claims made at the deployment are not yet checked", c.name.text)));
                    continue;
                }
            };
            let first = &b.names[0].text;
            let kind = if let Some(r) = requires.iter().find(|r| &r.name.text == first) {
                BindKind::Required { contract: r.contract.clone() }
            } else if b.names.iter().all(|n| state_names.contains(&n.text)) {
                BindKind::Place
            } else if b.names.iter().any(|n| state_names.contains(&n.text)) {
                let (s, o): (Vec<&Name>, Vec<&Name>) = b.names.iter().partition(|n| state_names.contains(&n.text));
                errors.push(err(b.span, &ddecl, format!(
                    "`{}` mixes state ({}) with names that are not state ({}); a binding places state or binds a provider, not both",
                    b.names.iter().map(|n| n.text.as_str()).collect::<Vec<_>>().join(", "),
                    s.iter().map(|n| format!("`{}`", n.text)).collect::<Vec<_>>().join(", "),
                    o.iter().map(|n| format!("`{}`", n.text)).collect::<Vec<_>>().join(", ")
                )));
                continue;
            } else if b.alternatives.len() == 1 && head_name(&b.alternatives[0]) == Some("process") {
                BindKind::Process
            } else {
                BindKind::Store
            };
            if b.names.len() > 1 && !matches!(kind, BindKind::Place) {
                errors.push(err(b.span, &ddecl, format!("only state can share a binding; `{}` names several things", b.names.iter().map(|n| n.text.as_str()).collect::<Vec<_>>().join(", "))));
                continue;
            }
            binds.push(Bind { names: b.names.clone(), alternatives: &b.alternatives, kind, span: b.span });
        }
    }
    for r in &requires {
        if !binds.iter().any(|b| matches!(b.kind, BindKind::Required { .. }) && b.names[0].text == r.name.text) && deploy.is_some() {
            errors.push(err(r.span, &cdecl, format!("`{}` is required but the deployment does not bind it to a provider", r.name.text)));
        }
    }
    // Every alternative must name a known provider (or a store binding / memory for placement).
    let store_bindings: HashSet<String> = binds.iter().filter(|b| matches!(b.kind, BindKind::Store)).map(|b| b.names[0].text.clone()).collect();
    for b in &binds {
        match &b.kind {
            BindKind::Required { contract } => {
                for alt in b.alternatives {
                    let Some(p) = head_name(alt) else {
                        errors.push(err(alt.span, &ddecl, format!("expected a provider for `{}`", b.names[0].text)));
                        continue;
                    };
                    match lib.providers.get(p) {
                        None => errors.push(err(alt.span, &ddecl, format!("unknown provider `{p}` for `{}` (the libraries loaded know {}); load its library with `--library`", b.names[0].text, lib.known()))),
                        Some((pc, _)) => {
                            let c = &contract.name.text;
                            if !pc.satisfies.iter().any(|n| &n.name.text == c) && &pc.name.text != c {
                                errors.push(err(alt.span, &ddecl, format!("`{p}` does not satisfy `{c}`, which `{}` requires", b.names[0].text)));
                            }
                            if !lib.contracts.contains_key(c) {
                                errors.push(err(contract.span, &cdecl, format!("unknown contract `{c}`; load its library with `--library`")));
                            }
                        }
                    }
                }
            }
            BindKind::Store => {
                for alt in b.alternatives {
                    match head_name(alt) {
                        Some(p) if lib.providers.contains_key(p) => {}
                        Some(p) => errors.push(err(alt.span, &ddecl, format!("unknown provider `{p}` for `{}` (the libraries loaded know {})", b.names[0].text, lib.known()))),
                        None => errors.push(err(alt.span, &ddecl, format!("expected a provider for `{}`", b.names[0].text))),
                    }
                }
            }
            BindKind::Place => {
                for alt in b.alternatives {
                    match head_name(alt) {
                        Some("memory") => {}
                        Some(s) if store_bindings.contains(s) => {}
                        Some(s) if lib.providers.contains_key(s) => {}
                        _ => errors.push(err(alt.span, &ddecl, format!(
                            "`{}` places state in `{}`, which is not a store: bind a store first (`db = DurableStore`) or use `memory`",
                            b.names.iter().map(|n| n.text.as_str()).collect::<Vec<_>>().join(", "),
                            printer::expr(alt)
                        ))),
                    }
                }
                if b.alternatives.len() > 1 {
                    errors.push(err(b.span, &ddecl, "alternatives for where state is placed are not yet supported; bind a store with alternatives and place the state in it"));
                }
            }
            BindKind::Process => {}
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    // The design space: one point per combination of alternatives.
    let mut points: Vec<Vec<(usize, usize)>> = vec![vec![]];
    for (i, b) in binds.iter().enumerate() {
        if matches!(b.kind, BindKind::Store | BindKind::Required { .. }) {
            let n = b.alternatives.len();
            points = points.iter().flat_map(|p| (0..n).map(move |j| { let mut q = p.clone(); q.push((i, j)); q })).collect();
        }
    }
    let mut out = Vec::new();
    for point in points {
        let mut f = Flattener::new(spec, comp, &lib, &binds, &point, &requires);
        f.notes.extend(placeholder_notes.iter().cloned());
        f.run();
        if !f.errors.is_empty() {
            errors.extend(f.errors);
            break;
        }
        out.push(f.finish());
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(out)
}

// ---- Flattening one design --------------------------------------------------------------------

/// How a store treats what is placed in it, read from its own actions.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Restart {
    /// `then every k. not held(k)`: everything placed there is lost.
    Empties,
    /// `then every k. not queued(k)`: queued writes are lost; what had landed is kept.
    DropsQueued,
    /// `then nothing changes`.
    Keeps,
}

struct StoreUse {
    binding: String,
    provider: String,
    restart: Restart,
    /// The store's landing action, if writes queue (`write-lands`).
    lands: Option<String>,
    placed: Vec<String>,
}

/// One `with`: the component action's parameters, and the arguments it gives the provider's.
type SharedUse = (Vec<Param>, Vec<Expr>);

struct Flattener<'a> {
    spec: &'a Spec,
    comp: &'a Component,
    lib: &'a Lib<'a>,
    binds: &'a [Bind<'a>],
    point: &'a [(usize, usize)],
    requires: &'a [&'a Requires],
    members: Vec<Member>,
    steps: HashMap<String, StepRole>,
    states: HashMap<String, StateRole>,
    claims: HashMap<String, ClaimOwner>,
    pinned: Vec<(String, String)>,
    notes: Vec<(NoteKind, Span, String)>,
    providers: Vec<ProviderUse>,
    labels: HashMap<String, (String, String)>,
    errors: Errs,
    boundaries: HashSet<String>,
    /// Per provider action shared with the component: the component's `some` pattern that says
    /// which occurrences it takes part in, as (component params, provider args).
    shared: HashMap<String, Vec<SharedUse>>,
    stores: Vec<StoreUse>,
    /// Flat names of each binding's members, for messages and the frame rule.
    provider_members: HashMap<String, ProviderMembers<'a>>,
    /// Provider actions a process restart takes over, besides those `process(...)` names (the
    /// call-style form: a component's own consumer restarts with its process).
    extra_parts: Vec<(String, Vec<Expr>)>,
    /// Placeholders read as no effect, per step (PRIN-11).
    step_placeholders: HashMap<String, Vec<String>>,
    design_placeholders: Vec<String>,
}

#[derive(Default)]
struct ProviderMembers<'a> {
    provider: String,
    givens: Vec<&'a Given>,
    states: Vec<&'a State>,
    actions: Vec<&'a Action>,
    /// Every name the provider and its contract declare (entities, givens, states, settings,
    /// actions, claims, setting types).
    names: HashSet<String>,
    types: HashSet<String>,
    /// Settings fixed by the binding to a value (`min-in-sync-replicas: 2`), substituted.
    subst: HashMap<String, Expr>,
}

impl<'a> Flattener<'a> {
    fn new(spec: &'a Spec, comp: &'a Component, lib: &'a Lib<'a>, binds: &'a [Bind<'a>], point: &'a [(usize, usize)], requires: &'a [&'a Requires]) -> Flattener<'a> {
        Flattener {
            spec,
            comp,
            lib,
            binds,
            point,
            requires,
            members: Vec::new(),
            steps: HashMap::new(),
            states: HashMap::new(),
            claims: HashMap::new(),
            pinned: Vec::new(),
            notes: Vec::new(),
            providers: Vec::new(),
            labels: HashMap::new(),
            errors: Vec::new(),
            boundaries: requires.iter().map(|r| r.name.text.clone()).collect(),
            shared: HashMap::new(),
            stores: Vec::new(),
            provider_members: HashMap::new(),
            extra_parts: Vec::new(),
            step_placeholders: HashMap::new(),
            design_placeholders: Vec::new(),
        }
    }

    fn chosen(&self, i: usize) -> &'a Expr {
        let j = self.point.iter().find(|(b, _)| *b == i).map(|(_, j)| *j).unwrap_or(0);
        &self.binds[i].alternatives[j]
    }

    fn note(&mut self, kind: NoteKind, span: Span, text: impl Into<String>) {
        self.notes.push((kind, span, text.into()));
    }

    fn finish(self) -> Composition {
        let mut items = vec![Item::Component(Component {
            kind: ComponentKind::Component,
            name: self.comp.name.clone(),
            params: None,
            satisfies: Vec::new(),
            extends: Vec::new(),
            extends_args: Vec::new(),
            extends_as: Vec::new(),
            members: self.members,
            span: self.comp.span,
        })];
        for item in &self.spec.items {
            if let Item::Placeholder(p) = item {
                items.push(Item::Placeholder(p.clone()));
            }
        }
        let choice = self
            .point
            .iter()
            .filter(|(i, _)| self.binds[*i].alternatives.len() > 1)
            .map(|(i, j)| (self.binds[*i].names[0].text.clone(), head_name(&self.binds[*i].alternatives[*j]).unwrap_or("?").to_string()))
            .collect();
        Composition {
            component: self.comp.name.text.clone(),
            flat: Spec { items, surface: 0 },
            choice,
            steps: self.steps,
            states: self.states,
            claims: self.claims,
            pinned: self.pinned,
            notes: self.notes,
            providers: self.providers,
            labels: self.labels,
            strict_types: false,
            logs: Vec::new(),
            claim_texts: HashMap::new(),
            contracts: Vec::new(),
            proofs: Vec::new(),
            links: Vec::new(),
            basis: Basis { step_placeholders: self.step_placeholders, design_placeholders: self.design_placeholders, ..Default::default() },
        }
    }

    fn run(&mut self) {
        // Providers first: the component's `with` and its types refer to them.
        for (i, b) in self.binds.iter().enumerate() {
            if let BindKind::Required { contract } = &b.kind {
                let alt = self.chosen(i);
                self.provider(&b.names[0].text, alt, contract);
            }
        }
        if !self.errors.is_empty() {
            return;
        }
        self.component_members();
        if !self.errors.is_empty() {
            return;
        }
        self.provider_actions();
        self.placement();
        if !self.errors.is_empty() {
            return;
        }
        self.processes();
        self.reopenings();
        self.library_placeholders();
    }

    // ---- Providers ------------------------------------------------------------------------

    fn provider(&mut self, binding: &str, alt: &'a Expr, required: &TypeExpr) {
        let pname = head_name(alt).unwrap().to_string();
        let (pc, _) = self.lib.providers[&pname];
        let contract = self.lib.contracts.get(&required.name.text).map(|(c, _)| *c);
        let decl = format!("`{binding} = {}`", printer::expr(alt));
        self.providers.push(ProviderUse {
            local: false,
            binding: binding.to_string(),
            provider: pname.clone(),
            library: self.lib.version_of(&pname),
            contract: contract.map(|c| c.name.text.clone()),
            role: format!("required as `{binding} : {}`", required.name.text),
            holds_state: false,
        });
        if self.lib.version_of(&pname).is_none() {
            self.note(NoteKind::Finding, alt.span, format!("`{pname}` comes from a library file with no `library NAME version N` line: what the design rests on cannot record its version"));
        }
        let mut pm = ProviderMembers { provider: pname.clone(), ..Default::default() };
        let all: Vec<&'a Member> = contract.iter().flat_map(|c| c.members.iter()).chain(pc.members.iter()).collect();
        for m in &all {
            match m {
                Member::Entity(e) => {
                    pm.names.insert(e.name.text.clone());
                    pm.types.insert(e.name.text.clone());
                }
                Member::Type(t) => {
                    pm.names.insert(t.name.text.clone());
                    pm.types.insert(t.name.text.clone());
                }
                Member::Given(g) => {
                    pm.names.insert(g.name.text.clone());
                    pm.givens.push(g);
                }
                Member::State(s) => {
                    pm.names.insert(s.name.text.clone());
                    pm.states.push(s);
                }
                Member::Setting(s) => {
                    pm.names.insert(s.name.text.clone());
                    // A finite choice declares its type; a number setting uses a library type.
                    if !s.alternatives.is_empty() {
                        pm.types.insert(s.ty.name.text.clone());
                    }
                }
                Member::Action(a) => {
                    pm.names.insert(a.name.text.clone());
                    pm.actions.push(a);
                }
                Member::Claim(c) => {
                    pm.names.insert(c.name.text.clone());
                }
                Member::Requires(r) => self.errors.push(err(r.span, &format!("component `{pname}`"), "a provider that itself requires providers is not yet supported")),
                Member::Dimension(d) => self.errors.push(err(d.span, &format!("component `{pname}`"), "a provider declaring a dimension is not yet supported")),
                Member::Definition(d) => self.errors.push(err(d.span, &format!("component `{pname}`"), "a provider declaring a definition is not yet supported")),
                Member::Placeholder(p) => self.note(NoteKind::NotYetExpressible, p.span, format!("in `{pname}`: <placeholder: {}>", p.text)),
                Member::Supply(b) => self.errors.push(err(b.span, &format!("component `{pname}`"), "a provider supplying a contract's open names is not yet supported")),
                Member::Link(l) => self.errors.push(err(l.span, &format!("component `{pname}`"), "a provider linking a promise to a proof is not yet supported")),
                Member::Open(o) => self.errors.push(err(o.span, &format!("component `{pname}`"), "a definition with no body is left open by a contract; a provider gives every definition a body")),
                Member::Instance(i) => self.errors.push(err(i.span, &format!("component `{pname}`"), "a provider made of instances of other components is not yet supported")),
            }
        }
        // Settings: fixed by the binding's arguments, or explored.
        let args = call_args(alt);
        let mut subst: HashMap<String, Expr> = HashMap::new();
        for a in &args {
            let Some(l) = &a.label else {
                self.errors.push(err(a.value.span, &decl, "a provider's settings are given by name: `acks := all-in-sync`"));
                continue;
            };
            if !pc.members.iter().any(|m| matches!(m, Member::Setting(s) if &s.name.text == l)) {
                self.errors.push(err(a.value.span, &decl, format!("`{pname}` has no setting `{l}`")));
            }
        }
        let q = |n: &str| format!("{binding}.{n}");
        let pm_names = pm.names.clone();
        let pm_types = pm.types.clone();
        for m in &pc.members {
            let Member::Setting(s) = m else { continue };
            let given = args.iter().find(|a| a.label.as_deref() == Some(s.name.text.as_str()));
            match (given, s.alternatives.is_empty()) {
                (Some(a), true) => {
                    // A setting with no alternatives (a number) takes the bound value.
                    subst.insert(s.name.text.clone(), a.value.clone());
                    self.note(NoteKind::Assumed, a.value.span, format!("`{}` = {} for `{binding}`, fixed by the deployment", q(&s.name.text), printer::expr(&a.value)));
                }
                (None, true) => self.errors.push(err(s.span, &decl, format!("`{pname}`'s setting `{}` has no alternatives to explore; give it a value in the binding (`{} := ...`)", s.name.text, s.name.text))),
                (g, false) => {
                    if let Some(a) = g {
                        let v = printer::expr(&a.value);
                        if !s.alternatives.iter().any(|x| x.name.text == v) {
                            self.errors.push(err(a.value.span, &decl, format!("`{v}` is not an alternative of `{}` ({})", s.name.text, s.alternatives.iter().map(|x| x.name.text.as_str()).collect::<Vec<_>>().join(" | "))));
                        }
                        self.pinned.push((q(&s.name.text), v));
                    }
                    self.members.push(Member::Setting(Setting {
                        name: nm(&q(&s.name.text), s.name.span),
                        ty: TypeExpr { name: nm(&q(&s.ty.name.text), s.ty.name.span), args: vec![], labelled: Vec::new(), maybe: false, to: None, span: s.ty.span },
                        alternatives: s.alternatives.clone(),
                        span: s.span,
                    }));
                }
            }
        }
        let rename = |n: &str| -> Option<Expr> {
            if let Some(v) = subst.get(n) {
                return Some(v.clone());
            }
            // A type the provider declares, written as a binder's type in a claim, is qualified
            // as its declaration is (`Record |> all(r -> ...)` reads `source.Record`).
            (pm_names.contains(n) || pm_types.contains(n)).then(|| name_e(&q(n), Span::default()))
        };
        let rename_ty = |t: &TypeExpr| -> TypeExpr {
            let mut bound = Vec::new();
            let mut t2 = map_type(t, &mut bound, &rename);
            if pm_types.contains(&t.name.text) {
                t2.name = nm(&q(&t.name.text), t.name.span);
            }
            t2
        };
        let rename_params = |ps: &[Param]| -> Vec<Param> { ps.iter().map(|p| Param { name: p.name.clone(), ty: p.ty.as_ref().map(&rename_ty) }).collect() };
        // Declarations, renamed into the binding's namespace.
        for m in &all {
            match m {
                Member::Entity(e) => self.members.push(Member::Entity(Entity { name: nm(&q(&e.name.text), e.name.span), identity: rename_params(&e.identity), span: e.span })),
                Member::Type(t) => self.members.push(Member::Type(TypeDecl {
                    name: nm(&q(&t.name.text), t.name.span),
                    params: rename_params(&t.params),
                    definition: t.definition.as_ref().map(|d| match d {
                        TypeDef::Alias(a) => TypeDef::Alias(rename_ty(a)),
                        TypeDef::Sum(alts) => TypeDef::Sum(alts.iter().map(|a| Alternative { name: a.name.clone(), payload: rename_params(&a.payload) }).collect()),
                        TypeDef::Placeholder(p) => TypeDef::Placeholder(p.clone()),
                    }),
                    span: t.span,
                })),
                Member::Given(g) => {
                    let mut bound: Vec<String> = g.params.iter().flatten().map(|p| p.name.text.clone()).collect();
                    self.members.push(Member::Given(Given {
                        name: nm(&q(&g.name.text), g.name.span),
                        params: g.params.as_ref().map(|ps| rename_params(ps)),
                        result: rename_ty(&g.result),
                        narrowed: g.narrowed.iter().map(|x| map_names(x, &mut bound, &rename)).collect(),
                        where_clause: g.where_clause.as_ref().map(|w| map_names(w, &mut bound, &rename)),
                        fact: g.fact.as_ref().map(|w| map_names(w, &mut bound, &rename)),
                        span: g.span,
                    }))
                }
                Member::State(s) => {
                    let flat = q(&s.name.text);
                    self.states.insert(flat.clone(), StateRole { owner: Some(binding.to_string()), ghost: s.ghost, ..Default::default() });
                    self.members.push(Member::State(State {
                        ghost: s.ghost,
                        store: None,
                        start: None,
                        name: nm(&flat, s.name.span),
                        params: s.params.as_ref().map(|ps| rename_params(ps)),
                        result: s.result.as_ref().map(&rename_ty),
                        span: s.span,
                    }))
                }
                _ => {}
            }
        }
        // Guarantees: the provider's own, and the contract's it keeps as stated.
        let contract_claims: Vec<&Claim> = contract.iter().flat_map(|c| c.members.iter()).filter_map(|m| match m { Member::Claim(c) => Some(c), _ => None }).collect();
        for m in &pc.members {
            let Member::Claim(c) = m else { continue };
            if c.kind == ClaimKind::Watch {
                self.note(NoteKind::NotElaborated, c.span, format!("watch `{}` of `{pname}`: watches are recorded, not checked here", c.name.text));
                continue;
            }
            if c.kind == ClaimKind::Guarantees {
                self.errors.push(err(c.span, &format!("component `{pname}`"), "`guarantees` belongs in a contract; a provider writes `guarantee`"));
                continue;
            }
            let body = match &c.body {
                Some(b) => b,
                None => match contract_claims.iter().find(|x| x.name.text == c.name.text).and_then(|x| x.body.as_ref()) {
                    Some(b) => b,
                    None => {
                        self.errors.push(err(c.span, &format!("component `{pname}`"), format!("`guarantee {}` has no body and the contract it satisfies has no guarantee of that name", c.name.text)));
                        continue;
                    }
                },
            };
            self.provider_claim(binding, &pname, c, body, &rename);
        }
        for cc in &contract_claims {
            if !pc.members.iter().any(|m| matches!(m, Member::Claim(c) if c.name.text == cc.name.text)) {
                self.note(NoteKind::Finding, cc.span, format!(
                    "`{pname}` does not say it keeps `{}`'s guarantee `{}`; the component may not count on it",
                    contract.map(|c| c.name.text.as_str()).unwrap_or("?"),
                    cc.name.text
                ));
            }
        }
        if let Some(c) = contract {
            if pc.members.iter().any(|m| matches!(m, Member::Claim(x) if x.body.is_some() && contract_claims.iter().any(|cc| cc.name.text == x.name.text))) {
                let restated: Vec<String> = pc.members.iter().filter_map(|m| match m {
                    Member::Claim(x) if x.body.is_some() && contract_claims.iter().any(|cc| cc.name.text == x.name.text) => Some(format!("`{}`", x.name.text)),
                    _ => None,
                }).collect();
                self.note(NoteKind::Finding, pc.span, format!(
                    "`{pname}` restates {} of `{}` in its own words; the ledger checks `{pname}`'s statement, which the component may count on only where it implies the contract's",
                    restated.join(", "),
                    c.name.text
                ));
            }
        }
        pm.provider = pname;
        pm.subst = subst.clone();
        self.provider_members.insert(binding.to_string(), pm);
    }

    fn provider_claim(&mut self, binding: &str, pname: &str, c: &Claim, body: &Expr, rename: &dyn Fn(&str) -> Option<Expr>) {
        // A two-state statement (`@ after X` inside the claim) is not yet elaborated.
        if has_after(body) && !matches!(&body.kind, ExprKind::At { .. }) {
            self.note(NoteKind::NotElaborated, c.span, format!(
                "guarantee `{}` of `{pname}` : {}: a statement about the state before and after a step (`@ after` inside the claim) is not yet elaborated",
                c.name.text,
                printer::expr(body)
            ));
            return;
        }
        let mut bound = Vec::new();
        let flat = format!("{binding}.{}", c.name.text);
        self.claims.insert(flat.clone(), ClaimOwner::Provider { binding: binding.to_string(), provider: pname.to_string() });
        self.members.push(Member::Claim(Claim {
            kind: ClaimKind::Guarantee,
            name: nm(&flat, c.name.span),
            body: Some(map_names(body, &mut bound, rename)),
            by: c.by.iter().map(|n| nm(&format!("{binding}.{}", n.text), n.span)).collect(),
            span: c.span,
        }));
    }

    // ---- The component --------------------------------------------------------------------

    fn component_members(&mut self) {
        let boundaries = self.boundaries.clone();
        let comp = self.comp;
        for m in &comp.members {
            match m {
                Member::Requires(_) => {}
                Member::State(s) => {
                    self.states.insert(s.name.text.clone(), StateRole { ghost: s.ghost, ..Default::default() });
                    self.members.push(Member::State(qualify_state(s, &boundaries)));
                }
                Member::Given(g) => self.members.push(Member::Given(Given {
                    name: g.name.clone(),
                    params: g.params.as_ref().map(|ps| ps.iter().map(|p| qualify_param(p, &boundaries)).collect()),
                    result: qualify_type(&g.result, &boundaries),
                    narrowed: g.narrowed.iter().map(|x| qualify_fields(x, &boundaries)).collect(),
                    where_clause: g.where_clause.as_ref().map(|w| qualify_fields(w, &boundaries)),
                    fact: g.fact.as_ref().map(|w| qualify_fields(w, &boundaries)),
                    span: g.span,
                })),
                Member::Action(a) => self.component_action(a),
                Member::Claim(c) => {
                    if c.kind == ClaimKind::Guarantees {
                        self.errors.push(err(c.span, &format!("component `{}`", comp.name.text), "`guarantees` belongs in a contract; a component writes `guarantee`"));
                        continue;
                    }
                    let Some(body) = &c.body else {
                        self.errors.push(err(c.span, &format!("guarantee `{}`", c.name.text), "this guarantee has no body; only a provider may keep a contract's guarantee as stated"));
                        continue;
                    };
                    let body = self.frame_bounds(&qualify_fields(body, &boundaries), &format!("guarantee `{}`", c.name.text));
                    self.claims.insert(c.name.text.clone(), ClaimOwner::Component);
                    self.members.push(Member::Claim(Claim { kind: c.kind, name: c.name.clone(), body: Some(body), by: c.by.clone(), span: c.span }));
                }
                Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Setting(_) | Member::Placeholder(_) | Member::Definition(_) => self.members.push(m.clone()),
                Member::Supply(_) | Member::Link(_) | Member::Open(_) | Member::Instance(_) => self.errors.push(err(
                    comp.span,
                    &format!("component `{}`", comp.name.text),
                    "proofs (`satisfies` blocks, `promise by proof`) are read in the form of 2026-12-11, a component with a header",
                )),
            }
        }
    }

    /// `P before source.committed(me) passes source.offset(r)`: where the frame is kept per
    /// partition and the spec names only the consumer, the partition is the record's own.
    fn frame_bounds(&mut self, e: &Expr, decl: &str) -> Expr {
        let span = e.span;
        let kind = match &e.kind {
            ExprKind::Before { answer, frame, bound } => {
                // A bound written with a provider's given but without the binding.
                if let ExprKind::Apply { function: bf, .. } = &bound.kind {
                    if let ExprKind::Name(bname) = &bf.kind {
                        if !bname.contains('.') {
                            for (b, pm) in &self.provider_members {
                                if pm.givens.iter().any(|g| &g.name.text == bname) {
                                    self.errors.push(err(bf.span, decl, format!(
                                        "unknown name `{bname}`: did you mean `{b}.{bname}`? `{bname}` belongs to what `{b}` is bound to ({}), so the component names it through `{b}`",
                                        pm.provider
                                    )));
                                }
                            }
                        }
                    }
                }
                let mut frame = (**frame).clone();
                if let (ExprKind::Apply { function, args }, ExprKind::Apply { function: bf, args: bargs }) = (&frame.kind, &bound.kind) {
                    if let (ExprKind::Name(fname), ExprKind::Name(bname), [rec]) = (&function.kind, &bf.kind, bargs.as_slice()) {
                        if let Some((b, sname)) = fname.split_once('.') {
                            if let Some(pm) = self.provider_members.get(b) {
                                let st = pm.states.iter().find(|s| s.name.text == sname);
                                let bg = bname.split_once('.').and_then(|(_, g)| pm.givens.iter().find(|x| x.name.text == g));
                                if let (Some(st), Some(bg)) = (st, bg) {
                                    let ps = st.params.clone().unwrap_or_default();
                                    let rec_ty = bg.params.as_ref().and_then(|p| p.first()).and_then(|p| p.ty.as_ref()).map(|t| t.name.text.clone());
                                    if args.len() < ps.len() {
                                        let mut args = args.clone();
                                        let mut filled = Vec::new();
                                        for p in &ps[args.len()..] {
                                            let want = p.ty.as_ref().map(|t| t.name.text.clone());
                                            let via = pm.givens.iter().find(|g| {
                                                g.params.as_ref().is_some_and(|gp| gp.len() == 1 && gp[0].ty.as_ref().map(|t| t.name.text.clone()) == rec_ty)
                                                    && Some(g.result.name.text.clone()) == want
                                            });
                                            match via {
                                                Some(g) => {
                                                    let v = apply_e(&format!("{b}.{}", g.name.text), vec![rec.value.clone()], rec.value.span);
                                                    filled.push(printer::expr(&v));
                                                    args.push(Arg { label: None, value: v });
                                                }
                                                None => break,
                                            }
                                        }
                                        if !filled.is_empty() {
                                            let before = printer::expr(&frame);
                                            frame = ex(ExprKind::Apply { function: function.clone(), args }, frame.span);
                                            self.note(NoteKind::Assumed, frame.span, format!(
                                                "in {decl}: `{before}` is kept per {}; read as `{}`, the frame of the record whose `{}` bounds it",
                                                ps[ps.len() - filled.len()..].iter().filter_map(|p| p.ty.as_ref()).map(|t| format!("`{}`", t.name.text)).collect::<Vec<_>>().join(", "),
                                                printer::expr(&frame),
                                                bg.name.text
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                ExprKind::Before { answer: answer.clone(), frame: Box::new(frame), bound: bound.clone() }
            }
            ExprKind::Binary { op, left, right } => ExprKind::Binary { op: *op, left: Box::new(self.frame_bounds(left, decl)), right: Box::new(self.frame_bounds(right, decl)) },
            ExprKind::Quantified { quantifier, binders, body } => ExprKind::Quantified { quantifier: *quantifier, binders: binders.clone(), body: Box::new(self.frame_bounds(body, decl)) },
            ExprKind::Not(x) => ExprKind::Not(Box::new(self.frame_bounds(x, decl))),
            other => other.clone(),
        };
        ex(kind, span)
    }

    fn component_action(&mut self, a: &Action) {
        let boundaries = self.boundaries.clone();
        let decl = format!("action `{}`", a.name.text);
        let guard: Vec<Expr> = a.guard.iter().map(|g| qualify_fields(g, &boundaries)).collect();
        let effects: Vec<Effect> = a.effect_list().iter().map(|e| qualify_effect(e, &boundaries)).collect();
        // A provider's state changes only through the provider's own actions.
        for e in &effects {
            if let Some(t) = effect_target(e) {
                if let Some((b, _)) = t.split_once('.') {
                    if self.boundaries.contains(b) {
                        let pname = self.provider_members.get(b).map(|p| p.provider.clone()).unwrap_or_default();
                        self.errors.push(err(a.span, &decl, format!(
                            "`{}` changes `{t}`, which belongs to `{b}` ({pname}): a provider's state changes only through its own actions; take part in one with `with {b}.ACTION(...)`",
                            a.name.text
                        )));
                    }
                }
            }
        }
        let mut role = StepRole::Action { with: None };
        let (mut guard, mut effects) = (guard, effects);
        if let Some(w) = &a.with {
            let w = qualify_fields(w, &boundaries);
            let (fname, args): (String, Vec<Expr>) = match &w.kind {
                ExprKind::Apply { function, args } => (head_name(function).unwrap_or("").to_string(), args.iter().map(|x| x.value.clone()).collect()),
                ExprKind::Name(n) => (n.clone(), Vec::new()),
                _ => (String::new(), Vec::new()),
            };
            let Some((b, pa)) = fname.split_once('.').filter(|(b, _)| self.boundaries.contains(*b)) else {
                self.errors.push(err(w.span, &decl, format!("`with {}`: expected an action of a provider the component requires (`with source.hand(...)`)", printer::expr(&w))));
                return;
            };
            let pm = &self.provider_members[b];
            let Some(pact) = pm.actions.iter().find(|x| x.name.text == pa).copied() else {
                self.errors.push(err(w.span, &decl, format!("`{}` ({}) has no action `{pa}`", b, pm.provider)));
                return;
            };
            if pact.params.len() != args.len() {
                self.errors.push(err(w.span, &decl, format!("`{b}.{pa}` takes {} argument(s), found {}", pact.params.len(), args.len())));
                return;
            }
            // The provider's guard and effects, with its parameters replaced by the arguments.
            let (pg, pe) = self.provider_body(b, pact, &args);
            guard.extend(pg);
            effects.extend(pe);
            let provider = pm.provider.clone();
            self.shared.entry(format!("{b}.{pa}")).or_default().push((a.params.clone(), args.clone()));
            role = StepRole::Action { with: Some(ProviderAction { binding: b.to_string(), provider, action: pa.to_string() }) };
        }
        self.steps.insert(a.name.text.clone(), role);
        self.members.push(Member::Action(Action { readiness: None,
            name: a.name.clone(),
            params: a.params.iter().map(|p| qualify_param(p, &boundaries)).collect(),
            on: None, with: None,
            guard,
            effects: Some(effects),
            span: a.span,
        }));
    }

    /// A provider action's guard and effects in flat names, its parameters replaced by `args`.
    fn provider_body(&self, binding: &str, pact: &Action, args: &[Expr]) -> (Vec<Expr>, Vec<Effect>) {
        let pm = &self.provider_members[binding];
        let names = pm.names.clone();
        let fixed = pm.subst.clone();
        let sub: HashMap<String, Expr> = pact.params.iter().map(|p| p.name.text.clone()).zip(args.iter().cloned()).collect();
        let f = |n: &str| -> Option<Expr> {
            if let Some(v) = sub.get(n).or_else(|| fixed.get(n)) {
                return Some(v.clone());
            }
            names.contains(n).then(|| name_e(&format!("{binding}.{n}"), Span::default()))
        };
        let g = pact.guard.iter().map(|x| map_names(x, &mut Vec::new(), &f)).collect();
        let e = pact.effect_list().iter().map(|x| map_effect(x, &mut Vec::new(), &f)).collect();
        (g, e)
    }

    /// Every provider action as an environment step, taken alone where the component has no
    /// part in it.
    fn provider_actions(&mut self) {
        let bindings: Vec<String> = self.provider_members.keys().cloned().collect();
        let mut bindings = bindings;
        bindings.sort();
        // Which provider actions a process restart takes over (`source.consumer(me)`).
        let process_parts = self.process_provider_parts();
        for b in bindings {
            let actions: Vec<&'a Action> = self.provider_members[&b].actions.clone();
            let provider = self.provider_members[&b].provider.clone();
            for pact in actions {
                let flat = format!("{b}.{}", pact.name.text);
                let params: Vec<Expr> = pact.params.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                // Keep the provider's own parameter names; its body is renamed into flat names.
                let (mut guard, effects) = self.provider_body(&b, pact, &params);
                let mut notes = Vec::new();
                if let Some(uses) = self.shared.get(&flat) {
                    for (cparams, cargs) in uses.clone() {
                        guard.push(self.not_shared(pact, &cparams, &cargs));
                        notes.push(format!("together with the component's action where {}", cargs.iter().map(printer::expr).collect::<Vec<_>>().join(", ")));
                    }
                }
                for (part, pargs) in process_parts.iter().filter(|(p, _)| p == &flat) {
                    let _ = part;
                    let eqs: Vec<Expr> = pact.params.iter().zip(pargs).map(|(p, a)| bin(BinaryOp::Eq, name_e(&p.name.text, p.name.span), a.clone())).collect();
                    if let Some(c) = conj(eqs) {
                        guard.push(ex(ExprKind::Not(Box::new(c)), pact.span));
                    }
                }
                let _ = notes;
                self.steps.insert(flat.clone(), StepRole::Provider(ProviderAction { binding: b.clone(), provider: provider.clone(), action: pact.name.text.clone() }));
                self.members.push(Member::Action(Action { readiness: None,
                    name: nm(&flat, pact.name.span),
                    params: pact.params.clone(),
                    on: None, with: None,
                    guard,
                    effects: Some(effects),
                    span: pact.span,
                }));
            }
        }
    }

    /// The guard that keeps a provider action from happening alone where the component takes
    /// part in it: `not (some t. c = me and r = carried-by(t))`.
    fn not_shared(&self, pact: &Action, cparams: &[Param], cargs: &[Expr]) -> Expr {
        let pnames: HashSet<String> = pact.params.iter().map(|p| p.name.text.clone()).collect();
        // Rename the component's parameters away from the provider's.
        let mut ren: HashMap<String, String> = HashMap::new();
        for p in cparams {
            let mut n = p.name.text.clone();
            while pnames.contains(&n) {
                n.push('\'');
            }
            ren.insert(p.name.text.clone(), n);
        }
        let f = |n: &str| ren.get(n).map(|x| name_e(x, Span::default()));
        let eqs: Vec<Expr> = pact
            .params
            .iter()
            .zip(cargs)
            .map(|(p, a)| bin(BinaryOp::Eq, name_e(&p.name.text, p.name.span), map_names(a, &mut Vec::new(), &f)))
            .collect();
        let body = conj(eqs).unwrap_or_else(|| name_e("?", pact.span));
        let used: Vec<Param> = cparams
            .iter()
            .filter(|p| cargs.iter().any(|a| names_in(a).contains(&p.name.text)))
            .map(|p| Param { name: nm(&ren[&p.name.text], p.name.span), ty: p.ty.clone() })
            .collect();
        let inner = if used.is_empty() {
            body
        } else {
            ex(ExprKind::Quantified { quantifier: Quantifier::Some, binders: used, body: Box::new(body) }, pact.span)
        };
        ex(ExprKind::Not(Box::new(inner)), pact.span)
    }

    // ---- Stores and placement ---------------------------------------------------------------

    fn store_use(&mut self, binding: &str, provider: &str, span: Span) -> Option<usize> {
        if let Some(i) = self.stores.iter().position(|s| s.binding == binding) {
            return Some(i);
        }
        let Some((pc, _)) = self.lib.providers.get(provider).copied() else {
            self.errors.push(err(span, "the deployment", format!("`{binding}` needs `{provider}`, which no loaded library declares; load the store library with `--library`")));
            return None;
        };
        let decl = format!("component `{provider}`");
        let restart = pc.members.iter().find_map(|m| match m {
            Member::Action(a) if a.name.text == "process-restarts" => Some(a),
            _ => None,
        });
        let Some(restart) = restart else {
            self.errors.push(err(pc.span, &decl, format!("`{provider}` is placed as a store but has no `process-restarts` action, so the tool cannot tell what a restart does to what is placed in it")));
            return None;
        };
        let kind = match restart.effects.as_deref() {
            Some([]) => Restart::Keeps,
            Some([Effect::Every { effect, .. }]) => match &**effect {
                Effect::Bare(Expr { kind: ExprKind::Not(inner), .. }) => match head_name(inner) {
                    Some("held") => Restart::Empties,
                    Some("queued") => Restart::DropsQueued,
                    _ => {
                        self.errors.push(err(restart.span, &decl, "the tool reads a store's restart as `every k. not held(k)`, `every k. not queued(k)` or `nothing changes`"));
                        return None;
                    }
                },
                _ => {
                    self.errors.push(err(restart.span, &decl, "the tool reads a store's restart as `every k. not held(k)`, `every k. not queued(k)` or `nothing changes`"));
                    return None;
                }
            },
            _ => {
                self.errors.push(err(restart.span, &decl, "the tool reads a store's restart as `every k. not held(k)`, `every k. not queued(k)` or `nothing changes`"));
                return None;
            }
        };
        // Writes queue where the store keeps `queued`; its landing action moves one to `held`.
        let queues = pc.members.iter().any(|m| matches!(m, Member::State(s) if s.name.text == "queued"));
        let lands = if queues {
            pc.members.iter().find_map(|m| match m {
                Member::Action(a) if a.effect_list().iter().any(|e| matches!(e, Effect::Bare(x) if head_name(x) == Some("held"))) => Some(a.name.text.clone()),
                _ => None,
            })
        } else {
            None
        };
        if queues && lands.is_none() {
            self.errors.push(err(pc.span, &decl, format!("`{provider}` queues writes but has no action that lands one (`then held(k), not queued(k)`)")));
            return None;
        }
        if queues != (kind == Restart::DropsQueued) {
            self.note(NoteKind::Finding, pc.span, format!("`{provider}` queues writes but its restart does not drop the queue, or the reverse; read as written"));
        }
        // What the store promises: guarantees the tool does not elaborate are recorded.
        for m in &pc.members {
            if let Member::Claim(c) = m {
                let text = c.body.as_ref().map(printer::expr).unwrap_or_default();
                let why = match &c.body {
                    Some(b) if has_placeholder(b) => "a placeholder; the flattening gives a store's writes the meaning the placeholder states (each action's writes land with the action) where the store does not queue them".to_string(),
                    Some(b) if has_after(b) => "a statement about the state before and after a step (`@ after` inside the claim) is not yet elaborated; the flattening keeps what had landed by construction".to_string(),
                    _ => "a store's own guarantees are not yet checked".to_string(),
                };
                self.note(NoteKind::NotElaborated, c.span, format!("guarantee `{}` of `{provider}` (bound to `{binding}`) : {text}: {why}", c.name.text));
            }
        }
        self.stores.push(StoreUse { binding: binding.to_string(), provider: provider.to_string(), restart: kind, lands, placed: Vec::new() });
        Some(self.stores.len() - 1)
    }

    fn placement(&mut self) {
        let mut placed: HashMap<String, String> = HashMap::new();
        let binds = self.binds;
        for (i, b) in binds.iter().enumerate() {
            if !matches!(b.kind, BindKind::Place) {
                continue;
            }
            let target = head_name(&b.alternatives[0]).unwrap_or("").to_string();
            let (sbinding, provider) = if target == "memory" {
                self.note(NoteKind::Assumed, b.span, "`memory` is process memory, which behaves as `VolatileStore`: a restart of its process loses everything in it");
                ("memory".to_string(), "VolatileStore".to_string())
            } else if let Some(j) = binds.iter().position(|x| matches!(x.kind, BindKind::Store) && x.names[0].text == target) {
                (target.clone(), head_name(self.chosen(j)).unwrap_or("").to_string())
            } else {
                // A store named directly: `waiting = VolatileStore`.
                (target.clone(), target.clone())
            };
            let _ = i;
            let Some(si) = self.store_use(&sbinding, &provider, b.span) else { continue };
            for n in &b.names {
                let Some(role) = self.states.get_mut(&n.text) else { continue };
                if role.ghost {
                    self.errors.push(err(n.span, "the deployment", format!("`{}` is ghost (bookkeeping) state: it is never stored, so it is never placed", n.text)));
                    continue;
                }
                if let Some(prev) = placed.insert(n.text.clone(), sbinding.clone()) {
                    self.errors.push(err(n.span, "the deployment", format!("`{}` is placed twice (in `{prev}` and `{sbinding}`)", n.text)));
                    continue;
                }
                role.placed = Some(sbinding.clone());
                self.stores[si].placed.push(n.text.clone());
            }
        }
        // Providers used as stores.
        for s in &self.stores {
            self.providers.push(ProviderUse {
            local: false,
                binding: s.binding.clone(),
                provider: s.provider.clone(),
                library: self.lib.version_of(&s.provider),
                contract: self.lib.providers.get(&s.provider).and_then(|(c, _)| c.satisfies.first().map(|n| n.name.text.clone())),
                role: if s.binding == "memory" { "process memory".into() } else { format!("store `{}`", s.binding) },
                holds_state: true,
            });
        }
        // Unplaced state.
        let mut unplaced: Vec<String> = self
            .comp
            .members
            .iter()
            .filter_map(|m| match m {
                Member::State(s) if !s.ghost && !placed.contains_key(&s.name.text) => Some(s.name.text.clone()),
                _ => None,
            })
            .collect();
        unplaced.sort();
        if !unplaced.is_empty() && !self.binds.is_empty() {
            let span = self.spec.items.iter().find_map(|i| match i { Item::Deploy(d) => Some(d.span), _ => None }).unwrap_or_default();
            self.note(NoteKind::Finding, span, format!(
                "{} {} not placed in the deployment (and not marked ghost): the tool keeps {} across every restart, as if in a store that never loses anything. Place {} (`{} = db`) or mark {} `ghost`",
                unplaced.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "),
                if unplaced.len() == 1 { "is" } else { "are" },
                if unplaced.len() == 1 { "it" } else { "them" },
                if unplaced.len() == 1 { "it" } else { "them" },
                unplaced.join(", "),
                if unplaced.len() == 1 { "it" } else { "them" },
            ));
        }
        // Queued writes: a landed copy of each placed state, and one landing action per state.
        let state_decls: HashMap<String, State> = self.members.iter().filter_map(|m| match m { Member::State(s) => Some((s.name.text.clone(), s.clone())), _ => None }).collect();
        let stores: Vec<(String, String, Option<String>, Vec<String>)> = self.stores.iter().map(|s| (s.binding.clone(), s.provider.clone(), s.lands.clone(), s.placed.clone())).collect();
        for (sb, provider, lands, placed) in stores {
            let Some(lands) = lands else { continue };
            for f in placed {
                let st = &state_decls[&f];
                let landed = format!("{sb}.landed-{f}");
                self.states.insert(landed.clone(), StateRole { internal: true, start_from: Some(f.clone()), placed: Some(sb.clone()), ..Default::default() });
                self.members.push(Member::State(State { ghost: false, store: None, start: None, name: nm(&landed, st.name.span), params: st.params.clone(), result: st.result.clone(), span: st.span }));
                let ps: Vec<Param> = st.params.clone().unwrap_or_default();
                let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                let live = apply_e(&f, args.clone(), st.span);
                let kept = apply_e(&landed, args, st.span);
                let name = format!("{sb}.{lands}-{f}");
                self.labels.insert(name.clone(), (format!("{sb}.{lands}"), f.clone()));
                self.steps.insert(name.clone(), StepRole::Lands { action: ProviderAction { binding: sb.clone(), provider: provider.clone(), action: lands.clone() }, field: f.clone() });
                self.members.push(Member::Action(Action { readiness: None,
                    name: nm(&name, st.span),
                    params: ps.iter().map(|p| Param { name: p.name.clone(), ty: None }).collect(),
                    on: None, with: None,
                    guard: vec![bin(BinaryOp::NotEq, live.clone(), kept.clone())],
                    effects: Some(vec![Effect::Becomes { target: kept, value: live }]),
                    span: st.span,
                }));
            }
            self.note(NoteKind::Assumed, Span::default(), format!(
                "`{sb}` ({provider}) queues writes: each write to a value placed there lands by its own step `{sb}.{lands}`, in any order, and a restart keeps only what had landed (the store's prose says an action's writes are queued; the tool reads `queued` as that queue)"
            ));
        }
    }

    /// What a restart of store `si` does to what is placed in it.
    fn restart_effects(&self, si: usize) -> Vec<Effect> {
        let s = &self.stores[si];
        let decls: HashMap<String, State> = self.members.iter().filter_map(|m| match m { Member::State(x) => Some((x.name.text.clone(), x.clone())), _ => None }).collect();
        let mut out = Vec::new();
        for f in &s.placed {
            let st = &decls[f];
            let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
            let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
            let target = apply_e(f, args.clone(), st.span);
            let inner = match s.restart {
                Restart::Keeps => continue,
                Restart::Empties => match &st.result {
                    None => Effect::Bare(ex(ExprKind::Not(Box::new(target)), st.span)),
                    Some(_) => Effect::Becomes { target, value: ex(ExprKind::Number("0".into()), st.span) },
                },
                Restart::DropsQueued => Effect::Becomes { target, value: apply_e(&format!("{}.landed-{f}", s.binding), args, st.span) },
            };
            out.push(if ps.is_empty() { inner } else { Effect::Every { binders: ps, effect: Box::new(inner) } });
        }
        out
    }

    /// Provider actions a process restart takes over: (`source.consumer-restarts`, its fixed args).
    fn process_provider_parts(&self) -> Vec<(String, Vec<Expr>)> {
        let mut out = self.extra_parts.clone();
        for b in self.binds {
            if !matches!(b.kind, BindKind::Process) {
                continue;
            }
            for a in call_args(&b.alternatives[0]) {
                let v = qualify_fields(&a.value, &self.boundaries);
                if let ExprKind::Apply { function, args } = &v.kind {
                    if let Some((pb, part)) = head_name(function).and_then(|n| n.split_once('.')) {
                        out.push((format!("{pb}.{part}-restarts"), args.iter().map(|x| x.value.clone()).collect()));
                    }
                }
            }
        }
        out
    }

    fn processes(&mut self) {
        let binds = self.binds;
        let mut in_process: HashSet<String> = HashSet::new();
        for b in binds {
            if !matches!(b.kind, BindKind::Process) {
                continue;
            }
            let pname = b.names[0].text.clone();
            let decl = format!("process `{pname}`");
            let mut effects = Vec::new();
            let mut parts = Vec::new();
            let mut store_ix: Vec<usize> = Vec::new();
            for a in call_args(&b.alternatives[0]) {
                let v = qualify_fields(&a.value, &self.boundaries);
                match &v.kind {
                    ExprKind::Name(n) if self.states.contains_key(n) => {
                        match self.states[n].placed.clone() {
                            Some(sb) => {
                                let si = self.stores.iter().position(|s| s.binding == sb).unwrap();
                                if !store_ix.contains(&si) {
                                    store_ix.push(si);
                                }
                            }
                            None => self.errors.push(err(v.span, &decl, format!("`{n}` is in the process but not placed anywhere; place it (`{n} = memory`)"))),
                        }
                    }
                    ExprKind::Name(n) => match self.stores.iter().position(|s| &s.binding == n) {
                        Some(si) => {
                            if !store_ix.contains(&si) {
                                store_ix.push(si);
                            }
                        }
                        None => self.errors.push(err(v.span, &decl, format!("`{n}` is not a store binding or placed state"))),
                    },
                    ExprKind::Apply { function, args } => {
                        let Some((pb, part)) = head_name(function).and_then(|n| n.split_once('.')).map(|(x, y)| (x.to_string(), y.to_string())) else {
                            self.errors.push(err(v.span, &decl, format!("cannot read `{}` as part of a process", printer::expr(&v))));
                            continue;
                        };
                        let Some(pm) = self.provider_members.get(&pb) else {
                            self.errors.push(err(v.span, &decl, format!("`{pb}` is not a provider the component requires")));
                            continue;
                        };
                        let an = format!("{part}-restarts");
                        let Some(pact) = pm.actions.iter().find(|x| x.name.text == an).copied() else {
                            self.errors.push(err(v.span, &decl, format!("`{pb}` ({}) has no action `{an}`, so the tool cannot tell what restarting its `{part}` does", pm.provider)));
                            continue;
                        };
                        if !pact.guard.is_empty() || args.len() > pact.params.len() {
                            self.errors.push(err(v.span, &decl, format!("`{pb}.{an}` has a guard or fewer parameters than `{}` gives; not yet supported in a process", printer::expr(&v))));
                            continue;
                        }
                        // The part's arguments fix the leading parameters; the rest range over every value.
                        let fixed: Vec<Expr> = args.iter().map(|x| x.value.clone()).collect();
                        let rest: Vec<Param> = pact.params[fixed.len()..].iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                        let mut all_args = fixed.clone();
                        all_args.extend(rest.iter().map(|p| name_e(&p.name.text, p.name.span)));
                        let (_, pe) = self.provider_body(&pb, pact, &all_args);
                        for e in pe {
                            effects.push(if rest.is_empty() { e } else { Effect::Every { binders: rest.clone(), effect: Box::new(e) } });
                        }
                        parts.push(format!("{} `{an}` for {}", pm.provider, fixed.iter().map(printer::expr).collect::<Vec<_>>().join(", ")));
                    }
                    _ => self.errors.push(err(v.span, &decl, format!("cannot read `{}` as part of a process", printer::expr(&v)))),
                }
            }
            for si in &store_ix {
                effects.extend(self.restart_effects(*si));
                let s = &self.stores[*si];
                in_process.insert(s.binding.clone());
                let what = match s.restart {
                    Restart::Empties => format!("loses {}", list_or_nothing(&s.placed)),
                    Restart::DropsQueued => format!("keeps only the landed writes of {}", list_or_nothing(&s.placed)),
                    Restart::Keeps => format!("keeps {}", list_or_nothing(&s.placed)),
                };
                parts.insert(0, format!("`{}` ({}) {what}", s.binding, s.provider));
            }
            let name = format!("{pname}.restarts");
            self.note(NoteKind::Assumed, b.span, format!("process `{pname}` restarts as one step `{name}`: {}", parts.join("; ")));
            self.steps.insert(name.clone(), StepRole::Restart { process: pname.clone(), parts });
            self.members.push(Member::Action(Action { readiness: None, name: nm(&name, b.span), params: vec![], on: None, with: None, guard: vec![], effects: Some(effects), span: b.span }));
        }
        // A store in no process restarts alone.
        for si in 0..self.stores.len() {
            let sb = self.stores[si].binding.clone();
            if in_process.contains(&sb) || self.stores[si].restart == Restart::Keeps {
                continue;
            }
            let name = format!("{sb}.process-restarts");
            let effects = self.restart_effects(si);
            let provider = self.stores[si].provider.clone();
            self.note(NoteKind::Assumed, Span::default(), format!("`{sb}` ({provider}) is in no process, so it restarts by itself (`{name}`)"));
            self.steps.insert(name.clone(), StepRole::Provider(ProviderAction { binding: sb.clone(), provider, action: "process-restarts".into() }));
            self.members.push(Member::Action(Action { readiness: None, name: nm(&name, Span::default()), params: vec![], on: None, with: None, guard: vec![], effects: Some(effects), span: Span::default() }));
        }
    }

    // ---- Reopening -------------------------------------------------------------------------

    fn reopenings(&mut self) {
        let boundaries = self.boundaries.clone();
        for item in &self.spec.items {
            let Item::Reopen(r) = item else { continue };
            let pname = r.provider.text.clone();
            let decl = format!("the reopening of `{pname}`");
            let loaded = self.lib.version_of(&pname).map(|(_, v)| v);
            if !self.lib.providers.contains_key(&pname) {
                self.errors.push(err(r.provider.span, &decl, format!("no loaded library declares `{pname}` (the libraries loaded know {})", self.lib.known())));
                continue;
            }
            // Where this provider is bound in this design, and what it holds there.
            let holders: Vec<(String, Vec<String>)> = self
                .stores
                .iter()
                .filter(|s| s.provider == pname)
                .map(|s| (s.binding.clone(), s.placed.clone()))
                .chain(self.providers.iter().filter(|p| p.provider == pname && p.role.starts_with("required")).map(|p| (p.binding.clone(), Vec::new())))
                .collect();
            for m in &r.members {
                let Member::Claim(c) = m else {
                    self.errors.push(err(r.span, &decl, "a reopening adds guarantees only, for now"));
                    continue;
                };
                let Some(body) = &c.body else { continue };
                let body = qualify_fields(body, &boundaries);
                let mentioned = names_in(&body);
                let holder = holders.iter().find(|(_, placed)| placed.iter().any(|f| mentioned.contains(f)));
                let Some((binding, _)) = holder else {
                    let held: Vec<String> = holders.iter().map(|(b, p)| format!("`{b}` (holding {})", list_or_nothing(p))).collect();
                    self.note(NoteKind::Finding, c.span, format!(
                        "`{}`, added by this team to {pname} (version {}), is not checked in this design: {pname} holds none of the state it mentions here{}",
                        c.name.text,
                        r.version,
                        if held.is_empty() { "; it is not bound at all".to_string() } else { format!(" (it is bound as {})", held.join(", ")) }
                    ));
                    continue;
                };
                // `@ after process-restarts`: the step that performs this provider's restart here.
                let step = self.restart_step_of(binding);
                let body = match (&body.kind, step) {
                    (ExprKind::At { expr, context }, Some(step)) if after_of(context).as_deref() == Some("process-restarts") => ex(
                        ExprKind::At { expr: expr.clone(), context: Box::new(apply_e("after", vec![name_e(&step, context.span)], context.span)) },
                        body.span,
                    ),
                    _ => body,
                };
                if let Some(l) = loaded {
                    if l != r.version {
                        self.note(NoteKind::Finding, c.span, format!(
                            "`{}` was added by this team to {pname} version {}; the library loaded is version {l}, and nothing establishes it there",
                            c.name.text, r.version
                        ));
                    }
                }
                self.claims.insert(c.name.text.clone(), ClaimOwner::Asserted { provider: pname.clone(), version: r.version, binding: binding.clone(), loaded });
                self.members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: c.name.clone(), body: Some(body), by: vec![], span: c.span }));
            }
        }
    }

    /// The flat step in which the store at `binding` restarts.
    fn restart_step_of(&self, binding: &str) -> Option<String> {
        for (name, role) in &self.steps {
            match role {
                StepRole::Restart { parts, .. } if parts.iter().any(|p| p.starts_with(&format!("`{binding}` "))) => return Some(name.clone()),
                StepRole::Provider(pa) if pa.binding == binding && pa.action == "process-restarts" => return Some(name.clone()),
                _ => {}
            }
        }
        None
    }

    /// Placeholders at the top of a library file this design uses: recorded, never silent.
    fn library_placeholders(&mut self) {
        let lib = self.lib;
        let mut used: BTreeSet<usize> = BTreeSet::new();
        for p in &self.providers {
            if let Some((_, i)) = lib.providers.get(&p.provider) {
                used.insert(*i);
            }
        }
        let _ = self.requires;
        for i in used {
            if i == 0 {
                continue;
            }
            let path = lib.paths[i].clone();
            let file = path.rsplit('/').next().unwrap_or(&path).to_string();
            let spec = lib_spec(lib, i);
            for item in &spec.items {
                if let Item::Placeholder(p) = item {
                    self.note(NoteKind::NotYetExpressible, p.span, format!("in library file {file}: <placeholder: {}>", p.text));
                }
            }
        }
    }
}

fn lib_spec<'a>(lib: &Lib<'a>, i: usize) -> &'a Spec {
    lib.specs[i]
}

fn list_or_nothing(xs: &[String]) -> String {
    if xs.is_empty() {
        "nothing placed there".into()
    } else {
        crate::system::and_list(&xs.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>())
    }
}

fn conj(mut es: Vec<Expr>) -> Option<Expr> {
    if es.is_empty() {
        return None;
    }
    let mut acc = es.remove(0);
    for e in es {
        acc = bin(BinaryOp::And, acc, e);
    }
    Some(acc)
}

fn after_of(context: &Expr) -> Option<String> {
    match &context.kind {
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "after") && args.len() == 1 => head_name(&args[0].value).map(str::to_string),
        _ => None,
    }
}

fn has_after(e: &Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| {
        if let ExprKind::At { context, .. } = &x.kind {
            if after_of(context).is_some() {
                found = true;
            }
        }
    });
    found
}

fn has_placeholder(e: &Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| found |= matches!(x.kind, ExprKind::Placeholder(_)));
    found
}

fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    for c in e.children() {
        walk(c, f);
    }
}

fn qualify_type(t: &TypeExpr, b: &HashSet<String>) -> TypeExpr {
    TypeExpr { name: t.name.clone(), args: t.args.iter().map(|a| qualify_fields(a, b)).collect(), labelled: t.labelled.iter().map(|(l, a)| (l.clone(), qualify_fields(a, b))).collect(), maybe: t.maybe, to: t.to.clone(), span: t.span }
}

fn qualify_param(p: &Param, b: &HashSet<String>) -> Param {
    Param { name: p.name.clone(), ty: p.ty.as_ref().map(|t| qualify_type(t, b)) }
}

fn qualify_state(s: &State, b: &HashSet<String>) -> State {
    State {
        ghost: s.ghost,
        store: s.store.clone(),
        start: s.start.as_ref().map(|v| qualify_fields(v, b)),
        name: s.name.clone(),
        params: s.params.as_ref().map(|ps| ps.iter().map(|p| qualify_param(p, b)).collect()),
        result: s.result.as_ref().map(|t| qualify_type(t, b)),
        span: s.span,
    }
}
