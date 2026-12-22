//! Composition of a spec's own components (decided 2026-12-12): a composition is a component
//! made of components, providers left as parameters, and a deployment supplies the providers.
//!
//! ```text
//! component PaymentSystem(requests : Channel(Request), ..., dedup : Dedup, max-tries : Natural)
//!   satisfies Bank(postings, ...)
//!   desk   = PaymentDesk(requests: requests, replies: replies, timer: timer, ...)
//!   server = PaymentServer(requests: requests, replies: replies, ledger: ledger, ...)
//! end
//! deploy
//!   ledger-db = TransactionalStore
//!   dedup-db  = ledger-db | VolatileStore
//!   system = PaymentSystem(requests: LossyChannel(Request, duplicates: false | true), ...)
//! end
//! ```
//!
//! Every instance (each component the composition holds, each provider the deployment binds)
//! becomes part of ONE flat component, which the elaborator and the explorer read as they read
//! any component. One instance of each; each point of the design space is its own flat component.
//!
//! The rules, from PRIN-10 (I/O automata: everything that happens is an event of exactly one
//! component) and METHOD-6 (provider faults fire on their own):
//!
//! * **Outputs are their owner's events.** `requests.append(pay(p))` in an action's `then` is an
//!   output of that action's component; the instance `requests` is bound to takes part as
//!   receiver, in the same step, through its own action `append`. A receiver cannot block an
//!   output: where its `when` does not hold, it ignores the input, and the step says so.
//! * **`with x.y(...)` takes part in another component's output.** `action hear(p, a) with
//!   replies.deliver(answered(p, a))` joins every `deliver` of the instance `replies` is bound to
//!   whose message has that shape; where `hear`'s `when` does not hold, the desk ignores it (an
//!   ignored input, a step of its own in the ledger). The deliver happens either way.
//! * **A provider's actions that no component outputs into fire on their own**, whenever their
//!   guards hold: a channel's `deliver`, `duplicate` and `lose`, a timer's `fires`, a store's
//!   restart. Nothing has to wire them in.
//! * **State declared through a store** (`state scratch.step(p) : Step = idle`) is placed in the
//!   store instance the parameter is bound to. The store's own actions say what happens to it: a
//!   restart written `every s. held(s) := none` (provisional form, 2026-12-12) puts every placed
//!   value back to its start value. A store action whose effect is a placeholder is read as no
//!   effect, never as code, and every verdict whose run takes it rests on it (PRIN-11).
//! * **Logs read by a claim.** A contract parameter typed as a log (`postings :
//!   AppendLog(Posting)`) is, in the contract's guarantees, the sequence of `append` events the
//!   instance bound to it has taken part in, in order (PRIN-9: what an outsider sees; PRIN-10:
//!   each append is its own event). The composition keeps it as `X.contents`.
//! * **A provider nothing takes part in is not run.** Where no component receives any of a
//!   provider's actions, none of its guarantees can be checked, and its inputs cannot be refused
//!   (PRIN-10), its own steps cannot change anything a claim or another component reads: its
//!   model is left out (cone of influence) and the ledger says so. Its appends are still kept.
//! * **Several events in one step.** An action's effects, the inputs its outputs cause, and the
//!   receivers of an event happen in one step, in that order. A later part that reads state an
//!   earlier part of the same step writes is not yet supported, and is reported.
//! * **Settings are fixed per design.** A parameter given a value (`max-tries: 2`, `dedup: off |
//!   keep-for(8)`) is that value in each design; a `match` on it, or a guard comparing it with a
//!   pattern (`dedup = keep-for(n)`, which binds `n`), is decided when the design is flattened.

use super::call::{assign, LogInstance, is_scope_value};
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// The scope's largest number, as the flat component names it: the explorer reads it as its
/// number bound (2026-12-13; internal, never written in a spec).
pub const NUMBERS: &str = "$numbers";

/// What a queue says about its delivery (decided 2026-12-13: push and pull are both first class).
pub(crate) const DELIVERY: &str = "a queue states its delivery: `delivery := push` (delivery is the queue's own output; the receiver cannot refuse it) or `delivery := pull` (taking the next message is the consumer's own event, `q.take`) (PRIN-12, 2026-12-13)";

/// The last surface that read the library queue model (`Queue`, `FifoQueue`, `delivery := push |
/// pull`, `q.take`), withdrawn 2026-12-18.
const LIBRARY_QUEUE_SURFACE: u32 = 20261217;

/// The message for a library queue in a file of the current surface.
const LIBRARY_QUEUE_WITHDRAWN: &str = "the library queue (`Queue`, `FifoQueue`, `delivery := push | pull`, `take`) is withdrawn (decided 2026-12-18): use the core `queue(T, capacity := bounded(n))` (or `capacity := unbounded`), its slots typed `Incoming(T)` and `Outgoing(T)`; a reader takes with `on q.receive` or looks with `match q.try-receive` (working name). A queue that loses or delivers again is a library process placed between core queues. A file written before 2026-12-18 says so with `-- (surface: 2026-12-17)`";

/// The members of a composite naming the ends it offers as a connection (provisional,
/// 2026-12-17: the decided words "the sending end and the receiving end"; see
/// `frontier/increments/provisional-names.md`).
const OFFERS_SENDING: &str = "sending-end";
const OFFERS_RECEIVING: &str = "receiving-end";

/// The error for an `asserts` whose body is a placeholder (decided 2026-12-13).
pub(crate) const PLACEHOLDER_ASSERTS: &str =
    "this `asserts` says nothing the tool can use: its body is a placeholder. Write the claim (`never(a)` for an action that never happens), or make it a comment";

/// Is this spec a composition of its own components (a component holding instances)?
pub fn is_system_form(spec: &Spec) -> bool {
    spec.items.iter().any(|i| matches!(i, Item::Component(c) if c.members.iter().any(|m| matches!(m, Member::Instance(_)))))
}

/// A fault of a store that lands writes, read from its library text by shape (store 4).
#[derive(Clone, Copy, Debug)]
enum StoreFault {
    /// `when pending(s) <> none then pending(s) := none` (`write-fails`).
    DropsPending,
    /// `when pending(s) <> none then landed(s) := some(v), pending(s) := none` (`tears`).
    Tears,
    /// `when landed(s) <> none then landed(s) := none` (`disk-loses`).
    LosesLanded,
}

fn store_fault(a: &Action) -> Option<StoreFault> {
    let shown: Vec<String> = a.guard.iter().map(printer::expr).collect();
    let effects: Vec<String> = a.effect_list().iter().map(printer::effect).collect();
    let [s] = a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>()[..] else {
        let [s, v] = a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>()[..] else { return None };
        return (shown == [format!("pending({s}) != none")] && effects == [format!("landed({s}) := some({v})"), format!("pending({s}) := none")]).then_some(StoreFault::Tears);
    };
    if shown == [format!("pending({s}) != none")] && effects == [format!("pending({s}) := none")] {
        return Some(StoreFault::DropsPending);
    }
    if shown == [format!("landed({s}) != none")] && effects == [format!("landed({s}) := none")] {
        return Some(StoreFault::LosesLanded);
    }
    None
}

/// Effects that change nothing and cause nothing, on every path: `()`, or a `match` whose arms
/// are all such.
fn ignores_everything(effects: &[Effect]) -> bool {
    !effects.is_empty()
        && effects.iter().all(|e| match e {
            Effect::Nothing(_) => true,
            Effect::Match(m) => m.arms.iter().all(|a| ignores_everything(&a.effects)),
            _ => false,
        })
}

/// `Sequence(Event(T))`: `T`.
fn sequence_message(t: &TypeExpr) -> Option<String> {
    if t.name.text != "Sequence" {
        return None;
    }
    let [Expr { kind: ExprKind::Apply { function, args }, .. }] = t.args.as_slice() else { return None };
    if head_name(function) != Some("Event") {
        return None;
    }
    match args.as_slice() {
        [Arg { value: Expr { kind: ExprKind::Name(m), .. }, .. }] => Some(m.clone()),
        _ => None,
    }
}

/// The label that placed an instance on a host, withdrawn (decided 2026-12-16 and 2026-12-17,
/// question 2): placement is a library function at the deployment. Read only to say so.
const WITHDRAWN_PLACEMENT_LABEL: &str = "fails-with";

static BEFORE_THE_TODO_RULE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Read library models as they were read before the rule that a library model containing a
/// `todo` is an error (decided 2026-12-18): only for the dated fixtures written before it (race
/// gallery 01 and 04 on Kafka-3-7-1 version 2, 2026-12-12), whose ground truth stands, as
/// allium-pkg's `seed_published_before_the_placeholder_rule` does for publishing. For the whole
/// process, from the call on.
pub fn models_before_the_todo_rule() {
    BEFORE_THE_TODO_RULE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// `todo`, or `todo(...)` with its note, in a printed member (the surface's spelling of "not yet
/// written", decided 2026-12-18), as written, where there is one.
fn todo_call(t: &str) -> Option<String> {
    let ident = |ch: char| ch.is_alphanumeric() || ch == '-' || ch == '_';
    let mut from = 0;
    while let Some(k) = t[from..].find("todo") {
        let at = from + k;
        let after = t[at + 4..].chars().next();
        if t[..at].chars().next_back().is_none_or(|ch| !ident(ch)) && after.is_none_or(|ch| !ident(ch)) {
            if after != Some('(') {
                return Some("todo".to_string());
            }
            let mut depth = 0usize;
            for (j, ch) in t[at..].char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            return Some(t[at..at + j + 1].to_string());
                        }
                    }
                    _ => {}
                }
            }
            return Some(t[at..].to_string());
        }
        from = at + 4;
    }
    None
}

/// The message for the withdrawn label.
fn withdrawn_placement(call: &Expr) -> String {
    format!(
        "`{WITHDRAWN_PLACEMENT_LABEL} :=` is withdrawn (decided 2026-12-16 and 2026-12-17, question 2): a component does not take its host as a parameter; place it with the library function, `{} |> fails-with(host)` (spelling provisional), and give the component `satisfies Crashable` with an `on crash` saying what a crash does to it",
        head_name(call).unwrap_or("...")
    )
}

/// The withdrawn placement label among a call's arguments, if written.
fn withdrawn_label(call: &Expr) -> Option<&Arg> {
    call_args(call).into_iter().find(|a| a.label.as_deref() == Some(WITHDRAWN_PLACEMENT_LABEL))
}

/// A member wired to another instance by a library function at the deployment (decided
/// 2026-12-16 and 2026-12-17, question 2): `DurableStore |> fails-with(desk-machine)`. Read from
/// the library, by no name: the function's body applies a library component to the function's
/// arguments, and each handler of that component (`on host.crashes () -> member.crash`) says that
/// in the step the other instance's event happens, the member takes its own input.
#[derive(Clone, Debug)]
struct Wiring {
    /// The function applied, as written (`fails-with`).
    function: String,
    /// The library component its body applies (`FailsWith`).
    component: String,
    member: String,
    /// The instance whose event drives the member (`desk-machine`).
    host: String,
    /// Its event (`crashes`).
    event: String,
    /// The member's input, taken in the same step (`crash`).
    input: String,
    /// What the input is given, where the library passes a value (`member.crash(stopped)`: the
    /// kind of crash, decided 2026-12-18; the member's `on crash` may match on it).
    arg: Option<Expr>,
    /// What the input does to the member's readiness, as the contract declaring it says
    /// (`on crash stops`, `on recover starts`; 2026-12-18, R2 downtime). Read by no name.
    readiness: Option<Readiness>,
}

/// An opt-in bound on how long a member takes to restart (decided 2026-12-18): its starting
/// input comes within `bound` of `instance`'s `event` (a clock's `ticks`) after it stopped. An
/// assumption: the tool holds back that event while the member has been down `bound` of them.
#[derive(Clone, Debug)]
struct RestartBound {
    member: String,
    instance: String,
    event: String,
    bound: Expr,
    /// As written in the contract, for the ledger (`within(clock.ticks, bound)`).
    written: String,
    /// The contract stating it (`RestartsWithin`).
    contract: String,
}

/// An assumption the ledger re-checks a claim without (decided 2026-12-18, R1), read by the
/// composition while it builds the variant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dropped {
    /// The members placed on this host stop together with it: without it, each may also stop
    /// on its own, in a step of its own (and start again on its own, where it can).
    Together(String),
    /// The opt-in restart bound of this member.
    RestartBound(String),
    /// A written `asserts` narrowing a provider's model (`never(a)`, `never(a) when c`): the
    /// binding and the assertion (`AgreeingClock.gains-nothing`).
    Narrowing(String, String),
}

thread_local! {
    /// The assumption dropped while composing a variant, if any ([`with_dropped`]).
    static DROPPED: std::cell::RefCell<Option<Dropped>> = const { std::cell::RefCell::new(None) };
}

/// Compose with `d` dropped (R1: a claim is re-checked without each assumption it rests on).
pub fn with_dropped<T>(d: Option<Dropped>, f: impl FnOnce() -> T) -> T {
    let before = DROPPED.with(|x| x.replace(d));
    let out = f();
    DROPPED.with(|x| *x.borrow_mut() = before);
    out
}

fn dropped() -> Option<Dropped> {
    DROPPED.with(|x| x.borrow().clone())
}

/// The assumption dropped on this thread, if any: a helper thread building the same variant sets
/// it again ([`with_dropped`]).
pub fn current_dropped() -> Option<Dropped> {
    dropped()
}

/// `X |> f(a)` (or `f(a, X)`) where `f` is a library definition: the value placed, the
/// definition, and its other arguments in order.
struct Placed<'a> {
    member: &'a Expr,
    def: &'a Definition,
    args: Vec<&'a Arg>,
}

/// Where a placement's other arguments are resolved: the deployment, or a composition's own
/// parameters and the providers it binds itself.
enum HostCtx<'b> {
    Deployment { path: String },
    Composition { args: &'b BTreeMap<String, Bound>, siblings: &'b BTreeMap<String, Bound> },
}

/// What a parameter of an instance is bound to in one design.
#[derive(Clone, Debug)]
enum Bound {
    /// Another instance: a provider or a component of the composition.
    Inst(String),
    /// A value: a setting (`off`, `keep-for(8)`, `2`, `true`).
    Value(Expr),
    /// A type (`LossyChannel(T : Type, ...)` given `Request`).
    Type(String),
    /// A placeholder written where an argument goes.
    Placeholder(String),
}

/// What an instance is, for the flattening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// A component of the composition, written in the spec.
    User,
    /// A provider whose model runs.
    Model,
    /// A store: state is placed in it; its restarts act on what is placed.
    Store,
    /// A provider nothing takes part in: not run (cone of influence).
    NotRun,
    /// A queue between components (library `queue`, PRIN-12), run as the tool's own model.
    Queue,
}

/// A queue's capacity and full policy, as bound.
#[derive(Clone, Debug, PartialEq, Eq)]
struct QueueShape {
    message: String,
    /// `None` for `unbounded`.
    capacity: Option<u64>,
    full: String,
    /// Pull delivery (decided 2026-12-13): taking the next message is the consumer's own event,
    /// `q.take`; the queue delivers only what was asked for. Push: delivery is the queue's own
    /// output, which the receiver cannot refuse.
    pull: bool,
    /// The core queue (2026-12-17): perfect, first in first out; full, it takes nothing more (a
    /// send waits for room); its reader's event is `receive`.
    core: bool,
}

impl QueueShape {
    /// Capacity 0 with pull delivery: a rendezvous (CSP's synchronous channel). A send happens
    /// only together with a take the consumer has made, and waits for one otherwise.
    fn rendezvous(&self) -> bool {
        self.pull && self.capacity == Some(0) && !self.core
    }
}

#[derive(Clone, Debug)]
struct Inst<'a> {
    name: String,
    comp: &'a Component,
    /// The library and version it comes from, where the library states one.
    library: Option<(String, u32)>,
    /// Written in this spec (not a library's).
    local: bool,
    args: BTreeMap<String, Bound>,
    kind: Kind,
    /// The component it was bound as, where that extends the provider whose model runs
    /// (`SteadyMemory extends Memory`), and every extension between them, outermost first: their
    /// `asserts` narrow what is known about the provider, and what they `satisfies` it satisfies.
    exts: Vec<&'a Component>,
}

impl Inst<'_> {
    fn describe(&self) -> String {
        if self.comp.name.text == super::CORE_QUEUE && self.library.is_none() && !self.local {
            return "the core queue".to_string();
        }
        match (&self.library, self.local) {
            (_, true) => format!("{} (written in this spec)", self.comp.name.text),
            (Some((l, v)), _) => format!("{} (library {l}, version {v})", self.comp.name.text),
            (None, false) => format!("{} (a library with no version stated)", self.comp.name.text),
        }
    }

    fn action(&self, name: &str) -> Option<&Action> {
        self.comp.members.iter().find_map(|m| match m {
            Member::Action(a) if a.name.text == name => Some(a),
            _ => None,
        })
    }

    fn states(&self) -> impl Iterator<Item = &State> {
        self.comp.members.iter().filter_map(|m| match m {
            Member::State(s) => Some(s),
            _ => None,
        })
    }
}

/// One choice point of the design space: a binding with alternatives, or `a | b` in an argument.
#[derive(Clone, Debug)]
struct Axis {
    /// `dedup-db`, `requests.duplicates`, `dedup`.
    name: String,
    alternatives: Vec<Expr>,
}

/// A part of one step: guards, state changes, and what to call it.
#[derive(Clone, Debug, Default)]
struct Piece {
    params: Vec<Param>,
    guards: Vec<Expr>,
    effects: Vec<Effect>,
    labels: Vec<String>,
    placeholders: Vec<String>,
    ignored: Vec<String>,
    /// The state each part of the step reads and writes, for the check that no later part reads
    /// what an earlier part writes.
    reads: BTreeSet<String>,
    writes: BTreeSet<String>,
    /// Messages appended to each kept log, in order.
    appended: Vec<(String, Expr)>,
    /// The instances taking part.
    parts: BTreeSet<String>,
    /// A `()` arm was taken: where this is an input's handler, the input is ignored.
    nothing: bool,
    /// Conditions under which a send can complete, each with the queue it waits on: a send on a
    /// pull rendezvous waits for the consumer's take (PRIN-12, decided 2026-12-13). Kept apart
    /// from `guards` so they come last in the step's guard, and the explorer can tell a step
    /// that waits only for a taker from one whose own guard is false.
    waits: Vec<(Expr, Trailing)>,
}

impl Piece {
    /// This piece followed by `next`, another component's part of the same step, caused by this
    /// one: `next` happens after it, so where `next` reads state this piece writes, it reads the
    /// value this piece leaves (each such read is replaced by that value, in terms of the state
    /// before the step).
    fn then(&self, next: &Piece, decl: &str, span: Span) -> Result<Piece, ElabError> {
        let clash: BTreeSet<String> = next.reads.intersection(&self.writes).cloned().collect();
        if clash.is_empty() {
            return Ok(self.join(next));
        }
        let changes: Vec<&Effect> = self.effects.iter().filter(|e| effect_head(e).is_some_and(|h| clash.contains(h))).collect();
        if changes.iter().any(|e| !matches!(e, Effect::Assign { .. } | Effect::Becomes { .. } | Effect::Every { .. })) {
            return Err(err(span, decl, format!(
                "one step here reads {} after an earlier part of the same step changes it in a way not yet followed",
                clash.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")
            )));
        }
        let after = |e: &Expr| value_after(e, &changes, &clash);
        let mut moved = next.clone();
        moved.guards = next.guards.iter().map(after).collect();
        moved.waits = next.waits.iter().map(|(g, q)| (after(g), q.clone())).collect();
        moved.effects = next.effects.iter().map(|e| effect_after(e, &changes, &clash)).collect();
        moved.appended = next.appended.iter().map(|(l, m)| (l.clone(), after(m))).collect();
        Ok(self.join(&moved))
    }

    /// The changes this piece makes to the states in `clash`, for reading after it; an error
    /// where one is not a change of state this reading follows.
    fn changes_to(&self, clash: &BTreeSet<String>, decl: &str, span: Span) -> Result<Vec<&Effect>, ElabError> {
        let changes: Vec<&Effect> = self.effects.iter().filter(|e| effect_head(e).is_some_and(|h| clash.contains(h))).collect();
        if changes.iter().any(|e| !matches!(e, Effect::Assign { .. } | Effect::Becomes { .. } | Effect::Every { .. })) {
            return Err(err(span, decl, format!(
                "one step here reads {} after an earlier part of the same step changes it in a way not yet followed",
                clash.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")
            )));
        }
        Ok(changes)
    }

    /// `e`, a later effect of the same step reading `reads`, with each read of a state this
    /// piece changes replaced by the value it leaves (effects in order, decided 2026-12-16).
    fn effect_after_parts(&self, e: &Effect, reads: &BTreeSet<String>, decl: &str) -> Result<Effect, ElabError> {
        let clash: BTreeSet<String> = reads.intersection(&self.writes).cloned().collect();
        if clash.is_empty() {
            return Ok(e.clone());
        }
        let changes = self.changes_to(&clash, decl, Span::default())?;
        Ok(effect_after(e, &changes, &clash))
    }

    /// A `()` arm was taken and the piece does nothing else: no change, no send, no append. A step
    /// that takes a `()` arm in one nested match and acts in another is not "ignored" (cold review
    /// of 14, round 2: "india ignores it" on a step where India stored and sent).
    fn changes_nothing(&self) -> bool {
        self.nothing && self.effects.is_empty() && self.appended.is_empty() && self.writes.is_empty()
    }

    /// This piece followed by `next`, a later part of the same action that does not read what
    /// this piece writes (see [`Piece::then`]).
    fn join(&self, next: &Piece) -> Piece {
        let mut p = self.clone();
        p.params.extend(next.params.iter().cloned());
        p.guards.extend(next.guards.iter().cloned());
        p.effects.extend(next.effects.iter().cloned());
        p.labels.extend(next.labels.iter().cloned());
        p.placeholders.extend(next.placeholders.iter().cloned());
        p.ignored.extend(next.ignored.iter().cloned());
        p.reads.extend(next.reads.iter().cloned());
        p.writes.extend(next.writes.iter().cloned());
        p.appended.extend(next.appended.iter().cloned());
        p.parts.extend(next.parts.iter().cloned());
        p.nothing |= next.nothing;
        p.waits.extend(next.waits.iter().cloned());
        p
    }
}

/// What a pattern binds to parts of a value, and the (part, sub-pattern) pairs left to the step.
type PartialMatch = (HashMap<String, Expr>, Vec<(Expr, Expr)>);

/// Does `e` hold an output's content marked `$sent(...)` anywhere?
fn has_sent(e: &Expr) -> bool {
    head_name(e) == Some("$sent") || e.children().into_iter().any(has_sent)
}

/// The state an effect changes: the head of its target.
fn effect_head(e: &Effect) -> Option<&str> {
    match e {
        Effect::Assign { target, .. } | Effect::Becomes { target, .. } => head_name(target),
        Effect::Every { effect, .. } => effect_head(effect),
        _ => None,
    }
}

/// `e` read after `changes` (in order, each in terms of the state before them): every read of a
/// state in `changed` is replaced by the value the changes leave it with.
fn value_after(e: &Expr, changes: &[&Effect], changed: &BTreeSet<String>) -> Expr {
    let read = |name: &str, args: Vec<Expr>, span: Span| -> Expr {
        let mut v = if args.is_empty() { name_e(name, span) } else { apply_e(name, args.clone(), span) };
        for c in changes {
            let (binders, target, value) = match c {
                Effect::Assign { target, value } | Effect::Becomes { target, value } => (Vec::new(), target, value),
                Effect::Every { binders, effect } => match &**effect {
                    Effect::Assign { target, value } | Effect::Becomes { target, value } => (binders.iter().map(|b| b.name.text.clone()).collect(), target, value),
                    _ => continue,
                },
                _ => continue,
            };
            if head_name(target) != Some(name) {
                continue;
            }
            let keys: Vec<Expr> = call_args(target).iter().map(|a| a.value.clone()).collect();
            // A key that is an `every` binder matches any argument; the rest must be equal.
            let mut sub: HashMap<String, Expr> = HashMap::new();
            let mut conds = Vec::new();
            for (k, a) in keys.iter().zip(&args) {
                match &k.kind {
                    ExprKind::Name(n) if binders.contains(n) => {
                        sub.insert(n.clone(), a.clone());
                    }
                    _ => conds.push(bin(BinaryOp::Eq, a.clone(), k.clone())),
                }
            }
            let f = |n: &str| sub.get(n).cloned();
            let new = map_names(value, &mut Vec::new(), &f);
            v = match conj(conds) {
                None => new,
                Some(c) => ex(
                    ExprKind::Match {
                        scrutinee: Box::new(c),
                        arms: vec![ExprArm { pattern: name_e("true", span), body: new }, ExprArm { pattern: name_e("false", span), body: v }],
                    },
                    span,
                ),
            };
        }
        v
    };
    fn walk(e: &Expr, changed: &BTreeSet<String>, read: &dyn Fn(&str, Vec<Expr>, Span) -> Expr) -> Expr {
        match &e.kind {
            ExprKind::Name(n) if changed.contains(n) => read(n, Vec::new(), e.span),
            ExprKind::Apply { function, .. } if head_name(function) == Some("$sent") => e.clone(),
            ExprKind::Apply { function, args } if head_name(function).is_some_and(|h| changed.contains(h)) => {
                let args = args.iter().map(|a| walk(&a.value, changed, read)).collect();
                read(head_name(function).unwrap(), args, e.span)
            }
            _ => e.map_children(&mut |c| walk(c, changed, read)),
        }
    }
    walk(e, changed, &read)
}

/// An effect of a later part of a step, its reads taken after `changes` (its targets keep their
/// heads; their arguments are reads).
fn effect_after(e: &Effect, changes: &[&Effect], changed: &BTreeSet<String>) -> Effect {
    let after = |x: &Expr| value_after(x, changes, changed);
    let target_after = |t: &Expr| match &t.kind {
        ExprKind::Apply { function, args } => ex(ExprKind::Apply { function: function.clone(), args: args.iter().map(|a| Arg { label: a.label.clone(), value: after(&a.value) }).collect() }, t.span),
        _ => t.clone(),
    };
    match e {
        Effect::Assign { target, value } => Effect::Assign { target: target_after(target), value: after(value) },
        Effect::Becomes { target, value } => Effect::Becomes { target: target_after(target), value: after(value) },
        Effect::Every { binders, effect } => Effect::Every { binders: binders.clone(), effect: Box::new(effect_after(effect, changes, changed)) },
        Effect::Bare(x) => Effect::Bare(after(x)),
        other => other.clone(),
    }
}

/// Every combination of one piece from each list, in order.
fn product(lists: Vec<Vec<Piece>>, decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
    let mut out = vec![Piece::default()];
    for list in lists {
        let mut next = Vec::new();
        for a in &out {
            for b in &list {
                next.push(a.then(b, decl, span)?);
            }
        }
        out = next;
    }
    Ok(out)
}

pub fn compose(spec: &Spec, libs: &[LibraryFile]) -> Result<Vec<Composition>, Errs> {
    let mut errors = Vec::new();
    let lib = Lib::new(spec, libs, &mut errors);
    errors.extend(contracts::privacy_errors(spec, &lib));
    // The spec's own components: those it composes, and providers written locally.
    let local: HashMap<String, &Component> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component => Some((c.name.text.clone(), c)),
            _ => None,
        })
        .collect();
    let deploys: Vec<&Deploy> = spec.items.iter().filter_map(|i| match i { Item::Deploy(d) => Some(d), _ => None }).collect();
    let [deploy] = deploys.as_slice() else {
        errors.push(ElabError::at(Span::default(), None, "the spec needs exactly one `deploy`, calling the composition"));
        return Err(errors);
    };
    let mut bindings: Vec<(&Name, &[Expr], Span)> = Vec::new();
    let mut notes = Vec::new();
    for m in &deploy.members {
        match m {
            DeployMember::Binding(b) if b.names.len() == 1 => bindings.push((&b.names[0], &b.alternatives, b.span)),
            DeployMember::Binding(b) => errors.push(err(b.span, "the deployment", "a deployment binds one name at a time")),
            DeployMember::Placeholder(p) => notes.push((NoteKind::NotYetExpressible, p.span, format!("<placeholder: {}>", p.text))),
            DeployMember::Claim(c) => notes.push((NoteKind::NotElaborated, c.span, format!("guarantee `{}` at the deployment: not yet checked", c.name.text))),
        }
    }
    let is_composition = |n: &str| local.get(n).is_some_and(|c| c.members.iter().any(|m| matches!(m, Member::Instance(_))));
    let calls: Vec<usize> = (0..bindings.len()).filter(|i| bindings[*i].1.iter().any(|a| head_name(a).is_some_and(is_composition))).collect();
    let [call] = calls.as_slice() else {
        errors.push(err(deploy.span, "the deployment", "the deployment calls one composition (a component holding instances of components) once"));
        return Err(errors);
    };
    let (sys_name, sys_alts, sys_span) = bindings[*call];
    if sys_alts.len() != 1 {
        errors.push(err(sys_span, "the deployment", format!("`{}` has alternatives; give the design choices as alternatives of its arguments", sys_name.text)));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let sys_call = &sys_alts[0];
    let comp = local[head_name(sys_call).unwrap()];
    // The design space.
    let mut axes: Vec<Axis> = Vec::new();
    let mut seen = HashSet::new();
    collect_axes(sys_call, &sys_name.text, true, &bindings, &mut axes, &mut seen);
    let mut points: Vec<Vec<usize>> = vec![vec![]];
    for a in &axes {
        points = points.iter().flat_map(|p| (0..a.alternatives.len()).map(move |j| { let mut q = p.clone(); q.push(j); q })).collect();
    }
    let mut out = Vec::new();
    for point in &points {
        let mut d = Design::new(spec, &lib, &local, &bindings, &axes, point, comp, sys_name.text.clone());
        d.notes.extend(notes.iter().cloned());
        d.run(sys_call);
        if !d.errors.is_empty() {
            errors.extend(d.errors);
            break;
        }
        out.push(d.finish());
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(out)
}

/// Every choice point an expression reaches: bindings with alternatives (by name) and `a | b`
/// written in an argument (by the path of parameter names that leads to it).
fn collect_axes(e: &Expr, path: &str, top: bool, binds: &[(&Name, &[Expr], Span)], axes: &mut Vec<Axis>, seen: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Name(n) => {
            if let Some((b, alts, _)) = binds.iter().find(|(b, _, _)| &b.text == n) {
                if seen.insert(b.text.clone()) {
                    if alts.len() > 1 {
                        axes.push(Axis { name: b.text.clone(), alternatives: alts.to_vec() });
                    }
                    for a in alts.iter() {
                        collect_axes(a, &b.text, false, binds, axes, seen);
                    }
                }
            }
        }
        ExprKind::Choice(alts) => {
            axes.push(Axis { name: path.to_string(), alternatives: alts.clone() });
            for a in alts {
                collect_axes(a, path, false, binds, axes, seen);
            }
        }
        ExprKind::Apply { args, .. } => {
            for (i, a) in args.iter().enumerate() {
                // A design choice at the top of the composition's call is named by its parameter
                // (`dedup`); one further in, by the path to it (`requests.duplicates`).
                let sub = match (&a.label, top) {
                    (Some(l), true) => l.clone(),
                    (Some(l), false) => format!("{path}.{l}"),
                    (None, _) => format!("{path}.{}", i + 1),
                };
                collect_axes(&a.value, &sub, false, binds, axes, seen);
            }
        }
        _ => {}
    }
}

/// One point of the design space, being flattened.
struct Design<'a> {
    /// The surface the spec was read in (`Spec::surface`): 0 for the current one.
    surface: u32,
    spec: &'a Spec,
    lib: &'a Lib<'a>,
    local: &'a HashMap<String, &'a Component>,
    binds: &'a [(&'a Name, &'a [Expr], Span)],
    axes: &'a [Axis],
    point: &'a [usize],
    comp: &'a Component,
    system: String,
    instances: BTreeMap<String, Inst<'a>>,
    /// Each sum the world declares, by name, and each constructor's sum.
    sums: HashMap<String, Vec<Alternative>>,
    ctor_sum: HashMap<String, String>,
    world_names: HashSet<String>,
    members: Vec<Member>,
    steps: HashMap<String, StepRole>,
    states: HashMap<String, StateRole>,
    claims: HashMap<String, ClaimOwner>,
    claim_texts: HashMap<String, String>,
    notes: Vec<(NoteKind, Span, String)>,
    errors: Errs,
    basis: Basis,
    /// Kept logs: instance → its message type.
    logs: BTreeMap<String, String>,
    /// Logs whose acknowledged view a claim reads: instance → its message type.
    acked: BTreeMap<String, String>,
    /// For each store instance: the flat states placed in it.
    placed: BTreeMap<String, Vec<String>>,
    /// Declared state, by flat name, for restarts.
    declared: HashMap<String, State>,
    contracts: Vec<String>,
    /// Every input handler of the components, resolved to what it comes through.
    handlers: Vec<Handler>,
    /// How many arms have had the names their patterns bind renamed apart (each gets its own
    /// suffix, so that handlers chained into one step never share a name).
    renamed_arms: usize,
    /// Where the action whose body is being read starts: a handler's arms are a `match` with
    /// the handler's own span (2026-12-16), which no written match has.
    body_start: usize,
    /// Stores already reported as bound into several components (FR-08).
    shared_reported: BTreeSet<String>,
    /// Per provider instance: its actions a written `asserts` says never happen
    /// (`asserts never-restarts : never(process-restarts)`): runs that take them are not
    /// explored (decided 2026-12-13: an `asserts` narrows the model).
    narrowed: HashMap<String, BTreeSet<String>>,
    /// `never(a(x...)) when c` (decided 2026-12-13): per instance and action, the names given to
    /// the action's parameters and the condition under which it never happens, in the provider's
    /// own terms.
    narrowed_when: HashMap<(String, String), Vec<NarrowedWhen>>,
    /// Some write to state keyed by a number needs the scope's numbers (`$numbers`).
    needs_numbers: bool,
    /// Each member wired to another instance's event by a library function at the deployment
    /// (`|> fails-with(host)`, decided 2026-12-16 and 2026-12-17).
    wirings: Vec<Wiring>,
    /// Members some wired input stops (2026-12-18, R2): between that input and one that starts
    /// them, they take no steps.
    stoppable: BTreeSet<String>,
    /// Core queues whose ends are all on one machine, with the machine: in its memory, lost when
    /// it crashes (decided 2026-12-18, "where a queue lives follows from its ends").
    lost_with: Vec<(String, String)>,
    /// Opt-in restart bounds (2026-12-18).
    restart_bounds: Vec<RestartBound>,
    /// Queues placed on a link of the world (`queue(...) |> carried-by(world.out-link)`, decided
    /// 2026-12-19, A1): queue, link.
    carried: Vec<(String, String)>,
    /// The deployment's call of the composition, where the world's power cuts are read.
    top: Option<&'a Expr>,
    /// Machines held as identities (`brokers := [world.mumbai-b1, ...]`, A7, 2026-12-19): each is a
    /// value of the type `Machine` in the flat spec.
    identities: BTreeSet<String>,
    /// Instances that stand for fields of a world record (`world.desk-machine`), by name.
    world_insts: BTreeSet<String>,
    /// Constructors of a library's types that the spec also declares: renamed apart in the
    /// library's text (`stopped` becomes `stopped'lib`), so each keeps its own meaning.
    lib_ctor_clash: Vec<String>,
    /// A component's handlers of its own inputs, those of a contract it satisfies (`on crash`
    /// of `Crashable`): taken only where something wires them, never on their own.
    own_inputs: Vec<(String, String, Action)>,
    /// Queues whose `delivered` view a claim reads: queue → message type (2026-12-14).
    delivered: BTreeMap<String, String>,
    /// Merged views (2026-12-14): each kept as one sequence of a sum the tool declares.
    merges: Vec<Merged>,
    /// The second run's copies of the states a two-run claim reads: (copy, original).
    phantoms: Vec<(String, String)>,
    /// Bounded responses whose obligation starts when a condition becomes true (2026-12-13): each
    /// keeps, per obligation, how far its frame has advanced while it waits, in ghost state every
    /// step updates.
    elapsed: Vec<Elapsed>,
    /// Each guarantee a component of the composition makes, as it was flattened: (instance,
    /// contract stating it or "" for the component's own, its name as written, its flat name).
    sources: Vec<(String, String, String, String)>,
    /// The proofs that satisfy `Invariant` (2026-12-12), read against a component of the
    /// composition (2026-12-15), and the promises linked to them.
    proofs: Vec<crate::invariant::ProofSpec>,
    links: Vec<crate::invariant::LinkSpec>,
    /// The composition the deployment calls and every composite inside it (2026-12-17): they
    /// hold instances and make promises, and take no steps of their own.
    composites: BTreeSet<String>,
    /// While a composite's members are instantiated: its parameters, by name, as bound.
    env: Vec<BTreeMap<String, Bound>>,
    /// The ends each composite offers as a connection: the queue whose sending end it hands out,
    /// and the queue whose receiving end (provisional, 2026-12-17).
    ends: HashMap<String, (Option<String>, Option<String>)>,
    /// Core queues whose histories a claim reads: their law is checked (2026-12-17).
    laws: BTreeSet<String>,
}

/// A contract parameter bound to a published view (2026-12-13; read 2026-12-14): the state
/// keeping it, its message type, and the instances whose own events it holds (for the check that
/// a merge shares an order).
#[derive(Clone, Debug)]
struct ViewOf {
    state: String,
    message: String,
    owners: BTreeSet<String>,
    /// As the spec writes it: `requests.sent`.
    shown: String,
}

/// `never(a(x...)) when c`: the names given to the action's parameters, and the condition.
type NarrowedWhen = (Vec<String>, Expr);

/// A merge of views that share one order: kept as one sequence of a sum the tool declares, each
/// source's messages wrapped in its own constructor, appended in the step order.
#[derive(Clone, Debug)]
struct Merged {
    state: String,
    sum: String,
    /// The component whose own events it holds, in that component's order.
    order: String,
    /// Each source: its state, its constructor in the sum, its message type.
    sources: Vec<(String, String, String)>,
}

/// The ghost state of one bounded response whose trigger is a condition: its name, the
/// obligation's binders (typed), the condition under which an obligation waits, the frame's
/// measure, and the bound.
#[derive(Clone, Debug)]
struct Elapsed {
    state: String,
    binders: Vec<Param>,
    waiting: Expr,
    measure: Expr,
    bound: Expr,
}

/// An input handler of a component (`on x.y(patterns) then ...`), resolved: the component, the
/// parameter it comes through, the instance bound there, and the event.
#[derive(Clone, Debug)]
struct Handler {
    comp: String,
    via: String,
    inst: String,
    event: String,
    /// The handler, its `on` written `x.y(patterns)` (a bare `on pay(p)` resolved).
    action: Action,
}

/// An event of a contract, with the types of its arguments.
type Event = (String, Vec<Option<TypeExpr>>);

/// A connection a component holds: its parameter, the instance bound there, the contract it is
/// typed with, and the events of that contract it accepts.
type Connection = (String, String, String, Vec<Event>);

/// A participant's label in a step's name (as against an arm's): `requests.deliver / server`.
const PART: char = '/';

/// The label of a part of a step where a stopped component misses another's event (2026-12-18).
const MISSED: &str = " is down: misses it";

impl<'a> Design<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        spec: &'a Spec,
        lib: &'a Lib<'a>,
        local: &'a HashMap<String, &'a Component>,
        binds: &'a [(&'a Name, &'a [Expr], Span)],
        axes: &'a [Axis],
        point: &'a [usize],
        comp: &'a Component,
        system: String,
    ) -> Design<'a> {
        let mut sums = HashMap::new();
        let mut ctor_sum = HashMap::new();
        let mut world_names = HashSet::new();
        for i in &spec.items {
            if let Item::Member(m) = i {
                match m {
                    Member::Type(t) => {
                        world_names.insert(t.name.text.clone());
                        if let Some(TypeDef::Sum(alts)) = &t.definition {
                            for a in alts {
                                ctor_sum.insert(a.name.text.clone(), t.name.text.clone());
                                world_names.insert(a.name.text.clone());
                            }
                            sums.insert(t.name.text.clone(), alts.clone());
                        }
                    }
                    Member::Given(g) => {
                        world_names.insert(g.name.text.clone());
                    }
                    Member::Definition(d) => {
                        world_names.insert(d.name.text.clone());
                    }
                    Member::Entity(e) => {
                        world_names.insert(e.name.text.clone());
                    }
                    Member::Dimension(d) => {
                        world_names.insert(d.name.text.clone());
                    }
                    _ => {}
                }
            }
        }
        Design {
            surface: spec.surface,
            spec,
            lib,
            local,
            binds,
            axes,
            point,
            comp,
            system,
            instances: BTreeMap::new(),
            sums,
            ctor_sum,
            elapsed: Vec::new(),
            world_names,
            members: Vec::new(),
            steps: HashMap::new(),
            states: HashMap::new(),
            claims: HashMap::new(),
            claim_texts: HashMap::new(),
            notes: Vec::new(),
            errors: Vec::new(),
            basis: Basis::default(),
            logs: BTreeMap::new(),
            acked: BTreeMap::new(),
            placed: BTreeMap::new(),
            declared: HashMap::new(),
            contracts: Vec::new(),
            handlers: Vec::new(),
            renamed_arms: 0,
            body_start: usize::MAX,
            shared_reported: BTreeSet::new(),
            narrowed: HashMap::new(),
            narrowed_when: HashMap::new(),
            needs_numbers: false,
            wirings: Vec::new(),
            stoppable: BTreeSet::new(),
            lost_with: Vec::new(),
            restart_bounds: Vec::new(),
            carried: Vec::new(),
            top: None,
            identities: BTreeSet::new(),
            world_insts: BTreeSet::new(),
            lib_ctor_clash: Vec::new(),
            own_inputs: Vec::new(),
            delivered: BTreeMap::new(),
            merges: Vec::new(),
            phantoms: Vec::new(),
            sources: Vec::new(),
            proofs: Vec::new(),
            links: Vec::new(),
            composites: BTreeSet::new(),
            env: Vec::new(),
            ends: HashMap::new(),
            laws: BTreeSet::new(),
        }
    }

    fn error(&mut self, span: Span, decl: &str, msg: impl Into<String>) {
        self.errors.push(err(span, decl, msg));
    }

    fn note(&mut self, kind: NoteKind, span: Span, text: impl Into<String>) {
        self.notes.push((kind, span, text.into()));
    }

    fn choice(&self) -> Vec<(String, String)> {
        self.axes.iter().zip(self.point).map(|(a, j)| (a.name.clone(), printer::expr(&a.alternatives[*j]))).collect()
    }

    fn chosen(&self, axis: &str) -> Option<&'a Expr> {
        self.axes.iter().position(|a| a.name == axis).map(|i| &self.axes[i].alternatives[self.point[i]])
    }

    fn finish(mut self) -> Composition {
        let choice = self.choice();
        if self.basis.impossible > 0 {
            let span = self.comp.span;
            let n = self.basis.impossible;
            self.notes.push((NoteKind::Assumed, span, format!(
                "{n} combination(s) of arms were not built as steps: their conditions contradict each other on their face (one value equal to two different constructors, or equal and not equal to one), so they can never happen"
            )));
        }
        // The scope's numbers, read by the explorer as its number bound (never chosen per instance).
        if self.needs_numbers {
            let span = self.comp.span;
            self.members.insert(0, Member::Given(Given { name: nm(NUMBERS, span), params: None, result: TypeExpr::named(nm("Natural", span)), narrowed: Vec::new(), where_clause: None, fact: None, span }));
        }
        let logs = self
            .logs
            .iter()
            .map(|(name, message)| LogInstance {
                name: name.clone(),
                provider: self.instances[name].comp.name.text.clone(),
                contents: format!("{name}.contents"),
                views: vec![(name.clone(), message.clone(), None)],
                queues: Vec::new(),
            })
            .collect();
        let providers = self
            .instances
            .values()
            .filter(|i| i.kind != Kind::User)
            .map(|i| ProviderUse {
                local: i.local,
                binding: i.name.clone(),
                provider: i.comp.name.text.clone(),
                library: i.library.clone(),
                contract: i.comp.satisfies.first().map(|s| s.name.text.clone()),
                role: match i.kind {
                    Kind::Store => format!("store `{}`", i.name),
                    Kind::NotRun => format!("`{}`, not run (nothing takes part in its steps)", i.name),
                    _ => format!("`{}`", i.name),
                },
                holds_state: i.kind == Kind::Store,
            })
            .collect();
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
        Composition {
            component: self.comp.name.text.clone(),
            flat: Spec { items, surface: 0 },
            choice,
            steps: self.steps,
            states: self.states,
            claims: self.claims,
            pinned: Vec::new(),
            notes: self.notes,
            providers,
            labels: HashMap::new(),
            strict_types: true,
            logs,
            claim_texts: self.claim_texts,
            contracts: self.contracts,
            proofs: self.proofs,
            links: self.links,
            basis: self.basis,
        }
    }

    fn run(&mut self, call: &'a Expr) {
        self.top = Some(call);
        self.instantiate(call);
        if !self.errors.is_empty() {
            return;
        }
        self.world();
        self.resolve_inputs();
        if !self.errors.is_empty() {
            return;
        }
        self.claims_of_contracts();
        self.pushed_readings();
        self.contracts_state_guarantees();
        self.proofs_of_components();
        self.liveness_reliance();
        if !self.errors.is_empty() {
            return;
        }
        self.library_models_complete();
        self.assumptions_over_arguments();
        if !self.errors.is_empty() {
            return;
        }
        self.decide_kinds();
        self.provider_worlds();
        self.contract_dimension_worlds();
        if !self.errors.is_empty() {
            return;
        }
        self.declared_simplifications();
        self.state();
        self.readiness_states();
        if !self.errors.is_empty() {
            return;
        }
        self.queues();
        if !self.errors.is_empty() {
            return;
        }
        self.events();
        self.power_cuts();
        self.identity_type();
        self.world_dials();
        self.store_steps();
        self.failure_domains();
        self.kept_logs();
        self.elapsed_updates();
        self.provider_notes();
    }

    /// Using a library whose model contains a `todo` is an error, as publishing one is (decided
    /// 2026-12-18, evening tail; question 7 of 2026-12-17 for publishing). Read of what the model
    /// runs: its steps, state and definitions. A placeholder
    /// (`<placeholder: ...>`) is the form a `todo` has until the surface takes `todo`. Read of
    /// each library component the design runs, and of every extension it is bound as; a
    /// component written in the spec is the author's own draft, reported as such elsewhere.
    fn library_models_complete(&mut self) {
        if BEFORE_THE_TODO_RULE.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        let mut reported: BTreeSet<String> = BTreeSet::new();
        let insts: Vec<Inst<'a>> = self.instances.values().cloned().collect();
        for i in insts {
            // A queue runs as the tool's own model, never its library's bodies.
            if self.is_core_queue(&i.name) || i.kind == Kind::Queue {
                continue;
            }
            for c in std::iter::once(i.comp).chain(i.exts.iter().copied()) {
                if self.local.get(&c.name.text).is_some_and(|l| std::ptr::eq(*l, c)) {
                    continue;
                }
                // What runs: steps, state and definitions. A free-standing placeholder among the
                // members (`<placeholder: lives inside its user's process>`) or in a claim is
                // listed as not elaborated, as before (which counts is for the authority).
                let Some((m, text)) = c.members.iter().filter(|m| matches!(m, Member::Action(_) | Member::State(_) | Member::Definition(_) | Member::Supply(_))).find_map(|m| {
                    let t = printer::member(m);
                    let gap = t.find("<placeholder:").map(|at| t[at..].split_inclusive('>').next().unwrap_or("").to_string()).or_else(|| todo_call(&t));
                    gap.map(|g| (m, g.split_whitespace().collect::<Vec<_>>().join(" ")))
                }) else {
                    continue;
                };
                if !reported.insert(c.name.text.clone()) {
                    continue;
                }
                let from = match self.lib.version_of(&c.name.text) {
                    Some((l, v)) => format!("library {l}, version {v}"),
                    None => "a library".to_string(),
                };
                let span = match m {
                    Member::Action(a) => a.span,
                    Member::Claim(k) => k.span,
                    _ => c.span,
                };
                self.error(span, &format!("component `{}` ({from})", c.name.text), format!(
                    "`{}` uses `{}` ({from}), whose model is not complete: it contains `{text}`. Using a library whose model contains a `todo` is an error, as publishing one is (decided 2026-12-18); a placeholder is a `todo` by another spelling",
                    i.name, c.name.text
                ));
            }
        }
    }

    /// Does instance `j` take on `Clock`, through what it satisfies, what those contracts extend,
    /// or what its component extends?
    fn is_clock(&self, j: &str) -> bool {
        let Some(inst) = self.instances.get(j) else { return false };
        let mut todo: Vec<String> = inst.comp.satisfies.iter().map(|t| t.name.text.clone()).collect();
        let mut comps: Vec<&Component> = vec![inst.comp];
        comps.extend(inst.exts.iter().copied());
        for c in &comps {
            todo.extend(c.satisfies.iter().map(|t| t.name.text.clone()));
            for e in &c.extends {
                if let Some((pc, _)) = self.lib.providers.get(&e.text) {
                    todo.extend(pc.satisfies.iter().map(|t| t.name.text.clone()));
                }
            }
        }
        let mut seen = HashSet::new();
        while let Some(k) = todo.pop() {
            if k == "Clock" {
                return true;
            }
            if !seen.insert(k.clone()) {
                continue;
            }
            if let Some((c, _)) = self.lib.contracts.get(&k) {
                todo.extend(c.extends.iter().map(|x| x.text.clone()));
            }
        }
        false
    }

    /// Do the rules of the model of time (decided 2026-12-19, T1 to T7, Q1 to Q8) apply to the file
    /// that declares `comp`? Not to a file dated before they were built (`(surface: 2026-12-19)` or
    /// earlier), which is read as written then.
    /// The cases of the plain sum `ty` as declared in the library file that declares `comp`.
    fn declared_cases(&self, comp: &Component, ty: &str) -> Option<Vec<String>> {
        let k = self.lib.providers.get(&comp.name.text).filter(|(c, _)| std::ptr::eq(*c, comp)).map(|(_, k)| *k)?;
        self.lib.specs.get(k)?.items.iter().find_map(|it| match it {
            Item::Member(Member::Type(t)) if t.name.text == ty => match &t.definition {
                Some(TypeDef::Sum(alts)) => Some(alts.iter().map(|a| a.name.text.clone()).collect::<Vec<_>>()),
                _ => None,
            },
            _ => None,
        })
    }

    /// The cases of `ty` each library instance sending on queue `q` declares, where every
    /// instance that sends on it (every one bound to it other than `receiver`) is a library's
    /// and declares `ty` as a plain sum itself; otherwise nothing, as a sender of the spec's
    /// own may send any case.
    fn cases_sent(&self, q: &str, receiver: &str, ty: &str) -> Vec<(String, String, Vec<String>)> {
        let mut out = Vec::new();
        for i in self.instances.values() {
            if i.name == receiver || i.name == q || !i.args.values().any(|b| matches!(b, Bound::Inst(n) if n == q)) {
                continue;
            }
            let Some(k) = self.lib.providers.get(&i.comp.name.text).filter(|(c, _)| std::ptr::eq(*c, i.comp)).map(|(_, k)| *k) else { return Vec::new() };
            let Some(Some((lib, _))) = self.lib.versions.get(k) else { return Vec::new() };
            match self.declared_cases(i.comp, ty) {
                Some(c) if !i.local => out.push((i.name.clone(), lib.clone(), c)),
                _ => return Vec::new(),
            }
        }
        out
    }

    fn time_rules_apply(&self, comp: &Component) -> bool {
        let i = self.lib.providers.get(&comp.name.text).filter(|(c, _)| std::ptr::eq(*c, comp)).map(|(_, i)| *i).unwrap_or(0);
        let surface = self.lib.specs.get(i).map(|s| s.surface).unwrap_or(0);
        surface == 0 || surface >= allium_surface::parser::TIME_SURFACE
    }

    /// A contract named for a behaviour states that behaviour as a guarantee; one with none is
    /// only a shape, named to promise nothing more (decided 2026-12-18, cold review Q5, after
    /// Lean: `satisfies` is an instance, a contract's guarantees its law fields). The tool cannot
    /// tell from a name what a contract promises, so it says, for every contract the design takes
    /// on, which state no guarantee and which state one only as a placeholder: a reader sees what
    /// `satisfies` checks and what it does not. An input marked `stops` or `starts` states what a
    /// crash or a restart does, and counts as a guarantee (`Crashable`'s, decided the same day).
    fn contracts_state_guarantees(&mut self) {
        let mut names: Vec<String> = Vec::new();
        let mut todo: Vec<String> = self.contracts.clone();
        while let Some(k) = todo.pop() {
            if names.contains(&k) {
                continue;
            }
            let Some((c, _)) = self.lib.contracts.get(&k).copied() else { continue };
            todo.extend(c.extends.iter().map(|x| x.text.clone()));
            names.push(k);
        }
        names.sort();
        let span = self.comp.span;
        for k in names {
            let (c, _) = self.lib.contracts[&k];
            let claims: Vec<&Claim> = c.members.iter().filter_map(|m| match m {
                Member::Claim(x) if matches!(x.kind, ClaimKind::Guarantee | ClaimKind::Guarantees) => Some(x),
                _ => None,
            }).collect();
            let marked = c.members.iter().any(|m| matches!(m, Member::Action(a) if a.is_input() && a.readiness.is_some()));
            let written = claims.iter().filter(|x| x.body.as_ref().is_some_and(|b| !has_placeholder(b))).count();
            let extends = if c.extends.is_empty() { String::new() } else { format!(" (beyond what it extends, {})", crate::system::and_list(&c.extends.iter().map(|x| format!("`{}`", x.text)).collect::<Vec<_>>())) };
            if written > 0 || marked {
                continue;
            }
            // A contract with no guarantee draws a warning (decided 2026-12-19, C2), among what was
            // noticed; one with a placeholder guarantee stays among what is assumed.
            if claims.is_empty() {
                self.note(NoteKind::Finding, span, format!("warning: contract `{k}` states no guarantee{extends}: a shape, promising nothing beyond its names, so `satisfies {k}` checks only that they match (decided 2026-12-18: a contract named for a behaviour states it as a guarantee; 2026-12-19, C2: one with no guarantee draws a warning)"));
                continue;
            }
            let line = {
                format!(
                    "contract `{k}` states its {} only as a placeholder ({}){extends}: nothing is checked of what satisfies it until written (decided 2026-12-18: a contract named for a behaviour states it as a guarantee)",
                    if claims.len() == 1 { "guarantee" } else { "guarantees" },
                    crate::system::and_list(&claims.iter().map(|x| format!("`{}`", x.name.text)).collect::<Vec<_>>())
                )
            };
            self.note(NoteKind::Assumed, span, line);
        }
    }

    /// `assume` talks only about a spec's arguments (decided 2026-12-18, hostile H2 and H5,
    /// minimalist 6): fixed facts given at the start, as TLA+'s `ASSUME` is about constants. An
    /// assumption over behaviour (histories, queues, events, state) is an error; such conditions
    /// go inside the claim or promise. Read of the spec's named assumptions (`asserts`, the form
    /// `assume` replaces) at the top level and in its own components. An extension's `asserts`
    /// narrowing a provider (`SteadyHost`'s `never(h.crashes)`) is not read here: what replaces it
    /// is for the authority.
    fn assumptions_over_arguments(&mut self) {
        let behaviour_heads = ["never", "Run", "Event", "merge"];
        let slot_types = ["Incoming", "Outgoing", "Queue", "SendingEnd", "ReceivingEnd", "Sequence"];
        let mut found: Vec<(Span, String, String)> = Vec::new();
        let check = |body: &Expr, behaviour: &dyn Fn(&str) -> Option<String>, out: &mut Vec<String>| {
            walk(body, &mut |x| match &x.kind {
                ExprKind::Apply { function, .. } => {
                    if let Some(h) = head_name(function).filter(|h| behaviour_heads.contains(h)) {
                        out.push(format!("`{h}(...)`, a statement about runs"));
                    }
                }
                ExprKind::Name(n) => {
                    if let Some(why) = behaviour(n) {
                        out.push(why);
                    }
                }
                _ => {}
            });
        };
        for item in &self.spec.items {
            match item {
                Item::Member(Member::Claim(k)) if k.kind == ClaimKind::Asserts => {
                    let Some(body) = &k.body else { continue };
                    let mut out = Vec::new();
                    check(body, &|_| None, &mut out);
                    if let Some(w) = out.into_iter().next() {
                        found.push((k.span, format!("assumption `{}`", k.name.text), w));
                    }
                }
                Item::Component(c) if c.extends.is_empty() => {
                    let states: BTreeSet<&str> = c.members.iter().filter_map(|m| match m {
                        Member::State(s) => Some(s.name.text.as_str()),
                        _ => None,
                    }).collect();
                    let actions: BTreeSet<&str> = c.members.iter().filter_map(|m| match m {
                        Member::Action(a) => Some(a.name.text.as_str()),
                        _ => None,
                    }).collect();
                    let behavioural: BTreeSet<&str> = c.header().iter().filter(|p| p.ty.as_ref().is_some_and(|t| slot_types.contains(&t.name.text.as_str()) || self.lib.contracts.contains_key(&t.name.text) || self.local.get(&t.name.text).is_some())).map(|p| p.name.text.as_str()).collect();
                    let why = |n: &str| -> Option<String> {
                        if states.contains(n) {
                            Some(format!("`{n}`, state of `{}`", c.name.text))
                        } else if actions.contains(n) {
                            Some(format!("`{n}`, an event of `{}`", c.name.text))
                        } else if behavioural.contains(n) {
                            Some(format!("`{n}`, a parameter of `{}` that behaves (a queue, a history or a component)", c.name.text))
                        } else {
                            None
                        }
                    };
                    for m in &c.members {
                        let Member::Claim(k) = m else { continue };
                        if k.kind != ClaimKind::Asserts {
                            continue;
                        }
                        let Some(body) = &k.body else { continue };
                        let mut out = Vec::new();
                        check(body, &why, &mut out);
                        if let Some(w) = out.into_iter().next() {
                            found.push((k.span, format!("assumption `{}` of `{}`", k.name.text, c.name.text), w));
                        }
                    }
                }
                _ => {}
            }
        }
        for (span, decl, why) in found {
            self.error(span, &decl, format!(
                "{decl} talks about behaviour ({why}): an assumption talks only about the spec's arguments, the facts fixed at the start (decided 2026-12-18). State the condition inside the claim or promise it is for (`... implies ...`), so the runs it leaves out stay visible"
            ));
        }
    }

    // ---- Instances ----------------------------------------------------------------------------

    /// The component or provider a name refers to: the spec's own, or a library's.
    fn component(&self, n: &str) -> Option<(&'a Component, Option<(String, u32)>)> {
        if let Some(c) = self.local.get(n) {
            return Some((c, None));
        }
        if let Some(x) = self.lib.providers.get(n).map(|(c, _)| (*c, self.lib.version_of(n))) {
            return Some(x);
        }
        // The core queue (2026-12-17): no library declares it.
        (n == super::CORE_QUEUE).then_some((&self.lib.core_queue, None))
    }

    /// Does `c` take a queue slot (`Incoming(T)` or `Outgoing(T)`) as a parameter?
    fn has_slots(c: &Component) -> bool {
        c.header().iter().any(|p| p.ty.as_ref().is_some_and(|t| matches!(t.name.text.as_str(), "Incoming" | "Outgoing")))
    }

    /// `Answer(Entry)` with each name the innermost composite binds to a type read as that type.
    fn applied_type(&self, e: &Expr) -> String {
        let env = self.env.last().cloned().unwrap_or_default();
        self.applied_type_in(e, &env)
    }

    fn applied_type_in(&self, e: &Expr, env: &BTreeMap<String, Bound>) -> String {
        let f = |n: &str| match env.get(n) {
            Some(Bound::Type(t)) => Some(super::msg_e(t, e.span)),
            _ => None,
        };
        printer::expr(&super::map_names(e, &mut Vec::new(), &f))
    }

    /// Is the instance `q` a core queue (2026-12-17)?
    fn is_core_queue(&self, q: &str) -> bool {
        self.instances.get(q).is_some_and(|i| std::ptr::eq(i.comp, &self.lib.core_queue))
    }

    /// The queue behind `j` for the end `end` (`send` or `receive`): `j` itself where it is a
    /// queue; the queue a connection offers as that end (`sending-end = a`) where `j` is one.
    fn end_queue(&self, j: &str, end: &str) -> Option<String> {
        match self.ends.get(j) {
            Some((s, r)) => if end == "send" { s.clone() } else { r.clone() }.and_then(|q| self.end_queue(&q, end)),
            None => Some(j.to_string()),
        }
    }

    fn instantiate(&mut self, call: &'a Expr) {
        let comp = self.comp;
        // The composition's parameters, bound by the deployment's call.
        let args = self.bind_args(comp, call, &self.system.clone(), "the deployment");
        let Some(args) = args else { return };
        let system = self.system.clone();
        self.hold(comp, &args, &system, "", 0);
        // The composition's own parameters, for its contracts.
        self.composites.insert(self.system.clone());
        self.instances.insert(
            self.system.clone(),
            Inst { name: self.system.clone(), comp, library: None, local: true, args, kind: Kind::User, exts: Vec::new() },
        );
    }

    /// Does `c` hold instances of other components (a composite, Q-2)?
    fn is_composite(c: &Component) -> bool {
        c.members.iter().any(|m| matches!(m, Member::Instance(_)))
    }

    /// Every instance composite `comp` holds, its parameters bound to `args`, each named with
    /// `prefix` (empty for the composition the deployment calls; `link/` for the members of a
    /// composite bound as `link`). A composite inside a composite is held in turn, its members
    /// named under it (2026-12-17: queues as core; compositions inside compositions).
    fn hold(&mut self, comp: &'a Component, args: &BTreeMap<String, Bound>, owner: &str, prefix: &str, depth: usize) {
        let decl = format!("component `{}`", comp.name.text);
        self.contracts.extend(comp.satisfies.iter().map(|s| s.name.text.clone()));
        // Inside a composite, the names of its parameters are what they are bound to.
        // At the top, only its value parameters (a world record, 2026-12-19): `world.desk-machine`.
        self.env.push(if depth == 0 { args.iter().filter(|(_, b)| matches!(b, Bound::Value(_))).map(|(k, b)| (k.clone(), b.clone())).collect() } else { args.clone() });
        // The providers it binds itself (`requests = Queue(Debit, capacity: 8, full: block)`, or a
        // component of this spec with no header, `detector-a = AnyTimeSuspicion`), instantiated as a
        // deployment's are, so the components it holds can be given them by name.
        let mut siblings: BTreeMap<String, Bound> = BTreeMap::new();
        let mut placed_siblings: Vec<(Vec<Placed<'a>>, String)> = Vec::new();
        for m in &comp.members {
            let Member::Instance(i) = m else { continue };
            let (chain, member) = self.placements(&i.call);
            // `queue(...) |> carried-by(world.link)`: the queue, carried (2026-12-19).
            let carried_of = carried_parts(member).map(|(q, _)| q);
            let Some(head) = head_name(carried_of.unwrap_or(member)) else { continue };
            let provider = match self.local.get(head) {
                Some(c) => c.params.is_none() && !Self::is_composite(c),
                // A library component held by the composition the deployment calls is a provider,
                // as before; a library composite, or a library process held inside a composite
                // (one with parameters), is held as a component.
                // A library process with queue slots (`Kafka-3-7-1(..., writes := writes, ...)`) is
                // wired to the composition's queues by name, so it is held as a component too.
                None => head == super::CORE_QUEUE || self.component(head).is_some_and(|(c, _)| !Self::is_composite(c) && !Self::has_slots(c) && (depth == 0 || c.params.is_none())),
            };
            if provider {
                // Placed on a host the composition is given (`Worker |> fails-with(host)`): the
                // member here, its placement read with the composition's own names below.
                let name = format!("{prefix}{}", i.name.text);
                if let Some(b) = self.resolve(member, &name, &name, &decl) {
                    if let (false, Bound::Inst(n)) = (chain.is_empty(), &b) {
                        placed_siblings.push((chain, n.clone()));
                    }
                    siblings.insert(i.name.text.clone(), b);
                }
            }
        }
        for (chain, n) in placed_siblings {
            for p in chain.iter().rev() {
                self.wire(p, &n, HostCtx::Composition { args, siblings: &siblings }, &decl);
            }
        }
        // The ends a composite offers as a connection (provisional, 2026-12-17): `sending-end = a`
        // and `receiving-end = b` name the queues whose sending and receiving ends it hands out.
        for m in &comp.members {
            let Member::Instance(i) = m else { continue };
            let which = match i.name.text.as_str() {
                OFFERS_SENDING => 0,
                OFFERS_RECEIVING => 1,
                _ => continue,
            };
            let ExprKind::Name(n) = &i.call.kind else {
                self.error(i.call.span, &decl, format!("`{} = ...` names a queue `{}` holds or is given", i.name.text, comp.name.text));
                continue;
            };
            let Some(Bound::Inst(q)) = siblings.get(n).or(args.get(n)).cloned() else {
                self.error(i.call.span, &decl, format!("`{} = {n}`: `{n}` is not a queue `{}` holds or is given", i.name.text, comp.name.text));
                continue;
            };
            let e = self.ends.entry(owner.to_string()).or_default();
            if which == 0 { e.0 = Some(q) } else { e.1 = Some(q) }
        }
        // Each instance it holds.
        for m in &comp.members {
            match m {
                Member::Instance(i) if matches!(i.name.text.as_str(), OFFERS_SENDING | OFFERS_RECEIVING) => {}
                Member::Instance(i) => {
                    // `PaymentDesk(...) |> fails-with(desk-host) |> recovers-with(desk-host)`: the
                    // component, placed (each placement in turn).
                    let (placed, call) = self.placements(&i.call);
                    if siblings.contains_key(&i.name.text) {
                        continue;
                    }
                    let Some(head) = head_name(call) else {
                        self.error(i.span, &decl, format!("`{} = ...`: expected a component called with its parameters", i.name.text));
                        continue;
                    };
                    if siblings.contains_key(&i.name.text) {
                        continue;
                    }
                    let (uc, library) = match self.local.get(head).copied() {
                        Some(c) => (c, None),
                        None => match self.component(head) {
                            Some((c, l)) if depth > 0 || Self::is_composite(c) || Self::has_slots(c) => (c, l),
                            _ => {
                                self.error(i.call.span, &decl, format!("`{head}` is not a component of this spec"));
                                continue;
                            }
                        },
                    };
                    let name = format!("{prefix}{}", i.name.text);
                    if self.instances.contains_key(&name) {
                        self.error(i.span, &decl, format!("two instances are named `{name}`"));
                        continue;
                    }
                    let mut bound = BTreeMap::new();
                    if let Some(a) = withdrawn_label(call) {
                        self.error(a.value.span, &decl, withdrawn_placement(call));
                        continue;
                    }
                    let given: Vec<&Arg> = call_args(call);
                    for p in uc.header() {
                        let Some(a) = given.iter().find(|a| a.label.as_deref() == Some(p.name.text.as_str())) else {
                            // An order is stated in the header and inferred at the call (SYNTAX-NOW).
                            if is_order(p) {
                                bound.insert(p.name.text.clone(), Bound::Value(name_e(&format!("{name}.{}", p.name.text), call.span)));
                                self.basis.inferred.push(inferred_order(&name, &p.name.text));
                                continue;
                            }
                            self.error(call.span, &decl, format!("`{}` needs `{}`", head, p.name.text));
                            continue;
                        };
                        let b = match &a.value.kind {
                            ExprKind::Name(n) if args.contains_key(n) => args[n].clone(),
                            ExprKind::Name(n) if siblings.contains_key(n) => siblings[n].clone(),
                            // `first-broker := world.mumbai-b1`: a machine or link of the world record.
                            ExprKind::Field { target, field } if self.world_field(target, field).is_some() => {
                                match self.resolve(&a.value, &format!("{name}.{}", p.name.text), &format!("{name}.{}", p.name.text), &decl) {
                                    Some(b) => b,
                                    None => continue,
                                }
                            }
                            // `servers := [world.a, world.b]`: machines of the world, as identities (A7).
                            ExprKind::Apply { function, args: xs } if head_name(function) == Some("$list") && !xs.is_empty() && xs.iter().all(|x| self.names_machine(&x.value)) => {
                                match self.resolve(&a.value, &format!("{name}.{}", p.name.text), &format!("{name}.{}", p.name.text), &decl) {
                                    Some(b) => b,
                                    None => continue,
                                }
                            }
                            ExprKind::Placeholder(t) => Bound::Placeholder(t.clone()),
                            ExprKind::Name(n) if p.ty.as_ref().is_some_and(|t| t.name.text == "Type") => Bound::Type(n.clone()),
                            ExprKind::Apply { .. } if p.ty.as_ref().is_some_and(|t| t.name.text == "Type") => Bound::Type(self.applied_type_in(&a.value, args)),
                            _ => Bound::Value(a.value.clone()),
                        };
                        // An end given a connection: the queue it offers as that end.
                        let end = p.ty.as_ref().and_then(|t| match t.name.text.as_str() {
                            super::SENDING_END => Some("send"),
                            super::RECEIVING_END => Some("receive"),
                            _ => None,
                        });
                        let b = match (b, end) {
                            (Bound::Inst(j), Some(end)) if self.ends.contains_key(&j) => match self.end_queue(&j, end) {
                                Some(q) => Bound::Inst(q),
                                None => {
                                    let side = if end == "send" { OFFERS_SENDING } else { OFFERS_RECEIVING };
                                    self.error(a.value.span, &decl, format!("`{}` of `{head}` is given `{j}`, which offers no {}: it names none with `{side} = ...`", p.name.text, side.replace('-', " ")));
                                    continue;
                                }
                            },
                            (b, _) => b,
                        };
                        bound.insert(p.name.text.clone(), typed_constructor(b, p));
                    }
                    for a in &given {
                        if !a.label.as_ref().is_some_and(|l| uc.header().iter().any(|p| &p.name.text == l)) {
                            self.error(a.value.span, &decl, format!("`{head}` has no parameter `{}`", a.label.clone().unwrap_or_else(|| printer::expr(&a.value))));
                        }
                    }
                    // Written in this spec: the spec's own component, not one from a library file
                    // that states no version (a library given directly), whose types are its
                    // library's (found 2026-12-19).
                    let local = self.local.get(&uc.name.text).is_some_and(|l| std::ptr::eq(*l, uc));
                    if Self::is_composite(uc) {
                        // A composite inside a composite: its members are held in turn, under its
                        // name; it keeps its own parameters, for its contracts.
                        let before: BTreeSet<String> = self.instances.keys().cloned().collect();
                        self.hold(uc, &bound, &name, &format!("{name}/"), depth + 1);
                        // Placed, it places each component it holds (`Sub(...) |> fails-with(h)`).
                        for p in placed.iter().rev() {
                            let members: Vec<String> = self.instances.iter().filter(|(k, x)| !before.contains(*k) && !self.composites.contains(*k) && x.kind == Kind::User).map(|(k, _)| k.clone()).collect();
                            for k in members {
                                self.wire(p, &k, HostCtx::Composition { args, siblings: &siblings }, &decl);
                            }
                        }
                        self.composites.insert(name.clone());
                        self.instances.insert(name.clone(), Inst { name: name.clone(), comp: uc, library, local, args: bound, kind: Kind::User, exts: Vec::new() });
                        continue;
                    }
                    self.contracts.extend(uc.satisfies.iter().map(|s| s.name.text.clone()));
                    self.instances.insert(name.clone(), Inst { name: name.clone(), comp: uc, library, local, args: bound, kind: Kind::User, exts: Vec::new() });
                    for p in placed.iter().rev() {
                        self.wire(p, &name, HostCtx::Composition { args, siblings: &siblings }, &decl);
                    }
                }
                Member::State(s) => self.error(s.span, &decl, "a composition holds instances and promises; its state belongs to the components it holds"),
                Member::Action(a) => self.error(a.span, &decl, "a composition holds instances and promises; its actions belong to the components it holds"),
                _ => {}
            }
        }
        self.env.pop();
    }

    /// The arguments of a call of `c`, each bound to an instance, a value or a type. Instances a
    /// call creates are named after the binding or the parameter (`requests`, `desk-scratch`).
    fn bind_args(&mut self, c: &'a Component, call: &'a Expr, path: &str, decl: &str) -> Option<BTreeMap<String, Bound>> {
        if let Some(a) = withdrawn_label(call) {
            self.error(a.value.span, decl, withdrawn_placement(call));
            return None;
        }
        let given: Vec<&Arg> = call_args(call);
        let header = c.header();
        let mut out = BTreeMap::new();
        let positional = given.iter().take_while(|a| a.label.is_none()).count();
        if positional > header.len() {
            self.error(call.span, decl, format!("`{}` takes {} argument(s), found {}", c.name.text, header.len(), given.len()));
            return None;
        }
        for a in &given[positional..] {
            if a.label.is_none() {
                self.error(a.value.span, decl, format!("in `{}`, an argument without a name follows named ones", printer::expr(call)));
                return None;
            }
        }
        for (i, p) in header.iter().enumerate() {
            let a = if i < positional { Some(given[i]) } else { given.iter().find(|a| a.label.as_deref() == Some(p.name.text.as_str())).copied() };
            let Some(a) = a else {
                // An order is stated in the header and inferred at the call (SYNTAX-NOW).
                if is_order(p) {
                    out.insert(p.name.text.clone(), Bound::Value(name_e(&format!("{path}.{}", p.name.text), call.span)));
                    self.basis.inferred.push(inferred_order(path, &p.name.text));
                    continue;
                }
                if p.name.text == "delivery" && c.name.text == "Queue" {
                    self.error(call.span, decl, format!("`{}`: {DELIVERY}", printer::expr(call)));
                    return None;
                }
                self.error(call.span, decl, format!("`{}` needs `{}`", c.name.text, p.name.text));
                return None;
            };
            let sub = if path == self.system && a.label.is_some() { p.name.text.clone() } else { format!("{path}.{}", a.label.clone().unwrap_or_else(|| (i + 1).to_string())) };
            let is_type = p.ty.as_ref().is_some_and(|t| t.name.text == "Type");
            let b = if is_type {
                match &a.value.kind {
                    ExprKind::Name(n) => match self.env.last().and_then(|env| env.get(n)) {
                        Some(Bound::Type(t)) => Bound::Type(t.clone()),
                        _ => Bound::Type(n.clone()),
                    },
                    // A type applied to types (`Answer(Custody)`, 2026-12-19), its names read as
                    // the composite binds them.
                    ExprKind::Apply { .. } => Bound::Type(self.applied_type(&a.value)),
                    _ => {
                        self.error(a.value.span, decl, format!("`{}` is a type; found `{}`", p.name.text, printer::expr(&a.value)));
                        return None;
                    }
                }
            } else {
                let inst_name = if path == self.system { p.name.text.clone() } else { sub.clone() };
                self.resolve(&a.value, &sub, &inst_name, decl)?
            };
            // A parameter typed by a contract is bound to a provider that satisfies it.
            if let (Bound::Inst(inst), Some(ty)) = (&b, &p.ty) {
                if self.lib.contracts.contains_key(&ty.name.text) {
                    let bound = &self.instances[inst];
                    let pc = bound.exts.first().copied().unwrap_or(bound.comp);
                    // What an extension declares it satisfies counts, at every level.
                    let satisfies = std::iter::once(bound.comp).chain(bound.exts.iter().copied()).any(|c| c.name.text == ty.name.text || c.satisfies.iter().any(|s| s.name.text == ty.name.text));
                    if !satisfies {
                        self.error(a.value.span, decl, format!("`{}` does not satisfy `{}`, which `{}` of `{}` requires", pc.name.text, ty.name.text, p.name.text, c.name.text));
                        return None;
                    }
                }
            }
            out.insert(p.name.text.clone(), typed_constructor(b, p));
        }
        Some(out)
    }

    /// What an argument is bound to in this design: `a | b` and named bindings resolved by the
    /// point, providers instantiated once per binding.
    fn resolve(&mut self, e: &'a Expr, path: &str, inst_name: &str, decl: &str) -> Option<Bound> {
        match &e.kind {
            ExprKind::Choice(_) => {
                let alt = self.chosen(path)?;
                self.resolve(alt, path, inst_name, decl)
            }
            ExprKind::Placeholder(t) => Some(Bound::Placeholder(t.clone())),
            // `DurableStore |> fails-with(desk-machine)`: the store, placed (2026-12-17).
            _ if self.placed(e).is_some() => {
                let p = self.placed(e).unwrap();
                let b = self.resolve(p.member, path, inst_name, decl)?;
                match &b {
                    Bound::Inst(m) => {
                        let m = m.clone();
                        self.wire(&p, &m, HostCtx::Deployment { path: path.to_string() }, decl);
                    }
                    _ => {
                        self.error(e.span, decl, format!("`{}`: `{}` places a component, and `{}` is not one", printer::expr(e), p.def.name.text, printer::expr(p.member)));
                        return None;
                    }
                }
                Some(b)
            }
            // `queue(...) |> carried-by(world.out-link)`: the queue, carried by a link of the world,
            // which may lose items within the link's one loss budget (A1: loss belongs to the path).
            _ if carried_parts(e).is_some() => {
                let (left, link) = carried_parts(e).unwrap();
                let q = self.resolve(left, path, inst_name, decl)?;
                let Bound::Inst(qn) = &q else {
                    self.error(left.span, decl, format!("`{}`: only a queue is carried by a link", printer::expr(left)));
                    return None;
                };
                if !self.is_core_queue(qn) {
                    self.error(left.span, decl, format!("`{}`: only a queue (`queue(T, capacity := ...)`) is carried by a link", printer::expr(left)));
                    return None;
                }
                let l = self.resolve(link, &format!("{path}.carrier"), &format!("{inst_name}.carrier"), decl)?;
                match &l {
                    Bound::Inst(ln) if self.world_insts.contains(ln) && !self.is_host(ln) => {
                        if let Some((_, other)) = self.carried.iter().find(|(x, _)| x == qn) {
                            if other != ln {
                                self.error(e.span, decl, format!("`{qn}` is carried by `{other}` and by `{ln}`; a queue is carried by one link"));
                                return None;
                            }
                        } else {
                            self.carried.push((qn.clone(), ln.clone()));
                        }
                    }
                    _ => {
                        self.error(link.span, decl, format!("`{}`: a queue is carried by a link of the world (`Link(from, to, loss := ...)`)", printer::expr(link)));
                        return None;
                    }
                }
                Some(q)
            }
            // A field of a world record (decided 2026-12-18, candidate C; group A, 2026-12-19):
            // `world.desk-machine`. The instance is named by its field, so every mention of it
            // is the same machine; a field that names a definition is that definition's instance.
            ExprKind::Field { target, field } if self.world_field(target, field).is_some() => {
                let v: &'a Expr = Box::leak(Box::new(self.world_field(target, field).unwrap()));
                let inst = if matches!(v.kind, ExprKind::Name(_)) { inst_name.to_string() } else { self.world_inst_name(target, field) };
                let b = self.resolve(v, &format!("{path}.{field}"), &inst, decl);
                if let Some(Bound::Inst(n)) = &b {
                    self.world_insts.insert(n.clone());
                }
                b
            }
            // `w.server-machine |> with(restart := unknown)`: the same thing with another setting
            // (A3: `with` changes settings, never identity).
            _ if with_parts(e).is_some() => {
                let v: &'a Expr = Box::leak(Box::new(self.world_value(e, 0)));
                if with_parts(v).is_some() {
                    self.error(e.span, decl, format!("`{}`: `with` copies a record or a component's settings, and `{}` is neither", printer::expr(e), printer::expr(v)));
                    return None;
                }
                self.resolve(v, path, inst_name, decl)
            }
            // `[world.mumbai-b1, world.mumbai-b2, world.mumbai-b3]`: a set of machines of the world,
            // held as identities (A7, 2026-12-19; `Set(Machine)`).
            ExprKind::Apply { function, args } if head_name(function) == Some("$list") && !args.is_empty() && args.iter().all(|a| self.names_machine(&a.value)) => {
                let mut names = Vec::new();
                for (k, a) in args.iter().enumerate() {
                    match self.resolve(&a.value, &format!("{path}.{k}"), &format!("{inst_name}.{k}"), decl)? {
                        Bound::Inst(n) => names.push(n),
                        _ => return Some(Bound::Value(e.clone())),
                    }
                }
                self.identities.extend(names.iter().cloned());
                let list = Expr { kind: ExprKind::Apply { function: function.clone(), args: names.iter().map(|n| Arg { label: None, value: name_e(n, e.span) }).collect() }, span: e.span };
                Some(Bound::Value(list))
            }
            // Inside a composite, one of its parameters: what it is bound to.
            ExprKind::Name(n) if self.env.last().is_some_and(|env| env.contains_key(n)) => self.env.last().unwrap().get(n).cloned(),
            ExprKind::Name(n) if self.binds.iter().any(|(b, _, _)| &b.text == n) => {
                let (b, alts, _) = *self.binds.iter().find(|(b, _, _)| &b.text == n).unwrap();
                let alt = if alts.len() > 1 { self.chosen(&b.text)? } else { &alts[0] };
                // `dedup-db = ledger-db`: the same instance as `ledger-db`.
                self.resolve(alt, &b.text, &b.text, decl)
            }
            _ => {
                let head = head_name(e);
                match head.and_then(|h| self.component(h)) {
                    Some((pc, library)) if !self.ctor_sum.contains_key(head.unwrap()) => {
                        if self.instances.contains_key(inst_name) {
                            return Some(Bound::Inst(inst_name.to_string()));
                        }
                        // `SteadyMemory extends Memory`: Memory's model runs; what the extension
                        // asserts is listed in every verdict resting on it. An extension of an
                        // extension (`PromptTimer extends FaithfulTimer extends ClockTimer`) is
                        // followed to the provider whose model runs, every level's asserts kept.
                        let (mut pc, mut library) = (pc, library);
                        let mut exts: Vec<&'a Component> = Vec::new();
                        while pc.params.is_none() {
                            let Some(base) = pc.extends.first() else { break };
                            if exts.iter().any(|x| x.name.text == base.text) || base.text == pc.name.text {
                                self.error(base.span, decl, format!("`{}` extends `{}`, which extends it in turn: an extension cannot extend itself", pc.name.text, base.text));
                                return None;
                            }
                            let Some((b, lib)) = self.component(&base.text) else {
                                self.error(base.span, decl, format!("`{}` extends `{}`, which no loaded library declares", pc.name.text, base.text));
                                return None;
                            };
                            // An extension only adds (SEAL-2): a name the extended component
                            // declares, declared again, is an override.
                            let theirs = super::call::published_names(b);
                            for x in std::iter::once(pc).chain(exts.iter().copied()) {
                                for m in &x.members {
                                    let n = match m {
                                        Member::Action(a) => &a.name,
                                        Member::State(x) => &x.name,
                                        Member::Claim(k) => &k.name,
                                        Member::Given(g) => &g.name,
                                        Member::Type(t) => &t.name,
                                        Member::Entity(x) => &x.name,
                                        _ => continue,
                                    };
                                    if theirs.contains(&n.text) {
                                        self.error(n.span, &format!("component `{}`", x.name.text), format!("`{}` is already declared by `{}`: an extension only adds (SEAL-2), so redefining it is an override; a library spec that is wrong is corrected upstream", n.text, b.name.text));
                                        return None;
                                    }
                                }
                            }
                            exts.push(pc);
                            (pc, library) = (b, lib);
                        }
                        if std::ptr::eq(pc, &self.lib.core_queue) {
                            for a in call_args(e) {
                                match a.label.as_deref() {
                                    Some("full") => {
                                        self.error(a.value.span, decl, "a full queue takes nothing more (decided 2026-12-17): a send into it waits for room. Dropping or rejecting when full is a library process placed in front of a queue");
                                        return None;
                                    }
                                    Some("delivery") => {
                                        self.error(a.value.span, decl, "`delivery :=` is withdrawn (decided 2026-12-18): a queue promises no delivery; a reader takes the next item with `on q.receive`, enabled only when an item is there. Remove the setting");
                                        return None;
                                    }
                                    Some(l) if !pc.header().iter().any(|p| p.name.text == l) => {
                                        self.error(a.value.span, decl, format!("`queue` has no setting `{l}`: it takes the type it carries and `capacity`"));
                                        return None;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        let args = if pc.params.is_some() { self.bind_args(pc, e, path, decl)? } else {
                            if let Some(a) = withdrawn_label(e) {
                                self.error(a.value.span, decl, withdrawn_placement(e));
                                return None;
                            }
                            if !call_args(e).is_empty() {
                                self.error(e.span, decl, format!("`{}` takes no arguments", pc.name.text));
                                return None;
                            }
                            BTreeMap::new()
                        };
                        let local = self.local.contains_key(&pc.name.text);
                        // A composite given as an argument (a library connection, a component
                        // made of components): its members are held under its name.
                        if Self::is_composite(pc) {
                            self.hold(pc, &args, inst_name, &format!("{inst_name}/"), self.env.len().max(1));
                            self.composites.insert(inst_name.to_string());
                            self.instances.insert(inst_name.to_string(), Inst { name: inst_name.to_string(), comp: pc, library, local, args, kind: Kind::User, exts });
                            return Some(Bound::Inst(inst_name.to_string()));
                        }
                        // A component of this spec bound in the deployment that handles inputs
                        // through its own parameters (`on requests.deliver(m)`) is run as a
                        // component, as one the composition holds is (2026-12-12).
                        let listens = local
                            && pc.members.iter().any(|m| matches!(m, Member::Action(a) if a.on.as_ref().and_then(split_call).is_some_and(|(x, _, _)| pc.header().iter().any(|p| p.name.text == x))));
                        let kind = if listens {
                            Kind::User
                        } else if pc.satisfies.iter().any(|s| s.name.text == "RecordStore") {
                            Kind::Store
                        } else if (pc.name.text == "Queue" && library.as_ref().is_some_and(|(l, _)| l == "queue")) || std::ptr::eq(pc, &self.lib.core_queue) {
                            // The library queue model (`Queue`, `FifoQueue`, push and pull) is
                            // withdrawn (decided 2026-12-18); a file of an earlier surface still
                            // reads it.
                            if !std::ptr::eq(pc, &self.lib.core_queue) && (self.surface == 0 || self.surface > LIBRARY_QUEUE_SURFACE) {
                                self.error(e.span, decl, format!("`{}`: {LIBRARY_QUEUE_WITHDRAWN}", printer::expr(e)));
                                return None;
                            }
                            Kind::Queue
                        } else {
                            Kind::Model
                        };
                        self.instances.insert(inst_name.to_string(), Inst { name: inst_name.to_string(), comp: pc, library, local, args, kind, exts });
                        Some(Bound::Inst(inst_name.to_string()))
                    }
                    _ => Some(Bound::Value(e.clone())),
                }
            }
        }
    }

    /// Every placement of a chain (`X |> fails-with(h) |> recovers-with(h)`), outermost first, and
    /// the value placed.
    /// A world value written out: a definition's body for its name, a record field for a field,
    /// and `with` applied. Anything else as it is.
    fn world_value(&self, e: &Expr, depth: usize) -> Expr {
        if depth > 32 {
            return e.clone();
        }
        match &e.kind {
            ExprKind::Name(n) => {
                if let Some(Bound::Value(v)) = self.env.last().and_then(|env| env.get(n)) {
                    return self.world_value(&v.clone(), depth + 1);
                }
                match self.binds.iter().find(|(b, alts, _)| &b.text == n && alts.len() == 1) {
                    Some((_, alts, _)) => self.world_value(&alts[0], depth + 1),
                    None => e.clone(),
                }
            }
            ExprKind::Field { target, field } => match self.world_field(target, field) {
                Some(v) => self.world_value(&v, depth + 1),
                None => e.clone(),
            },
            _ if with_parts(e).is_some() => {
                let (left, changes) = with_parts(e).unwrap();
                let base = self.world_value(left, depth + 1);
                match &base.kind {
                    ExprKind::Apply { function, args } => {
                        let mut args = args.clone();
                        for c in changes {
                            let Some(l) = &c.label else { return e.clone() };
                            match args.iter_mut().find(|a| a.label.as_ref() == Some(l)) {
                                Some(a) => a.value = c.value.clone(),
                                None => args.push((*c).clone()),
                            }
                        }
                        Expr { kind: ExprKind::Apply { function: function.clone(), args }, span: base.span }
                    }
                    _ => e.clone(),
                }
            }
            _ => e.clone(),
        }
    }

    /// The name of the instance a world field stands for: the field's own name, unless the
    /// composition already uses it for something else (`to-abroad` the queue and `world.to-abroad`
    /// the link), then the field under the record's name (`world/to-abroad`).
    fn world_inst_name(&self, target: &Expr, field: &str) -> String {
        let clash = self.comp.members.iter().any(|m| matches!(m, Member::Instance(i) if i.name.text == field))
            || self.comp.header().iter().any(|p| p.name.text == field)
            || self.binds.iter().any(|(b, _, _)| b.text == field);
        if !clash {
            return field.to_string();
        }
        match &target.kind {
            ExprKind::Name(n) => format!("{n}/{field}"),
            _ => format!("world/{field}"),
        }
    }

    /// Is `inst` a host: does its component take on a contract a placement definition asks of
    /// its host (`fails-with(host : Host, member : Crashable)`)? Read from contracts, never from a
    /// name (PRIN-14; layering audit B3).
    fn is_host(&self, inst: &str) -> bool {
        let wanted: BTreeSet<String> = self
            .lib
            .defs
            .values()
            .flat_map(|d| d.params.split_last().map(|(_, rest)| rest.to_vec()).unwrap_or_default())
            .filter_map(|p| p.ty.map(|t| t.name.text.clone()))
            .filter(|n| self.lib.contracts.contains_key(n))
            .collect();
        self.instances.get(inst).is_some_and(|i| std::iter::once(i.comp).chain(i.exts.iter().copied()).any(|c| c.satisfies.iter().any(|s| wanted.iter().any(|w| self.contract_reaches(&s.name.text, w, 0)))))
    }

    /// Does `e` name an instance of the world (`world.mumbai-b1`)?
    fn names_machine(&self, e: &Expr) -> bool {
        let v = self.world_value(e, 0);
        matches!(e.kind, ExprKind::Field { .. }) && head_name(&v).is_some_and(|h| self.component(h).is_some())
    }

    /// The expression a world record gives field `field`, when `target` is a record written with
    /// its fields named.
    fn world_field(&self, target: &Expr, field: &str) -> Option<Expr> {
        let v = self.world_value(target, 0);
        let ExprKind::Apply { function, args } = &v.kind else { return None };
        let ctor = head_name(function)?;
        if self.component(ctor).is_some() {
            return None;
        }
        args.iter().find(|a| a.label.as_deref() == Some(field)).map(|a| a.value.clone())
    }

    fn placements(&self, e: &'a Expr) -> (Vec<Placed<'a>>, &'a Expr) {
        let mut out = Vec::new();
        let mut cur = e;
        while let Some(p) = self.placed(cur) {
            cur = p.member;
            out.push(p);
        }
        (out, cur)
    }

    /// `X |> f(a)`, or `f(a, X)`, where `f` is a definition of a loaded library: a placement
    /// (decided 2026-12-16 and 2026-12-17, question 2). None for anything else.
    fn placed(&self, e: &'a Expr) -> Option<Placed<'a>> {
        let lib: &'a Lib<'a> = self.lib;
        match &e.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } => {
                let (f, args): (&str, Vec<&'a Arg>) = match &right.kind {
                    ExprKind::Name(f) => (f, Vec::new()),
                    ExprKind::Apply { function, args } => match &function.kind {
                        ExprKind::Name(f) => (f, args.iter().collect()),
                        _ => return None,
                    },
                    _ => return None,
                };
                // `carried-by` places a queue on a link, read in `resolve`.
                if f == "carried-by" {
                    return None;
                }
                let def = lib.defs.get(f).copied()?;
                Some(Placed { member: left, def, args })
            }
            ExprKind::Apply { function, args } => {
                let ExprKind::Name(f) = &function.kind else { return None };
                if self.component(f).is_some() || f == "carried-by" {
                    return None;
                }
                let def = lib.defs.get(f).copied()?;
                let (last, rest) = args.split_last()?;
                Some(Placed { member: &last.value, def, args: rest.iter().collect() })
            }
            _ => None,
        }
    }

    /// Is contract `k` the contract `t`, or does it extend it, at any depth?
    fn contract_reaches(&self, k: &str, t: &str, depth: usize) -> bool {
        if k == t {
            return true;
        }
        if depth > 16 {
            return false;
        }
        self.lib.contracts.get(k).is_some_and(|(c, _)| c.extends.iter().any(|x| self.contract_reaches(&x.text, t, depth + 1)))
    }

    /// Read a placement of `member` from the library: the definition's body applies a library
    /// component to its arguments, and each of that component's handlers wires another
    /// instance's event to one of the member's inputs. The tool knows none of the names.
    fn wire(&mut self, p: &Placed<'a>, member: &str, ctx: HostCtx<'_>, decl: &str) {
        let d = p.def;
        let f = d.name.text.clone();
        let shown = format!("|> {f}({})", p.args.iter().map(|a| printer::expr(&a.value)).collect::<Vec<_>>().join(", "));
        let Some((mp, others)) = d.params.split_last() else {
            self.error(d.span, decl, format!("`{shown}`: `{f}` takes nothing to place"));
            return;
        };
        if others.len() != p.args.len() {
            self.error(p.member.span, decl, format!("`{shown}`: `{f}` takes {} argument(s) besides what it places, found {}", others.len(), p.args.len()));
            return;
        }
        // What it places must take on the contract the function asks for (`Crashable`).
        if let Some(ty) = mp.ty.as_ref().filter(|t| self.lib.contracts.contains_key(&t.name.text)) {
            let i = &self.instances[member];
            // Satisfied directly, or through a contract that extends it (`Timeout extends Crashable`).
            let ok = std::iter::once(i.comp).chain(i.exts.iter().copied()).any(|c| c.name.text == ty.name.text || c.satisfies.iter().any(|s| self.contract_reaches(&s.name.text, &ty.name.text, 0)));
            if !ok {
                self.error(p.member.span, decl, format!(
                    "`{}` does not satisfy `{}`, which `{f}` asks of what it places: give it `satisfies {}` and handle each of its inputs (decided 2026-12-16: every input is handled)",
                    i.comp.name.text, ty.name.text, ty.name.text
                ));
                return;
            }
        }
        // The definition's arguments, by its parameters' names.
        let mut given: HashMap<String, Option<&'a Expr>> = HashMap::new();
        given.insert(mp.name.text.clone(), None);
        for (q, a) in others.iter().zip(&p.args) {
            given.insert(q.name.text.clone(), Some(&a.value));
        }
        let body_err = format!("`{f}`'s body is not a library component applied to `{f}`'s parameters, so the tool cannot read what it places (read so far: `def {f}(...) = Component(param := ...)`)");
        let ExprKind::Apply { function, args: wargs } = &d.body.kind else {
            self.error(d.span, decl, body_err);
            return;
        };
        let Some(wname) = head_name(function).map(str::to_string) else {
            self.error(d.span, decl, body_err);
            return;
        };
        let Some((w, _)) = self.lib.providers.get(&wname).copied() else {
            self.error(d.span, decl, body_err);
            return;
        };
        // Each parameter of the wiring component: the member (`None`) or an argument.
        let mut wired: HashMap<String, Option<&'a Expr>> = HashMap::new();
        for (k, q) in w.header().iter().enumerate() {
            let a = wargs.iter().find(|a| a.label.as_deref() == Some(q.name.text.as_str())).or_else(|| wargs.get(k).filter(|a| a.label.is_none()));
            let Some(ExprKind::Name(n)) = a.map(|a| &a.value.kind) else {
                self.error(d.span, decl, body_err.clone());
                return;
            };
            let Some(v) = given.get(n) else {
                self.error(d.span, decl, body_err.clone());
                return;
            };
            wired.insert(q.name.text.clone(), *v);
        }
        let mut any = false;
        for m in &w.members {
            let Member::Action(a) = m else { continue };
            let Some((x, event, _)) = a.on.as_ref().and_then(split_call) else { continue };
            let mut outs = Vec::new();
            outputs_in(a.effect_list(), &mut outs);
            let host_e = match wired.get(&x) {
                Some(Some(h)) => *h,
                _ => {
                    self.error(a.span, decl, format!("`{wname}` (through `{f}`): only a handler of another instance's event that gives the member an input is read so far"));
                    return;
                }
            };
            let inputs: Vec<String> = outs.iter().filter(|(q, _)| matches!(wired.get(q), Some(None))).map(|(_, i)| i.clone()).collect();
            let mut with_args = Vec::new();
            outputs_with_args(a.effect_list(), &mut with_args);
            if inputs.len() != outs.len() || inputs.is_empty() {
                self.error(a.span, decl, format!("`{wname}` (through `{f}`): only a handler of another instance's event that gives the member an input is read so far"));
                return;
            }
            let host = match &ctx {
                HostCtx::Deployment { path } => self.resolve(host_e, &format!("{path}.{f}"), &printer::expr(host_e), decl),
                HostCtx::Composition { args, siblings } => match &host_e.kind {
                    ExprKind::Name(n) => args.get(n).or(siblings.get(n)).cloned(),
                    // `fails-with(world.desk-machine)`: a machine of the world record the
                    // composition is given (2026-12-19), named by its field.
                    ExprKind::Field { target, field } => match &target.kind {
                        ExprKind::Name(n) => match args.get(n) {
                            Some(Bound::Value(v)) => {
                                let v = v.clone();
                                match self.world_field(&v, field) {
                                    Some(fe) => {
                                        let fe: &'a Expr = Box::leak(Box::new(fe));
                                        let inst = if let ExprKind::Name(m) = &fe.kind { m.clone() } else { self.world_inst_name(target, field) };
                                        let b = self.resolve(fe, &format!("{n}.{field}"), &inst, decl);
                                        if let Some(Bound::Inst(i)) = &b {
                                            self.world_insts.insert(i.clone());
                                        }
                                        b
                                    }
                                    None => None,
                                }
                            }
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                },
            };
            let Some(Bound::Inst(host)) = host else {
                self.error(host_e.span, decl, format!("`{shown}`: `{}` is not an instance here (a host the {} is given)", printer::expr(host_e), match ctx { HostCtx::Deployment { .. } => "deployment", HostCtx::Composition { .. } => "composition" }));
                return;
            };
            for input in inputs {
                any = true;
                let readiness = self.input_readiness(member, &input, decl);
                if matches!(readiness, Some(Readiness::Stops)) {
                    self.stoppable.insert(member.to_string());
                }
                let arg = with_args.iter().find(|(_, i, _)| i == &input).and_then(|(_, _, xs)| match xs.as_slice() {
                    [x] => Some(x.clone()),
                    _ => None,
                });
                self.wirings.push(Wiring { function: f.clone(), component: wname.clone(), member: member.to_string(), host: host.clone(), event: event.clone(), input, arg, readiness });
            }
        }
        if !any {
            self.error(d.span, decl, format!("`{wname}` (through `{f}`) handles no event, so `{shown}` places nothing"));
        }
    }

    /// A provider is run only where some component takes part in one of its actions; otherwise
    /// its own steps cannot change anything a claim or a component reads (its inputs cannot be
    /// refused, PRIN-10), and it is left out (cone of influence).
    fn decide_kinds(&mut self) {
        // A handler that ignores every input it takes (`on outcomes.acknowledged(e) then ()`) takes
        // part in nothing the run can see: it changes no state and causes nothing (2026-12-14).
        let mut received: HashSet<String> = self.handlers.iter().filter(|h| !ignores_everything(h.action.effect_list())).map(|h| h.inst.clone()).collect();
        let ignored_only: BTreeSet<String> = self.handlers.iter().filter(|h| ignores_everything(h.action.effect_list()) && !received.contains(&h.inst)).map(|h| format!("{}.{}", h.inst, h.event)).collect();
        // A log whose acknowledged view a claim reads runs, so its acknowledgements happen.
        received.extend(self.acked.keys().cloned());
        // A host something is placed on runs: its failure takes its members down.
        received.extend(self.wirings.iter().map(|w| w.host.clone()));
        let names: Vec<String> = self.instances.keys().cloned().collect();
        for n in names {
            let i = &self.instances[&n];
            if i.kind != Kind::Model || received.contains(&n) {
                continue;
            }
            let checkable = i.comp.members.iter().any(|m| matches!(m, Member::Claim(c) if c.body.as_ref().is_some_and(|b| !has_placeholder(b))));
            if checkable {
                continue;
            }
            let ignored: Vec<String> = ignored_only.iter().filter(|e| e.starts_with(&format!("{n}."))).map(|e| format!("`{e}`")).collect();
            // A link of the world takes no steps of its own, but it is not left out: its loss is
            // read on the queues it carries (cold review of 14, round 2: "not run" beside "its loss
            // dial is 0" read as a contradiction).
            let carries: Vec<String> = self.carried.iter().filter(|(_, l)| l == &n).map(|(q, _)| q.clone()).collect();
            if !carries.is_empty() {
                let loss = match carries.iter().find_map(|q| self.carried_loss(q)) {
                    Some((_, k)) => format!("may lose at most {k} of them over the whole run, shared"),
                    None => "its loss dial is 0 here, so it loses none of them".to_string(),
                };
                let why = format!(
                    "`{n}` ({}) takes no steps of its own: what it does is read on the queues it carries, {} ({loss}), and nothing else of it is run",
                    i.describe(),
                    crate::system::and_list(&carries.iter().map(|q| format!("`{q}`")).collect::<Vec<_>>())
                );
                self.basis.not_run.push(why.clone());
                self.note(NoteKind::Assumed, i.comp.span, why);
                self.instances.get_mut(&n).unwrap().kind = Kind::NotRun;
                continue;
            }
            let why = format!(
                "`{n}` ({}) is not run: no component takes part in any of its actions{}, none of its guarantees can be checked, and it cannot refuse an input (PRIN-10), so its own steps (faults included) change nothing a claim or a component reads. What is appended to it is kept",
                i.describe(),
                if ignored.is_empty() { String::new() } else { format!(" (its handlers of {} change nothing: `then ()`)", crate::system::and_list(&ignored)) }
            );
            self.basis.not_run.push(why.clone());
            self.note(NoteKind::Assumed, i.comp.span, why);
            self.instances.get_mut(&n).unwrap().kind = Kind::NotRun;
        }
    }

    // ---- Inputs ---------------------------------------------------------------------------------

    /// Each component's input handlers, resolved to what they come through, and the check that
    /// every input a component accepts has a handler (decided 2026-12-12, the compatibility
    /// check): the events of a connection's contract that the component does not itself emit
    /// are its inputs, and the handlers of each must cover every message it can carry, as a
    /// `match` must cover every case.
    fn resolve_inputs(&mut self) {
        let users: Vec<String> = self.instances.values().filter(|i| i.kind == Kind::User && !self.composites.contains(&i.name)).map(|i| i.name.clone()).collect();
        for u in users {
            let inst = self.instances[&u].clone();
            let cname = inst.comp.name.text.clone();
            let mut emitted: Vec<(String, String)> = Vec::new();
            for m in &inst.comp.members {
                if let Member::Action(a) = m {
                    outputs_in(a.effect_list(), &mut emitted);
                }
            }
            let emitted: HashSet<(String, String)> = emitted.into_iter().collect();
            // A slot's type decides what a component may do there (2026-12-18): send on an
            // `Outgoing` slot, receive from an `Incoming` one.
            for p in inst.comp.header() {
                let Some(t) = &p.ty else { continue };
                let x = &p.name.text;
                if let Some((old, new)) = super::WITHDRAWN_ENDS.iter().find(|(o, _)| *o == t.name.text) {
                    self.error(t.name.span, &format!("component `{cname}`"), format!("`{x} : {old}(...)`: `{old}` is withdrawn (decided 2026-12-18): a slot's direction is its type, `{x} : {new}(...)`"));
                }
                if t.name.text == super::RECEIVING_END {
                    if let Some((_, y)) = emitted.iter().find(|(px, _)| px == x) {
                        self.error(inst.comp.span, &format!("component `{cname}`"), format!("`{x}.{y}`: `{x}` is incoming ({}); a component sends only on an outgoing slot", printer::type_expr(t)));
                    }
                }
                if t.name.text == super::SENDING_END {
                    if let Some(a) = inst.comp.members.iter().find_map(|m| match m { Member::Action(a) if a.on.as_ref().and_then(split_call).is_some_and(|(px, _, _)| &px == x) => Some(a), _ => None }) {
                        self.error(a.span, &format!("component `{cname}`"), format!("`on {x}.…`: `{x}` is outgoing ({}); a component receives only from an incoming slot", printer::type_expr(t)));
                    }
                }
            }
            // Each connection: the parameter, the instance, its contract's events (with the
            // types of their arguments) that the component does not emit.
            let mut accepts: Vec<Connection> = Vec::new();
            for p in inst.comp.header() {
                let Some(Bound::Inst(j)) = inst.args.get(&p.name.text) else { continue };
                if self.instances[j].kind == Kind::Store {
                    continue;
                }
                let Some(ty) = &p.ty else { continue };
                let Some(events) = self.contract_events(ty) else { continue };
                // A contract's `on` events are the provider's own inputs (another's outputs, PRIN-10):
                // never delivered to a component that holds it.
                let provider_inputs = self.contract_inputs(ty);
                let ins = events.into_iter().filter(|(y, _)| !emitted.contains(&(p.name.text.clone(), y.clone())) && !provider_inputs.contains(y)).collect();
                accepts.push((p.name.text.clone(), j.clone(), ty.name.text.clone(), ins));
            }
            // A queue tells its producer what its full policy makes it say (`room`, `rejected`):
            // the end the producer is given must carry it.
            for p in inst.comp.header() {
                let Some(Bound::Inst(j)) = inst.args.get(&p.name.text) else { continue };
                if self.instances[j].kind != Kind::Queue || !emitted.contains(&(p.name.text.clone(), "send".into())) {
                    continue;
                }
                let Ok(shape) = self.queue_shape(j) else { continue };
                let says = match shape.full.as_str() {
                    "block" if shape.rendezvous() => None,
                    "block" => Some("room"),
                    "reject" if shape.capacity != Some(0) => Some("rejected"),
                    _ => None,
                };
                let Some(says) = says else { continue };
                let has = p.ty.as_ref().and_then(|t| self.contract_events(t)).is_some_and(|es| es.iter().any(|(e, _)| e == says));
                if !has {
                    let ty = p.ty.as_ref().map(printer::type_expr).unwrap_or_else(|| "no contract".into());
                    let end = if says == "room" { "BlockingQueueIn" } else { "RejectingQueueIn" };
                    self.error(inst.comp.span, &format!("component `{cname}`"), format!(
                        "`{cname}` sends into `{j}` (a queue with full: {}), which answers a producer with `{says}`; `{cname}` takes `{}` as {ty}, which has no `{says}`, so the answer would reach no handler. Give `{}` the end `{end}({})` and handle `on {}.{says}`",
                        shape.full, p.name.text, p.name.text, shape.message, p.name.text
                    ));
                }
            }
            let mut mine: Vec<Handler> = Vec::new();
            let mut fresh = 0usize;
            // Its own inputs: those of the contracts it satisfies (`on crash` of `Crashable`),
            // which only something wiring them (a placement) causes.
            // A contract's handlers of its parameters' events (`on writes.receive`,
            // `on first-broker.crashes`) belong to its description of its runs, not to inputs it
            // declares for whoever takes it on: each satisfier handles those parameters itself.
            let own: Vec<(String, String)> = inst.comp.satisfies.iter().flat_map(|k| {
                let mut v: Vec<String> = self.contract_inputs(k).into_iter().filter(|y| !y.contains('.')).collect();
                v.sort();
                v.into_iter().map(move |y| (y, k.name.text.clone()))
            }).collect();
            let mut handled_own: BTreeSet<String> = BTreeSet::new();
            for m in &inst.comp.members {
                let Member::Action(a) = m else { continue };
                let Some(on) = &a.on else { continue };
                let Some(y) = own_input_name(on) else { continue };
                let y = &y;
                if !own.iter().any(|(x, _)| x == y) {
                    continue;
                }
                if !handled_own.insert(y.clone()) {
                    self.error(a.span, &format!("`on {y}` of `{cname}`"), format!("two handlers of `{cname}` take `{y}`: one input, one handler"));
                }
                self.own_inputs.push((u.clone(), y.clone(), a.clone()));
            }
            for (y, k) in &own {
                if !handled_own.contains(y) {
                    self.error(inst.comp.span, &format!("component `{cname}`"), format!(
                        "`{cname}` satisfies `{k}`, whose input `{y}` it does not handle: every input a component accepts must be handled (decided 2026-12-12 and 2026-12-16). Write `on {y}` and its arm (`() -> ...`), with `()` where nothing changes"
                    ));
                }
            }
            for m in &inst.comp.members {
                let Member::Action(a) = m else { continue };
                if a.on.as_ref().and_then(own_input_name).is_some_and(|y| handled_own.contains(&y)) {
                    continue;
                }
                let decl = format!("action `{}` of `{cname}`", a.name.text);
                if a.with.is_some() {
                    self.error(a.span, &decl, "`with` is withdrawn (decided 2026-12-12): an input is handled with `on`, `on source.hand` with its arms (`r -> ...`); a component's own step is `action name when ... then ...`");
                    continue;
                }
                let Some(on) = &a.on else { continue };
                let decl = format!("`on {}` of `{cname}`", a.name.text);
                // `on <placeholder: ...>(t)`: an event the surface cannot yet name. It never
                // happens here, and every verdict rests on that (2026-12-12, for the authority).
                if let ExprKind::Apply { function, .. } = &on.kind {
                    if let ExprKind::Placeholder(t) = &function.kind {
                        let why = format!("the input `on <placeholder: {t}>` of `{u}` ({cname}) never happens: its event is a placeholder");
                        self.note(NoteKind::NotYetExpressible, a.span, why.clone());
                        self.basis.design_placeholders.push(why);
                        continue;
                    }
                }
                // `on each(brokers, b -> b.crashes)`: one handler per machine of the set, the
                // element bound by the arms' first part (decided 2026-12-18, candidate B;
                // provisional), joined with that machine's event as `FailsWith` joins one host's.
                if let Some((set_x, binder, y, rest)) = each_form(on) {
                    let elems: Vec<String> = match inst.args.get(&set_x) {
                        Some(Bound::Value(list)) => match &list.kind {
                            ExprKind::Apply { function, args } if head_name(function) == Some("$list") => args.iter().filter_map(|a| match &a.value.kind {
                                ExprKind::Name(n) if self.identities.contains(n) => Some(n.clone()),
                                _ => None,
                            }).collect(),
                            _ => Vec::new(),
                        },
                        _ => Vec::new(),
                    };
                    if elems.is_empty() {
                        self.error(a.span, &decl, format!("`on each({set_x}, ...)`: `{set_x}` is not a set of machines of the world `{cname}` is given (`{set_x} := [world.m1, world.m2]`)"));
                        continue;
                    }
                    for m in elems {
                        let px = format!("{set_x}#{m}");
                        if let Some(i) = self.instances.get_mut(&u) {
                            i.args.insert(px.clone(), Bound::Inst(m.clone()));
                        }
                        let id = name_e(&m, on.span);
                        let sub = |n: &str| (binder.as_deref() == Some(n)).then(|| id.clone());
                        let effects = a.effects.as_ref().map(|es| es.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &sub)).collect());
                        let mut params: Vec<Param> = a.params.iter().filter(|p| Some(p.name.text.as_str()) != binder.as_deref() && !self.is_constructor(&p.name.text)).cloned().collect();
                        let pats: Vec<Expr> = rest.iter().map(|p| self.name_wildcards(p, &mut params, &mut fresh)).collect();
                        let call = Expr {
                            kind: ExprKind::Apply {
                                function: Box::new(ex(ExprKind::Field { target: Box::new(name_e(&px, on.span)), field: y.clone() }, on.span)),
                                args: pats.into_iter().map(|v| Arg { label: None, value: v }).collect(),
                            },
                            span: on.span,
                        };
                        let action = Action { name: nm(&format!("{px}.{y}"), a.name.span), params, on: Some(call), effects, ..a.clone() };
                        mine.push(Handler { comp: u.clone(), via: px, inst: m, event: y.clone(), action });
                    }
                    continue;
                }
                let (x, y, pats) = match split_call(on) {
                    Some(t) => t,
                    None => {
                        // `on pay(p)`: a request sent to the component, through whichever of its
                        // connections delivers a message of that kind.
                        let Some(c) = head_name(on).map(str::to_string) else {
                            self.error(a.span, &decl, "expected an event: `on source.hand` or `on pay`");
                            continue;
                        };
                        let found: Vec<(String, String)> = accepts
                            .iter()
                            .flat_map(|(x, _, _, ins)| ins.iter().filter(|(_, tys)| tys.len() == 1 && tys[0].as_ref().is_some_and(|t| self.sum_of(t).is_some_and(|alts| alts.iter().any(|al| al.name.text == c)))).map(move |(y, _)| (x.clone(), y.clone())))
                            .collect();
                        match found.as_slice() {
                            [(x, y)] => (x.clone(), y.clone(), vec![on.clone()]),
                            [] => {
                                self.error(a.span, &decl, format!("`on {c}`: nothing `{cname}` is given delivers a `{c}`; name the event it comes as (`on requests.deliver` with the arm `{c}(...) -> ...`), or connect `{cname}` to a queue that carries it"));
                                continue;
                            }
                            many => {
                                self.error(a.span, &decl, format!("`on {c}`: {} each deliver a `{c}`; name the one meant (`on {}.{}` with the arm `{c}(...) -> ...`)", crate::system::and_list(&many.iter().map(|(x, y)| format!("`{x}.{y}`")).collect::<Vec<_>>()), many[0].0, many[0].1));
                                continue;
                            }
                        }
                    }
                };
                let Some(Bound::Inst(j)) = inst.args.get(&x).cloned() else {
                    self.error(a.span, &decl, format!("`{x}` is not something `{cname}` is given (a parameter bound to a provider or a queue)"));
                    continue;
                };
                if let Some((_, _, k, ins)) = accepts.iter().find(|(px, _, _, _)| px == &x) {
                    if !ins.iter().any(|(e, _)| e == &y) {
                        self.error(a.span, &decl, format!("`{y}` is not an event `{cname}` receives through `{x}` ({k} publishes {}; those `{cname}` emits are its outputs, not inputs)", crate::system::and_list(&self.contract_events(&TypeExpr::named(nm(k, a.span))).unwrap_or_default().iter().map(|(e, _)| format!("`{e}`")).collect::<Vec<_>>())));
                        continue;
                    }
                }
                // The names the patterns bind (constructors aside), and a name of its own for
                // each `_`, which the step ranges over.
                let mut params: Vec<Param> = a.params.iter().filter(|p| !self.is_constructor(&p.name.text)).cloned().collect();
                let pats: Vec<Expr> = pats.iter().map(|p| self.name_wildcards(p, &mut params, &mut fresh)).collect();
                let call = Expr {
                    kind: ExprKind::Apply {
                        function: Box::new(ex(ExprKind::Field { target: Box::new(name_e(&x, on.span)), field: y.clone() }, on.span)),
                        args: pats.into_iter().map(|v| Arg { label: None, value: v }).collect(),
                    },
                    span: on.span,
                };
                // A clock's ticks and readings reach another component only by message (decided
                // 2026-12-19, T1): a handler of a clock's event joins the reader to the clock's own
                // step, a shared sense of time with no message.
                if self.is_clock(&j) && self.time_rules_apply(inst.comp) {
                    self.error(a.span, &decl, format!(
                        "`on {x}.{y}`: `{x}` is a clock, and a clock's ticks and readings reach another component only by message (decided 2026-12-19, T1: there is no shared sense of time, and a reading is a lower bound); give `{cname}` a queue on which it hears what the clock reads"
                    ));
                    continue;
                }
                let action = Action { name: nm(&format!("{x}.{y}"), a.name.span), params, on: Some(call), ..a.clone() };
                mine.push(Handler { comp: u.clone(), via: x, inst: j, event: y, action });
            }
            // Every input accepted is handled, every message of it covered, none twice.
            for (x, _, k, ins) in &accepts {
                for (y, tys) in ins {
                    let hs: Vec<&Handler> = mine.iter().filter(|h| &h.via == x && &h.event == y).collect();
                    let decl = format!("component `{cname}`");
                    // A component that reads an incoming slot by looking (`match x.try-receive`,
                    // 2026-12-18) reads it with its own steps: the take is not an input it must
                    // handle (`sketch-queue-reading.md` 2b).
                    if hs.is_empty() && k == super::RECEIVING_END && y == "receive" && component_looks_at(inst.comp, x) {
                        continue;
                    }
                    // A clock's events are not inputs of the components given it (decided
                    // 2026-12-19, T1): they hear it only by message, so there is nothing to handle.
                    let from_clock = matches!(inst.args.get(x), Some(Bound::Inst(j)) if self.is_clock(j));
                    if hs.is_empty() && from_clock && self.time_rules_apply(inst.comp) {
                        continue;
                    }
                    if hs.is_empty() {
                        let arm = match tys.len() {
                            0 => "()".to_string(),
                            1 => "m".to_string(),
                            n => format!("({})", vec!["_"; n].join(", ")),
                        };
                        self.error(inst.comp.span, &decl, format!(
                            "`{cname}` has no handler for its input `{x}.{y}` (`{x}` : {k}, whose events `{cname}` does not emit are inputs it accepts): every input a component accepts must be handled (decided 2026-12-12). Write `on {x}.{y}` and its arms (`{arm} -> ...`), with `()` where it is ignored"
                        ));
                        continue;
                    }
                    let rows: Vec<Vec<Expr>> = hs.iter().map(|h| call_args(h.action.on.as_ref().unwrap()).iter().map(|a| a.value.clone()).collect()).collect();
                    if let Some(w) = self.uncovered(&rows, tys) {
                        self.error(hs[0].action.span, &decl, format!(
                            "`{cname}` handles `{x}.{y}` but not `{x}.{y}({})`: the handlers of one input must cover every message it can carry, as a `match` must cover every case",
                            w.join(", ")
                        ));
                    }
                    // An arm for a case the connected library never sends (decided 2026-12-19,
                    // C9): its type, as the sending library declares it, has no such case, so the
                    // arm is never taken. Read from the declaration, not from a run.
                    if let (Some(Bound::Inst(j)), Some(Some(t))) = (inst.args.get(x), tys.first()) {
                        let sent = self.cases_sent(j, &inst.name, &t.name.text);
                        // Each arm's constructor: the handler's own pattern, or the arms of a
                        // `match` on the message it names.
                        let mut arms: Vec<(String, Span)> = Vec::new();
                        let known: Vec<String> = self.ctors_of(t).map(|cs| cs.into_iter().map(|(c, _)| c).collect()).or_else(|| self.declared_cases(inst.comp, &t.name.text)).unwrap_or_default();
                        let case = |c: &str| known.iter().any(|k| k == c);
                        for (h, r) in hs.iter().zip(&rows) {
                            match r.first().map(|p| (p, head_name(p))) {
                                Some((p, Some(c))) if case(c) => arms.push((c.to_string(), p.span)),
                                Some((Expr { kind: ExprKind::Name(v), .. }, _)) => {
                                    for e in h.action.effects.iter().flatten() {
                                        if let Effect::Match(m) = e {
                                            if matches!(&m.scrutinee.kind, ExprKind::Name(n) if n == v) {
                                                arms.extend(m.arms.iter().filter_map(|a| head_name(&a.pattern).filter(|c| case(c)).map(|c| (c.to_string(), a.pattern.span))));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        for (c, span) in arms {
                            if sent.is_empty() || sent.iter().any(|(_, _, cases)| cases.contains(&c)) {
                                continue;
                            }
                            let who = crate::system::and_list(&sent.iter().map(|(i, l, cases)| format!(
                                "`{i}` (library `{l}`, whose `{}` has {})",
                                t.name.text,
                                crate::system::and_list(&cases.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>())
                            )).collect::<Vec<_>>());
                            self.note(NoteKind::Finding, span, format!(
                                "warning: `{cname}`'s arm `{c}` of `on {x}.{y}` is never taken: only {who} sends on `{x}`, and none has a case `{c}` (decided 2026-12-19, C9)"
                            ));
                        }
                    }
                    for (i, r) in rows.iter().enumerate() {
                        for q in rows.iter().skip(i + 1) {
                            if r.len() == q.len() && r.iter().zip(q).all(|(a, b)| self.overlap(a, b)) {
                                self.error(hs[i].action.span, &decl, format!(
                                    "two handlers of `{cname}` take `{x}.{y}({})`: one message, one handler",
                                    r.iter().map(printer::expr).collect::<Vec<_>>().join(", ")
                                ));
                            }
                        }
                    }
                }
            }
            self.handlers.extend(mine);
        }
    }

    /// The events a contract publishes, its own and those of the contracts it extends, each with
    /// the types of its arguments in the terms of the use (`ChannelOut(Reply)`: `deliver(m : Reply)`).
    fn contract_events(&self, ty: &TypeExpr) -> Option<Vec<Event>> {
        // The slots on a core queue (2026-12-18): an incoming slot's input is `receive`; an
        // outgoing slot accepts nothing.
        let carried = || ty.args.first().map(|a| match &a.kind {
            ExprKind::Name(n) => TypeExpr::named(nm(n, a.span)),
            _ => TypeExpr::named(nm(&printer::expr(a), a.span)),
        });
        match ty.name.text.as_str() {
            super::RECEIVING_END => return Some(vec![("receive".to_string(), vec![carried()])]),
            super::SENDING_END => return Some(Vec::new()),
            _ => {}
        }
        let (k, _) = self.lib.contracts.get(&ty.name.text).copied()?;
        let mut sub: HashMap<String, String> = HashMap::new();
        for (p, a) in k.header().iter().zip(&ty.args) {
            if let ExprKind::Name(n) = &a.kind {
                sub.insert(p.name.text.clone(), n.clone());
            }
        }
        let mut out: Vec<Event> = Vec::new();
        for m in &k.members {
            if let Member::Action(a) = m {
                let tys = a.params.iter().map(|p| p.ty.as_ref().map(|t| match sub.get(&t.name.text) {
                    Some(n) => TypeExpr { name: nm(n, t.name.span), ..t.clone() },
                    None => t.clone(),
                })).collect();
                out.push((a.name.text.clone(), tys));
            }
        }
        for x in &k.extends {
            for e in self.contract_events(&TypeExpr::named(x.clone())).unwrap_or_default() {
                if !out.iter().any(|(n, _)| n == &e.0) {
                    out.push(e);
                }
            }
        }
        Some(out)
    }

    /// The events a contract (or one it extends) declares with `on`: the provider's inputs.
    fn contract_inputs(&self, ty: &TypeExpr) -> HashSet<String> {
        let Some((k, _)) = self.lib.contracts.get(&ty.name.text).copied() else { return HashSet::new() };
        let mut out: HashSet<String> = k.members.iter().filter_map(|m| match m {
            // `on each(brokers, b -> b.crashes)` handles the events of the machines it is given,
            // not an input of its own.
            Member::Action(a) if a.is_input() && !a.on.as_ref().is_some_and(|on| each_form(on).is_some()) => Some(a.name.text.clone()),
            _ => None,
        }).collect();
        for x in &k.extends {
            out.extend(self.contract_inputs(&TypeExpr::named(x.clone())));
        }
        out
    }

    fn is_constructor(&self, n: &str) -> bool {
        self.ctor_sum.contains_key(n) || matches!(n, "true" | "false" | "none")
    }

    /// `e` with each free name replaced by `f`, without capture, the spec's constructors read
    /// as constants in patterns (`crate::subst`).
    fn subst_expr(&self, e: &Expr, bound: &mut Vec<String>, f: &dyn Fn(&str) -> Option<Expr>) -> Expr {
        Substitution::new(f).with_constants(&|n| self.is_constructor(n)).expr(e, bound)
    }

    /// As `subst_expr`, for an effect.
    fn subst_effect(&self, e: &Effect, bound: &mut Vec<String>, f: &dyn Fn(&str) -> Option<Expr>) -> Effect {
        Substitution::new(f).with_constants(&|n| self.is_constructor(n)).effect(e, bound)
    }

    /// The sum a type names, if it names one.
    fn sum_of(&self, t: &TypeExpr) -> Option<&Vec<Alternative>> {
        if t.maybe {
            return None;
        }
        self.sums.get(&t.name.text)
    }

    /// `_` in an input's pattern becomes a name of its own (`_1`, ...), added to the handler's
    /// parameters: the step ranges over it.
    fn name_wildcards(&self, p: &Expr, params: &mut Vec<Param>, fresh: &mut usize) -> Expr {
        match &p.kind {
            ExprKind::Name(n) if n == "_" => {
                *fresh += 1;
                let x = format!("_{fresh}");
                params.push(Param { name: nm(&x, p.span), ty: None });
                name_e(&x, p.span)
            }
            ExprKind::Apply { function, args } => ex(
                ExprKind::Apply {
                    function: function.clone(),
                    args: args.iter().map(|a| Arg { label: a.label.clone(), value: self.name_wildcards(&a.value, params, fresh) }).collect(),
                },
                p.span,
            ),
            _ => p.clone(),
        }
    }

    /// The constructors of a type, each with the types of its fields, where the type is a sum,
    /// a maybe or `Boolean`.
    fn ctors_of(&self, t: &TypeExpr) -> Option<Vec<(String, Vec<Option<TypeExpr>>)>> {
        if t.maybe {
            return Some(vec![("some".into(), vec![Some(TypeExpr { maybe: false, ..t.clone() })]), ("none".into(), vec![])]);
        }
        if t.name.text == "Boolean" {
            return Some(vec![("true".into(), vec![]), ("false".into(), vec![])]);
        }
        let alts = self.sums.get(&t.name.text)?;
        Some(alts.iter().map(|a| (a.name.text.clone(), a.payload.iter().map(|p| p.ty.clone()).collect())).collect())
    }

    /// A pattern's head: a constructor with its arguments, or `None` for one that takes
    /// anything (`_` or a name it binds). A constant is a constructor of its own.
    fn pat_head<'e>(&self, p: &'e Expr) -> Option<(String, Vec<&'e Expr>)> {
        match &p.kind {
            ExprKind::Name(n) if self.is_constructor(n) => Some((n.clone(), Vec::new())),
            ExprKind::Name(_) => None,
            ExprKind::Apply { function, args } => match head_name(function) {
                Some(c) if self.is_constructor(c) || c == "some" => Some((c.to_string(), args.iter().map(|a| &a.value).collect())),
                _ => Some((printer::expr(p), Vec::new())),
            },
            _ => Some((printer::expr(p), Vec::new())),
        }
    }

    /// A message no row of patterns takes, shown as patterns, or none if they cover every one
    /// (Maranget's usefulness check, the cases enumerated from the types).
    fn uncovered(&self, rows: &[Vec<Expr>], tys: &[Option<TypeExpr>]) -> Option<Vec<String>> {
        if tys.is_empty() {
            return if rows.is_empty() { Some(Vec::new()) } else { None };
        }
        let wild = || name_e("_", Span::default());
        if let Some(cs) = tys[0].as_ref().and_then(|t| self.ctors_of(t)) {
            for (c, fields) in &cs {
                let mut sub: Vec<Vec<Expr>> = Vec::new();
                for r in rows {
                    match self.pat_head(&r[0]) {
                        None => {
                            let mut v: Vec<Expr> = (0..fields.len()).map(|_| wild()).collect();
                            v.extend(r[1..].iter().cloned());
                            sub.push(v);
                        }
                        Some((n, args)) if &n == c && args.len() == fields.len() => {
                            let mut v: Vec<Expr> = args.into_iter().cloned().collect();
                            v.extend(r[1..].iter().cloned());
                            sub.push(v);
                        }
                        _ => {}
                    }
                }
                let mut tys2 = fields.clone();
                tys2.extend(tys[1..].iter().cloned());
                if let Some(w) = self.uncovered(&sub, &tys2) {
                    let (args, rest) = w.split_at(fields.len());
                    let shown = if fields.is_empty() { c.clone() } else { format!("{c}({})", args.join(", ")) };
                    let mut out = vec![shown];
                    out.extend(rest.iter().cloned());
                    return Some(out);
                }
            }
            return None;
        }
        let rest: Vec<Vec<Expr>> = rows.iter().filter(|r| self.pat_head(&r[0]).is_none()).map(|r| r[1..].to_vec()).collect();
        self.uncovered(&rest, &tys[1..]).map(|w| {
            let mut out = vec!["_".to_string()];
            out.extend(w);
            out
        })
    }

    /// Can one message match both patterns?
    fn overlap(&self, a: &Expr, b: &Expr) -> bool {
        match (self.pat_head(a), self.pat_head(b)) {
            (None, _) | (_, None) => true,
            (Some((c, xs)), Some((d, ys))) => c == d && xs.len() == ys.len() && xs.iter().zip(&ys).all(|(x, y)| self.overlap(x, y)),
        }
    }

    /// The simplifications declared about each provider the design binds (METHOD-6): its own
    /// `asserts` items, and those of an extension bound in its place. Listed in every verdict
    /// resting on the provider (PRIN-11); never proved.
    ///
    /// An `asserts` must assert something (decided 2026-12-13): a body that is, or holds, a
    /// placeholder is an error, wherever the `asserts` is written. A written one narrows the
    /// model: `never(a)`, `a` an action of the provider, leaves every run that takes `a`
    /// unexplored; a durability promise links two views of a log (read where claims name a
    /// view); any other written claim is listed as not yet read, so the model is not narrowed by
    /// it, and the verdict says so.
    fn declared_simplifications(&mut self) {
        let insts: Vec<Inst<'a>> = self.instances.values().cloned().collect();
        let mut reported: BTreeSet<String> = BTreeSet::new();
        for i in insts {
            let owners: Vec<&Component> = std::iter::once(i.comp).chain(i.exts.iter().copied()).collect();
            for c in &owners {
                for m in &c.members {
                    let Member::Claim(k) = m else { continue };
                    if k.kind != ClaimKind::Asserts || !k.body.as_ref().is_none_or(has_placeholder) {
                        continue;
                    }
                    if reported.insert(format!("{}.{}", c.name.text, k.name.text)) {
                        self.error(k.span, &format!("asserts `{}` of `{}`", k.name.text, c.name.text), PLACEHOLDER_ASSERTS);
                    }
                }
            }
            if i.kind == Kind::User {
                continue;
            }
            let mut out = Vec::new();
            for (c, own) in owners.iter().map(|c| (*c, std::ptr::eq(*c, i.comp))) {
                for m in &c.members {
                    let Member::Claim(k) = m else { continue };
                    let Some(body) = k.body.as_ref().filter(|_| k.kind == ClaimKind::Asserts) else { continue };
                    if has_placeholder(body) {
                        continue;
                    }
                    let who = if own {
                        format!("`{}.{}` (declared by the provider about itself; not proved", c.name.text, k.name.text)
                    } else {
                        format!("`{}.{}` (asserted about `{}` by `{}` extending it; not proved", c.name.text, k.name.text, i.comp.name.text, c.name.text)
                    };
                    // R1's re-check: this assertion dropped, the model is not narrowed by it.
                    let key = Dropped::Narrowing(i.name.clone(), format!("{}.{}", c.name.text, k.name.text));
                    if dropped() == Some(key.clone()) {
                        continue;
                    }
                    match self.never_action(&i, body) {
                        Some(Ok((a, Some((names, c))))) => {
                            let shown = printer::expr(&c);
                            self.narrowed_when.entry((i.name.clone(), a.clone())).or_default().push((names, c));
                            let text = format!("{who}): `{}.{a}` never happens where `{shown}` holds, so its steps there are not explored", i.name);
                            self.basis.droppable.push((format!("assumption: {text}"), key));
                            self.basis.narrowings.entry(i.name.clone()).or_default().push(text);
                        }
                        Some(Ok((a, None))) => {
                            self.narrowed.entry(i.name.clone()).or_default().insert(a.clone());
                            let text = format!("{who}): `{}.{a}` never happens, so runs that take it are not explored", i.name);
                            self.basis.droppable.push((format!("assumption: {text}"), key));
                            self.basis.narrowings.entry(i.name.clone()).or_default().push(text);
                        }
                        Some(Err(why)) => self.error(k.span, &format!("asserts `{}` of `{}`", k.name.text, c.name.text), why),
                        None if self.is_durability_promise(body, &owners) => out.push(format!("{who}; a durability promise, read where a claim names a view of the log)")),
                        None => {
                            self.note(NoteKind::NotElaborated, k.span, format!("asserts `{}` of `{}`: {}: written, but the tool does not yet read this form, so the model is not narrowed by it", k.name.text, c.name.text, printer::expr(body)));
                            out.push(format!("{who}; written, but not yet read by the tool, so the model is not narrowed by it)"));
                        }
                    }
                }
            }
            if !out.is_empty() {
                self.basis.provider_asserts.entry(i.name.clone()).or_default().extend(out);
            }
        }
    }

    /// Does a written `asserts` say that action `a` of instance `i` never happens?
    fn is_narrowed(&self, i: &str, a: &str) -> bool {
        self.narrowed.get(i).is_some_and(|x| x.contains(a))
    }

    /// `never(a)`: the action `a` of provider `i` never happens. `None` where the body is not of
    /// this form; an error where it names no action of the provider.
    #[allow(clippy::type_complexity)]
    fn never_action(&self, i: &Inst<'a>, body: &Expr) -> Option<Result<(String, Option<(Vec<String>, Expr)>), String>> {
        let ExprKind::Apply { function, args } = &body.kind else { return None };
        if head_name(function) != Some("never") {
            return None;
        }
        // `never(a) when c`, `never(a(x, y)) when c` (decided 2026-12-13): the action never
        // happens where `c` holds, `x` and `y` naming its parameters.
        let when = args.iter().find(|a| a.label.as_deref() == Some(allium_surface::parser::NEVER_WHEN)).map(|a| a.value.clone());
        let args: Vec<&Arg> = args.iter().filter(|a| a.label.as_deref() != Some(allium_surface::parser::NEVER_WHEN)).collect();
        let [a] = args.as_slice() else {
            return Some(Err("`never(a)` takes one action of the provider".into()));
        };
        let (n, names) = match (&a.value.kind, &when) {
            (ExprKind::Name(n), _) => (n, Vec::new()),
            (ExprKind::Apply { function, args }, Some(_)) if head_name(function).is_some() && args.iter().all(|x| x.label.is_none() && matches!(&x.value.kind, ExprKind::Name(_))) => {
                (match &function.kind {
                    ExprKind::Name(n) => n,
                    _ => unreachable!(),
                }, args.iter().map(|x| head_name(&x.value).unwrap_or_default().to_string()).collect())
            }
            _ => return Some(Err(format!("`never({})`: name one action of `{}` (its arguments are read only with `when`, as names of its parameters)", printer::expr(&a.value), i.comp.name.text))),
        };
        let own: Vec<String> = i.comp.members.iter().filter_map(|m| match m {
            Member::Action(x) if !x.is_input() => Some(x.name.text.clone()),
            _ => None,
        }).collect();
        if own.contains(n) {
            let arity = i.comp.members.iter().find_map(|m| match m {
                Member::Action(x) if &x.name.text == n => Some(x.params.len()),
                _ => None,
            });
            if !names.is_empty() && arity != Some(names.len()) {
                return Some(Err(format!("`never({})`: `{n}` takes {} value(s)", printer::expr(&a.value), arity.unwrap_or(0))));
            }
            Some(Ok((n.clone(), when.map(|c| (names, c)))))
        } else {
            Some(Err(format!(
                "`never({n})`: `{}` has no action `{n}` of its own{}",
                i.comp.name.text,
                if own.is_empty() { String::new() } else { format!(" (it has {})", own.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")) }
            )))
        }
    }

    /// Does an `asserts` equate two views of the log it is about (`KeptKafka = emitted(KeptKafka)`)?
    fn is_durability_promise(&self, body: &Expr, owners: &[&Component]) -> bool {
        let me = |e: &Expr| -> bool {
            let n = match &e.kind {
                ExprKind::Name(n) => Some(n.as_str()),
                ExprKind::Apply { function, args } if matches!(head_name(function), Some("emitted" | "acknowledged")) && args.len() == 1 => match &args[0].value.kind {
                    ExprKind::Name(n) => Some(n.as_str()),
                    _ => None,
                },
                _ => None,
            };
            n.is_some_and(|n| owners.iter().any(|c| c.name.text == n))
        };
        matches!(&body.kind, ExprKind::Binary { op: BinaryOp::Eq, left, right } if me(left) && me(right))
    }

    // ---- Renaming -------------------------------------------------------------------------------

    /// An instance's names in flat terms: its state `x` is `inst.x`; a parameter bound to a value
    /// is the value; one bound to a type is the type; one bound to an instance is that instance.
    fn renamer(&self, inst: &str) -> impl Fn(&str) -> Option<Expr> + '_ {
        let i = &self.instances[inst];
        let own: HashSet<String> = i.states().map(|s| s.name.text.clone()).collect();
        let inst = inst.to_string();
        move |n: &str| -> Option<Expr> {
            if own.contains(n) {
                return Some(name_e(&format!("{inst}.{n}"), Span::default()));
            }
            match self.instances[&inst].args.get(n) {
                Some(Bound::Value(v)) => Some(v.clone()),
                Some(Bound::Type(t)) => Some(name_e(t, Span::default())),
                Some(Bound::Inst(j)) => Some(name_e(j, Span::default())),
                Some(Bound::Placeholder(t)) => Some(ex(ExprKind::Placeholder(t.clone()), Span::default())),
                None => None,
            }
        }
    }

    /// `xs |> iter(x -> effect)` (read as `every x.` over `match $in(xs, x)`): written out item by
    /// item where `xs` is a list the composition knows (`brokers := [world.b1, ...]`), in order,
    /// in one step; otherwise `$in` becomes `xs |> contains(...)` and stays under `every`.
    fn iter_items(&mut self, inst: &str, effects: &[Effect], params: &[String]) -> Vec<Effect> {
        let mut out = Vec::new();
        for e in effects {
            let Effect::Every { binders, effect } = e else {
                out.push(e.clone());
                continue;
            };
            let (Effect::Match(m), [b]) = (&**effect, binders.as_slice()) else {
                out.push(e.clone());
                continue;
            };
            let in_args = call_args(&m.scrutinee);
            let (Some("$in"), [xs, _]) = (head_name(&m.scrutinee), in_args.as_slice()) else {
                out.push(e.clone());
                continue;
            };
            let then: Vec<Effect> = m.arms.iter().find(|a| matches!(&a.pattern.kind, ExprKind::Name(t) if t == "true")).map(|a| a.effects.clone()).unwrap_or_default();
            let list = self.rename(inst, &xs.value, params);
            match &list.kind {
                ExprKind::Apply { function, args } if head_name(function) == Some("$list") => {
                    for item in args {
                        let x = b.name.text.clone();
                        let v = item.value.clone();
                        let sub = |n: &str| (n == x).then(|| v.clone());
                        let each: Vec<Effect> = then.iter().map(|t| self.subst_effect(t, &mut Vec::new(), &sub)).collect();
                        out.extend(self.iter_items(inst, &each, params));
                    }
                }
                _ => {
                    self.renamed_arms += 1;
                    let y = format!("{}'{}", b.name.text, self.renamed_arms);
                    let span = m.scrutinee.span;
                    let test = ex(ExprKind::ArmFn { pattern: Box::new(name_e(&y, span)), body: Box::new(bin(BinaryOp::Eq, name_e(&y, span), name_e(&b.name.text, span))) }, span);
                    let contains = apply_e("contains", vec![test, xs.value.clone()], span);
                    let mut m2 = m.clone();
                    m2.scrutinee = contains;
                    out.push(Effect::Every { binders: binders.clone(), effect: Box::new(Effect::Match(m2)) });
                }
            }
        }
        out
    }

    fn rename(&self, inst: &str, e: &Expr, bound: &[String]) -> Expr {
        let f = self.renamer(inst);
        let mut b = bound.to_vec();
        let e = if self.is_library_instance(inst) { rename_name(&hygienic_expr(e, &self.spec_names()), &self.lib_ctor_clash) } else { e.clone() };
        let e = self.inline_local_defs(inst, &e);
        let all = |items: &[String]| self.covers_every_identity(items);
        known_membership(&self.subst_expr(&e, &mut b, &f), &all)
    }

    /// Do `items` name every value of their identity type (every machine of that kind held as an
    /// identity)? Then membership among them always holds.
    fn covers_every_identity(&self, items: &[String]) -> bool {
        let Some(comp) = items.first().and_then(|i| self.instances.get(i)).map(|i| i.comp.name.text.clone()) else { return false };
        let of_kind: BTreeSet<&String> = self.identities.iter().filter(|m| self.instances.get(*m).is_some_and(|i| i.comp.name.text == comp)).collect();
        !of_kind.is_empty() && of_kind.iter().all(|m| items.contains(m)) && items.iter().all(|i| self.identities.contains(i))
    }

    /// The definitions a component writes for itself (`due-by(k : Key) : Boolean = ...` in
    /// `ClockTimer`, `late(k)` in `PromptTimer`), its own and those of what it extends: read
    /// over its state, so each use is replaced by the body, its parameters given by the
    /// arguments, before the component's names are renamed into the flat model.
    fn local_defs(&self, inst: &str) -> Vec<&'a Definition> {
        let Some(i) = self.instances.get(inst) else { return Vec::new() };
        std::iter::once(i.comp).chain(i.exts.iter().copied()).flat_map(|c| c.members.iter().filter_map(|m| match m {
            Member::Definition(d) => Some(d),
            _ => None,
        })).collect()
    }

    fn inline_local_defs(&self, inst: &str, e: &Expr) -> Expr {
        let defs = self.local_defs(inst);
        if defs.is_empty() {
            return e.clone();
        }
        fn go(me: &Design<'_>, defs: &[&Definition], e: &Expr, depth: u32) -> Expr {
            let find = |n: &str, arity: usize| defs.iter().find(|d| d.name.text == n && d.params.len() == arity).copied();
            let expand = |d: &Definition, args: Vec<Expr>| -> Expr {
                let map: HashMap<String, Expr> = d.params.iter().map(|p| p.name.text.clone()).zip(args).collect();
                let body = me.subst_expr(&d.body, &mut Vec::new(), &|x| map.get(x).cloned());
                if depth < 16 { go(me, defs, &body, depth + 1) } else { body }
            };
            match &e.kind {
                ExprKind::Apply { function, args } => {
                    if let ExprKind::Name(n) = &function.kind {
                        if let Some(d) = find(n, args.len()) {
                            return expand(d, args.iter().map(|a| go(me, defs, &a.value, depth)).collect());
                        }
                    }
                    e.map_children(&mut |c| go(me, defs, c, depth))
                }
                ExprKind::Name(n) => match find(n, 0) {
                    Some(d) => expand(d, Vec::new()),
                    None => e.clone(),
                },
                _ => e.map_children(&mut |c| go(me, defs, c, depth)),
            }
        }
        go(self, &defs, e, 0)
    }

    fn rename_type(&self, inst: &str, t: &TypeExpr) -> TypeExpr {
        let i = &self.instances[inst];
        let mut out = TypeExpr {
            args: t.args.iter().map(|a| self.rename(inst, a, &[])).collect(),
            labelled: t.labelled.iter().map(|(l, a)| (l.clone(), self.rename(inst, a, &[]))).collect(),
            ..t.clone()
        };
        if let Some(Bound::Type(n)) = i.args.get(&t.name.text) {
            out.name = nm(n, t.name.span);
        } else if self.contract_dimensions(inst).iter().any(|d| d.name.text == t.name.text) {
            // A dimension of a contract the instance satisfies (`Clock`'s `Ticks`): its own.
            out.name = nm(&format!("{inst}.{}", t.name.text), t.name.span);
        } else if let Some((p, d)) = t.name.text.split_once('.') {
            // `clock.Ticks`: the dimension of the instance `clock` is bound to.
            if let Some(Bound::Inst(j)) = i.args.get(p) {
                if self.contract_dimensions(j).iter().any(|x| x.name.text == d) {
                    out.name = nm(&format!("{j}.{d}"), t.name.span);
                }
            }
        }
        out
    }

    /// What a member's input does to its readiness, as the contract declaring the input says
    /// (`on crash stops`, `on recover starts`, decided 2026-12-18, R2; spelling provisional): read
    /// from the contracts the member satisfies and those they extend, by no name. A starting input
    /// with `within(clock.ticks, n)` is an opt-in restart bound, recorded here.
    fn input_readiness(&mut self, member: &str, input: &str, decl: &str) -> Option<Readiness> {
        let i = self.instances.get(member)?.clone();
        let mut found: Option<Readiness> = None;
        let sats: Vec<&'a TypeExpr> = std::iter::once(i.comp).chain(i.exts.iter().copied()).flat_map(|c| c.satisfies.iter()).collect();
        for sat in sats {
            // The contract satisfied, and those it extends: the first declares the parameters the
            // satisfies clause gives.
            let mut chain: Vec<(&'a Component, bool)> = Vec::new();
            let mut todo: Vec<(String, bool)> = vec![(sat.name.text.clone(), true)];
            let mut seen = HashSet::new();
            while let Some((c, direct)) = todo.pop() {
                if !seen.insert(c.clone()) {
                    continue;
                }
                let Some((k, _)) = self.lib.contracts.get(&c).copied() else { continue };
                chain.push((k, direct));
                todo.extend(k.extends.iter().map(|x| (x.text.clone(), false)));
            }
            for (k, _direct) in chain {
                for m in &k.members {
                    let Member::Action(a) = m else { continue };
                    if !a.is_input() || a.name.text != input {
                        continue;
                    }
                    let Some(r) = &a.readiness else { continue };
                    match r {
                        Readiness::Starts { within: Some(w) } => {
                            // No wall-clock promise in a spec (decided 2026-12-19, A4): a restart
                            // bound is withdrawn; the component restarts eventually while its machine
                            // runs, and a figure for how soon is a service level for monitoring.
                            self.error(a.span, decl, format!(
                                "`on {input} starts {}` of `{}`: a restart bound is withdrawn (decided 2026-12-19: a spec makes no wall-clock promise). The component restarts eventually while its machine runs; how soon is a service level for monitoring, not something a verdict rests on",
                                printer::expr(w), k.name.text
                            ));
                            found = Some(r.clone());
                        }
                        _ => {
                            if found.is_none() {
                                found = Some(r.clone());
                            }
                        }
                    }
                }
            }
        }
        found
    }

    /// The dimensions declared by the contracts an instance satisfies, directly, through the
    /// contracts they extend, or through the components it was bound as (`SkewingClock
    /// satisfies Clock`, whose `dimension Ticks of Natural` is each clock's own unit). Each
    /// instance has its own: `ist.Ticks` and `clock.Ticks` are different units (decided
    /// 2026-12-17, questions 3 and 10: no silent conversion across clocks).
    fn contract_dimensions(&self, inst: &str) -> Vec<&'a Dimension> {
        let Some(i) = self.instances.get(inst) else { return Vec::new() };
        let mut contracts: Vec<String> = std::iter::once(i.comp).chain(i.exts.iter().copied()).flat_map(|c| c.satisfies.iter().map(|s| s.name.text.clone())).collect();
        let mut seen = HashSet::new();
        let mut out: Vec<&'a Dimension> = Vec::new();
        while let Some(c) = contracts.pop() {
            if !seen.insert(c.clone()) {
                continue;
            }
            let Some((k, _)) = self.lib.contracts.get(&c).copied() else { continue };
            contracts.extend(k.extends.iter().map(|x| x.text.clone()));
            for m in &k.members {
                if let Member::Dimension(d) = m {
                    if !out.iter().any(|x| x.name.text == d.name.text) {
                        out.push(d);
                    }
                }
            }
        }
        out
    }

    /// The readiness of each member a wired input stops (decided 2026-12-18, R2), and, where it
    /// states a restart bound, how many of the bound's events have passed while it is down.
    fn readiness_states(&mut self) {
        let span = self.comp.span;
        let machines: BTreeSet<String> = self.wirings.iter().filter(|w| matches!(w.readiness, Some(Readiness::Starts { .. })) && self.stoppable.contains(&w.member)).map(|w| w.host.clone()).collect();
        for h in machines {
            let running = format!("{h}.$running");
            self.states.insert(running.clone(), StateRole { owner: Some(h.clone()), ..Default::default() });
            self.members.push(Member::State(State {
                ghost: false,
                store: None,
                name: nm(&running, span),
                params: None,
                result: Some(TypeExpr::named(nm("Boolean", span))),
                start: Some(name_e("true", span)),
                span,
            }));
        }
        let members: Vec<String> = self.stoppable.iter().cloned().collect();
        for m in members {
            let owner = self.instances.get(&m).filter(|i| i.kind == Kind::Model).map(|_| m.clone());
            let ready = format!("{m}.$ready");
            self.states.insert(ready.clone(), StateRole { owner: owner.clone(), ..Default::default() });
            self.members.push(Member::State(State {
                ghost: false,
                store: None,
                name: nm(&ready, span),
                params: None,
                result: Some(TypeExpr::named(nm("Boolean", span))),
                start: Some(name_e("true", span)),
                span,
            }));
            if self.restart_bounds.iter().any(|b| b.member == m) && dropped() != Some(Dropped::RestartBound(m.clone())) {
                let waited = format!("{m}.$waited");
                self.states.insert(waited.clone(), StateRole { owner, ..Default::default() });
                self.members.push(Member::State(State {
                    ghost: false,
                    store: None,
                    name: nm(&waited, span),
                    params: None,
                    result: Some(TypeExpr::named(nm("Natural", span))),
                    start: Some(ex(ExprKind::Number("0".into()), span)),
                    span,
                }));
            }
        }
    }

    /// Each instance's own copy of the dimensions its contracts declare (`ist.Ticks`), declared
    /// once in the flat model.
    fn contract_dimension_worlds(&mut self) {
        let names: Vec<String> = self.instances.keys().cloned().collect();
        for n in names {
            for d in self.contract_dimensions(&n) {
                let flat = format!("{n}.{}", d.name.text);
                if self.world_names.insert(flat.clone()) {
                    self.members.push(Member::Dimension(Dimension { name: nm(&flat, d.name.span), ..d.clone() }));
                }
            }
        }
    }

    fn rename_effect(&self, inst: &str, e: &Effect, bound: &[String]) -> Effect {
        let f = self.renamer(inst);
        let mut b = bound.to_vec();
        let e = if self.is_library_instance(inst) { rename_name_effect(&hygienic_effect(e, &self.spec_names()), &self.lib_ctor_clash) } else { e.clone() };
        self.subst_effect(&e, &mut b, &f)
    }

    /// Is `inst` a library's component (its text the library's, read in the library's scope)?
    fn is_library_instance(&self, inst: &str) -> bool {
        self.instances.get(inst).is_some_and(|i| !i.local)
    }

    /// The names the spec takes from libraries by `refer`.
    fn spec_referred(&self) -> HashSet<String> {
        self.spec.items.iter().filter_map(|i| match i {
            Item::Import(im) => Some(im.names.iter().map(|r| r.name.text.clone()).collect::<Vec<_>>()),
            _ => None,
        }).flatten().collect()
    }

    /// Each name the spec declares at the top, with what it is: its types' constructors, givens,
    /// entities and definitions.
    fn spec_declared(&self) -> HashMap<String, String> {
        let mut out = HashMap::new();
        for i in &self.spec.items {
            let Item::Member(m) = i else { continue };
            match m {
                Member::Type(t) => {
                    if let Some(TypeDef::Sum(alts)) = &t.definition {
                        for a in alts {
                            out.insert(a.name.text.clone(), format!("a constructor of its `{}`", t.name.text));
                        }
                    }
                }
                Member::Given(g) => {
                    out.insert(g.name.text.clone(), "a given".to_string());
                }
                Member::Definition(d) => {
                    out.insert(d.name.text.clone(), "a definition".to_string());
                }
                _ => {}
            }
        }
        out
    }

    /// The names the spec itself declares at the top (givens, entities and their identity
    /// fields, definitions): a library's text never sees them
    /// (scoping, found 2026-12-20: a library's pattern `at-most(n, _)` read `n` as the spec's
    /// constant `n` and stopped covering its case).
    fn spec_names(&self) -> HashSet<String> {
        let mut out = HashSet::new();
        for i in &self.spec.items {
            let Item::Member(m) = i else { continue };
            match m {
                Member::Given(g) => {
                    out.insert(g.name.text.clone());
                }
                Member::Entity(e) => {
                    out.insert(e.name.text.clone());
                    out.extend(e.identity.iter().map(|p| p.name.text.clone()));
                }
                Member::Definition(d) => {
                    out.insert(d.name.text.clone());
                }
                _ => {}
            }
        }
        out
    }

    // ---- The world, state and claims ----------------------------------------------------------

    fn world(&mut self) {
        for i in &self.spec.items {
            if let Item::Member(m) = i {
                match m {
                    Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_) => self.members.push(m.clone()),
                    Member::Definition(d) if is_scope_value(&d.body, self.spec) => {}
                    Member::Definition(_) => self.members.push(m.clone()),
                    Member::Link(_) => {}
                    // A named assumption of the world (core forms Q10).
                    Member::Claim(k) if k.kind == ClaimKind::Asserts && k.body.is_some() => self.members.extend(assumption_given(k)),
                    _ => self.error(Span::default(), "the world", "only declarations of the world belong outside a component"),
                }
            }
        }
    }

    /// What a library provider whose model runs is written over (2026-12-13): the declarations
    /// of the world in its library's file (`type Acks = all | leader-only | none`, `type Group`),
    /// the types and givens declared in the contracts it satisfies (`OrderedLog`'s `Record`,
    /// `Partition`, `Consumer`), and its own (`given group-of(c : Consumer) : Group`). Each is
    /// one declaration however many instances run (a type is a set of values, shared), and a name
    /// the spec declares itself is the spec's.
    fn provider_worlds(&mut self) {
        // Constructors of library types (not taken into the spec by `refer`) that the spec also
        // declares: renamed apart in every library text read below.
        let declared = self.spec_declared();
        let referred = self.spec_referred();
        for spec in self.lib.specs.clone() {
            for item in &spec.items {
                let Item::Member(Member::Type(t)) = item else { continue };
                // A type the spec takes by `refer` is read in the spec's own scope: its
                // constructors are the spec's to use, clash or not (reported below).
                if self.world_names.contains(&t.name.text) || referred.contains(&t.name.text) {
                    continue;
                }
                if let Some(TypeDef::Sum(alts)) = &t.definition {
                    for a in alts {
                        if declared.contains_key(&a.name.text) && !self.lib_ctor_clash.contains(&a.name.text) {
                            self.lib_ctor_clash.push(a.name.text.clone());
                        }
                    }
                }
            }
        }
        // A library process held as a component (`Kafka-3-7-1(..., writes := writes)`) brings its library's
        // types as a provider does.
        let models: Vec<String> = self.instances.values().filter(|i| matches!(i.kind, Kind::Model | Kind::User) && !i.local).map(|i| i.name.clone()).collect();
        let mut added: Vec<(String, String)> = Vec::new();
        for n in models {
            let inst = self.instances[&n].clone();
            let mut found: Vec<&'a Member> = Vec::new();
            if let Some((_, i)) = self.lib.providers.get(&inst.comp.name.text).copied() {
                for item in &self.lib.specs[i].items {
                    if let Item::Member(m @ (Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_) | Member::Definition(_))) = item {
                        found.push(m);
                    }
                }
            }
            let mut contracts: Vec<String> = inst.comp.satisfies.iter().map(|s| s.name.text.clone()).collect();
            let mut seen = HashSet::new();
            while let Some(c) = contracts.pop() {
                if !seen.insert(c.clone()) {
                    continue;
                }
                let Some((k, _)) = self.lib.contracts.get(&c).copied() else { continue };
                contracts.extend(k.extends.iter().map(|x| x.text.clone()));
                found.extend(k.members.iter().filter(|m| matches!(m, Member::Type(_) | Member::Given(_))));
            }
            found.extend(inst.comp.members.iter().filter(|m| matches!(m, Member::Type(_) | Member::Given(_))));
            for m in found {
                let name = match m {
                    Member::Type(t) => &t.name.text,
                    Member::Dimension(d) => &d.name.text,
                    Member::Entity(e) => &e.name.text,
                    Member::Given(g) => &g.name.text,
                    Member::Definition(d) => &d.name.text,
                    _ => continue,
                };
                if self.world_names.contains(name) {
                    // A type the spec names through an import (`refer [Crash]`): its constructors
                    // are still the library's, and known as constructors.
                    if let Member::Type(t) = m {
                        if let Some(TypeDef::Sum(alts)) = &t.definition {
                            for a in alts {
                                self.ctor_sum.entry(a.name.text.clone()).or_insert_with(|| t.name.text.clone());
                            }
                            // A type with fewer cases fits inside one with more (decided
                            // 2026-12-19, C9): the composition reads the one with more, so every
                            // receiver's coverage is checked against every case that can be sent.
                            if let Some(have) = self.sums.get(name) {
                                let shown = |a: &Alternative| (a.name.text.clone(), a.payload.iter().map(printer::param).collect::<Vec<_>>());
                                let wider: Vec<_> = alts.iter().map(shown).collect();
                                if have.len() < alts.len() && have.iter().all(|h| wider.contains(&shown(h))) {
                                    self.sums.insert(name.clone(), alts.clone());
                                }
                            }
                        }
                    }
                    continue;
                }
                self.world_names.insert(name.clone());
                if let Member::Type(t) = m {
                    if let Some(TypeDef::Sum(alts)) = &t.definition {
                        // A constructor of the library's type that the spec also declares (as a
                        // constructor of its own, a given or a definition): one name, two meanings.
                        // Reported, never resolved silently (library scope, 2026-12-20).
                        let spec_declared = self.spec_declared();
                        for a in alts {
                            if let Some(what) = spec_declared.get(&a.name.text) {
                                let span = self.comp.span;
                                self.note(NoteKind::Finding, span, format!(
                                    "`{}` is a constructor of the library's `{}` ({}) and also {what} in the spec: one name with two meanings, told apart only by type where both can be read. Renaming the spec's would make each use plain",
                                    a.name.text, t.name.text, inst.describe()
                                ));
                            }
                        }
                        let alts: Vec<Alternative> = alts.iter().map(|a| if self.lib_ctor_clash.contains(&a.name.text) { Alternative { name: nm(&format!("{}'lib", a.name.text), a.name.span), ..a.clone() } } else { a.clone() }).collect();
                        for a in &alts {
                            self.ctor_sum.insert(a.name.text.clone(), t.name.text.clone());
                            self.world_names.insert(a.name.text.clone());
                        }
                        self.sums.insert(t.name.text.clone(), alts.clone());
                    }
                }
                added.push((name.clone(), inst.describe()));
                // Read in the library's scope: a name the library binds in a pattern is its own,
                // whatever the spec declares.
                let m = match m {
                    Member::Definition(d) => Member::Definition(Definition { body: rename_name(&hygienic_expr(&d.body, &self.spec_names()), &self.lib_ctor_clash), ..d.clone() }),
                    Member::Type(t) => match &t.definition {
                        Some(TypeDef::Sum(alts)) if alts.iter().any(|a| self.lib_ctor_clash.contains(&a.name.text)) => Member::Type(TypeDecl {
                            definition: Some(TypeDef::Sum(alts.iter().map(|a| if self.lib_ctor_clash.contains(&a.name.text) { Alternative { name: nm(&format!("{}'lib", a.name.text), a.name.span), ..a.clone() } } else { a.clone() }).collect())),
                            ..t.clone()
                        }),
                        _ => m.clone(),
                    },
                    other => other.clone(),
                };
                self.members.push(m);
            }
        }
        if !added.is_empty() {
            let span = self.comp.span;
            self.note(NoteKind::Assumed, span, format!(
                "declared by the providers whose models run, one each however many instances run: {}",
                added.iter().map(|(n, by)| format!("`{n}` ({by})")).collect::<Vec<_>>().join(", ")
            ));
        }
    }

    fn state(&mut self) {
        let users: Vec<String> = self.instances.values().filter(|i| matches!(i.kind, Kind::User | Kind::Model)).map(|i| i.name.clone()).collect();
        for u in users {
            let inst = self.instances[&u].clone();
            for s in inst.states() {
                let flat = format!("{u}.{}", s.name.text);
                let decl = format!("state `{}` of `{}`", s.name.text, inst.comp.name.text);
                let Some(start) = &s.start else {
                    self.error(s.span, &decl, "a state's start value is given where it is declared (`= ...`)");
                    continue;
                };
                let params: Option<Vec<Param>> = s.params.as_ref().map(|ps| ps.iter().map(|p| Param { name: p.name.clone(), ty: p.ty.as_ref().map(|t| self.rename_type(&u, t)) }).collect());
                let bound: Vec<String> = s.params.iter().flatten().map(|p| p.name.text.clone()).collect();
                let flat_state = State {
                    ghost: s.ghost,
                    store: None,
                    name: nm(&flat, s.name.span),
                    params,
                    result: s.result.as_ref().map(|t| self.rename_type(&u, t)),
                    start: Some(self.rename(&u, start, &bound)),
                    span: s.span,
                };
                let mut role = StateRole { owner: (inst.kind == Kind::Model).then(|| u.clone()), ghost: s.ghost, ..Default::default() };
                if let Some(st) = &s.store {
                    match inst.args.get(&st.text) {
                        Some(Bound::Inst(j)) if self.instances[j].kind == Kind::Store => {
                            // One store bound into several components with no key telling their
                            // state apart (FR-08): shared, or one each? Not guessed (2026-12-12).
                            let others: Vec<String> = self.placed.get(j).into_iter().flatten().filter_map(|f| f.split_once('.').map(|(o, _)| o.to_string())).filter(|o| o != &u).collect::<BTreeSet<_>>().into_iter().collect();
                            if !others.is_empty() && !self.shared_reported.contains(j) {
                                self.shared_reported.insert(j.clone());
                                self.error(st.span, &decl, format!(
                                    "state shared between components {} and `{u}`: the store `{j}` is bound into each, with no key telling their state apart. Say whether it is shared or separate (bind a store to each, or key the state by the component)",
                                    crate::system::and_list(&others.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>())
                                ));
                            }
                            self.placed.entry(j.clone()).or_default().push(flat.clone());
                            role.placed = Some(j.clone());
                        }
                        _ => {
                            self.error(st.span, &decl, format!("`{}` is not a store parameter of `{}`", st.text, inst.comp.name.text));
                            continue;
                        }
                    }
                } else if inst.kind == Kind::User && !s.ghost {
                    self.note(NoteKind::Finding, s.span, format!("`{flat}` is not declared through a store: the tool keeps it across every restart"));
                }
                self.declared.insert(flat.clone(), flat_state.clone());
                self.states.insert(flat, role);
                self.members.push(Member::State(flat_state));
            }
        }
    }

    /// D6 (decided 2026-12-20): a deadline claim whose end comes from a reading the acting component did not request is
    /// warned about. A claim `h <= s + n` over the items a component sends (`confirmed(_, s, h)`) takes the end of its
    /// interval, `h`, from what the component puts in that place. Where that is a reading heard on a queue whose sender
    /// sends it in its own step, or in answer to someone else, it is pushed: it may be older than the end it stands for,
    /// so the interval reads shorter than it was. Only a reading sent in answer to the component's own request bounds
    /// the end from above (to overstate an interval, read before its start and request after its end).
    fn pushed_readings(&mut self) {
        let users: Vec<String> = self.instances.values().filter(|i| i.kind == Kind::User && !Self::is_composite(i.comp)).map(|i| i.name.clone()).collect();
        for u in users {
            let inst = self.instances[&u].clone();
            // Each claim the component makes, with what its contract's parameters stand for.
            let mut claims: Vec<(String, Expr, Span, HashMap<String, Expr>)> = Vec::new();
            for m in &inst.comp.members {
                if let Member::Claim(c) = m {
                    if let Some(b) = &c.body {
                        claims.push((c.name.text.clone(), b.clone(), c.span, HashMap::new()));
                    }
                }
            }
            for sat in &inst.comp.satisfies {
                let Some((k, _)) = self.lib.contracts.get(&sat.name.text).copied() else { continue };
                let header = k.header();
                let mut map = HashMap::new();
                for (i, a) in sat.args.iter().enumerate() {
                    match &a.kind {
                        ExprKind::Binary { op: BinaryOp::Eq, left, right } if matches!(left.kind, ExprKind::Name(_)) => {
                            if let ExprKind::Name(n) = &left.kind {
                                map.insert(n.clone(), (**right).clone());
                            }
                        }
                        _ => {
                            if let Some(p) = header.get(i) {
                                map.insert(p.name.text.clone(), a.clone());
                            }
                        }
                    }
                }
                for m in &k.members {
                    if let Member::Claim(c) = m {
                        if let Some(b) = &c.body {
                            claims.push((c.name.text.clone(), b.clone(), c.span, map.clone()));
                        }
                    }
                }
            }
            for (claim, body, span, map) in claims {
                let mut intervals = Vec::new();
                interval_ends(&body, &map, &mut intervals);
                for (queue_param, ctor, at, end) in intervals {
                    // What the component puts in that place, where it sends `ctor` on that queue.
                    let mut sites = Vec::new();
                    for m in &inst.comp.members {
                        if let Member::Action(a) = m {
                            sends_of(a, &queue_param, &ctor, at, &mut sites);
                        }
                    }
                    let mut warned = BTreeSet::new();
                    let mut found: Vec<(Span, String)> = Vec::new();
                    for (put, heard) in sites {
                        for (source, via) in reading_sources(inst.comp, &put, &heard) {
                            let Some(Bound::Inst(q)) = inst.args.get(&source) else { continue };
                            for w in self.instances.values().filter(|w| w.name != u && w.args.values().any(|b| matches!(b, Bound::Inst(j) if j == q))) {
                                let Some(wp) = w.args.iter().find(|(_, b)| matches!(b, Bound::Inst(j) if j == q)).map(|(p, _)| p.clone()) else { continue };
                                for a in w.comp.members.iter().filter_map(|m| if let Member::Action(a) = m { Some(a) } else { None }) {
                                    if !sends_on(a.effects.as_deref().unwrap_or(&[]), &wp) {
                                        continue;
                                    }
                                    // Sent in answer to `u`'s own request: in a handler of a queue `u` sends on.
                                    let asked_by_u = a.on.as_ref().and_then(|o| receive_param(o)).and_then(|rp| match w.args.get(&rp) {
                                        Some(Bound::Inst(rq)) => Some(inst.args.values().any(|b| matches!(b, Bound::Inst(j) if j == rq))),
                                        _ => None,
                                    });
                                    if asked_by_u == Some(true) {
                                        continue;
                                    }
                                    let how = match &a.on {
                                        None => format!("in its own step `{}`", a.name.text),
                                        Some(_) => format!("in answer to `{}`, not to `{u}`", a.name.text),
                                    };
                                    let key = (printer::expr(&put), q.clone());
                                    if !warned.insert(key) {
                                        continue;
                                    }
                                    found.push((span, format!(
                                        "warning: `{claim}` takes the end of its interval (`{end}`, of `{ctor}` sent on `{queue_param}`) from `{}`{via}, a reading `{}` pushes on `{q}` {how}, not one `{u}` requested: a pushed reading may be older than the end it stands for, so the interval can read shorter than it was (decided 2026-12-20, D6: to overstate an interval, read before its start and request after its end)",
                                        printer::expr(&put),
                                        w.name
                                    )));
                                }
                            }
                        }
                    }
                    for (sp, text) in found {
                        self.note(NoteKind::Finding, sp, text);
                    }
                }
            }
        }
    }

    /// The guarantees of the contracts each component satisfies, in flat terms: a contract
    /// parameter typed as a log is the sequence of appends the instance bound to it takes part
    /// in.
    fn claims_of_contracts(&mut self) {
        let users: Vec<String> = self.instances.values().filter(|i| i.kind == Kind::User).map(|i| i.name.clone()).collect();
        let users_all = users.clone();
        for u in users {
            let inst = self.instances[&u].clone();
            for s in &inst.comp.satisfies {
                let decl = format!("`{} satisfies {}`", inst.comp.name.text, printer::type_expr(s));
                let Some((k, _)) = self.lib.contracts.get(&s.name.text).copied() else {
                    self.error(s.span, &decl, format!("unknown contract `{}`", s.name.text));
                    continue;
                };
                let header = k.header();
                if header.len() != s.args.len() {
                    self.error(s.span, &decl, format!("`{}` takes {} argument(s), found {}", k.name.text, header.len(), s.args.len()));
                    continue;
                }
                // Mapping in the arguments (2026-12-13): `sent = requests.sent`, one per parameter.
                let Some(args) = self.mapped_args(header, &s.args, &decl) else { continue };
                // Each contract parameter: the sequence it names, a value, or a placeholder.
                let mut sub: HashMap<String, Expr> = HashMap::new();
                let mut placeholders: HashMap<String, String> = HashMap::new();
                // Log parameters: the instance and the message type, for the views a claim names.
                let mut log_params: HashMap<String, (String, String)> = HashMap::new();
                // Parameters bound to a published view (2026-12-13): the state keeping it, its
                // message type, and the instances whose events it holds.
                let mut viewed: HashMap<String, ViewOf> = HashMap::new();
                // A contract over queue slots (`Kafka-3-7-1(..., reads : Outgoing(Entry), ...)`), taken
                // on by a component or run as itself: its guarantees read the slots' histories
                // (`reads.sent`), each a published view of the queue the slot is given.
                let mut slots: HashSet<String> = HashSet::new();
                for (p, a) in header.iter().zip(&args) {
                    let a = *a;
                    if let ExprKind::Field { target, field } = &a.kind {
                        match self.published_view(&inst, target, field, p) {
                            Ok(v) => {
                                // Whose events the view holds, beside the claim that reads it
                                // (cold review H6: the mapping chooses what a claim is about).
                                let whose = if v.owners.is_empty() {
                                    "the events of no component".to_string()
                                } else {
                                    format!("the events of {}", crate::system::and_list(&v.owners.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>()))
                                };
                                self.basis.view_owners.push((k.name.text.clone(), format!(
                                    "view: `{}` is `{}`, {whose} (as `{}` satisfies `{}`)",
                                    p.name.text, v.shown, inst.comp.name.text, k.name.text
                                )));
                                sub.insert(p.name.text.clone(), name_e(&v.state, a.span));
                                viewed.insert(p.name.text.clone(), v);
                            }
                            Err(m) => self.error(a.span, &decl, m),
                        }
                        continue;
                    }
                    let target = match &a.kind {
                        ExprKind::Name(n) => inst.args.get(n).cloned(),
                        ExprKind::Placeholder(t) => Some(Bound::Placeholder(t.clone())),
                        // A value computed from the component's parameters (2026-12-13:
                        // `satisfies UniformCharacters(otp-character(alphabet))`).
                        ExprKind::Apply { .. } => Some(Bound::Value(self.rename(&u, a, &[]))),
                        _ => None,
                    };
                    match target {
                        // A described contract run as itself (`Kafka-3-7-1(...)`): its guarantees
                        // read its slots' histories (`reads.sent`) as the wiring gives them.
                        Some(Bound::Inst(_)) if p.ty.as_ref().is_some_and(|t| matches!(t.name.text.as_str(), "Incoming" | "Outgoing")) => {
                            slots.insert(p.name.text.clone());
                            // Only the views a guarantee names are kept: each kept view is a growing
                            // history in every state, so an unread one only multiplies states.
                            let texts: Vec<String> = k.members.iter().filter_map(|m| match m { Member::Claim(c) => c.body.as_ref().map(printer::expr), _ => None }).collect();
                            let named = |view: &str| {
                                let w = format!("{}.{view}", p.name.text);
                                texts.iter().any(|t| t.match_indices(&w).any(|(i, _)| {
                                    let before = t[..i].chars().last();
                                    let after = t[i + w.len()..].chars().next();
                                    !before.is_some_and(|c| c.is_alphanumeric() || c == '-' || c == '.') && !after.is_some_and(|c| c.is_alphanumeric() || c == '-')
                                }))
                            };
                            for view in ["sent", "received"].into_iter().filter(|v| named(v)) {
                                if let Ok(v) = self.published_view(&inst, &name_e(&p.name.text, a.span), view, p) {
                                    let key = format!("{}.{view}", p.name.text);
                                    sub.insert(key.clone(), name_e(&v.state, a.span));
                                    viewed.insert(key, v);
                                }
                            }
                        }
                        Some(Bound::Inst(j)) => {
                            // A log no guarantee reads is not kept: its contents would only
                            // multiply the states.
                            let read = k.members.iter().any(|m| matches!(m, Member::Claim(c) if c.body.as_ref().is_some_and(|b| names_in(b).contains(&p.name.text))));
                            let is_log = read && p.ty.as_ref().is_some_and(|t| t.name.text == "AppendLog");
                            // A queue's end read by a claim: `emitted(q)` is what its producers sent
                            // into it, in order (PRIN-10: each send is the producer's event).
                            if read && self.instances[&j].kind == Kind::Queue {
                                match self.queue_shape(&j) {
                                    Ok(shape) => {
                                        log_params.insert(p.name.text.clone(), (j.clone(), shape.message));
                                    }
                                    Err(m) => self.error(a.span, &decl, m),
                                }
                                continue;
                            }
                            if is_log {
                                let msg = p.ty.as_ref().and_then(|t| t.args.first()).map(printer::expr);
                                let Some(msg) = msg else {
                                    self.error(s.span, &decl, format!("`{}` : AppendLog needs the type of message it carries", p.name.text));
                                    continue;
                                };
                                let pc = self.instances[&j].comp;
                                if !pc.satisfies.iter().any(|x| x.name.text == "AppendLog") {
                                    self.error(a.span, &decl, format!("`{}` is bound to `{j}` ({}), which does not satisfy `AppendLog`", p.name.text, pc.name.text));
                                    continue;
                                }
                                if let Some(m0) = self.logs.get(&j).or(self.acked.get(&j)) {
                                    if m0 != &msg {
                                        self.error(a.span, &decl, format!("`{j}` is read as a log of `{m0}` and of `{msg}`; one log, one kind of message, for now"));
                                        continue;
                                    }
                                }
                                log_params.insert(p.name.text.clone(), (j.clone(), msg));
                            } else {
                                sub.insert(p.name.text.clone(), name_e(&j, a.span));
                            }
                        }
                        Some(Bound::Value(v)) => {
                            sub.insert(p.name.text.clone(), v);
                        }
                        Some(Bound::Placeholder(t)) => {
                            placeholders.insert(p.name.text.clone(), t);
                        }
                        // A type parameter passed on (`satisfies Kafka-3-7-1(Entry, ...)`).
                        Some(Bound::Type(t)) => {
                            sub.insert(p.name.text.clone(), name_e(&t, a.span));
                        }
                        _ => self.error(a.span, &decl, format!("`{}` is not a parameter of `{}`", printer::expr(a), inst.comp.name.text)),
                    }
                }
                for m in &k.members {
                    let Member::Claim(c) = m else { continue };
                    let taken = self.claims.contains_key(&c.name.text) || self.basis.liveness.iter().any(|l| l.name == c.name.text) || self.basis.probabilities.iter().any(|p| p.name == c.name.text) || self.basis.fairness.values().any(|(_, n)| n == &c.name.text);
                    // A library contract several instances take on names each one's claims by its instance,
                    // the first included (the cold review of 14: the abroad trail's claims read as
                    // Kafka's in general).
                    // Only a library's contract, taken on by several components (not the composites
                    // around them): a spec's own contract keeps its plain names.
                    let from_library = self.lib.contracts.get(&k.name.text).is_some_and(|(_, i)| *i > 0);
                    let shared = from_library && users_all.iter().filter(|x| !Self::is_composite(self.instances[*x].comp) && self.instances[*x].comp.satisfies.iter().any(|t| t.name.text == k.name.text)).count() > 1;
                    let name = if taken || shared { format!("{u}.{}", c.name.text) } else { c.name.text.clone() };
                    self.basis.contract_claims.push((name.clone(), u.clone(), inst.comp.name.text.clone()));
                    // A library's own component taking on a contract (E1, 2026-12-20): its failure
                    // is the library's own check failing at use.
                    if let Some((_, i)) = self.lib.providers.get(&inst.comp.name.text).copied().filter(|(_, i)| *i > 0) {
                        let library = match &self.lib.versions[i] {
                            Some((n, v)) => format!("{n} {v}"),
                            None => self.lib.paths[i].clone(),
                        };
                        self.basis.library_claims.push(super::LibraryClaim { claim: name.clone(), instance: u.clone(), component: inst.comp.name.text.clone(), contract: k.name.text.clone(), library });
                    }
                    let Some(body) = &c.body else { continue };
                    let qualified;
                    let body = if slots.is_empty() {
                        body
                    } else {
                        qualified = super::qualify_fields(body, &slots);
                        &qualified
                    };
                    let cdecl = format!("guarantee `{name}` of `{}`, as `{}` satisfies it", k.name.text, inst.comp.name.text);
                    // Merges: only of views that share one order (PRIN-8), decided here from the
                    // mapping, never by trust; each becomes one kept sequence.
                    let merged = match self.merges_in(body, &viewed, &u, &cdecl) {
                        Ok(b) => b,
                        Err(e) => {
                            self.errors.push(e);
                            continue;
                        }
                    };
                    let body = &merged;
                    // A claim across runs (PRIN-13): `every r1, r2 : Run(Self). ...`.
                    let body = &match self.two_run(&name, body, &sub, &cdecl, &k.name.text) {
                        Ok(Some(b)) => {
                            self.sources.push((u.clone(), k.name.text.clone(), c.name.text.clone(), name.clone()));
                            self.claims.insert(name.clone(), ClaimOwner::Contract { contract: k.name.text.clone() });
                            self.claim_texts.insert(name.clone(), printer::expr(c.body.as_ref().unwrap()));
                            self.members.push(Member::Claim(Claim { kind: c.kind, name: nm(&name, c.name.span), body: Some(b), by: c.by.clone(), span: c.span }));
                            continue;
                        }
                        Ok(None) => body.clone(),
                        Err(e) => {
                            self.errors.push(e);
                            continue;
                        }
                    };
                    // The view of each log the claim names (decided 2026-12-12).
                    let mut promises = Vec::new();
                    let viewed = match self.views(body, &log_params, &mut promises) {
                        Ok(b) => b,
                        Err(why) => {
                            self.note(NoteKind::NotElaborated, c.span, format!("guarantee `{name}` of `{}` is not checked: {why}", k.name.text));
                            continue;
                        }
                    };
                    if let Err(why) = event_compared_with_value(&viewed, &log_params) {
                        self.error(c.span, &format!("guarantee `{name}` of `{}`", k.name.text), why);
                        continue;
                    }
                    if !promises.is_empty() {
                        self.basis.durability.insert(name.clone(), promises);
                    }
                    let f = |n: &str| sub.get(n).cloned();
                    let flat = self.subst_expr(&viewed, &mut Vec::new(), &f);
                    let mentions = names_in(body);
                    let resting: Vec<String> = placeholders.iter().filter(|(p, _)| mentions.contains(*p)).map(|(p, t)| format!("`{}` of `{}` is bound to <placeholder: {t}>", p, k.name.text)).collect();
                    if !resting.is_empty() {
                        self.basis.claim_placeholders.insert(name.clone(), resting);
                    }
                    if is_liveness(body) {
                        self.error(c.span, &format!("guarantee `{name}` of `{}`", k.name.text), crate::EVENTUALLY_WITHDRAWN);
                        continue;
                    }
                    if self.probability_claim(&name, Some(&k.name.text), &u, body, &flat, c.span) {
                        continue;
                    }
                    if self.fairness_promise(&name, &u, body, c.span) {
                        continue;
                    }
                    let flat = if names_in(body).contains("responds") { self.response_claim(&name, Some(&k.name.text), &u, body, &flat, c.span) } else { flat };
                    self.sources.push((u.clone(), k.name.text.clone(), c.name.text.clone(), name.clone()));
                    self.claims.insert(name.clone(), ClaimOwner::Contract { contract: k.name.text.clone() });
                    self.claim_texts.insert(name.clone(), printer::expr(c.body.as_ref().unwrap()));
                    self.members.push(Member::Claim(Claim { kind: c.kind, name: nm(&name, c.name.span), body: Some(flat), by: c.by.clone(), span: c.span }));
                }
            }
            // A component's own guarantees, in no contract: private.
            for m in &inst.comp.members {
                let Member::Claim(c) = m else { continue };
                let Some(body) = &c.body else { continue };
                let name = format!("{u}.{}", c.name.text);
                let flat = self.rename(&u, body, &[]);
                // The views of the logs its own parameters are bound to (2026-12-13: a component's
                // own guarantee may read what it appended, as its contracts' do).
                let flat = if names_in(body).contains("emitted") || names_in(body).contains("acknowledged") {
                    let mut logs: HashMap<String, (String, String)> = HashMap::new();
                    for p in inst.comp.header() {
                        let Some(t) = p.ty.as_ref().filter(|t| t.name.text == "AppendLog") else { continue };
                        let (Some(Bound::Inst(j)), Some(msg)) = (inst.args.get(&p.name.text), t.args.first()) else { continue };
                        logs.insert(j.clone(), (j.clone(), printer::expr(msg)));
                    }
                    let mut promises = Vec::new();
                    match self.views(&flat, &logs, &mut promises) {
                        Ok(v) => {
                            if !promises.is_empty() {
                                self.basis.durability.insert(name.clone(), promises);
                            }
                            v
                        }
                        Err(why) => {
                            self.note(NoteKind::NotElaborated, c.span, format!("guarantee `{name}` is not checked: {why}"));
                            continue;
                        }
                    }
                } else {
                    flat
                };
                if is_liveness(body) {
                    self.error(c.span, &format!("guarantee `{name}`"), crate::EVENTUALLY_WITHDRAWN);
                    continue;
                }
                if self.probability_claim(&name, None, &u, body, &flat, c.span) {
                    continue;
                }
                if self.fairness_promise(&name, &u, body, c.span) {
                    continue;
                }
                let flat = if names_in(body).contains("responds") { self.response_claim(&name, None, &u, body, &flat, c.span) } else { flat };
                self.sources.push((u.clone(), String::new(), c.name.text.clone(), name.clone()));
                self.claims.insert(name.clone(), ClaimOwner::Component);
                self.claim_texts.insert(name.clone(), printer::expr(body));
                self.members.push(Member::Claim(Claim { kind: c.kind, name: nm(&name, c.name.span), body: Some(flat), by: c.by.clone(), span: c.span }));
            }
        }
    }

    /// The proofs that satisfy `Invariant` (2026-12-12), read in a composition (2026-12-15):
    /// `proof P satisfies Invariant(PaymentServer, debited-at-most-once)` names a component of the
    /// composition (one instance of it) and a guarantee it makes, through a contract it satisfies
    /// or its own. `holds(s)` reads that component's state, its parameters' values and the views
    /// its queues and logs publish (`s.postings.appended`), as the component's guarantees do. The
    /// system the obligations are over is the whole composition (every component and provider
    /// takes steps); `holds` becomes a private claim of the flat component, owned by the proof.
    /// A promise is linked by its name, or through the contract that states it
    /// (`PaymentService.debited-at-most-once by P`).
    fn proofs_of_components(&mut self) {
        let shape = crate::invariant::invariant_shape();
        let spec = self.spec;
        for i in &spec.items {
            let Item::Proof(p) = i else { continue };
            let decl = format!("proof `{}`", p.name.text);
            if p.satisfies.name.text != shape.contract {
                self.error(p.satisfies.span, &decl, format!("a proof satisfies the library contract `{}` (the only proof contract so far); `{}` is not one", shape.contract, p.satisfies.name.text));
                continue;
            }
            let [sys, promise] = p.satisfies.args.as_slice() else {
                self.error(p.satisfies.span, &decl, format!("`{}` takes a component and one of its promises: `{}(Component, promise)`", shape.contract, shape.contract));
                continue;
            };
            let (ExprKind::Name(sys_n), ExprKind::Name(promise_n)) = (&sys.kind, &promise.kind) else {
                self.error(p.satisfies.span, &decl, format!("`{}` takes the component and the promise by name", shape.contract));
                continue;
            };
            let insts: Vec<String> = self.instances.values().filter(|x| x.kind == Kind::User && &x.comp.name.text == sys_n).map(|x| x.name.clone()).collect();
            let u = match insts.as_slice() {
                [u] => u.clone(),
                [] => {
                    self.error(sys.span, &decl, format!("`{sys_n}` is not a component of `{}`: a proof is checked against a component the composition holds", self.comp.name.text));
                    continue;
                }
                _ => {
                    self.error(sys.span, &decl, format!("`{}` holds several `{sys_n}` ({}); a proof over one of several instances is not yet supported", self.comp.name.text, insts.join(", ")));
                    continue;
                }
            };
            let found: Vec<String> = self.sources.iter().filter(|(x, _, g, _)| x == &u && g == promise_n).map(|(_, _, _, f)| f.clone()).collect();
            let Some(flat_promise) = found.first().cloned() else {
                self.error(promise.span, &decl, format!("`{promise_n}` is not a guarantee `{sys_n}` makes (through a contract it satisfies, or its own)"));
                continue;
            };
            if self.claims.contains_key(&p.name.text) || self.proofs.iter().any(|q| q.name == p.name.text) {
                self.error(p.name.span, &decl, format!("`{}` is already the name of a claim or a proof", p.name.text));
                continue;
            }
            let errs = crate::invariant::block_errors(shape, &p.blocks, &decl);
            if !errs.is_empty() {
                for (span, m) in errs {
                    let span = if span.line == 0 { p.span } else { span };
                    self.error(span, &decl, m);
                }
                continue;
            }
            let holds = p.blocks.iter().find(|b| shape.opens.iter().any(|(o, _)| o == &b.name.text)).unwrap();
            let s_name = holds.params.first().map(|x| x.name.text.clone()).unwrap_or_default();
            let body = crate::invariant::strip_state(&holds.body, &s_name);
            // The views the component's queues and logs publish, then its own names.
            let inst = self.instances[&u].clone();
            let mut failure: Option<String> = None;
            let body = self.proof_views(&inst, &body, &mut failure);
            if let Some(m) = failure {
                self.error(holds.span, &decl, m);
                continue;
            }
            let flat = self.rename(&u, &body, &[]);
            self.claims.insert(p.name.text.clone(), ClaimOwner::Proof { proof: p.name.text.clone() });
            self.claim_texts.insert(p.name.text.clone(), printer::expr(&holds.body));
            self.members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: p.name.clone(), body: Some(flat), by: Vec::new(), span: holds.span }));
            self.proofs.push(crate::invariant::ProofSpec {
                name: p.name.text.clone(),
                component: sys_n.clone(),
                promise: flat_promise,
                contract_text: printer::type_expr(&p.satisfies),
                holds: p.name.text.clone(),
                holds_text: printer::expr(&holds.body),
                supplied: p
                    .blocks
                    .iter()
                    .filter(|b| shape.guarantees.iter().any(|(g, _)| g == &b.name.text))
                    .map(|b| (b.name.text.clone(), b.params.iter().map(|x| x.name.text.clone()).collect(), b.body.clone()))
                    .collect(),
                span: p.span,
            });
        }
        // The links, at the top level.
        for i in &spec.items {
            let Item::Member(Member::Link(l)) = i else { continue };
            let decl = format!("`{} by {}`", l.promise.text, l.proof.text);
            let (contract, g) = match l.promise.text.rsplit_once('.') {
                Some((k, g)) => (Some(k.to_string()), g.to_string()),
                None => (None, l.promise.text.clone()),
            };
            let found: Vec<String> = self
                .sources
                .iter()
                .filter(|(_, k, x, _)| x == &g && contract.as_ref().is_none_or(|c| c == k))
                .map(|(_, _, _, f)| f.clone())
                .collect();
            let flat = match found.as_slice() {
                [f] => f.clone(),
                [] => {
                    self.error(l.promise.span, &decl, format!("`{}` is not a guarantee a component of `{}` makes", l.promise.text, self.comp.name.text));
                    continue;
                }
                _ => {
                    self.error(l.promise.span, &decl, format!("`{}` names several guarantees; name it through its contract (`Contract.{g}`)", l.promise.text));
                    continue;
                }
            };
            if !spec.items.iter().any(|i| matches!(i, Item::Proof(p) if p.name.text == l.proof.text)) {
                self.error(l.proof.span, &decl, format!("there is no proof `{}`", l.proof.text));
                continue;
            }
            if self.links.iter().any(|x| x.promise == flat) {
                self.error(l.span, &decl, format!("`{}` is already linked to a proof", l.promise.text));
                continue;
            }
            self.links.push(crate::invariant::LinkSpec { promise: flat, proof: l.proof.text.clone(), span: l.span });
        }
    }

    /// `postings.appended`, `requests.delivered` in a proof's `holds`, where the first name is a
    /// queue or log parameter of the component: the state keeping that view (as in the
    /// component's contracts).
    fn proof_views(&mut self, inst: &Inst<'a>, e: &Expr, failure: &mut Option<String>) -> Expr {
        if let ExprKind::Field { target, field } = &e.kind {
            if let ExprKind::Name(x) = &target.kind {
                if let Some(Bound::Inst(_)) = inst.args.get(x) {
                    let header = inst.comp.header();
                    let param = header.iter().find(|q| &q.name.text == x).cloned();
                    // A log's messages are its type's first argument (`AppendLog(Posting, order)`),
                    // read as the view's `Sequence(Event(Posting))`.
                    let ty = param.as_ref().and_then(|q| q.ty.as_ref()).and_then(|t| match t.args.first() {
                        Some(Expr { kind: ExprKind::Name(m), span }) => {
                            let ev = Expr { kind: ExprKind::Apply { function: Box::new(name_e("Event", *span)), args: vec![Arg { label: None, value: super::msg_e(m, *span) }] }, span: *span };
                            let mut seq = TypeExpr::named(nm("Sequence", *span));
                            seq.args = vec![ev];
                            Some(seq)
                        }
                        _ => None,
                    });
                    let p = Param { name: nm(x, e.span), ty };
                    match self.published_view(inst, target, field, &p) {
                        Ok(v) => return name_e(&v.state, e.span),
                        Err(m) => {
                            failure.get_or_insert(m);
                            return e.clone();
                        }
                    }
                }
            }
        }
        e.map_children(&mut |c| self.proof_views(inst, c, failure))
    }

    /// A contract's arguments in its parameters' order: positional, or mapped by name
    /// (`sent = requests.sent`, decided 2026-12-13), each parameter once.
    fn mapped_args<'e>(&mut self, header: &[Param], args: &'e [Expr], decl: &str) -> Option<Vec<&'e Expr>> {
        let mapped: Vec<(&str, &Expr, Span)> = args
            .iter()
            .filter_map(|a| match &a.kind {
                ExprKind::Binary { op: BinaryOp::Eq, left, right } => match &left.kind {
                    ExprKind::Name(n) => Some((n.as_str(), &**right, a.span)),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        if mapped.is_empty() {
            return Some(args.iter().collect());
        }
        if mapped.len() != args.len() {
            self.error(args[0].span, decl, "the arguments of a contract are all positional or all mapped by name (`sent = requests.sent`)");
            return None;
        }
        let mut out = Vec::new();
        for p in header {
            match mapped.iter().filter(|(n, _, _)| *n == p.name.text).collect::<Vec<_>>().as_slice() {
                [(_, e, _)] => out.push(*e),
                [] => {
                    self.error(args[0].span, decl, format!("`{}` is not mapped", p.name.text));
                    return None;
                }
                [_, (_, _, sp), ..] => {
                    self.error(*sp, decl, format!("`{}` is mapped twice", p.name.text));
                    return None;
                }
            }
        }
        for (n, _, sp) in &mapped {
            if !header.iter().any(|p| &p.name.text == n) {
                self.error(*sp, decl, format!("the contract has no parameter `{n}`"));
                return None;
            }
        }
        Some(out)
    }

    /// `requests.sent`, `requests.delivered`, `postings.appended`: a view a queue or a log
    /// publishes (decided 2026-12-13: views are published names; read 2026-12-14 as the
    /// sequence of that queue's or log's events of that kind, in its own order: the queue and log
    /// libraries do not publish them yet). The view is kept from now on.
    fn published_view(&mut self, inst: &Inst<'a>, target: &Expr, view: &str, p: &Param) -> Result<ViewOf, String> {
        let shown = format!("{}.{view}", printer::expr(target));
        let ExprKind::Name(x) = &target.kind else { return Err(format!("`{shown}`: a view is read from a queue or a log the component is given")) };
        // A composite also reads the histories of the queues it holds (`done = queue(...)`).
        let held = || {
            let n = if inst.name == self.system { x.clone() } else { format!("{}/{x}", inst.name) };
            (self.composites.contains(&inst.name) && self.instances.contains_key(&n)).then_some(Bound::Inst(n))
        };
        let Some(Bound::Inst(j)) = inst.args.get(x).cloned().or_else(held) else { return Err(format!("`{shown}`: `{x}` is not a queue or a log `{}` is given or holds", inst.comp.name.text)) };
        // A connection (a composite offering ends): `sent` is its sending end's, `received` its
        // receiving end's (Q-10: every connection reads alike).
        let j = if self.ends.contains_key(&j) {
            let end = if view == "sent" { "send" } else { "receive" };
            self.end_queue(&j, end).ok_or_else(|| format!("`{shown}`: `{j}` offers no {} end", if end == "send" { "sending" } else { "receiving" }))?
        } else {
            j
        };
        let ji = self.instances[&j].clone();
        let from_param = p.ty.as_ref().and_then(sequence_message);
        // The instances whose own events each view holds (PRIN-10).
        let mut producers: BTreeSet<String> = BTreeSet::new();
        for u in self.instances.values().filter(|i| i.kind == Kind::User) {
            for m in &u.comp.members {
                let Member::Action(a) = m else { continue };
                let mut outs = Vec::new();
                outputs_in(a.effect_list(), &mut outs);
                if outs.iter().any(|(y, ev)| matches!(u.args.get(y), Some(Bound::Inst(k)) if k == &j) && (ev == "send" || ev == "append")) {
                    producers.insert(u.name.clone());
                }
            }
        }
        let consumers: BTreeSet<String> = self.handlers.iter().filter(|h| h.inst == j && (h.event == "deliver" || h.event == "receive")).map(|h| h.comp.clone()).collect();
        if ji.kind == Kind::Queue && self.is_core_queue(&j) {
            let message = self.queue_shape(&j)?.message;
            return match view {
                "sent" => {
                    self.logs.insert(j.clone(), message.clone());
                    self.laws.insert(j.clone());
                    Ok(ViewOf { state: format!("{j}.contents"), message, owners: producers, shown })
                }
                "received" => {
                    self.delivered.insert(j.clone(), message.clone());
                    self.laws.insert(j.clone());
                    Ok(ViewOf { state: format!("{j}.received"), message, owners: consumers, shown })
                }
                _ => Err(format!("`{shown}`: a queue's histories are `sent` (every send into it, in its order) and `received` (every receive from it, in its order) (2026-12-17)")),
            };
        }
        if ji.kind == Kind::Queue {
            let message = self.queue_shape(&j)?.message;
            return match view {
                "sent" => {
                    self.logs.insert(j.clone(), message.clone());
                    Ok(ViewOf { state: format!("{j}.contents"), message, owners: producers, shown })
                }
                "delivered" => {
                    self.delivered.insert(j.clone(), message.clone());
                    Ok(ViewOf { state: format!("{j}.delivered"), message, owners: consumers, shown })
                }
                _ => Err(format!("`{shown}`: a queue's views are `sent` (what its producers sent, in order) and `delivered` (what it delivered, each delivery and redelivery, in order)")),
            };
        }
        let is_log = ji.comp.satisfies.iter().any(|t| t.name.text == "AppendLog");
        if is_log && view == "appended" {
            let message = from_param.ok_or_else(|| format!("`{shown}`: the contract parameter it is bound to names its messages, `Sequence(Event(T))`"))?;
            self.logs.insert(j.clone(), message.clone());
            return Ok(ViewOf { state: format!("{j}.contents"), message, owners: producers, shown });
        }
        Err(format!("`{shown}`: `{j}` ({}) publishes no view `{view}`; a log's is `appended`, a queue's `sent` and `delivered`", ji.describe()))
    }

    /// Every `merge(a, b)` of the claim: the views merged must share one order, the order of one
    /// component's own events (its outputs and the inputs it handles; PRIN-8, PRIN-10), decided
    /// from the mapping. Each merge becomes one kept sequence of a sum the tool declares, and the
    /// patterns read along it (a response's trigger, outcomes and frame; a filter) are wrapped in
    /// the constructor of the view their messages come from.
    fn merges_in(&mut self, body: &Expr, viewed: &HashMap<String, ViewOf>, owner: &str, decl: &str) -> Result<Expr, ElabError> {
        fn leaves<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) -> bool {
            match &e.kind {
                ExprKind::Apply { function, args } if head_name(function) == Some("merge") => args.iter().all(|a| leaves(&a.value, out)),
                ExprKind::Name(_) => {
                    out.push(e);
                    true
                }
                _ => false,
            }
        }
        // `[a, b] |> merge` reads as `merge([a, b])` (2026-12-19): the piped form of the call.
        fn unpipe(e: &Expr) -> Expr {
            if let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &e.kind {
                let bare = match &right.kind {
                    ExprKind::Name(n) => n == "merge",
                    ExprKind::Apply { function, args } => head_name(function) == Some("merge") && args.is_empty(),
                    _ => false,
                };
                if bare {
                    // The list's histories, as the parser keeps `merge([a, b])`'s.
                    let args = match &left.kind {
                        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "$list") => args.iter().map(|a| Arg { label: None, value: unpipe(&a.value) }).collect(),
                        _ => vec![Arg { label: None, value: unpipe(left) }],
                    };
                    return ex(ExprKind::Apply { function: Box::new(ex(ExprKind::Name("merge".into()), right.span)), args }, e.span);
                }
            }
            e.map_children(&mut unpipe)
        }
        let body = &unpipe(body);
        let mut failure: Option<ElabError> = None;
        let out = self.rewrite_merges(body, viewed, owner, decl, &mut failure, &leaves);
        match failure {
            Some(e) => Err(e),
            None => Ok(out),
        }
    }

    #[allow(clippy::type_complexity)]
    fn rewrite_merges(&mut self, e: &Expr, viewed: &HashMap<String, ViewOf>, owner: &str, decl: &str, failure: &mut Option<ElabError>, leaves: &dyn for<'e> Fn(&'e Expr, &mut Vec<&'e Expr>) -> bool) -> Expr {
        // `merge(...) |> responds(t, o, within(f, n))`, `merge(...) |> filter(p) |> all(q)`: every
        // stage of the pipeline reads the merged view, so each is wrapped; and a merge inside a
        // stage (`merge(...) |> take-before(e)` in `q`) over the same views is the same view.
        if let ExprKind::Binary { op: BinaryOp::Pipe, .. } = &e.kind {
            let mut stages: Vec<&Expr> = Vec::new();
            let mut base = e;
            while let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &base.kind {
                stages.push(right);
                base = left;
            }
            stages.reverse();
            if head_name(base) == Some("merge") {
                let Some(m) = self.merged(base, viewed, owner, decl, failure, leaves) else { return e.clone() };
                // A bound counts events of the view's own order (decided 2026-12-19, Q5): a frame
                // that is another order's history counts events no observer of the view sees in
                // order with it.
                let timed = self.instances.get(owner).is_none_or(|i| self.time_rules_apply(i.comp));
                let view = name_e(&m.state, base.span);
                let mut acc = view.clone();
                for st in stages {
                    if let Some(bad) = self.frame_of_another_order(st, &m, viewed).filter(|_| timed) {
                        failure.get_or_insert(err(st.span, decl, bad));
                        return e.clone();
                    }
                    let w = self.wrap_along(st, &m, viewed, &view);
                    let w = self.rewrite_merges(&w, viewed, owner, decl, failure, leaves);
                    acc = ex(ExprKind::Binary { op: BinaryOp::Pipe, left: Box::new(acc), right: Box::new(w) }, e.span);
                }
                return acc;
            }
        }
        if head_name(e) == Some("merge") {
            let Some(m) = self.merged(e, viewed, owner, decl, failure, leaves) else { return e.clone() };
            return name_e(&m.state, e.span);
        }
        e.map_children(&mut |c| self.rewrite_merges(c, viewed, owner, decl, failure, leaves))
    }

    /// The kept sequence for `merge(...)`, checked for a shared order.
    #[allow(clippy::type_complexity)]
    fn merged(&mut self, e: &Expr, viewed: &HashMap<String, ViewOf>, owner: &str, decl: &str, failure: &mut Option<ElabError>, leaves: &dyn for<'e> Fn(&'e Expr, &mut Vec<&'e Expr>) -> bool) -> Option<Merged> {
        let mut ls = Vec::new();
        if !leaves(e, &mut ls) {
            failure.get_or_insert(err(e.span, decl, format!("`{}`: `merge` takes the sequences a contract is given (or merges of them)", printer::expr(e))));
            return None;
        }
        let mut views = Vec::new();
        for l in &ls {
            let ExprKind::Name(n) = &l.kind else { unreachable!() };
            match viewed.get(n) {
                Some(v) => views.push((n.clone(), v.clone())),
                None => {
                    failure.get_or_insert(err(l.span, decl, format!("`{n}` in `{}` is not bound to a view of a queue or a log, so it has no order to merge in", printer::expr(e))));
                    return None;
                }
            }
        }
        let owners: BTreeSet<&String> = views.iter().flat_map(|(_, v)| v.owners.iter()).collect();
        let shared = owners.len() == 1 && views.iter().all(|(_, v)| v.owners.len() == 1);
        if !shared {
            let whose: Vec<String> = views
                .iter()
                .map(|(n, v)| format!("`{n}` is `{}`, {}", v.shown, if v.owners.is_empty() { "the events of no component".to_string() } else { format!("the events of {}", crate::system::and_list(&v.owners.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>())) }))
                .collect();
            failure.get_or_insert(err(e.span, decl, format!(
                "`{}` merges sequences that share no order (PRIN-8): {}. A merge is of one component's own events, its outputs and the inputs it handles, which share that component's order; state the claim where one observer sees everything it mentions",
                printer::expr(e),
                whose.join("; ")
            )));
            return None;
        }
        let order = owners.into_iter().next().unwrap().clone();
        let key: Vec<String> = views.iter().map(|(_, v)| v.state.clone()).collect();
        if let Some(m) = self.merges.iter().find(|m| m.sources.iter().map(|(s, _, _)| s.clone()).collect::<Vec<_>>() == key) {
            return Some(m.clone());
        }
        let n = self.merges.len() + 1;
        let state = format!("{owner}.$merged-{n}");
        let sum = format!("Merged-{n}-of-{owner}");
        let sources: Vec<(String, String, String)> = views.iter().map(|(p, v)| (v.state.clone(), format!("{p}-of-merged-{n}"), v.message.clone())).collect();
        let span = e.span;
        let alts: Vec<Alternative> = sources.iter().map(|(_, c, msg)| Alternative { name: nm(c, span), payload: vec![Param { name: nm("m", span), ty: Some(super::msg_ty(msg, span)) }] }).collect();
        for (_, c, _) in &sources {
            self.ctor_sum.insert(c.clone(), sum.clone());
        }
        self.sums.insert(sum.clone(), alts.clone());
        self.members.push(Member::Type(TypeDecl { name: nm(&sum, span), params: Vec::new(), definition: Some(TypeDef::Sum(alts)), span }));
        self.note(NoteKind::Assumed, span, format!(
            "`{}` is read in `{order}`'s own order, the order of its own events (its outputs and the inputs it handles; PRIN-8): {} share it. Kept as one sequence, each step's events in the order the step takes them",
            printer::expr(e),
            crate::system::and_list(&views.iter().map(|(_, v)| format!("`{}`", v.shown)).collect::<Vec<_>>())
        ));
        let m = Merged { state, sum, order, sources };
        self.merges.push(m.clone());
        Some(m)
    }

    /// The combinator after a merged view, its patterns wrapped in the constructor of the view
    /// their messages come from; a frame counted in one of the merged views (`sent |>
    /// filter(pay(p))`) becomes the merged view filtered by that view's constructor.
    fn wrap_along(&self, right: &Expr, m: &Merged, viewed: &HashMap<String, ViewOf>, view: &Expr) -> Expr {
        let wrap = |p: &Expr| self.wrap_pattern(p, m);
        let ExprKind::Apply { function, args } = &right.kind else { return right.clone() };
        let head = head_name(right).unwrap_or_default();
        let mut new_args: Vec<Arg> = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let v = match head {
                "responds" if i < 2 => wrap(&a.value),
                "responds" if i == 2 => self.wrap_frame(&a.value, m, viewed, view),
                "filter" | "contains" | "all" if i == 0 => wrap(&a.value),
                _ => a.value.clone(),
            };
            new_args.push(Arg { label: a.label.clone(), value: v });
        }
        ex(ExprKind::Apply { function: function.clone(), args: new_args }, right.span)
    }

    /// `responds(t, o, within(h, n))` after a merged view, `h` a history of another order than the
    /// view's: the message saying so (decided 2026-12-19, Q5: there is no global time, so a count
    /// across two orders has no meaning). Only where the file is read under the model of time.
    fn frame_of_another_order(&self, right: &Expr, m: &Merged, viewed: &HashMap<String, ViewOf>) -> Option<String> {
        if head_name(right) != Some("responds") {
            return None;
        }
        let ExprKind::Apply { args, .. } = &right.kind else { return None };
        let bound = &args.get(2)?.value;
        let ExprKind::Apply { args: wargs, .. } = &bound.kind else { return None };
        if head_name(bound) != Some("within") || wargs.len() != 2 {
            return None;
        }
        let frame = &wargs[0].value;
        let src = match &frame.kind {
            ExprKind::Name(n) => n.clone(),
            ExprKind::Binary { op: BinaryOp::Pipe, left, .. } => match &left.kind {
                ExprKind::Name(n) => n.clone(),
                _ => return None,
            },
            _ => return None,
        };
        let v = viewed.get(&src)?;
        if m.sources.iter().any(|(st, _, _)| st == &v.state) || (v.owners.len() == 1 && v.owners.contains(&m.order)) {
            return None;
        }
        let whose = if v.owners.is_empty() { "the events of no component".to_string() } else { format!("the events of {}", crate::system::and_list(&v.owners.iter().map(|o| format!("`{o}`")).collect::<Vec<_>>())) };
        Some(format!(
            "`within({src}, ...)` counts `{}`, {whose}, while the view is read in `{}`'s own order: a count across two orders has no meaning, as there is no global time (decided 2026-12-19, Q5). Count the view's own events (`within(_, n)`), or state the deadline as values read from one clock",
            v.shown, m.order
        ))
    }

    fn wrap_frame(&self, bound: &Expr, m: &Merged, viewed: &HashMap<String, ViewOf>, view: &Expr) -> Expr {
        let ExprKind::Apply { function, args } = &bound.kind else { return bound.clone() };
        if head_name(bound) != Some("within") || args.len() != 2 {
            return bound.clone();
        }
        let frame = &args[0].value;
        // `p`, or `p |> filter(q)`, with `p` a merged view.
        let (src, pat) = match &frame.kind {
            ExprKind::Name(n) => (n.clone(), None),
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } if head_name(right) == Some("filter") && call_args(right).len() == 1 => match &left.kind {
                ExprKind::Name(n) => (n.clone(), Some(call_args(right)[0].value.clone())),
                _ => return bound.clone(),
            },
            _ => return bound.clone(),
        };
        let Some(v) = viewed.get(&src) else { return bound.clone() };
        let Some((_, ctor, _)) = m.sources.iter().find(|(st, _, _)| st == &v.state) else { return bound.clone() };
        let span = frame.span;
        let inner = pat.unwrap_or_else(|| name_e("_", span));
        // A predicate, `pattern -> condition`, keeps its condition: `ctor(pattern) -> condition`.
        let wrapped = match &inner.kind {
            ExprKind::ArmFn { pattern, body } => ex(ExprKind::ArmFn { pattern: Box::new(apply_e(ctor, vec![(**pattern).clone()], span)), body: body.clone() }, inner.span),
            _ => apply_e(ctor, vec![inner], span),
        };
        let f = bin(BinaryOp::Pipe, view.clone(), apply_e("filter", vec![wrapped], span));
        ex(ExprKind::Apply { function: function.clone(), args: vec![Arg { label: None, value: f }, args[1].clone()] }, bound.span)
    }

    /// A pattern of the merged views' messages, in the merged sum: each constructor wrapped in
    /// that of every view whose messages it builds (`answered(p, _)` from `heard`).
    fn wrap_pattern(&self, p: &Expr, m: &Merged) -> Expr {
        match &p.kind {
            // A predicate, `pattern -> condition`: its pattern wrapped, its condition as written;
            // a test written out, `x -> match x P -> b _ -> false end`: `P` wrapped.
            ExprKind::ArmFn { pattern, body } => match (&pattern.kind, &body.kind) {
                (ExprKind::Name(_), ExprKind::Match { scrutinee, arms }) if crate::sequences::test_pattern(pattern, body).is_some() => {
                    let mut arms = arms.clone();
                    arms[0].pattern = self.wrap_pattern(&arms[0].pattern, m);
                    let body = ex(ExprKind::Match { scrutinee: scrutinee.clone(), arms }, body.span);
                    ex(ExprKind::ArmFn { pattern: pattern.clone(), body: Box::new(body) }, p.span)
                }
                _ => ex(ExprKind::ArmFn { pattern: Box::new(self.wrap_pattern(pattern, m)), body: body.clone() }, p.span),
            },
            ExprKind::Choice(xs) => ex(ExprKind::Choice(xs.iter().map(|x| self.wrap_pattern(x, m)).collect()), p.span),
            ExprKind::Binary { op: BinaryOp::Or, left, right } => bin(BinaryOp::Or, self.wrap_pattern(left, m), self.wrap_pattern(right, m)),
            _ => {
                let sum = head_name(p).and_then(|h| self.ctor_sum.get(h));
                let ctors: Vec<&String> = m.sources.iter().filter(|(_, _, msg)| Some(msg) == sum).map(|(_, c, _)| c).collect();
                match ctors.as_slice() {
                    [] => p.clone(),
                    [c] => apply_e(c, vec![p.clone()], p.span),
                    many => ex(ExprKind::Choice(many.iter().map(|c| apply_e(c, vec![p.clone()], p.span)).collect()), p.span),
                }
            }
        }
    }

    /// `every r1, r2 : Run(Self). body` (PRIN-13; `Run(Self)` decided 2026-12-14): a claim
    /// relating two runs of whatever satisfies the contract. `r1.x` is the parameter `x` as it was
    /// in run `r1`: the state keeping its view; `r2.x` is a second copy of that state, which the
    /// explorer fills from a second run (self-composition: every pair of runs within the scope).
    /// The steps never write the copies, so the claim is checked on pairs of runs only.
    fn two_run(&mut self, name: &str, body: &Expr, sub: &HashMap<String, Expr>, decl: &str, contract: &str) -> Result<Option<Expr>, ElabError> {
        let ExprKind::Quantified { quantifier: Quantifier::Every, binders, body: inner } = &body.kind else { return Ok(None) };
        let runs: Vec<&Param> = binders.iter().filter(|b| b.ty.as_ref().is_some_and(|t| t.name.text == "Run")).collect();
        if runs.is_empty() {
            return Ok(None);
        }
        let self_arg = |t: &TypeExpr| matches!(t.args.as_slice(), [Expr { kind: ExprKind::Name(n), .. }] if n == "Self");
        if runs.len() != 2 || binders.len() != 2 || !runs.iter().all(|b| b.ty.as_ref().is_some_and(self_arg)) {
            return Err(err(body.span, decl, "a claim across runs is read as `every r1, r2 : Run(Self). ...` (two runs of whatever satisfies the contract); other forms are not yet read"));
        }
        let (r1, r2) = (runs[0].name.text.clone(), runs[1].name.text.clone());
        let mut pairs: Vec<(String, String)> = Vec::new();
        let mut failure: Option<ElabError> = None;
        #[allow(clippy::too_many_arguments)]
        fn walk(e: &Expr, r1: &str, r2: &str, sub: &HashMap<String, Expr>, pairs: &mut Vec<(String, String)>, failure: &mut Option<ElabError>, decl: &str, contract: &str) -> Expr {
            if let ExprKind::Field { target, field } = &e.kind {
                if let ExprKind::Name(r) = &target.kind {
                    if r == r1 || r == r2 {
                        let Some(ExprKind::Name(state)) = sub.get(field).map(|x| &x.kind) else {
                            failure.get_or_insert(err(e.span, decl, format!("`{r}.{field}`: `{field}` is not a parameter of the contract bound to a view")));
                            return e.clone();
                        };
                        if r == r1 {
                            return name_e(state, e.span);
                        }
                        let copy = format!("$r2.{state}");
                        if !pairs.iter().any(|(s, _)| s == state) {
                            pairs.push((state.clone(), copy.clone()));
                        }
                        return name_e(&copy, e.span);
                    }
                }
            }
            if let ExprKind::Name(n) = &e.kind {
                if n == r1 || n == r2 {
                    failure.get_or_insert(err(e.span, decl, format!("`{n}` is a run: read a parameter as it was in it, `{n}.x`")));
                }
                // No silent arguments (S-12): a parameter that differs between runs is read
                // through the run it is taken from, never defaulted to the first.
                if matches!(sub.get(n).map(|x| &x.kind), Some(ExprKind::Name(_))) {
                    failure.get_or_insert(err(e.span, decl, format!("`{n}` is a parameter of `{contract}`; in a claim over runs, read it through a run (`{r1}.{n}`)")));
                }
            }
            e.map_children(&mut |c| walk(c, r1, r2, sub, pairs, failure, decl, contract))
        }
        let flat = walk(inner, &r1, &r2, sub, &mut pairs, &mut failure, decl, contract);
        if let Some(e) = failure {
            return Err(e);
        }
        // Every parameter that differs between runs was read through a run above; what is left
        // (values computed from the component's parameters) is the same in both.
        let f = |n: &str| sub.get(n).cloned();
        let flat = self.subst_expr(&flat, &mut Vec::new(), &f);
        for (state, copy) in &pairs {
            self.phantoms.push((copy.clone(), state.clone()));
        }
        // Not promised (2026-12-14, PRIN-11): where the claim has a condition, each part of it and
        // the conclusion are kept as parts the explorer reads on pairs of runs, so it can show a
        // pair where a part fails and what happens then. Never checked on their own.
        if let (ExprKind::Binary { op: BinaryOp::Implies, left, right }, ExprKind::Binary { op: BinaryOp::Implies, left: wl, right: wr }) = (&flat.kind, &inner.kind) {
            let parts: Vec<(String, Expr, String)> = split_and(left)
                .into_iter()
                .zip(split_and(wl))
                .enumerate()
                .map(|(k, (f, w))| (format!("{name}.$if-{}", k + 1), f, printer::expr(&w)))
                .chain(std::iter::once((format!("{name}.$then"), (**right).clone(), printer::expr(wr))))
                .collect();
            for (n, body, text) in parts {
                self.claims.insert(n.clone(), ClaimOwner::Liveness { claim: name.to_string() });
                self.claim_texts.insert(n.clone(), text);
                self.basis.two_run.insert(n.clone(), pairs.clone());
                let span = body.span;
                self.members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: nm(&n, span), body: Some(body), by: Vec::new(), span }));
            }
        }
        self.basis.two_run.insert(name.to_string(), pairs);
        Ok(Some(flat))
    }

    /// A bounded response (decided 2026-12-13), in flat terms: `every x. [P implies] view |>
    /// responds(trigger, outcomes, within(frame, n))`. It is a safety claim, returned for the
    /// search and the proofs to check like any other. Two readings, by what the trigger is:
    ///
    /// * a pattern of the view's messages: the obligation starts at each such message, and the
    ///   frame is the view itself, `_` or a pattern of its messages (`List.responds`, read along
    ///   the view alone);
    /// * a condition (`emitted(requests) |> contains(r)`, `till(w) = me`): the obligation starts
    ///   when the condition becomes true and waits until the view holds an outcome; the frame is
    ///   anything that can be measured (a log's length, a pattern of the view's messages counted,
    ///   a count, a clock's reading). The composition keeps, per obligation, how far the frame has
    ///   advanced while it waits, in ghost state every step updates ([`Elapsed`]), and the claim
    ///   reads it.
    ///
    /// Either way, the one unbounded part, that the frame advances at all, is checked as a search
    /// for a run ending in a loop in which an obligation waits for ever (SCOPE-2 as amended): there
    /// the frame never advances, so the bound never comes due.
    fn response_claim(&mut self, name: &str, contract: Option<&str>, owner: &str, body: &Expr, flat: &Expr, span: Span) -> Expr {
        let whose = contract.map(|k| format!(" of `{k}`")).unwrap_or_default();
        let (binders, inner) = match &flat.kind {
            ExprKind::Quantified { quantifier: Quantifier::Every, binders, body } => (binders.clone(), &**body),
            _ => (Vec::new(), flat),
        };
        // `P implies R`, and `Q or R`, which is `not Q implies R`: the same claim, so the same
        // reading and the same assumptions, whichever is written (cold review of 14, round 2).
        let is_response = |e: &Expr| names_in(e).contains("responds");
        let (premise, goal) = match &inner.kind {
            ExprKind::Binary { op: BinaryOp::Implies, left, right } => (Some((**left).clone()), &**right),
            ExprKind::Binary { op: BinaryOp::Or, left, right } if is_response(right) && !is_response(left) => (Some(ex(ExprKind::Not(left.clone()), left.span)), &**right),
            _ => (None, inner),
        };
        let call = match &goal.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } => right.piped(left),
            ExprKind::Apply { .. } => Some(goal.clone()),
            _ => None,
        };
        let parts = call.as_ref().and_then(|c| match &c.kind {
            ExprKind::Apply { function, args } if head_name(function) == Some("responds") && args.len() == 4 => Some(args.iter().map(|a| a.value.clone()).collect::<Vec<_>>()),
            _ => None,
        });
        let Some(parts) = parts else {
            self.note(NoteKind::Assumed, span, format!(
                "guarantee `{name}`{whose}: checked as a safety claim; that its frames advance is not checked, as the tool reads that only of a promise written `X |> all(x -> [P implies] view |> responds(trigger, outcomes, within(frame, n)))`"
            ));
            return flat.clone();
        };
        let [trigger, outcomes, bound, view] = [&parts[0], &parts[1], &parts[2], &parts[3]];
        let frame = match &bound.kind {
            ExprKind::Apply { function, args } if head_name(function) == Some("within") && args.len() == 2 => (args[0].value.clone(), args[1].value.clone()),
            // The elaborator reports the malformed bound.
            _ => return flat.clone(),
        };
        let close = |e: Expr, bs: &[Param]| if bs.is_empty() { e } else { ex(ExprKind::Quantified { quantifier: Quantifier::Every, binders: bs.to_vec(), body: Box::new(e) }, span) };
        let with_premise = |e: Expr| match &premise {
            Some(p) => bin(BinaryOp::And, p.clone(), e),
            None => e,
        };
        let shown = |e: &Expr| printer::expr(e);
        // What the author wrote: a pattern of a merged view without the tool's wrapping.
        let merged_ctors: HashSet<String> = self.merges.iter().flat_map(|m| m.sources.iter().map(|(_, k, _)| k.clone())).collect();
        let written = |e: &Expr| printer::expr(&unwrapped(e, &merged_ctors));
        let every = is_wildcard_e(&frame.0) || shown(&frame.0) == shown(view);
        // `within(view |> filter(p), n)`: the messages of the view matching `p`.
        let frame = match &frame.0.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } if shown(left) == shown(view) && head_name(right) == Some("filter") && call_args(right).len() == 1 => (call_args(right)[0].value.clone(), frame.1),
            _ => frame,
        };
        // A pattern of another log's messages (`emitted(requests) |> contains(read(tx, s)) implies
        // emitted(replies) |> responds(read(tx, s), ...)`, the working form of 2026-12-13): the
        // obligation starts where the premise says the trigger happened, on its own log.
        let view_message = match &view.kind {
            ExprKind::Name(n) => n.strip_suffix(".contents").and_then(|j| self.logs.get(j)).cloned(),
            _ => None,
        };
        // Foreign where its constructor belongs to another sum than the view's messages, or where the
        // premise says it is contained in a log other than the view.
        let contained_elsewhere = premise.as_ref().is_some_and(|p| {
            let text = printer::expr(p);
            text.contains(&format!("contains({})", shown(trigger))) && !text.contains(&shown(view))
        });
        let foreign = self.response_pattern(trigger)
            && (contained_elsewhere || head_name(arm_pattern(trigger)).and_then(|h| self.ctor_sum.get(h)).zip(view_message.as_ref()).is_some_and(|(sum, msg)| sum != msg));
        if foreign && premise.is_none() {
            self.error(span, &format!("guarantee `{name}`{whose}"), format!(
                "the trigger `{}` is not a message of the view `{}`: say where the obligation starts, `{} |> contains({}) implies ...`, or write the trigger as a condition",
                shown(trigger), self.shown_view(view), "emitted(log)", shown(trigger)
            ));
            return flat.clone();
        }
        if self.response_pattern(trigger) && !foreign {
            let waiting = apply_e("$waiting", vec![trigger.clone(), outcomes.clone(), bound.clone(), view.clone()], span);
            let frame_text = if every {
                format!("every message of `{}` advances it", self.shown_view(view))
            } else {
                match merged_source(&frame.0, &merged_ctors) {
                    // `within(sent |> filter(x -> x.p == p), n)` over a merge: the messages of `sent`.
                    Some(src) => format!("each message of `{src}` matching `{}` advances it", written(&frame.0)),
                    None => format!("each message of `{}` matching `{}` advances it", self.shown_view(view), written(&frame.0)),
                }
            };
            self.basis.responses.insert(name.to_string(), format!("frame: {frame_text}; bound: {} advances; an obligation starts at each message matching `{}` and is answered by a later one matching `{}`", shown(&frame.1), written(trigger), written(outcomes)));
            self.own_frame(name, owner, view, &frame_text);
            let premise = with_premise(waiting.clone());
            let goal = ex(ExprKind::Not(Box::new(waiting)), span);
            self.loop_check(name, contract, owner, body, close(premise, &binders), close(goal, &binders), span);
            return flat.clone();
        }
        // The trigger is a condition: the obligation starts when it becomes true.
        let typed = match self.binder_types(&binders, flat) {
            Ok(t) => t,
            Err(why) => {
                self.error(span, &format!("guarantee `{name}`{whose}"), why);
                return flat.clone();
            }
        };
        let answered = apply_e("contains", vec![outcomes.clone(), view.clone()], span);
        let unanswered = ex(ExprKind::Not(Box::new(answered.clone())), span);
        let waiting = if foreign { with_premise(unanswered) } else { with_premise(bin(BinaryOp::And, trigger.clone(), unanswered)) };
        let starts = if foreign { premise.as_ref().map(|p| self.shown_view(p)).unwrap_or_default() } else { self.shown_view(trigger) };
        let (measure, frame_text) = if every {
            (apply_e("$measure", vec![view.clone()], span), format!("the length of `{}` (each message added advances it)", self.shown_view(view)))
        } else if self.response_pattern(&frame.0) && head_name(arm_pattern(&frame.0)).is_some_and(|h| self.is_constructor(h)) {
            (apply_e("$measure", vec![apply_e("filter", vec![frame.0.clone(), view.clone()], span)], span), format!("the messages of `{}` matching `{}`, counted", self.shown_view(view), written(&frame.0)))
        } else {
            (apply_e("$measure", vec![frame.0.clone()], span), format!("`{}`, measured (a log's length, or a count as it stands; one that goes back advances by nothing)", self.shown_view(&frame.0)))
        };
        let state = format!("{name}.$elapsed");
        let key: Vec<Expr> = typed.iter().map(|b| name_e(&b.name.text, span)).collect();
        let elapsed = apply_e(&state, key, span);
        self.states.insert(state.clone(), StateRole { ghost: true, internal: true, ..Default::default() });
        self.members.push(Member::State(State {
            ghost: true,
            store: None,
            name: nm(&state, span),
            params: (!typed.is_empty()).then(|| typed.clone()),
            result: Some(TypeExpr::named(nm("Natural", span))),
            start: Some(ex(ExprKind::Number("0".into()), span)),
            span,
        }));
        self.elapsed.push(Elapsed { state, binders: typed.clone(), waiting: waiting.clone(), measure, bound: frame.1.clone() });
        self.basis.responses.insert(name.to_string(), format!(
            "frame: {frame_text}; bound: {} advances; an obligation starts when `{}` becomes true and is answered when `{}` holds a message matching `{}` (the tool keeps how far the frame advanced while it waits)",
            shown(&frame.1), starts, self.shown_view(view), written(outcomes)
        ));
        self.loop_check(name, contract, owner, body, close(waiting.clone(), &typed), close(answered, &typed), span);
        // B1: where the frame is the view itself, the answer is one of its events, so a waiting
        // obligation that has seen `n` of them can no longer be answered in time.
        close(apply_e(if every { "$within-view" } else { "$within" }, vec![waiting, elapsed, frame.1.clone()], span), &typed)
    }

    /// A deadline counted in the promiser's own events (decided 2026-12-18, cold review Q3):
    /// allowed, and that its frame advances becomes a named assumption of the claim ("these events
    /// keep coming"), shown with the run that breaks it, not a line of its own. Read where the
    /// view is a merge of the promiser's own events (its order); a view another component's
    /// events advance is left as before.
    fn own_frame(&mut self, name: &str, owner: &str, view: &Expr, frame_text: &str) {
        let shown = printer::expr(view);
        let Some(m) = self.merges.iter().find(|m| m.state == shown) else { return };
        if m.order != owner {
            return;
        }
        self.basis.own_frames.insert(name.to_string(), format!("the frame of `{name}` advances: these events keep coming, `{owner}`'s own ({frame_text})"));
    }

    /// `probability(C) <= r` with one argument (provisional, 2026-12-13): the probability that a
    /// run within the scope reaches a state where `C` holds. `C` becomes a claim of its own the
    /// explorer reads (never checked as a guarantee); the bound is a fraction of whole numbers.
    /// True where the claim is of this shape and was taken.
    fn probability_claim(&mut self, name: &str, contract: Option<&str>, owner: &str, body: &Expr, flat: &Expr, span: Span) -> bool {
        let ExprKind::Binary { op, left, right } = &flat.kind else { return false };
        let opname = match op {
            BinaryOp::Le => "<=",
            BinaryOp::Lt => "<",
            BinaryOp::Ge => ">=",
            BinaryOp::Gt => ">",
            BinaryOp::Eq => "=",
            _ => return false,
        };
        let event = match &left.kind {
            ExprKind::Apply { function, args } if head_name(function) == Some("probability") && args.len() == 1 => args[0].value.clone(),
            _ => return false,
        };
        let whose = contract.map(|k| format!(" of `{k}`")).unwrap_or_default();
        let number = |e: &Expr| match &e.kind {
            ExprKind::Number(n) => n.parse::<u64>().ok(),
            _ => None,
        };
        let bound = match &right.kind {
            ExprKind::Binary { op: BinaryOp::Div, left: a, right: b } => number(a).zip(number(b)).filter(|(_, d)| *d > 0),
            _ => number(right).map(|n| (n, 1)),
        };
        let Some(bound) = bound else {
            self.error(span, &format!("guarantee `{name}`{whose}"), format!(
                "`{}`: the bound on a probability is a fraction of two whole numbers (`1 / 1296`)",
                printer::expr(right)
            ));
            return true;
        };
        let ev = format!("{name}.$event");
        self.claims.insert(ev.clone(), ClaimOwner::Liveness { claim: name.to_string() });
        self.claim_texts.insert(ev.clone(), printer::expr(&event));
        self.members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: nm(&ev, span), body: Some(event), by: Vec::new(), span }));
        self.basis.probabilities.push(ProbabilityClaim {
            name: name.to_string(),
            text: printer::expr(body),
            owner: owner.to_string(),
            contract: contract.map(str::to_string),
            event: ev,
            op: opname.to_string(),
            bound,
        });
        true
    }

    /// A fairness promise (2026-12-13: a fairness promise names its kind; spelling provisional):
    /// `guarantee g : fair(weak)`, `fair(strong)`, `fair(within(frame, n))` (bounded in a frame)
    /// or `fair(probabilistic)`, about the promising component's own actions. One that names no
    /// kind is an error. True where the claim is one (it is then not a claim of its own).
    fn fairness_promise(&mut self, name: &str, owner: &str, body: &Expr, span: Span) -> bool {
        let ExprKind::Apply { function, args } = &body.kind else {
            if matches!(&body.kind, ExprKind::Name(n) if n == "fair") {
                self.error(span, &format!("guarantee `{name}`"), FAIRNESS_KINDS);
                return true;
            }
            return false;
        };
        if head_name(function) != Some("fair") {
            return false;
        }
        let kind = match args.as_slice() {
            [a] => match &a.value.kind {
                ExprKind::Name(k) if k == "weak" || k == "strong" || k == "probabilistic" => k.clone(),
                ExprKind::Apply { function, args } if head_name(function) == Some("within") && args.len() == 2 => "bounded".to_string(),
                _ => {
                    self.error(span, &format!("guarantee `{name}`"), format!("`{}`: {FAIRNESS_KINDS}", printer::expr(body)));
                    return true;
                }
            },
            _ => {
                self.error(span, &format!("guarantee `{name}`"), format!("`{}`: {FAIRNESS_KINDS}", printer::expr(body)));
                return true;
            }
        };
        if matches!(kind.as_str(), "bounded" | "probabilistic") {
            self.note(NoteKind::NotElaborated, span, format!(
                "guarantee `{name}`: a fairness promise of kind {kind} is read but not yet checked: the search for a run ending in a loop checks qualitative fairness only, and assumes weak fairness of `{owner}`'s actions in its place (every verdict that rests on it says so)"
            ));
        }
        self.basis.fairness.insert(owner.to_string(), (kind, name.to_string()));
        true
    }

    /// A trigger written as a pattern of messages (as against a condition).
    fn response_pattern(&self, p: &Expr) -> bool {
        match &p.kind {
            // A predicate, `pattern -> condition`: a pattern of messages with a condition.
            ExprKind::ArmFn { pattern, .. } => self.response_pattern(pattern),
            ExprKind::Binary { op: BinaryOp::Or, left, right } => self.response_pattern(left) && self.response_pattern(right),
            ExprKind::Choice(xs) => xs.iter().all(|x| self.response_pattern(x)),
            ExprKind::Placeholder(_) => true,
            _ => self.pattern_shape(p),
        }
    }

    /// A view as the spec names it: `emitted(replies)` for the kept contents of `replies`.
    fn shown_view(&self, e: &Expr) -> String {
        let mut text = printer::expr(e);
        for log in self.logs.keys() {
            text = text.replace(&format!("{log}.contents"), &format!("emitted({log})"));
        }
        // A merged view as the spec wrote it, `merge([sent, logged])`, never its kept state's name.
        for m in &self.merges {
            if text.contains(&m.state) {
                let names: Vec<String> = m.sources.iter().map(|(_, c, _)| c.split("-of-merged-").next().unwrap_or(c).to_string()).collect();
                text = text.replace(&m.state, &format!("merge([{}])", names.join(", ")));
            }
        }
        text
    }

    /// The binders of a response with their types: as written, or the type of the constructor
    /// field each is used in (`read(tx, s)` gives `tx` the type of `read`'s first field).
    fn binder_types(&self, binders: &[Param], e: &Expr) -> Result<Vec<Param>, String> {
        let mut out = Vec::new();
        for b in binders {
            if b.ty.is_some() {
                out.push(b.clone());
                continue;
            }
            let ty = self.field_type_of(&b.name.text, e);
            let Some(ty) = ty else {
                return Err(format!(
                    "a bounded response whose trigger is a condition keeps how far its frame has advanced for each `{}`, so it needs the binder's type: write `every {} : T.`",
                    b.name.text, b.name.text
                ));
            };
            out.push(Param { name: b.name.clone(), ty: Some(ty) });
        }
        Ok(out)
    }

    /// The type of the constructor field `x` is written in, somewhere in `e`.
    fn field_type_of(&self, x: &str, e: &Expr) -> Option<TypeExpr> {
        // `read(y, _) -> y == x`: `x` compared with a name the pattern binds has that name's type.
        if let ExprKind::ArmFn { pattern, body } = &e.kind {
            let mut found = None;
            compared_with(body, x, &mut |y| {
                if found.is_none() {
                    found = self.field_type_of(y, pattern);
                }
            });
            if found.is_some() {
                return found;
            }
        }
        if let ExprKind::Apply { function, args } = &e.kind {
            if let Some(c) = head_name(function) {
                if let Some(alts) = self.ctor_sum.get(c).and_then(|sum| self.sums.get(sum)) {
                    if let Some(alt) = alts.iter().find(|a| a.name.text == c) {
                        for (a, p) in args.iter().zip(&alt.payload) {
                            if matches!(&a.value.kind, ExprKind::Name(n) if n == x) {
                                if let Some(t) = &p.ty {
                                    return Some(t.clone());
                                }
                            }
                        }
                    }
                }
            }
            // A given or a state applied to `x`: the type of its parameter.
            if let Some(f) = head_name(function) {
                if let Some(t) = self.param_type_of(f, x, args) {
                    return Some(t);
                }
            }
        }
        e.children().into_iter().find_map(|c| self.field_type_of(x, c))
    }

    /// Where `f(args)` is a given of the world with `x` among its arguments: the type of that
    /// parameter.
    fn param_type_of(&self, f: &str, x: &str, args: &[Arg]) -> Option<TypeExpr> {
        let given = self.spec.items.iter().find_map(|i| match i {
            Item::Member(Member::Given(g)) if g.name.text == f => Some(g),
            _ => None,
        })?;
        let params = given.params.as_ref()?;
        args.iter().zip(params).find_map(|(a, p)| matches!(&a.value.kind, ExprKind::Name(n) if n == x).then(|| p.ty.clone()).flatten())
    }

    /// The search for a run ending in a loop, for the one unbounded part of a bounded response:
    /// that its frame advances. `premise` is the obligation waiting and `goal` its being
    /// answered, each closed under the response's binders; a run that reaches `premise` and then
    /// loops for ever without `goal` is one where the obligation waits and its frame never
    /// advances (were it to advance, the state would change, or the bound would pass).
    #[allow(clippy::too_many_arguments)]
    fn loop_check(&mut self, name: &str, contract: Option<&str>, owner: &str, body: &Expr, premise: Expr, goal: Expr, span: Span) {
        if has_placeholder(&premise) || has_placeholder(&goal) {
            let whose = contract.map(|k| format!(" of `{k}`")).unwrap_or_default();
            self.note(NoteKind::NotElaborated, span, format!(
                "guarantee `{name}`{whose}: that its frame advances is not checked: a placeholder in the trigger or the outcomes (read as false it would fail where the placeholder might hold; read as true it would hold vacuously)"
            ));
            return;
        }
        let check = format!("{name}: frame advances");
        let premise_name = format!("{name}.$premise");
        let goal_name = format!("{name}.$goal");
        // Each half mentions the other (`or true`, which changes nothing) so that every binder's
        // type is fixed by its uses, wherever in the promise they are.
        let strip = |e: &Expr| -> (Vec<Param>, Expr) {
            match &e.kind {
                ExprKind::Quantified { quantifier: Quantifier::Every, binders, body } => (binders.clone(), (**body).clone()),
                _ => (Vec::new(), e.clone()),
            }
        };
        let ((bs, p), (_, q)) = (strip(&premise), strip(&goal));
        let close = |e: Expr| if bs.is_empty() { e } else { ex(ExprKind::Quantified { quantifier: Quantifier::Every, binders: bs.clone(), body: Box::new(e) }, span) };
        let either = |x: &Expr, y: &Expr| bin(BinaryOp::And, x.clone(), bin(BinaryOp::Or, y.clone(), name_e("true", span)));
        for (n, e) in [(&premise_name, close(either(&p, &q))), (&goal_name, close(either(&q, &p)))] {
            self.claims.insert(n.clone(), ClaimOwner::Liveness { claim: check.clone() });
            self.claim_texts.insert(n.clone(), printer::expr(&e));
            self.members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: nm(n, span), body: Some(e), by: Vec::new(), span }));
        }
        self.basis.liveness.push(LivenessClaim {
            name: check,
            contract: contract.map(str::to_string),
            text: printer::expr(body),
            owner: owner.to_string(),
            fair: Vec::new(),
            relies: Vec::new(),
            premise: premise_name,
            goal: goal_name,
            of_composition: owner == self.system,
            response: Some(name.to_string()),
            fairness: "weak".into(),
            fairness_text: Vec::new(),
        });
    }

    /// Every step updates the ghost state of each bounded response whose trigger is a condition
    /// (2026-12-13): how far its frame advanced while its obligation waited, read from the state
    /// before the step and the state after it.
    fn elapsed_updates(&mut self) {
        if self.elapsed.is_empty() {
            return;
        }
        let elapsed = std::mem::take(&mut self.elapsed);
        for m in self.members.iter_mut() {
            let Member::Action(a) = m else { continue };
            let Some(effects) = a.effects.as_mut() else { continue };
            let changes: Vec<Effect> = effects.iter().filter(|e| matches!(e, Effect::Assign { .. } | Effect::Becomes { .. } | Effect::Every { .. })).cloned().collect();
            let changed: BTreeSet<String> = changes.iter().filter_map(|e| effect_head(e).map(str::to_string)).collect();
            let refs: Vec<&Effect> = changes.iter().collect();
            let span = a.span;
            for g in &elapsed {
                // The obligation's binders, renamed apart from the step's own parameters (an
                // action `answer(j)` and a promise `every j.` must not share `j`).
                let fresh: HashMap<String, String> = g.binders.iter().map(|b| (b.name.text.clone(), format!("{}$obligation", b.name.text))).collect();
                let rn = |n: &str| fresh.get(n).map(|x| name_e(x, span));
                let waiting = map_names(&g.waiting, &mut Vec::new(), &rn);
                let measure = map_names(&g.measure, &mut Vec::new(), &rn);
                let binders: Vec<Param> = g.binders.iter().map(|b| Param { name: nm(&fresh[&b.name.text], b.name.span), ty: b.ty.clone() }).collect();
                let key: Vec<Expr> = binders.iter().map(|b| name_e(&b.name.text, span)).collect();
                let now = apply_e(&g.state, key, span);
                let after = |e: &Expr| value_after(e, &refs, &changed);
                let value = apply_e("$advance", vec![now.clone(), waiting.clone(), after(&waiting), measure.clone(), after(&measure), g.bound.clone()], span);
                let assign = Effect::Assign { target: now, value };
                let eff = if binders.is_empty() { assign } else { Effect::Every { binders, effect: Box::new(assign) } };
                effects.push(eff);
            }
        }
        self.elapsed = elapsed;
    }

    /// Whose actions are fair, and whose promises each liveness promise relies on, in an order
    /// with no cycles (decided 2026-12-13, after Abadi and Lamport 1995: liveness assumptions used
    /// in a cycle prove false things). A component's own actions are fair while its promise is
    /// checked; a composition's are those of the components it holds. It relies on the
    /// liveness promises of the components bound to its parameters, each checked before it. A
    /// cycle of reliance is an error naming the components.
    fn liveness_reliance(&mut self) {
        if self.basis.liveness.is_empty() {
            return;
        }
        let held: Vec<String> = self.comp.members.iter().filter_map(|m| match m {
            Member::Instance(i) if self.instances.get(&i.name.text).is_some_and(|x| x.kind == Kind::User) => Some(i.name.text.clone()),
            _ => None,
        }).collect();
        let promising: BTreeSet<String> = self.basis.liveness.iter().map(|l| l.owner.clone()).collect();
        // The components an instance holds through its parameters.
        let bound_to = |me: &str| -> BTreeSet<String> {
            self.instances[me].args.values().filter_map(|b| match b {
                Bound::Inst(v) => Some(v.clone()),
                Bound::Value(Expr { kind: ExprKind::Name(v), .. }) => Some(v.clone()),
                _ => None,
            }).filter(|v| v != me && self.instances.get(v).is_some_and(|x| x.kind == Kind::User)).collect()
        };
        let mut relies: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for o in &promising {
            let mut r = bound_to(o);
            if *o == self.system {
                for h in &held {
                    r.extend(bound_to(h).into_iter().filter(|v| !held.contains(v)));
                }
                r.retain(|v| !held.contains(v));
            }
            r.retain(|v| promising.contains(v));
            relies.insert(o.clone(), r);
        }
        // An order with no cycles: each promise after those it relies on.
        let mut order: Vec<String> = Vec::new();
        let mut left: Vec<String> = promising.iter().cloned().collect();
        while !left.is_empty() {
            let ready: Vec<String> = left.iter().filter(|o| relies[*o].iter().all(|v| order.contains(v))).cloned().collect();
            if ready.is_empty() {
                // Every component left relies on another left: name a cycle.
                let mut cycle = vec![left[0].clone()];
                loop {
                    let last = cycle.last().unwrap().clone();
                    let next = relies[&last].iter().find(|v| left.contains(v)).unwrap().clone();
                    if let Some(at) = cycle.iter().position(|c| *c == next) {
                        cycle.drain(..at);
                        break;
                    }
                    cycle.push(next);
                }
                let name = |i: &String| format!("`{i}` ({})", self.instances[i].comp.name.text);
                let steps: Vec<String> = cycle.iter().enumerate().map(|(k, c)| format!("{} relies on {}", name(c), name(&cycle[(k + 1) % cycle.len()]))).collect();
                self.error(self.comp.span, &format!("component `{}`", self.comp.name.text), format!(
                    "liveness promises rely on each other in a cycle: {}. Each would be checked assuming the other's promise, which is circular and can prove false things (Abadi and Lamport 1995); a promise may rely only on promises checked before it (decided 2026-12-13). Break the cycle: let one side rely on nothing of the other's liveness",
                    steps.join(", and ")
                ));
                return;
            }
            for o in ready {
                left.retain(|x| *x != o);
                order.push(o);
            }
        }
        let mut sorted = Vec::new();
        for o in &order {
            for l in self.basis.liveness.iter().filter(|l| &l.owner == o) {
                let mut l = l.clone();
                l.fair = if *o == self.system { held.clone() } else { vec![o.clone()] };
                // The kind of fairness assumed: each fair instance's own promise (2026-12-13).
                let kinds: Vec<(String, Option<(String, String)>)> = l.fair.iter().map(|f| (f.clone(), self.basis.fairness.get(f).cloned())).collect();
                l.fairness = if !kinds.is_empty() && kinds.iter().all(|(_, k)| k.as_ref().is_some_and(|(k, _)| k == "strong")) { "strong".into() } else { "weak".into() };
                l.fairness_text = kinds
                    .iter()
                    .map(|(f, k)| match k {
                        Some((k, n)) if k == "weak" || k == "strong" => format!("`{f}` promises {k} fairness of its own actions (`{n}`)"),
                        Some((k, n)) => format!("`{f}` promises {k} fairness (`{n}`), which is not yet checked; weak fairness of its actions is assumed in its place"),
                        None => format!("`{f}` writes no fairness promise: weak fairness of its own actions is assumed (provisional, 2026-12-13)"),
                    })
                    .collect();
                l.relies = relies[o].iter().cloned().collect();
                sorted.push(l);
            }
        }
        self.basis.liveness = sorted;
    }

    /// A claim's logs read through the view it names (decided 2026-12-12): `emitted(log)` is what
    /// the writer appended (the append events, PRIN-10); `acknowledged(log)` what the log
    /// acknowledged; plain `log` what readers get, which the tool computes from another view only
    /// through the log's stated durability promise (listed in the verdict). No view is a silent
    /// default: with no promise, a claim over plain `log` is not checked, and the note says why.
    fn views(&mut self, e: &Expr, logs: &HashMap<String, (String, String)>, promises: &mut Vec<String>) -> Result<Expr, String> {
        if let ExprKind::Apply { function, args } = &e.kind {
            if let (Some(v @ ("emitted" | "acknowledged")), [arg]) = (head_name(function), args.as_slice()) {
                if let ExprKind::Name(p) = &arg.value.kind {
                    if let Some((j, msg)) = logs.get(p) {
                        return self.view_of(j, msg, v, e.span);
                    }
                }
                // An alternative the spec declares with that name (`acknowledged(e)` of Kafka's
                // `Answer`, 2026-12-19) is that alternative, not a log's view.
                let declares = |m: &Member| matches!(m, Member::Type(TypeDecl { definition: Some(TypeDef::Sum(alts)), .. }) if alts.iter().any(|a| a.name.text == v));
                let declared = self.sums.values().any(|alts| alts.iter().any(|a| a.name.text == v))
                    || self.lib.specs.iter().any(|sp| sp.items.iter().any(|i| match i {
                        Item::Member(m) => declares(m),
                        Item::Component(c) => c.members.iter().any(declares),
                        _ => false,
                    }));
                if !declared {
                    return Err(format!("`{}`: `{v}` takes a log the contract is given", printer::expr(e)));
                }
            }
        }
        if let ExprKind::Name(p) = &e.kind {
            if let Some((j, msg)) = logs.get(p) {
                // What readers get: carried from another view by a durability promise.
                let classes = self.durability_promises(j);
                for (want, what) in [("emitted", "emitted"), ("acknowledged", "acknowledged")] {
                    if let Some(names) = classes.iter().find(|(a, b, _)| (a == "readers" && b == want) || (b == "readers" && a == want)).map(|(_, _, n)| n) {
                        promises.push(format!("{} (what readers of `{j}` get is what was {what}; stated by `{}`, not proved)", names, self.instances[j].describe()));
                        return self.view_of(j, msg, want, e.span);
                    }
                }
                return Err(format!(
                    "`{p}` names what readers of `{j}` ({}) get, and `{}` states no durability promise linking that to what was emitted or acknowledged; state the claim over `emitted({p})` or `acknowledged({p})`, or bind a log that promises durability",
                    self.instances[j].describe(),
                    self.instances[j].comp.name.text
                ));
            }
        }
        let mut failure: Option<String> = None;
        let out = e.map_children(&mut |c| match self.views(c, logs, promises) {
            Ok(x) => x,
            Err(m) => {
                failure.get_or_insert(m);
                c.clone()
            }
        });
        match failure {
            Some(m) => Err(m),
            None => Ok(out),
        }
    }

    /// The state holding one view of log `j`, kept from now on.
    fn view_of(&mut self, j: &str, msg: &str, view: &str, span: Span) -> Result<Expr, String> {
        if view == "emitted" {
            self.logs.insert(j.to_string(), msg.to_string());
            return Ok(name_e(&format!("{j}.contents"), span));
        }
        let i = &self.instances[j];
        let has = i.action("acknowledged").is_some_and(|a| !a.params.is_empty());
        if !has {
            return Err(format!("`acknowledged` of `{j}`: `{}` has no `acknowledged(m, ...)` event the tool can read the view from", i.comp.name.text));
        }
        self.acked.insert(j.to_string(), msg.to_string());
        Ok(name_e(&format!("{j}.acknowledged"), span))
    }

    /// The durability promises log `j` states about itself: each `guarantee` or `asserts` in
    /// its body equating two of its views, the log named by its own component name
    /// (`asserts keeps-every-append : ReliableLog = emitted(ReliableLog)`; spelling provisional).
    /// Each pair of views linked, and the promises that link them, in words.
    fn durability_promises(&self, j: &str) -> Vec<(String, String, String)> {
        let i = &self.instances[j];
        // The log names itself by its component's name, or by the extension bound in its place.
        let names: Vec<String> = std::iter::once(i.comp.name.text.clone()).chain(i.exts.iter().map(|x| x.name.text.clone())).collect();
        let is_me = |n: &String| names.contains(n);
        let view = |e: &Expr| -> Option<String> {
            match &e.kind {
                ExprKind::Name(n) if is_me(n) => Some("readers".into()),
                ExprKind::Apply { function, args } => match (head_name(function), args.as_slice()) {
                    (Some(v @ ("emitted" | "acknowledged")), [a]) if matches!(&a.value.kind, ExprKind::Name(n) if is_me(n)) => Some(v.to_string()),
                    _ => None,
                },
                _ => None,
            }
        };
        let mut edges: Vec<(String, String, String)> = Vec::new();
        let owners: Vec<&Component> = std::iter::once(i.comp).chain(i.exts.iter().copied()).collect();
        for c in owners {
            for m in &c.members {
                let Member::Claim(k) = m else { continue };
                let Some(ExprKind::Binary { op: BinaryOp::Eq, left, right }) = k.body.as_ref().map(|b| &b.kind) else { continue };
                if let (Some(a), Some(b)) = (view(left), view(right)) {
                    edges.push((a, b, format!("`{}.{}`", c.name.text, k.name.text)));
                }
            }
        }
        // Linked through a chain of promises: readers = acknowledged = emitted.
        let mut out = edges.clone();
        for (a, b, n) in &edges {
            for (c, d, m) in &edges {
                let shared = [(a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c)];
                for (x, y, z, w) in shared {
                    if y == z && x != w {
                        out.push((x.clone(), w.clone(), format!("{n} and {m}")));
                    }
                }
            }
        }
        out
    }

    /// Each kept log: its contents, and the append events added to them.
    fn kept_logs(&mut self) {
        let span = self.comp.span;
        for (name, msg) in self.acked.clone() {
            let state = format!("{name}.acknowledged");
            let ty = TypeExpr { name: nm("$List", span), args: vec![super::msg_e(&msg, span)], labelled: Vec::new(), maybe: false, to: None, span };
            self.states.insert(state.clone(), StateRole { owner: Some(name.clone()), ..Default::default() });
            self.members.push(Member::State(State { ghost: false, store: None, name: nm(&state, span), params: None, result: Some(ty), start: Some(name_e("$nil", span)), span }));
            self.note(NoteKind::Assumed, span, format!(
                "`acknowledged({name})` is the sequence of `{name}`'s own `acknowledged` events, by the message each acknowledges, in order ({})",
                self.instances[&name].describe()
            ));
        }
        // A queue's `delivered` view, each merge of views, and the second run's copies (2026-12-14).
        let list = |t: &str| TypeExpr { name: nm("$List", span), args: vec![super::msg_e(t, span)], labelled: Vec::new(), maybe: false, to: None, span };
        let mut kept: Vec<(String, String, Option<String>)> = Vec::new();
        for (q, msg) in self.delivered.clone() {
            kept.push((self.received_state(&q), msg, Some(q)));
        }
        for m in self.merges.clone() {
            kept.push((m.state.clone(), m.sum.clone(), None));
        }
        let mut types: HashMap<String, String> = self.logs.iter().map(|(n, m)| (format!("{n}.contents"), m.clone())).collect();
        types.extend(kept.iter().map(|(s, m, _)| (s.clone(), m.clone())));
        for (copy, original) in self.phantoms.clone() {
            if let Some(m) = types.get(&original) {
                kept.push((copy, m.clone(), None));
            }
        }
        for (state, msg, owner) in kept {
            if self.states.contains_key(&state) {
                continue;
            }
            self.states.insert(state.clone(), StateRole { owner, ghost: state.starts_with("$r2.") || state.contains(".$merged-"), ..Default::default() });
            self.members.push(Member::State(State { ghost: false, store: None, name: nm(&state, span), params: None, result: Some(list(&msg)), start: Some(name_e("$nil", span)), span }));
        }
        for (name, msg) in self.logs.clone() {
            let contents = format!("{name}.contents");
            let ty = TypeExpr { name: nm("$List", span), args: vec![super::msg_e(&msg, span)], labelled: Vec::new(), maybe: false, to: None, span };
            self.states.insert(contents.clone(), StateRole { owner: Some(name.clone()), ..Default::default() });
            self.members.push(Member::State(State { ghost: false, store: None, name: nm(&contents, span), params: None, result: Some(ty), start: Some(name_e("$nil", span)), span }));
            self.note(NoteKind::Assumed, span, format!(
                "`{name}` ({}) is read, in the guarantees that name it as a log, as the sequence of `append` events it takes part in, in order (PRIN-9, PRIN-10); what it does with them afterwards is its own model's",
                self.instances[&name].describe()
            ));
        }
    }

    // ---- Events ---------------------------------------------------------------------------------

    /// Every step of the system: each component's own actions with what their outputs cause;
    /// each provider's actions nobody outputs into, with the components that take part.
    /// Power cuts (decided 2026-12-19, A; network 7): a world field `power := cuts([rack-a], at-most(n,
    /// whole-run))` gives a step per rack listed, at most n in a run, in which every machine on that
    /// rack that is up crashes with `lost-power`, with everything placed on it, in one step.
    fn power_cuts(&mut self) {
        let Some(call) = self.top else { return };
        let mut found: Vec<(String, Expr)> = Vec::new();
        for a in call_args(call) {
            let w = self.world_value(&a.value, 0);
            let ExprKind::Apply { function, args } = &w.kind else { continue };
            if head_name(function).is_some_and(|c| self.component(c).is_some()) {
                continue;
            }
            for f in args {
                let v = self.world_value(&f.value, 0);
                if head_name(&v) == Some("cuts") {
                    found.push((f.label.clone().unwrap_or_else(|| "power".into()), v));
                }
            }
        }
        let span = self.comp.span;
        for (field, v) in found {
            let args = call_args(&v);
            let (Some(racks), Some(dial)) = (args.first().map(|a| a.value.clone()), args.get(1).map(|a| self.world_value(&a.value, 0))) else {
                self.error(v.span, "the world", format!("`{}`: power cuts are `cuts([rack, ...], at-most(n, whole-run))`", printer::expr(&v)));
                continue;
            };
            let most = match &dial.kind {
                ExprKind::Apply { function, args } if head_name(function) == Some("at-most") => match args.first().map(|a| &a.value.kind) {
                    Some(ExprKind::Number(n)) => n.parse::<u64>().ok(),
                    _ => None,
                },
                _ => None,
            };
            let Some(most) = most else {
                self.error(v.span, "the world", format!("`{}`: a power cut's dial is `at-most(n, whole-run)`, with n a number", printer::expr(&dial)));
                continue;
            };
            if most == 0 {
                continue;
            }
            let racks: Vec<(String, Expr)> = match &self.world_value(&racks, 0).kind {
                ExprKind::Apply { function, args } if head_name(function) == Some("$list") => args.iter().map(|a| { let r = self.world_value(&a.value, 0); (printer::expr(&r), r) }).collect(),
                _ => {
                    self.error(racks.span, "the world", format!("`{}`: the racks a power cut may take are a list, `[rack-a, ...]`", printer::expr(&racks)));
                    continue;
                }
            };
            let counter = format!("{field}.cut");
            self.states.insert(counter.clone(), StateRole { owner: Some(field.clone()), ..Default::default() });
            self.members.push(Member::State(State { ghost: false, store: None, name: nm(&counter, span), params: None, result: Some(TypeExpr::named(nm("Natural", span))), start: Some(ex(ExprKind::Number("0".into()), span)), span }));
            let num = |n: u64| ex(ExprKind::Number(n.to_string()), span);
            let mut machines: Vec<(String, String, Expr)> = self
                .instances
                .values()
                .filter(|i| self.world_insts.contains(&i.name) && self.is_host(&i.name))
                .filter_map(|i| match i.args.get("rack") {
                    Some(Bound::Value(r)) => { let r = self.world_value(r, 0); Some((i.name.clone(), printer::expr(&r), r)) }
                    _ => None,
                })
                .collect();
            machines.sort_by(|a, b| a.0.cmp(&b.0));
            for (rack, rack_e) in racks {
                // Racks are compared by value, not by name (soundness record, 2026-12-21): a machine given another
                // rack's name is on this rack in every instance where the two racks are one.
                if machines.is_empty() {
                    self.notes.push((NoteKind::Assumed, v.span, format!("a power cut on `{rack}` takes no machine: no machine of the world is on it")));
                    continue;
                }
                let on: Vec<(String, Option<Expr>)> = machines.iter().map(|(m, r, re)| (m.clone(), (r != &rack).then(|| re.clone()))).collect();
                let spent = name_e(&counter, span);
                let mut lists = vec![vec![Piece {
                    guards: vec![bin(BinaryOp::Lt, spent.clone(), num(most))],
                    effects: vec![assign(spent.clone(), bin(BinaryOp::Add, spent, num(1)))],
                    labels: vec![format!("{PART}{rack} loses power")],
                    reads: [counter.clone()].into_iter().collect(),
                    writes: [counter.clone()].into_iter().collect(),
                    ..Default::default()
                }]];
                for (m, other_rack) in &on {
                    // Up: the machine crashes with `lost-power`, and everything placed on it with it.
                    let up = name_e(&format!("{m}.up"), span);
                    let crash = Action {
                        readiness: None,
                        name: nm("crashes", span),
                        params: vec![Param { name: nm("how", span), ty: None }],
                        on: None,
                        with: None,
                        guard: vec![name_e("up", span)],
                        effects: Some(vec![assign(name_e("up", span), name_e("false", span))]),
                        span,
                    };
                    let handlers: Vec<Handler> = self.handlers.iter().filter(|h| &h.inst == m && h.event == "crashes").cloned().collect();
                    let comps: Vec<String> = handlers.iter().map(|h| h.comp.clone()).collect::<BTreeSet<_>>().into_iter().collect();
                    let Some(mut down) = self.shared_pieces(m, &crash, &handlers, &comps, &format!("a power cut of `{rack}`")) else { return };
                    for p in down.iter_mut() {
                        p.parts.insert(m.clone());
                    }
                    // Already down: nothing more happens to it.
                    down.push(Piece {
                        guards: vec![bin(BinaryOp::Eq, up, name_e("false", span))],
                        labels: vec![format!("{PART}{m} is already down")],
                        reads: [format!("{m}.up")].into_iter().collect(),
                        ..Default::default()
                    });
                    // Given another rack's name: on this rack only where the two are one rack.
                    if let Some(re) = other_rack {
                        for p in down.iter_mut() {
                            p.guards.insert(0, bin(BinaryOp::Eq, re.clone(), rack_e.clone()));
                        }
                        down.push(Piece {
                            guards: vec![bin(BinaryOp::NotEq, re.clone(), rack_e.clone())],
                            labels: vec![format!("{PART}{m} is on another rack")],
                            ..Default::default()
                        });
                    }
                    lists.push(down);
                }
                let combos = match product(lists, "a power cut", span) {
                    Ok(c) => c,
                    Err(e) => {
                        self.errors.push(e);
                        return;
                    }
                };
                let role = StepRole::Provider(ProviderAction { binding: field.clone(), provider: "PowerCuts".into(), action: "cuts".into() });
                let several = combos.len() > 1;
                // What is fixed for an instance and a choice comes first: which racks are one, and how the machines
                // go down. A combination that cannot apply then fails before reading the state, and the explorer
                // refuses it once rather than in every state (2026-12-21, the rack fix's cost).
                let fixed: Vec<Expr> = on.iter().filter_map(|(_, r)| r.as_ref()).flat_map(|re| [bin(BinaryOp::Eq, re.clone(), rack_e.clone()), bin(BinaryOp::NotEq, re.clone(), rack_e.clone())]).collect();
                for mut p in combos {
                    // Every machine on the rack crashes `lost-power`.
                    let lost = if self.lib_ctor_clash.iter().any(|c| c == "lost-power") { "lost-power'lib" } else { "lost-power" };
                    let (mut first, rest): (Vec<Expr>, Vec<Expr>) = p.guards.drain(..).partition(|g| fixed.contains(g));
                    first.push(bin(BinaryOp::Eq, name_e("how", span), name_e(lost, span)));
                    first.extend(rest);
                    p.guards = first;
                    p.params = vec![Param { name: nm("how", span), ty: None }];
                    p.parts.insert(field.clone());
                    let name = step_name(&format!("{field}.cuts-{rack}"), &p, several);
                    self.add_step(name, p, role.clone(), span);
                }
            }
        }
    }

    /// The world's dials, once per machine and link (item 40, H6's half): each instance with its
    /// settings, naming every field of the world record that stands for it. Several fields
    /// behind one instance are one machine (or link), and the report says so.
    fn world_dials(&mut self) {
        let Some(call) = self.top else { return };
        let span = self.comp.span;
        for a in call_args(call) {
            let w = self.world_value(&a.value, 0);
            let ExprKind::Apply { function, args } = &w.kind else { continue };
            if head_name(function).is_some_and(|c| self.component(c).is_some()) {
                continue;
            }
            // Instance (by its name in the run) -> the fields standing for it, and its settings.
            let mut by: Vec<(String, Vec<String>, String)> = Vec::new();
            for f in args {
                let Some(field) = &f.label else { continue };
                let v = self.world_value(&f.value, 0);
                let comp = head_name(&v).filter(|h| self.component(h).is_some());
                let Some(comp) = comp else { continue };
                let key = match &f.value.kind {
                    ExprKind::Name(n) if self.binds.iter().any(|(b, _, _)| &b.text == n) => n.clone(),
                    _ => self.world_inst_name(&name_e("world", span), field),
                };
                let shown = printer::expr(&v);
                match by.iter_mut().find(|(k, _, _)| k == &key) {
                    Some((_, fs, _)) => fs.push(field.clone()),
                    None => by.push((key, vec![field.clone()], format!("{comp}: {shown}"))),
                }
            }
            for (key, fields, shown) in by {
                if fields.len() > 1 {
                    let fs: Vec<String> = fields.iter().map(|f| format!("`{f}`")).collect();
                    self.note(NoteKind::Finding, span, format!(
                        "the world's fields {} all stand for one instance, `{key}`: one machine or link, so they fail, restart and lose power together (H6), not independently; its dials: {shown}",
                        crate::system::and_list(&fs)
                    ));
                } else {
                    let field = &fields[0];
                    let named = if field == &key { format!("`{key}`") } else { format!("`{key}` (field `{field}`)") };
                    self.note(NoteKind::Assumed, span, format!("the world's {named}, its dials as written: {shown}"));
                }
            }
        }
    }

    /// The machines held as identities (A7), as the values of the type `Machine`.
    fn identity_type(&mut self) {
        if self.identities.is_empty() {
            return;
        }
        let span = self.comp.span;
        // One type per component the identities are instances of, named as the component is
        // (B5: whatever the library calls it), its values the instances.
        let mut by: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for m in &self.identities {
            if let Some(i) = self.instances.get(m) {
                by.entry(i.comp.name.text.clone()).or_default().push(m.clone());
            }
        }
        for (comp, ms) in by {
            let alternatives = ms.iter().map(|m| Alternative { name: nm(m, span), payload: Vec::new() }).collect();
            self.members.push(Member::Type(TypeDecl { name: nm(&comp, span), params: Vec::new(), definition: Some(TypeDef::Sum(alternatives)), span }));
        }
    }

    fn events(&mut self) {
        // Which provider actions are inputs (some component outputs into them).
        let mut inputs: HashSet<(String, String)> = HashSet::new();
        for u in self.instances.values().filter(|i| i.kind == Kind::User) {
            for m in &u.comp.members {
                let Member::Action(a) = m else { continue };
                let mut outs = Vec::new();
                outputs_in(a.effect_list(), &mut outs);
                for (x, y) in outs {
                    if let Some(Bound::Inst(j)) = u.args.get(&x) {
                        inputs.insert((j.clone(), y));
                    }
                }
            }
        }
        let names: Vec<String> = self.instances.keys().cloned().collect();
        for n in &names {
            let inst = self.instances[n].clone();
            match inst.kind {
                Kind::User => {
                    for m in &inst.comp.members {
                        let Member::Action(a) = m else { continue };
                        // Inputs happen as part of the event that causes them.
                        if a.is_input() {
                            continue;
                        }
                        self.own_event(n, a);
                    }
                }
                Kind::Model => {
                    for m in &inst.comp.members {
                        let Member::Action(a) = m else { continue };
                        // An input (`on append(m)`, or an action a component outputs into)
                        // happens only when something sends it.
                        if a.is_input() || inputs.contains(&(n.clone(), a.name.text.clone())) {
                            continue;
                        }
                        if self.is_narrowed(n, &a.name.text) {
                            continue;
                        }
                        self.provider_event(n, a);
                    }
                }
                Kind::Queue => {
                    for a in self.queue_events(n) {
                        self.provider_event(n, &a);
                    }
                }
                Kind::Store | Kind::NotRun => {}
            }
        }
    }

    /// A component's own action, with what its outputs cause.
    fn own_event(&mut self, u: &str, a: &Action) {
        let decl = format!("action `{}` of `{u}`", a.name.text);
        let params: Vec<String> = a.params.iter().map(|p| p.name.text.clone()).collect();
        let pieces = match self.body(u, a, &params, &decl) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let several = pieces.len() > 1;
        for mut p in pieces {
            let mut ps: Vec<Param> = a.params.iter().map(|x| Param { name: x.name.clone(), ty: x.ty.as_ref().map(|t| self.rename_type(u, t)) }).collect();
            ps.append(&mut p.params);
            p.params = ps;
            p.parts.insert(u.to_string());
            let name = step_name(&format!("{u}.{}", a.name.text), &p, several);
            self.add_step(name, p, StepRole::Action { with: None }, a.span);
        }
    }

    /// A provider's own action, firing whenever its guard holds, with the components that take
    /// part in it.
    fn provider_event(&mut self, j: &str, a: &Action) {
        let decl = format!("`{j}.{}`", a.name.text);
        let inst = self.instances[j].clone();
        let role = StepRole::Provider(ProviderAction { binding: j.to_string(), provider: inst.comp.name.text.clone(), action: a.name.text.clone() });
        // The handlers: inputs `on x.y(...)` of components, x bound to `j`, y this action.
        let handlers: Vec<Handler> = self.handlers.iter().filter(|h| h.inst == j && h.event == a.name.text).cloned().collect();
        let comps: Vec<String> = handlers.iter().map(|h| h.comp.clone()).collect::<BTreeSet<_>>().into_iter().collect();
        if self.is_core_queue(j) && a.name.text != "lose" {
            // A core queue's receive needs a reader; its readers compete, one receiving each item
            // (2026-12-17), each receive recording which in the step.
            for c in &comps {
                let mine: Vec<Handler> = handlers.iter().filter(|h| &h.comp == c).cloned().collect();
                let many = mine.len() > 1;
                for h in mine {
                    self.handled_event(j, a, &h, many, &role, &decl);
                }
            }
            return;
        }
        if comps.len() > 1 {
            // Every component that handles it takes part (I/O automata: an output reaches every
            // component it is an input of), each through one of its handlers.
            self.shared_event(j, a, &handlers, &comps, &role, &decl);
            return;
        }
        if handlers.is_empty() {
            // Alone.
            let params: Vec<String> = a.params.iter().map(|p| p.name.text.clone()).collect();
            let pieces = match self.provider_body(j, a, &HashMap::new(), &params, &decl) {
                Ok(p) => p,
                Err(e) => {
                    self.errors.push(e);
                    return;
                }
            };
            let several = pieces.len() > 1;
            for mut p in pieces {
                p.params = a.params.iter().map(|x| Param { name: x.name.clone(), ty: None }).collect();
                p.parts.insert(j.to_string());
                let name = step_name(&format!("{j}.{}", a.name.text), &p, several);
                self.add_step(name, p, role.clone(), a.span);
            }
            return;
        }
        let many = handlers.len() > 1;
        for h in handlers {
            self.handled_event(j, a, &h, many, &role, &decl);
        }
    }

    /// A provider's event `a` with one handler `h` of a component taking part: one step per path
    /// through the provider's body and the handler's. A path of the handler through a `()` arm
    /// is the input ignored (PRIN-10: the provider's event happens either way).
    fn handled_event(&mut self, j: &str, a: &Action, h: &Handler, many: bool, role: &StepRole, decl: &str) {
        let u = h.comp.clone();
        let b = &h.action;
        let bdecl = format!("`on {}.{}` of `{u}`", h.via, h.event);
        let pats: Vec<Expr> = b.on.as_ref().map(|e| call_args(e).iter().map(|x| x.value.clone()).collect()).unwrap_or_default();
        if pats.len() != a.params.len() {
            self.error(b.span, &bdecl, format!("`{j}.{}` takes {} argument(s), found {}", a.name.text, a.params.len(), pats.len()));
            return;
        }
        // The handler's parameters (the names its patterns bind), renamed apart from the provider's.
        let pnames: HashSet<String> = a.params.iter().map(|p| p.name.text.clone()).collect();
        let mut ren: HashMap<String, String> = HashMap::new();
        for p in &b.params {
            let mut n = p.name.text.clone();
            while pnames.contains(&n) {
                n.push('\'');
            }
            ren.insert(p.name.text.clone(), n);
        }
        let rf = |n: &str| ren.get(n).map(|x| name_e(x, Span::default()));
        // Each provider parameter is given by the handler's pattern: the step ranges over the
        // messages of that shape (other shapes are other handlers', checked to cover them all).
        let mut sub: HashMap<String, Expr> = HashMap::new();
        // A parameter the handler ignores (`_ -> ()`) stays the provider's own, so the provider's
        // body still fixes its type (`reads v -> when v == count`).
        let mut wild: Vec<Param> = Vec::new();
        for (p, pat) in a.params.iter().zip(&pats) {
            if !self.pattern_shape(pat) {
                self.error(pat.span, &bdecl, format!("`{}`: a pattern of an input is `_`, a name it binds, or a constructor applied to patterns", printer::expr(pat)));
                return;
            }
            if matches!(&pat.kind, ExprKind::Name(n) if n == "_") {
                wild.push(Param { name: p.name.clone(), ty: None });
                continue;
            }
            sub.insert(p.name.text.clone(), self.subst_expr(pat, &mut Vec::new(), &rf));
        }
        let owner = match self.provider_body(j, a, &sub, &[], decl) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let bparams: Vec<String> = b.params.iter().map(|p| ren[&p.name.text].clone()).collect();
        let renamed = Action {
            params: b.params.iter().map(|p| Param { name: nm(&ren[&p.name.text], p.name.span), ty: p.ty.clone() }).collect(),
            guard: Vec::new(),
            effects: b.effects.as_ref().map(|es| es.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &rf)).collect()),
            on: None,
            with: None,
            ..b.clone()
        };
        let mut takes = match self.body(&u, &renamed, &bparams, &bdecl) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let shown = format!("{j}.{}", a.name.text);
        let shape = if many { Some(pats.iter().map(printer::expr).collect::<Vec<_>>().join(", ")) } else { None };
        for t in takes.iter_mut() {
            if t.changes_nothing() {
                // Ignored where a `()` arm is taken (decided 2026-12-12): the arms say which.
                t.labels.insert(0, format!("{PART}{u} ignores it"));
                t.ignored.push(format!("`{u}` ignores `{shown}` where its handler takes a `()` arm"));
            } else {
                t.labels.insert(0, format!("{PART}{u}"));
            }
            if let Some(sh) = &shape {
                t.labels.insert(1, sh.clone());
            }
        }
        if let Some(missed) = self.missed_while_down(j, &u, &shown, a.span) {
            takes.push(missed);
        }
        let combos = match product(vec![owner, takes], decl, a.span) {
            Ok(c) => c,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let several = combos.len() > 1;
        for mut p in combos {
            p.params = b.params.iter().filter(|x| x.name.text != "_").map(|x| Param { name: nm(&ren[&x.name.text], x.name.span), ty: None }).collect();
            p.params.extend(wild.iter().cloned());
            p.parts.insert(j.to_string());
            if !p.labels.iter().any(|l| l.ends_with(MISSED)) {
                p.parts.insert(u.clone());
            }
            let name = step_name(&shown, &p, several);
            self.add_step(name, p, role.clone(), a.span);
        }
    }

    /// A provider's event `a` that several components take part in: one step per path through
    /// the provider's body and one handler's path in each component. Each handler's patterns
    /// are matched against the event's parameters (a name stands for the parameter; anything
    /// else is a condition that binds the names in it), with its names renamed apart.
    fn shared_event(&mut self, j: &str, a: &Action, handlers: &[Handler], comps: &[String], role: &StepRole, decl: &str) {
        let Some(combos) = self.shared_pieces(j, a, handlers, comps, decl) else { return };
        let shown = format!("{j}.{}", a.name.text);
        let several = combos.len() > 1;
        for mut p in combos {
            p.params = a.params.iter().map(|x| Param { name: x.name.clone(), ty: None }).collect();
            p.parts.insert(j.to_string());
            let name = step_name(&shown, &p, several);
            self.add_step(name, p, role.clone(), a.span);
        }
    }

    /// The pieces of provider `j`'s event `a` with every component that handles it, one per way
    /// it can go. `None` after an error.
    fn shared_pieces(&mut self, j: &str, a: &Action, handlers: &[Handler], comps: &[String], decl: &str) -> Option<Vec<Piece>> {
        let params: Vec<String> = a.params.iter().map(|p| p.name.text.clone()).collect();
        let owner = match self.provider_body(j, a, &HashMap::new(), &params, decl) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(e);
                return None;
            }
        };
        let mut lists = vec![owner];
        let shown = format!("{j}.{}", a.name.text);
        for c in comps {
            let mut takes_of_c = Vec::new();
            let hs: Vec<&Handler> = handlers.iter().filter(|h| &h.comp == c).collect();
            let many = hs.len() > 1;
            for h in hs {
                let b = &h.action;
                let bdecl = format!("`on {}.{}` of `{c}`", h.via, h.event);
                let pats: Vec<Expr> = b.on.as_ref().map(|e| call_args(e).iter().map(|x| x.value.clone()).collect()).unwrap_or_default();
                if pats.len() != a.params.len() {
                    self.error(b.span, &bdecl, format!("`{shown}` takes {} argument(s), found {}", a.params.len(), pats.len()));
                    return None;
                }
                self.renamed_arms += 1;
                let k = self.renamed_arms;
                let mut ren: HashMap<String, Expr> = HashMap::new();
                let mut guards = Vec::new();
                for (p, pat) in a.params.iter().zip(&pats) {
                    match &pat.kind {
                        ExprKind::Name(n) if !self.is_constructor(n) && !self.world_names.contains(n) => {
                            ren.insert(n.clone(), name_e(&p.name.text, pat.span));
                        }
                        _ => {
                            for n in pattern_names(pat) {
                                ren.entry(n.clone()).or_insert_with(|| name_e(&format!("{n}'{k}"), pat.span));
                            }
                            let rf = |n: &str| ren.get(n).cloned();
                            let renamed = self.subst_expr(pat, &mut Vec::new(), &rf);
                            let param = name_e(&p.name.text, pat.span);
                            guards.push(bin(BinaryOp::Eq, apply_e("some", vec![param], pat.span), apply_e("some", vec![renamed], pat.span)));
                        }
                    }
                }
                let rf = |n: &str| ren.get(n).cloned();
                let renamed = Action {
                    params: Vec::new(),
                    guard: Vec::new(),
                    effects: b.effects.as_ref().map(|es| es.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &rf)).collect()),
                    on: None,
                    with: None,
                    ..b.clone()
                };
                let mut takes = match self.body(c, &renamed, &params, &bdecl) {
                    Ok(p) => p,
                    Err(e) => {
                        self.errors.push(e);
                        return None;
                    }
                };
                let mut reads = BTreeSet::new();
                for g in &guards {
                    self.state_names(g, &mut reads);
                }
                let head = Piece { guards: guards.clone(), reads, ..Default::default() };
                for t in takes.iter_mut() {
                    if t.changes_nothing() {
                        t.labels.insert(0, format!("{PART}{c} ignores it"));
                        t.ignored.push(format!("`{c}` ignores `{shown}` where its handler takes a `()` arm"));
                    } else {
                        t.labels.insert(0, format!("{PART}{c}"));
                    }
                    if many {
                        t.labels.insert(1, pats.iter().map(printer::expr).collect::<Vec<_>>().join(", "));
                    }
                    t.parts.insert(c.clone());
                    t.nothing = false;
                    *t = head.join(t);
                }
                takes_of_c.extend(takes);
            }
            if let Some(missed) = self.missed_while_down(j, c, &shown, a.span) {
                takes_of_c.push(missed);
            }
            lists.push(takes_of_c);
        }
        match product(lists, decl, a.span) {
            Ok(c) => Some(c),
            Err(e) => {
                self.errors.push(e);
                None
            }
        }
    }

    /// A provider's event that a stopped component would take part in (decided 2026-12-18, R2):
    /// the event still happens, and the stopped component misses it, except a queue's delivery,
    /// which waits in the queue until the component is started again. `None` where `c` is never
    /// stopped or `j` is a queue.
    fn missed_while_down(&self, j: &str, c: &str, shown: &str, span: Span) -> Option<Piece> {
        if !self.stoppable.contains(c) || self.instances.get(j).is_some_and(|i| i.kind == Kind::Queue) {
            return None;
        }
        let _ = shown;
        Some(Piece {
            guards: vec![bin(BinaryOp::Eq, name_e(&format!("{c}.$ready"), span), name_e("false", span))],
            labels: vec![format!("{PART}{c}{MISSED}")],
            reads: [format!("{c}.$ready")].into_iter().collect(),
            ..Default::default()
        })
    }

    /// Is `pat` a pattern an input may take: `_`, a name it binds, a constructor (alone or
    /// applied to such patterns), or a constant?
    fn pattern_shape(&self, pat: &Expr) -> bool {
        match &pat.kind {
            ExprKind::Name(_) | ExprKind::Number(_) => true,
            ExprKind::Apply { function, args } => {
                let Some(c) = head_name(function) else { return false };
                (self.ctor_sum.contains_key(c) || c == "some") && args.iter().all(|a| self.pattern_shape(&a.value))
            }
            _ => false,
        }
    }

    /// A call in `e` to an event of an instance `inst` is given (`out.send(m)`, `inbox.take`),
    /// read from `inst`'s own text: the actions and inputs of the component it is bound to.
    fn event_call_in(&self, inst: &str, e: &Expr) -> Option<Expr> {
        let target = |f: &Expr| -> Option<(String, String)> {
            match &f.kind {
                ExprKind::Field { target, field } => match &target.kind {
                    ExprKind::Name(x) => Some((x.clone(), field.clone())),
                    _ => None,
                },
                ExprKind::Name(n) => n.split_once('.').map(|(x, f)| (x.to_string(), f.to_string())),
                _ => None,
            }
        };
        let is_event = |x: &str, f: &str| -> bool {
            let Some(i) = self.instances.get(inst) else { return false };
            let Some(Bound::Inst(j)) = i.args.get(x) else { return false };
            let Some(ji) = self.instances.get(j) else { return false };
            ji.comp.members.iter().any(|m| matches!(m, Member::Action(a) if a.name.text == f))
        };
        let hit = match &e.kind {
            ExprKind::Apply { function, .. } => target(function).filter(|(x, f)| is_event(x, f)).map(|_| e.clone()),
            ExprKind::Field { .. } => target(e).filter(|(x, f)| is_event(x, f)).map(|_| e.clone()),
            _ => None,
        };
        hit.or_else(|| e.children().into_iter().find_map(|c| self.event_call_in(inst, c)))
    }

    /// A provider action's guard and effects as the pieces of one step, its parameters replaced
    /// by `sub` where given (and kept as `params` otherwise).
    fn provider_body(&mut self, j: &str, a: &Action, sub: &HashMap<String, Expr>, params: &[String], decl: &str) -> Result<Vec<Piece>, ElabError> {
        if a.with.is_some() {
            return Err(err(a.span, decl, "a provider taking part in another's action is not yet supported"));
        }
        let f = |n: &str| sub.get(n).cloned();
        let substituted = Action {
            guard: a.guard.iter().map(|g| self.subst_expr(g, &mut Vec::new(), &f)).collect(),
            effects: a.effects.as_ref().map(|es| es.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &f)).collect()),
            ..a.clone()
        };
        let mut pieces = self.body(j, &substituted, params, decl)?;
        // A log whose acknowledged view a claim reads keeps its acknowledgements, in order.
        if a.name.text == "acknowledged" && self.acked.contains_key(j) {
            if let Some(p0) = a.params.first() {
                let m = sub.get(&p0.name.text).cloned().unwrap_or_else(|| name_e(&p0.name.text, a.span));
                for p in pieces.iter_mut() {
                    p.appended.push((format!("{j}.acknowledged"), m.clone()));
                }
            }
        }
        // A queue whose `delivered` view a claim reads keeps each delivery, in order (2026-12-14).
        let take = if self.is_core_queue(j) { "receive" } else { "deliver" };
        if a.name.text == take && self.delivered.contains_key(j) && self.instances[j].kind == Kind::Queue {
            if let Some(p0) = a.params.first() {
                let m = sub.get(&p0.name.text).cloned().unwrap_or_else(|| name_e(&p0.name.text, a.span));
                let state = self.received_state(j);
                for p in pieces.iter_mut() {
                    p.appended.push((state.clone(), m.clone()));
                }
            }
        }
        if a.effects.is_some() && a.effect_list().iter().all(|e| matches!(e, Effect::Nothing(_))) {
            for p in pieces.iter_mut() {
                p.labels.push("nothing changes".into());
            }
        }
        Ok(pieces)
    }

    /// An action's guard and effects, in flat terms, one piece per path through its matches; each
    /// output adds what it causes in the receiving instance.
    fn body(&mut self, inst: &str, a: &Action, params: &[String], decl: &str) -> Result<Vec<Piece>, ElabError> {
        // A guard only reads (decided 2026-12-16, core forms Q5): no sending, setting or calling.
        for g in &a.guard {
            if let Some(call) = self.event_call_in(inst, g) {
                return Err(err(call.span, decl, format!(
                    "`{}` in the guard of {decl} takes part in an event of `{}`: a guard only reads (decided 2026-12-16, core forms Q5: no sending, setting or calling). Move it to the effects after `then`, and state in the guard what must hold for it",
                    printer::expr(&call),
                    printer::expr(match &call.kind { ExprKind::Apply { function, .. } => function, _ => &call }).rsplit_once('.').map(|(t, _)| t.to_string()).unwrap_or_default()
                )));
            }
        }
        // The guard, with settings decided.
        let mut guards = Vec::new();
        for g in &a.guard {
            for c in split_and(g) {
                guards.push(self.rename(inst, &c, params));
            }
        }
        let Some(guards) = self.decide_guards(guards, decl, a.span)? else {
            self.note(NoteKind::Assumed, a.span, format!("{decl} is left out where its guard is false with the design's settings"));
            return Ok(Vec::new());
        };
        let outer = std::mem::replace(&mut self.body_start, a.span.start);
        let paths = self.expand(inst, a.effect_list(), params, decl);
        self.body_start = outer;
        let paths = paths?;
        let mut out = Vec::new();
        for mut p in paths {
            let mut g = guards.clone();
            g.append(&mut p.guards);
            p.guards = g;
            for x in &p.guards.clone() {
                self.state_names(x, &mut p.reads);
            }
            out.push(p);
        }
        Ok(out)
    }

    /// The paths through `match slot.try-receive` (the look, 2026-12-18), each following one of
    /// `paths`: where the queue holds an item, it is taken as the core queue's receive takes it
    /// (the first item, the law's record, the `received` history) and the `some` arm runs with
    /// it; where the queue is empty, the `none` arm runs and nothing is recorded.
    fn look(&mut self, inst: &str, m: &Match, params: &[String], paths: &[Piece], decl: &str) -> Result<Vec<Piece>, ElabError> {
        let (slot, at) = look_slot(&m.scrutinee).unwrap();
        let shown = format!("{slot}.{}", super::LOOK);
        let i = &self.instances[inst];
        let typed = i.comp.header().iter().chain(i.exts.iter().flat_map(|c| c.header())).find(|p| p.name.text == slot).and_then(|p| p.ty.clone());
        let q = match (i.args.get(&slot), &typed) {
            (Some(Bound::Inst(q)), Some(t)) if t.name.text == super::RECEIVING_END && self.is_core_queue(q) => q.clone(),
            (Some(Bound::Inst(_)), Some(t)) if t.name.text == super::SENDING_END => {
                return Err(err(at, decl, format!("`{shown}`: `{slot}` is outgoing ({}); a component looks only at an incoming slot", printer::type_expr(t))));
            }
            _ => return Err(err(at, decl, format!("`{shown}`: the look reads a slot typed `{}(T)` bound to a queue (decided 2026-12-18)", super::RECEIVING_END))),
        };
        let shape = self.queue_shape(&q).map_err(|x| err(at, decl, x))?;
        if shape.capacity == Some(0) {
            return Err(err(at, decl, format!("`{shown}`: `{q}` is a rendezvous (capacity 0), which holds nothing to look at; a look on a rendezvous is not yet supported")));
        }
        // The arms: `some(x)` (or `some(_)`), `none`, and `_` for whichever is left.
        let mut some_arm: Option<(Option<String>, &Arm)> = None;
        let mut none_arm: Option<&Arm> = None;
        for arm in &m.arms {
            match &arm.pattern.kind {
                ExprKind::Apply { function, args } if head_name(function) == Some("some") && args.len() == 1 && some_arm.is_none() => match &args[0].value.kind {
                    ExprKind::Name(x) if x == "_" => some_arm = Some((None, arm)),
                    ExprKind::Name(x) => some_arm = Some((Some(x.clone()), arm)),
                    _ => return Err(err(arm.pattern.span, decl, format!("`{}`: an arm of the look on `{slot}` is `some(x)`, binding the item taken, or `none`; match on the item inside the arm", printer::expr(&arm.pattern)))),
                },
                ExprKind::Name(n) if n == "none" && none_arm.is_none() => none_arm = Some(arm),
                ExprKind::Name(n) if n == "_" => {
                    if some_arm.is_none() {
                        some_arm = Some((None, arm));
                    }
                    if none_arm.is_none() {
                        none_arm = Some(arm);
                    }
                }
                _ => return Err(err(arm.pattern.span, decl, format!("`{}`: the look on `{slot}` gives `some(x)`, the item taken, or `none`; this arm takes neither, or one already taken", printer::expr(&arm.pattern)))),
            }
        }
        let (Some((x, some_arm)), Some(none_arm)) = (some_arm, none_arm) else {
            return Err(err(m.span, decl, format!("the look on `{slot}` gives `some(x)` or `none`: a match on `{shown}` takes both")));
        };
        let span = m.span;
        let held = name_e(&format!("{q}.held"), span);
        let mut out = Vec::new();
        // `some(x)`: the core queue's receive, with the item a parameter of the step.
        self.renamed_arms += 1;
        let k = self.renamed_arms;
        let item = format!("{}'{k}", x.as_deref().unwrap_or("item"));
        let recv = self.queue_events(&q).into_iter().find(|a| a.name.text == "receive").ok_or_else(|| err(at, decl, format!("internal error: `{q}` has no receive")))?;
        let to_item = |n: &str| (n == "m").then(|| name_e(&item, span));
        let guards: Vec<Expr> = recv.guard.iter().map(|g| self.subst_expr(g, &mut Vec::new(), &to_item)).collect();
        let effects: Vec<Effect> = recv.effect_list().iter().map(|e| self.subst_effect(e, &mut Vec::new(), &to_item)).collect();
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        for g in &guards {
            self.state_names(g, &mut reads);
        }
        for e in &effects {
            if let Effect::Assign { target, value } = e {
                if let Some(h) = head_name(target) {
                    writes.insert(h.to_string());
                }
                self.state_names(value, &mut reads);
            }
        }
        let mut appended = Vec::new();
        if self.delivered.contains_key(&q) {
            appended.push((self.received_state(&q), name_e(&item, span)));
        }
        let head = Piece {
            params: vec![Param { name: nm(&item, span), ty: None }],
            guards,
            effects,
            labels: vec![format!("{PART}{q} looked at: some")],
            reads,
            writes,
            appended,
            parts: [q.clone()].into_iter().collect(),
            ..Default::default()
        };
        let ren = |n: &str| (Some(n) == x.as_deref()).then(|| name_e(&item, span));
        let arm_effects: Vec<Effect> = some_arm.effects.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &ren)).collect();
        let mut bound = params.to_vec();
        bound.push(item.clone());
        for inner in self.expand(inst, &arm_effects, &bound, decl)? {
            for p in paths {
                out.push(p.then(&head, decl, span)?.then(&inner, decl, span)?);
            }
        }
        // `none`: the queue is empty at this step; nothing is taken or recorded.
        let empty = bin(BinaryOp::Eq, apply_e("$length", vec![held], span), ex(ExprKind::Number("0".into()), span));
        let head = Piece { guards: vec![empty], labels: vec![format!("{PART}{q} looked at: none")], reads: [format!("{q}.held")].into_iter().collect(), parts: [q.clone()].into_iter().collect(), ..Default::default() };
        for inner in self.expand(inst, &none_arm.effects, params, decl)? {
            for p in paths {
                out.push(p.then(&head, decl, span)?.then(&inner, decl, span)?);
            }
        }
        Ok(out)
    }

    /// Guards with the settings decided: `keep-for(8) = keep-for(n)` holds and binds `n` to 8;
    /// `off = keep-for(n)` is false. None where the guard is false in this design.
    fn decide_guards(&self, guards: Vec<Expr>, decl: &str, span: Span) -> Result<Option<Vec<Expr>>, ElabError> {
        let mut out: Vec<Expr> = Vec::new();
        let mut binds: HashMap<String, Expr> = HashMap::new();
        for g in guards {
            let g = self.subst_expr(&g, &mut Vec::new(), &|n: &str| binds.get(n).cloned());
            if let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &g.kind {
                if let (Some(_), Some(_)) = (self.constant(left), self.constant_pattern(right)) {
                    match self.match_static(left, right) {
                        Some(bs) => {
                            binds.extend(bs);
                            continue;
                        }
                        None => return Ok(None),
                    }
                }
            }
            if let Some(v) = self.truth_value(&g) {
                if v {
                    continue;
                }
                return Ok(None);
            }
            out.push(g);
        }
        let _ = (decl, span);
        Ok(Some(out))
    }

    /// A constant built from the world's constructors, numbers and truth values.
    fn constant(&self, e: &Expr) -> Option<()> {
        match &e.kind {
            ExprKind::Number(_) => Some(()),
            ExprKind::Name(n) if n == "true" || n == "false" || self.ctor_sum.contains_key(n) => Some(()),
            ExprKind::Apply { function, args } => {
                let c = head_name(function)?;
                self.ctor_sum.contains_key(c).then_some(())?;
                for a in args {
                    self.constant(&a.value)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    /// A pattern over constants: constructors, numbers, `_` and names it binds.
    fn constant_pattern(&self, e: &Expr) -> Option<()> {
        match &e.kind {
            ExprKind::Number(_) | ExprKind::Name(_) => Some(()),
            ExprKind::Apply { function, args } => {
                let c = head_name(function)?;
                self.ctor_sum.contains_key(c).then_some(())?;
                for a in args {
                    self.constant_pattern(&a.value)?;
                }
                Some(())
            }
            _ => None,
        }
    }

    /// Match a constant against a pattern: the names the pattern binds, or none if it does not
    /// match.
    fn match_static(&self, v: &Expr, pat: &Expr) -> Option<HashMap<String, Expr>> {
        let mut out = HashMap::new();
        match (&v.kind, &pat.kind) {
            (_, ExprKind::Name(n)) if n == "_" => Some(out),
            (_, ExprKind::Name(n)) if !self.ctor_sum.contains_key(n) && n != "true" && n != "false" && !self.world_names.contains(n) => {
                out.insert(n.clone(), v.clone());
                Some(out)
            }
            (ExprKind::Name(a), ExprKind::Name(b)) => (a == b).then_some(out),
            (ExprKind::Number(a), ExprKind::Number(b)) => (a == b).then_some(out),
            (ExprKind::Apply { function: f1, args: a1 }, ExprKind::Apply { function: f2, args: a2 }) => {
                if head_name(f1) != head_name(f2) || a1.len() != a2.len() {
                    return None;
                }
                for (x, y) in a1.iter().zip(a2) {
                    out.extend(self.match_static(&x.value, &y.value)?);
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// `v` against pattern `pat` as far as their shapes go: the names the pattern binds to parts
    /// of `v`, and the pairs (part of `v`, sub-pattern) where `v`'s part is not built by a
    /// constructor and so can be matched only when the step runs. None where the shapes differ.
    fn match_partial(&self, v: &Expr, pat: &Expr) -> Option<PartialMatch> {
        let ctor = |e: &Expr| head_name(e).is_some_and(|c| self.is_constructor(c) || c == "some") && (matches!(e.kind, ExprKind::Apply { .. }) || self.is_constructor(head_name(e).unwrap()));
        match (&v.kind, &pat.kind) {
            (_, ExprKind::Name(n)) if n == "_" => Some((HashMap::new(), Vec::new())),
            (_, ExprKind::Name(n)) if !self.ctor_sum.contains_key(n) && n != "true" && n != "false" && n != "none" && !self.world_names.contains(n) => {
                Some(([(n.clone(), v.clone())].into_iter().collect(), Vec::new()))
            }
            _ if !ctor(v) && !matches!(v.kind, ExprKind::Number(_)) => Some((HashMap::new(), vec![(v.clone(), pat.clone())])),
            (ExprKind::Apply { function: f1, args: a1 }, ExprKind::Apply { function: f2, args: a2 }) => {
                if head_name(f1) != head_name(f2) || a1.len() != a2.len() {
                    return None;
                }
                let mut binds = HashMap::new();
                let mut rest = Vec::new();
                for (x, y) in a1.iter().zip(a2) {
                    let (b, r) = self.match_partial(&x.value, &y.value)?;
                    binds.extend(b);
                    rest.extend(r);
                }
                Some((binds, rest))
            }
            (ExprKind::Name(a), ExprKind::Name(b)) => (a == b).then(|| (HashMap::new(), Vec::new())),
            (ExprKind::Number(a), ExprKind::Number(b)) => (a == b).then(|| (HashMap::new(), Vec::new())),
            _ => None,
        }
    }

    /// The truth value of a condition on constants alone (`true = true`, `2 < 2`), if it has one.
    fn truth_value(&self, e: &Expr) -> Option<bool> {
        match &e.kind {
            ExprKind::Name(n) if n == "true" => Some(true),
            ExprKind::Name(n) if n == "false" => Some(false),
            ExprKind::Binary { op: op @ (BinaryOp::Eq | BinaryOp::NotEq), left, right } => {
                self.constant(left)?;
                self.constant(right)?;
                let same = printer::expr(left) == printer::expr(right);
                Some(if *op == BinaryOp::Eq { same } else { !same })
            }
            ExprKind::Not(x) => self.truth_value(x).map(|b| !b),
            _ => None,
        }
    }

    /// Every path through an action's effects: matches on a setting are decided here; others
    /// become one piece per arm, its pattern a condition.
    fn expand(&mut self, inst: &str, effects: &[Effect], params: &[String], decl: &str) -> Result<Vec<Piece>, ElabError> {
        let effects = &self.iter_items(inst, effects, params);
        let mut paths = vec![Piece::default()];
        for e in effects {
            match e {
                // `do x <- d ... end` in an action (2026-12-13): `x` is drawn from `d`, a
                // probabilistic choice of the step. It becomes a parameter of the step, possible
                // where `d` gives it weight (`$possible(d, x)`, which the explorer reads as the
                // choice's probability).
                Effect::Match(m) if head_name(&m.scrutinee) == Some("$draw") => {
                    let [arm] = m.arms.as_slice() else {
                        return Err(err(m.span, decl, "internal error: a draw with more than one arm"));
                    };
                    let drawn_from = call_args(&m.scrutinee);
                    let (ExprKind::Name(x), [d]) = (&arm.pattern.kind, drawn_from.as_slice()) else {
                        return Err(err(m.span, decl, "a `do` block in an action draws into a name: `x <- distribution`"));
                    };
                    self.renamed_arms += 1;
                    let k = self.renamed_arms;
                    let drawn = format!("{x}'{k}");
                    let d = self.rename(inst, &d.value, params);
                    let ren = |n: &str| (n == x).then(|| name_e(&drawn, arm.pattern.span));
                    let arm_effects: Vec<Effect> = arm.effects.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &ren)).collect();
                    let guard = apply_e("$possible", vec![d, name_e(&drawn, arm.pattern.span)], m.span);
                    let mut reads = BTreeSet::new();
                    self.state_names(&guard, &mut reads);
                    let head = Piece { params: vec![Param { name: nm(&drawn, arm.pattern.span), ty: None }], guards: vec![guard], labels: vec![format!("{x} drawn")], reads, ..Default::default() };
                    let mut bound = params.to_vec();
                    bound.push(drawn.clone());
                    let mut next = Vec::new();
                    for inner in self.expand(inst, &arm_effects, &bound, decl)? {
                        for p in &paths {
                            next.push(p.then(&head, decl, m.span)?.then(&inner, decl, m.span)?);
                        }
                    }
                    paths = next;
                }
                // The look (decided 2026-12-18; `try-receive` a working name): `match
                // q.try-receive` with arms `some(x)`, the item, now taken, and `none`, the queue
                // empty at this step. An empty look is not recorded.
                Effect::Match(m) if look_slot(&m.scrutinee).is_some() => {
                    let next = self.look(inst, m, params, &paths, decl)?;
                    paths = next;
                }
                Effect::Match(m) => {
                    let scrutinee = self.rename(inst, &m.scrutinee, params);
                    let mut next = Vec::new();
                    if self.constant(&scrutinee).is_some() {
                        // Decided by the design: the first arm that matches.
                        let arm = m.arms.iter().find_map(|arm| self.match_static(&scrutinee, &arm.pattern).map(|b| (arm, b)));
                        let Some((arm, binds)) = arm else {
                            return Err(err(m.span, decl, format!("no arm of the match on `{}` takes `{}`", printer::expr(&m.scrutinee), printer::expr(&scrutinee))));
                        };
                        let f = |n: &str| binds.get(n).cloned();
                        let effects: Vec<Effect> = arm.effects.iter().map(|x| self.subst_effect(x, &mut Vec::new(), &f)).collect();
                        for inner in self.expand(inst, &effects, params, decl)? {
                            for p in &paths {
                                let mut q = p.then(&inner, decl, m.span)?;
                                q.labels.insert(p.labels.len(), printer::expr(&arm.pattern));
                                next.push(q);
                            }
                        }
                        paths = next;
                        continue;
                    }
                    self.exhaustive(m, decl)?;
                    let mut earlier: Vec<Expr> = Vec::new();
                    // A scrutinee built by a constructor (`outcome(tx, committed)`, a message
                    // passed in) is never taken by an arm for another constructor.
                    let built = self.pat_head(&scrutinee).map(|(c, _)| c).filter(|c| self.is_constructor(c) || c == "some" || c == "none");
                    let mut kept = false;
                    for arm in &m.arms {
                        let other = self.pat_head(&arm.pattern).map(|(c, _)| c);
                        if built.is_some() && other.as_ref().is_some_and(|c| (self.is_constructor(c) || c == "some" || c == "none") && Some(c) != built.as_ref()) {
                            earlier.push(arm.pattern.clone());
                            continue;
                        }
                        // A built scrutinee is taken apart where its shape meets the pattern's:
                        // the pattern's names stand for the parts they meet, and only the parts
                        // that are not built (`tx` against `attempt(w, n)`) are left as a
                        // condition. The first arm that takes it whatever its parts are is the
                        // last arm considered.
                        if built.is_some() {
                            let Some((binds, residual)) = self.match_partial(&scrutinee, &arm.pattern) else {
                                earlier.push(arm.pattern.clone());
                                continue;
                            };
                            let f = |n: &str| binds.get(n).cloned();
                            let effects: Vec<Effect> = arm.effects.iter().map(|x| self.subst_effect(x, &mut params.to_vec(), &f)).collect();
                            if residual.is_empty() && !kept {
                                for inner in self.expand(inst, &effects, params, decl)? {
                                    for p in &paths {
                                        let mut q = p.then(&inner, decl, m.span)?;
                                        q.labels.insert(p.labels.len(), printer::expr(&arm.pattern));
                                        next.push(q);
                                    }
                                }
                                break;
                            }
                            kept = true;
                            self.renamed_arms += 1;
                            let k = self.renamed_arms;
                            let mut guards = Vec::new();
                            let mut bound = params.to_vec();
                            let mut ren: HashMap<String, Expr> = HashMap::new();
                            let mut wild = 0usize;
                            for (v, p) in &residual {
                                for b in pattern_names(p).into_iter().filter(|n| !self.is_constructor(n) && !self.world_names.contains(n)) {
                                    ren.entry(b.clone()).or_insert_with(|| name_e(&format!("{b}'{k}"), p.span));
                                }
                                let rf = |n: &str| ren.get(n).cloned();
                                let p2 = fresh_wildcards(&self.subst_expr(p, &mut Vec::new(), &rf), &format!("'{k}"), &mut wild);
                                bound.extend(pattern_names(&p2));
                                guards.push(bin(BinaryOp::Eq, v.clone(), p2));
                            }
                            let rf = |n: &str| ren.get(n).cloned();
                            let effects: Vec<Effect> = effects.iter().map(|x| self.subst_effect(x, &mut Vec::new(), &rf)).collect();
                            earlier.push(arm.pattern.clone());
                            let mut reads = BTreeSet::new();
                            for g in &guards {
                                self.state_names(g, &mut reads);
                            }
                            let head = Piece { guards, labels: vec![printer::expr(&arm.pattern)], reads, ..Default::default() };
                            for inner in self.expand(inst, &effects, &bound, decl)? {
                                for p in &paths {
                                    next.push(p.then(&head, decl, m.span)?.then(&inner, decl, m.span)?);
                                }
                            }
                            continue;
                        }
                        kept = true;
                        // The names the pattern binds, renamed apart: the step may chain other
                        // components' handlers, whose names must not meet these.
                        let binders: Vec<String> = pattern_names(&arm.pattern).into_iter().filter(|n| !self.is_constructor(n) && !self.world_names.contains(n)).collect();
                        self.renamed_arms += 1;
                        let k = self.renamed_arms;
                        let ren: HashMap<String, Expr> = binders.iter().map(|b| (b.clone(), name_e(&format!("{b}'{k}"), arm.pattern.span))).collect();
                        let rf = |n: &str| ren.get(n).cloned();
                        let mut wild = 0usize;
                        // A bare `_` takes what no earlier arm took; inside a constructor each `_` is a
                        // name of its own.
                        let renamed = self.subst_expr(&arm.pattern, &mut Vec::new(), &rf);
                        let pattern = if matches!(&arm.pattern.kind, ExprKind::Name(n) if n == "_") { renamed } else { fresh_wildcards(&renamed, &format!("'{k}"), &mut wild) };
                        let arm_effects: Vec<Effect> = arm.effects.iter().map(|x| self.subst_effect(x, &mut Vec::new(), &rf)).collect();
                        let cond = self.arm_condition(&scrutinee, &pattern, &earlier, decl, m.span)?;
                        earlier.push(pattern.clone());
                        let mut reads = BTreeSet::new();
                        self.state_names(&cond, &mut reads);
                        // An arm of a `match` on a condition reads as the condition, so a trace says
                        // which way it went without the source (cold review of 14, round 2:
                        // `[false, false, true]` needed the library open to decode).
                        let label = match &arm.pattern.kind {
                            ExprKind::Name(b) if b == "true" => printer::expr(&m.scrutinee),
                            ExprKind::Name(b) if b == "false" => format!("not ({})", printer::expr(&m.scrutinee)),
                            _ => printer::expr(&arm.pattern),
                        };
                        let head = Piece { guards: vec![cond], labels: vec![label], reads, ..Default::default() };
                        let mut bound = params.to_vec();
                        bound.extend(pattern_names(&pattern));
                        for inner in self.expand(inst, &arm_effects, &bound, decl)? {
                            for p in &paths {
                                next.push(p.then(&head, decl, m.span)?.then(&inner, decl, m.span)?);
                            }
                        }
                    }
                    paths = next;
                }
                Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                    self.note(NoteKind::NotYetExpressible, *span, format!("in {decl}: `<placeholder: {t}>` is read as no effect, never as code; every verdict whose run takes it rests on it"));
                    for p in paths.iter_mut() {
                        p.placeholders.push(format!("in {decl}: <placeholder: {t}>"));
                    }
                }
                // `()`: nothing changes; an input whose handler takes it is ignored.
                Effect::Nothing(_) => {
                    for p in paths.iter_mut() {
                        p.nothing = true;
                    }
                }
                Effect::Bare(x) if output_of(x).is_some() => {
                    let (target, action, args) = output_of(x).unwrap();
                    // The arguments read the state the earlier parts of the step leave (effects in
                    // order, decided 2026-12-16), written in terms of the state before the step;
                    // an output's content is fixed when it is sent (`freeze_message`).
                    let renamed: Vec<Expr> = args.iter().map(|a| self.rename(inst, a, params)).collect();
                    let mut next = Vec::new();
                    let mut shared: Option<Vec<Piece>> = None;
                    for p in &paths {
                        let after: Vec<Expr> = renamed.iter().map(|r| self.read_after(p, r, decl, x.span)).collect::<Result<_, _>>()?;
                        let inputs = if after == renamed {
                            if shared.is_none() {
                                let frozen: Vec<Expr> = renamed.iter().map(|r| self.freeze_message(r)).collect();
                                shared = Some(self.input(inst, &target, &action, &frozen, decl, x.span)?);
                            }
                            shared.clone().unwrap()
                        } else {
                            let frozen: Vec<Expr> = after.iter().map(|r| self.freeze_message(r)).collect();
                            self.input(inst, &target, &action, &frozen, decl, x.span)?
                        };
                        for i in &inputs {
                            next.push(p.then(i, decl, x.span)?);
                        }
                    }
                    paths = next;
                }
                Effect::Every { binders, effect } => {
                    // `every s. x(s) := v`, or a `match` under `every` whose arms change state or
                    // do nothing: read as one change of every value per target, its new value
                    // chosen by the same match (a `()` arm keeps the old value).
                    let Some(assigns) = every_as_assigns(effect) else {
                        return Err(err(Span::default(), decl, format!("`{}`: under `every`, only changes of state (`x(s) := v`), or a `match` whose arms make them or do nothing, are read so far", printer::effect(e))));
                    };
                    let mut bound = params.to_vec();
                    bound.extend(binders.iter().map(|b| b.name.text.clone()));
                    for (target, value) in assigns {
                        let r = self.rename_effect(inst, &Effect::Assign { target, value }, &bound);
                        let Effect::Assign { target, value } = &r else { unreachable!() };
                        let mut reads = BTreeSet::new();
                        self.state_names(value, &mut reads);
                        let Some(h) = head_name(target).map(str::to_string) else {
                            return Err(err(Span::default(), decl, format!("`{}` is not a change of state", printer::effect(&r))));
                        };
                        if !self.states.contains_key(&h) || !h.starts_with(&format!("{inst}.")) {
                            return Err(err(Span::default(), decl, format!("`{}` changes `{h}`, which is not state of `{inst}`: a component changes only its own state", printer::effect(&r))));
                        }
                        let every = Effect::Every { binders: binders.clone(), effect: Box::new(r.clone()) };
                        for p in paths.iter_mut() {
                            // It reads what the earlier parts of the step left (in order, 2026-12-16).
                            let e = p.effect_after_parts(&every, &reads, decl)?;
                            p.effects.push(e);
                            p.writes.insert(h.clone());
                            p.reads.extend(reads.iter().cloned());
                        }
                    }
                }
                other => {
                    let r = self.rename_effect(inst, other, params);
                    let mut reads = BTreeSet::new();
                    let mut writes = BTreeSet::new();
                    match &r {
                        Effect::Assign { target, value } | Effect::Becomes { target, value } => {
                            if let Some(h) = head_name(target) {
                                writes.insert(h.to_string());
                            }
                            self.state_names(value, &mut reads);
                            if let ExprKind::Apply { args, .. } = &target.kind {
                                for a in args {
                                    self.state_names(&a.value, &mut reads);
                                }
                            }
                        }
                        _ => {
                            return Err(err(Span::default(), decl, format!("`{}` is not a change of state or an output (`x.action(...)` of an instance the component is given)", printer::effect(other))));
                        }
                    }
                    if let Some(h) = writes.iter().next() {
                        // A loss draws on the budget of the link carrying the queue (A1).
                        let link_budget = self.carried.iter().any(|(x, l)| x == inst && h == &format!("{l}.lost"));
                        if !link_budget && (!self.states.contains_key(h) || !h.starts_with(&format!("{inst}."))) {
                            return Err(err(Span::default(), decl, format!("`{}` changes `{h}`, which is not state of `{inst}`: a component changes only its own state; another's changes through its own actions", printer::effect(other))));
                        }
                    }
                    for p in paths.iter_mut() {
                        // Effects in one step happen in order (decided 2026-12-16): this one reads
                        // what the earlier ones set, written in terms of the state before the step.
                        let e = p.effect_after_parts(&r, &reads, decl)?;
                        p.effects.push(e);
                        p.writes.extend(writes.iter().cloned());
                        p.reads.extend(reads.iter().cloned());
                    }
                }
            }
        }
        Ok(paths)
    }

    /// What an output causes: the receiving instance's action, with its parameters given; where
    /// its `when` does not hold, it ignores the input (PRIN-10). An append to a kept log adds the
    /// message to its contents either way: the append is the sender's event.
    fn input(&mut self, inst: &str, target: &str, action: &str, args: &[Expr], decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
        let Some(Bound::Inst(j)) = self.instances[inst].args.get(target).cloned() else {
            return Err(err(span, decl, format!("`{target}.{action}(...)`: `{target}` is not an instance `{inst}` is given")));
        };
        // The arguments, in flat terms, already fixed by the sender (see `expand`).
        let args: Vec<Expr> = args.to_vec();
        let ji = self.instances[&j].clone();
        let mut appended = Vec::new();
        if action == "append" && self.logs.contains_key(&j) {
            let [m] = args.as_slice() else {
                return Err(err(span, decl, format!("`{target}.append` takes one message")));
            };
            appended.push((format!("{j}.contents"), m.clone()));
        }
        let base = Piece { appended, parts: [j.clone()].into_iter().collect(), ..Default::default() };
        if ji.kind == Kind::Queue {
            let shape = self.queue_shape(&j).map_err(|x| err(span, decl, x))?;
            if shape.core && action != "send" {
                return Err(err(span, decl, format!("`{target}.{action}`: a component sends into a queue with `send`, and receives from it with `on {target}.receive`; the receive is the reader's own step, enabled only when an item is there (2026-12-18)")));
            }
            // Pull: the consumer takes the next message as its own event (decided 2026-12-13).
            if action == "take" {
                if !shape.pull {
                    return Err(err(span, decl, format!("`{target}.take`: `{j}` delivers by push (its own output, which the receiver cannot refuse), so there is nothing to take; bind it with `delivery := pull` for the consumer to take each message")));
                }
                if !args.is_empty() {
                    return Err(err(span, decl, format!("`{target}.take` takes no arguments: it asks for the next message")));
                }
                let asked = name_e(&format!("{j}.asked"), span);
                let p = Piece {
                    effects: vec![assign(asked.clone(), bin(BinaryOp::Add, asked, ex(ExprKind::Number("1".into()), span)))],
                    labels: vec![format!("{PART}{j} is asked for its next message")],
                    writes: [format!("{j}.asked")].into_iter().collect(),
                    reads: [format!("{j}.asked")].into_iter().collect(),
                    parts: [j.clone()].into_iter().collect(),
                    ..Default::default()
                };
                return Ok(vec![base.then(&p, decl, span)?]);
            }
            if action != "send" {
                return Err(err(span, decl, format!("`{target}.{action}`: a component sends into a queue with `send`, and takes from a pull queue with `take`; `{action}` is the queue's own event")));
            }
            let [m] = args.as_slice() else {
                return Err(err(span, decl, format!("`{target}.send` takes one message")));
            };
            // What the producer emitted into the queue, where a claim reads `emitted(q)`.
            let base = if self.logs.contains_key(&j) {
                Piece { appended: vec![(format!("{j}.contents"), m.clone())], ..base }
            } else {
                base
            };
            let mut out = Vec::new();
            for piece in self.queue_send(&j, m, decl, span)? {
                out.push(base.then(&piece, decl, span)?);
            }
            return Ok(out);
        }
        match ji.kind {
            Kind::NotRun | Kind::Queue => return Ok(vec![base]),
            Kind::Store => return Err(err(span, decl, format!("`{target}.{action}`: a store is written by changing the state placed in it, not by calling it"))),
            Kind::User => return Err(err(span, decl, format!("`{target}.{action}`: an output to another component of the composition is not yet supported (only to providers)"))),
            Kind::Model => {}
        }
        let Some(pa) = ji.action(action) else {
            return Err(err(span, decl, format!("`{j}` ({}) has no action `{action}`", ji.comp.name.text)));
        };
        if pa.params.len() != args.len() {
            return Err(err(span, decl, format!("`{j}.{action}` takes {} argument(s), found {}", pa.params.len(), args.len())));
        }
        let sub: HashMap<String, Expr> = pa.params.iter().map(|p| p.name.text.clone()).zip(args.iter().cloned()).collect();
        let jdecl = format!("`{j}.{action}`");
        let takes = self.provider_body(&j, pa, &sub, &[], &jdecl)?;
        let mut out = Vec::new();
        for t in takes {
            out.push(base.then(&t, decl, span)?);
        }
        if !pa.guard.is_empty() {
            let f = |n: &str| sub.get(n).cloned();
            let guards: Vec<Expr> = pa.guard.iter().map(|g| self.rename(&j, &self.subst_expr(g, &mut Vec::new(), &f), &[])).collect();
            let mut reads = BTreeSet::new();
            for g in &guards {
                self.state_names(g, &mut reads);
            }
            let ignore = Piece {
                guards: vec![ex(ExprKind::Not(Box::new(conj(guards).unwrap())), span)],
                labels: vec![format!("{PART}{j} ignores {action}")],
                ignored: vec![format!("`{j}` ignores `{action}` where `{}` does not hold", pa.guard.iter().map(printer::expr).collect::<Vec<_>>().join(", "))],
                reads,
                ..Default::default()
            };
            out.push(base.then(&ignore, decl, span)?);
        }
        Ok(out)
    }

    /// The condition under which an arm is taken. `_` takes what no earlier arm took.
    fn arm_condition(&self, scrutinee: &Expr, pattern: &Expr, earlier: &[Expr], decl: &str, span: Span) -> Result<Expr, ElabError> {
        match head_name(pattern) {
            Some("true") => Ok(scrutinee.clone()),
            Some("false") => Ok(ex(ExprKind::Not(Box::new(scrutinee.clone())), scrutinee.span)),
            Some("_") => {
                let mut nots = Vec::new();
                for p in earlier {
                    if !pattern_names(p).is_empty() {
                        return Err(err(span, decl, format!("`_` after the arm `{}`, which binds names, is not yet supported", printer::expr(p))));
                    }
                    nots.push(ex(ExprKind::Not(Box::new(bin(BinaryOp::Eq, scrutinee.clone(), p.clone()))), span));
                }
                Ok(conj(nots).unwrap_or_else(|| name_e("true", span)))
            }
            _ => Ok(bin(BinaryOp::Eq, scrutinee.clone(), pattern.clone())),
        }
    }

    /// A match must cover every case, once.
    fn exhaustive(&self, m: &Match, decl: &str) -> Result<(), ElabError> {
        let heads: Vec<String> = m.arms.iter().filter_map(|a| head_name(&a.pattern).map(str::to_string)).collect();
        if heads.len() != m.arms.len() {
            return Err(err(m.span, decl, "each arm of a match is a constructor, alone or applied to names, or `_`"));
        }
        if heads.iter().any(|h| h == "_") {
            if heads.last().map(String::as_str) != Some("_") || heads.iter().filter(|h| *h == "_").count() > 1 {
                return Err(err(m.span, decl, "`_` is the last arm of a match"));
            }
            return Ok(());
        }
        let first = &heads[0];
        let all: Vec<String> = if first == "true" || first == "false" {
            vec!["true".into(), "false".into()]
        } else if first == "some" || first == "none" {
            vec!["some".into(), "none".into()]
        } else if let Some(sum) = self.ctor_sum.get(first) {
            self.sums[sum].iter().map(|a| a.name.text.clone()).collect()
        } else {
            return Err(err(m.arms[0].pattern.span, decl, format!("`{first}` is not a constructor of a declared type, `some`, `none`, `true`, `false` or `_`")));
        };
        let missing: Vec<&String> = all.iter().filter(|c| !heads.contains(c)).collect();
        if !missing.is_empty() {
            let shown = missing.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ");
            // A handler's arms (2026-12-16) are a match on its payload, which the spec does not
            // name: the parser gives that match the handler's own span.
            if m.span.start == self.body_start {
                return Err(err(m.span, decl, format!("its arms do not cover {shown}: a handler's arms must cover every case of its event, as a match must")));
            }
            return Err(err(m.span, decl, format!("the match on `{}` does not cover {shown}: a match must cover every case", printer::expr(&m.scrutinee))));
        }
        Ok(())
    }

    /// The flat state an expression reads.
    /// `e`, read after the earlier parts `p` of the same step (effects in order, decided
    /// 2026-12-16): each read of a state `p` changes is replaced by the value `p` leaves it with.
    fn read_after(&self, p: &Piece, e: &Expr, decl: &str, span: Span) -> Result<Expr, ElabError> {
        let mut reads = BTreeSet::new();
        self.state_names(e, &mut reads);
        let clash: BTreeSet<String> = reads.intersection(&p.writes).cloned().collect();
        if clash.is_empty() {
            return Ok(e.clone());
        }
        let changes = p.changes_to(&clash, decl, span)?;
        Ok(value_after(e, &changes, &clash))
    }

    fn state_names(&self, e: &Expr, out: &mut BTreeSet<String>) {
        // What an output carries was read by its sender, before the step.
        if head_name(e) == Some("$sent") && matches!(e.kind, ExprKind::Apply { .. }) {
            return;
        }
        if has_sent(e) {
            for c in e.children() {
                self.state_names(c, out);
            }
            if let ExprKind::Name(n) = &e.kind {
                if self.states.contains_key(n) {
                    out.insert(n.clone());
                }
            }
            return;
        }
        for n in names_in(e) {
            if self.states.contains_key(&n) {
                out.insert(n);
            }
        }
    }

    /// One flat step, with the kept logs' contents extended by what it appends.
    fn add_step(&mut self, name: String, p: Piece, role: StepRole, span: Span) {
        let mut p = p;
        // Downtime (decided 2026-12-18, R2): a member a wired input has stopped takes part in no
        // step until one starts it. Its inputs wait: a queue's delivery to it waits in the queue.
        let mut taking: BTreeSet<String> = p.parts.clone();
        for w in &p.writes {
            if let Some(st) = self.states.get(w).and_then(|r| r.placed.clone()) {
                taking.insert(st);
            }
        }
        let mut ready: Vec<Expr> = taking.iter().filter(|m| self.stoppable.contains(*m)).map(|m| bin(BinaryOp::Eq, name_e(&format!("{m}.$ready"), span), name_e("true", span))).collect();
        // An opt-in restart bound (2026-12-18): the clock's event waits while the member has been
        // down `bound` of them, and counts them while it is down. The step is built twice: with
        // the member up (nothing counted), and with it down (counted, while within the bound).
        if let StepRole::Provider(pa) = &role {
            let drop = dropped();
            let split = self.restart_bounds.iter().find(|b| b.instance == pa.binding && b.event == pa.action && self.stoppable.contains(&b.member) && drop != Some(Dropped::RestartBound(b.member.clone())) && !p.labels.iter().any(|l| l == &format!("$bound {}", b.member))).cloned();
            if let Some(b) = split {
                // The member's promise, kept while its machine runs (a perfect environment); a
                // machine that is down interferes: then nothing is counted and nothing waits.
                let up = name_e(&format!("{}.$ready", b.member), span);
                let waited = name_e(&format!("{}.$waited", b.member), span);
                let machines: BTreeSet<String> = self.wirings.iter().filter(|w| w.member == b.member && matches!(w.readiness, Some(Readiness::Starts { .. }))).map(|w| w.host.clone()).collect();
                let running = |v: bool| -> Vec<Expr> { machines.iter().map(|h| bin(BinaryOp::Eq, name_e(&format!("{h}.$running"), span), name_e(if v { "true" } else { "false" }, span))).collect() };
                let tag = format!("$bound {}", b.member);
                let mut when_up = p.clone();
                when_up.labels.push(tag.clone());
                when_up.guards.insert(0, bin(BinaryOp::Eq, up.clone(), name_e("true", span)));
                self.add_step(format!("{name} [{} up]", b.member), when_up, role.clone(), span);
                for h in &machines {
                    let mut machine_down = p.clone();
                    machine_down.labels.push(tag.clone());
                    machine_down.guards.insert(0, bin(BinaryOp::Eq, name_e(&format!("{h}.$running"), span), name_e("false", span)));
                    machine_down.guards.insert(0, bin(BinaryOp::Eq, up.clone(), name_e("false", span)));
                    self.add_step(format!("{name} [{} down, `{h}` down]", b.member), machine_down, role.clone(), span);
                }
                let mut when_down = p.clone();
                when_down.labels.push(tag);
                when_down.guards.insert(0, bin(BinaryOp::Lt, waited.clone(), b.bound.clone()));
                for g in running(true) {
                    when_down.guards.insert(0, g);
                }
                when_down.guards.insert(0, bin(BinaryOp::Eq, up, name_e("false", span)));
                when_down.effects.push(Effect::Assign { target: waited.clone(), value: bin(BinaryOp::Add, waited, ex(ExprKind::Number("1".into()), span)) });
                self.add_step(format!("{name} [{} down]", b.member), when_down, role, span);
                return;
            }
        }
        if !ready.is_empty() {
            ready.append(&mut p.guards);
            p.guards = ready;
        }
        // `never(a) when c`: the step of `a` is cut where `c` holds.
        let provider = match &role {
            StepRole::Provider(pa) | StepRole::Lands { action: pa, .. } | StepRole::Action { with: Some(pa) } => Some(pa.clone()),
            _ => None,
        };
        if let Some(pa) = provider {
            let conds = self.narrowed_when.get(&(pa.binding.clone(), pa.action.clone())).cloned().unwrap_or_default();
            let params: Vec<String> = self.instances.get(&pa.binding).and_then(|i| i.action(&pa.action)).map(|a| a.params.iter().map(|x| x.name.text.clone()).collect()).unwrap_or_default();
            for (names, c) in conds {
                let rename = self.renamer(&pa.binding);
                let by_name = |n: &str| match names.iter().position(|x| x == n) {
                    Some(k) => params.get(k).map(|q| name_e(q, span)),
                    None => rename(n),
                };
                let c = self.subst_expr(&c, &mut Vec::new(), &by_name);
                p.guards.push(ex(ExprKind::Not(Box::new(c)), span));
            }
        }
        let mut effects = p.effects;
        // A send's waits come last: the explorer reads a step whose first false condition is one
        // of them as waiting for a taker.
        let mut guards = p.guards;
        // A write to state keyed by a number stays within the scope's numbers; beyond, the run is
        // cut and reported (2026-12-13).
        let mut waits = p.waits;
        let mut bound: BTreeSet<String> = p.params.iter().map(|x| x.name.text.clone()).collect();
        for e in &effects {
            self.within_numbers(e, &mut bound, &mut waits);
        }
        if !waits.is_empty() {
            self.basis.trailing.insert(name.clone(), (guards.len(), waits.iter().map(|(_, q)| q.clone()).collect()));
            guards.extend(waits.into_iter().map(|(g, _)| g));
        }
        let mut appended = p.appended.clone();
        // A merge of views keeps every message appended to any of them, in the step's order.
        for (state, m) in &p.appended {
            for g in &self.merges {
                if let Some((_, ctor, _)) = g.sources.iter().find(|(s, _, _)| s == state) {
                    appended.push((g.state.clone(), apply_e(ctor, vec![m.clone()], span)));
                }
            }
        }
        let mut by_log: BTreeMap<String, Expr> = BTreeMap::new();
        for (state, m) in &appended {
            let acc = by_log.remove(state).unwrap_or_else(|| name_e(state, span));
            by_log.insert(state.clone(), apply_e("$snoc", vec![acc, m.clone()], span));
        }
        for (state, v) in by_log {
            effects.push(Effect::Assign { target: name_e(&state, span), value: v });
        }
        if self.steps.contains_key(&name) {
            self.error(span, &name, format!("two steps are named `{name}`"));
            return;
        }
        // Arms that can never be taken together (one value equal to two different constructors,
        // or equal and not equal to one): the step can never happen, so it is not built. Common
        // where several receivers each match on the same event (`to = me` in three replicas).
        if self.contradictory(&guards) {
            self.basis.impossible += 1;
            return;
        }
        if !p.placeholders.is_empty() {
            self.basis.step_placeholders.insert(name.clone(), p.placeholders);
        }
        // The step's draws (2026-12-13): which of its guard conditions weigh a drawn value.
        let draws: Vec<(usize, String)> = guards.iter().enumerate().filter(|(_, g)| head_name(g) == Some("$possible")).map(|(i, g)| (i, call_args(g).get(1).map(|a| printer::expr(&a.value)).unwrap_or_default())).collect();
        if !draws.is_empty() {
            self.basis.draws.insert(name.clone(), draws);
        }
        if !p.ignored.is_empty() {
            self.basis.ignored.insert(name.clone(), p.ignored.join("; "));
        }
        // Stores holding state the step writes take part too.
        let mut parts = p.parts.clone();
        for w in &p.writes {
            if let Some(st) = self.states.get(w).and_then(|r| r.placed.clone()) {
                parts.insert(st);
            }
        }
        // A step only a provider takes part in, on its own (a store's restart, a fault): it is not
        // progress of the design, for the deadlock check.
        let design = parts.iter().any(|x| self.instances.get(x).is_some_and(|i| matches!(i.kind, Kind::User | Kind::Queue)));
        if !design && !matches!(role, StepRole::Action { .. }) {
            self.basis.quiet.insert(name.clone());
        }
        self.basis.participants.insert(name.clone(), parts.into_iter().collect());
        // A provider's own action (a queue's delivery, a host's crash, a store's write landing):
        // what a budget may bound, by its qualified name.
        if let StepRole::Provider(pa) | StepRole::Lands { action: pa, .. } = &role {
            self.basis.provided.insert(name.clone(), format!("{}.{}", pa.binding, pa.action));
        }
        if let StepRole::Action { .. } = &role {
            if let Some((owner, action)) = name.split(" ").next().and_then(|h| h.split_once('.')) {
                self.basis.owned.insert(name.clone(), (owner.to_string(), action.to_string()));
            }
        }
        self.steps.insert(name.clone(), role);
        self.members.push(Member::Action(Action { readiness: None, name: nm(&name, span), params: p.params, on: None, with: None, guard: guards, effects: Some(effects), span }));
    }

    /// Do these conditions contradict each other on their face: one value equal to two different
    /// constructors, or equal to one and not equal to it?
    fn contradictory(&self, guards: &[Expr]) -> bool {
        let ctor = |e: &Expr| -> Option<String> {
            let h = head_name(e)?;
            (self.is_constructor(h) || matches!(h, "true" | "false")).then(|| printer::expr(e))
        };
        let mut is: HashMap<String, String> = HashMap::new();
        let mut is_not: Vec<(String, String)> = Vec::new();
        let mut eqs: Vec<(String, String)> = Vec::new();
        for g in guards.iter().flat_map(split_and) {
            match &g.kind {
                ExprKind::Binary { op: BinaryOp::Eq, left, right } => {
                    if let (None, Some(c)) = (ctor(left), ctor(right)) {
                        eqs.push((printer::expr(left), c));
                    } else if let (Some(c), None) = (ctor(left), ctor(right)) {
                        eqs.push((printer::expr(right), c));
                    }
                }
                ExprKind::Not(inner) => {
                    if let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &inner.kind {
                        if let (None, Some(c)) = (ctor(left), ctor(right)) {
                            is_not.push((printer::expr(left), c));
                        }
                    }
                }
                _ => {}
            }
        }
        // Two constructors differ for certain where their heads do; with arguments under one head
        // (`append(e, i, t)` and `append(e2, i2, t2)`) they may be equal.
        let head = |c: &str| c.split('(').next().unwrap_or(c).to_string();
        for (x, c) in eqs {
            match is.get(&x) {
                Some(d) if head(d) != head(&c) => return true,
                Some(_) => {}
                None => {
                    is.insert(x, c);
                }
            }
        }
        // Not equal to a constructor with no arguments, and equal to it.
        is_not.iter().any(|(x, c)| !c.contains('(') && is.get(x) == Some(c))
    }

    /// The conditions that keep a write to state keyed by a number within the scope's numbers:
    /// each key that is a number, or a constructor holding numbers, other than a parameter of the
    /// step or an `every` binder (those range over the scope already).
    fn within_numbers(&mut self, e: &Effect, bound: &mut BTreeSet<String>, out: &mut Vec<(Expr, Trailing)>) {
        match e {
            Effect::Assign { target, .. } | Effect::Becomes { target, .. } => {
                let Some(st) = head_name(target).map(str::to_string) else { return };
                let Some(params) = self.members.iter().find_map(|m| match m {
                    Member::State(x) if x.name.text == st => x.params.clone(),
                    _ => None,
                }) else {
                    return;
                };
                for (a, p) in call_args(target).iter().zip(&params) {
                    let Some(ty) = &p.ty else { continue };
                    for g in self.fits(&a.value, &ty.name.text, bound) {
                        if !out.iter().any(|(x, _)| x == &g) {
                            self.needs_numbers = true;
                            out.push((g, Trailing::WithinNumbers(st.clone())));
                        }
                    }
                }
            }
            Effect::Every { binders, effect } => {
                let added: Vec<String> = binders.iter().map(|b| b.name.text.clone()).filter(|b| bound.insert(b.clone())).collect();
                self.within_numbers(effect, bound, out);
                for b in added {
                    bound.remove(&b);
                }
            }
            _ => {}
        }
    }

    /// `a <= $numbers` for each number in a key of type `ty`.
    fn fits(&self, a: &Expr, ty: &str, bound: &BTreeSet<String>) -> Vec<Expr> {
        if let ExprKind::Name(n) = &a.kind {
            if bound.contains(n) {
                return Vec::new();
            }
        }
        // What a message carries is read as it was sent (`$sent`): so are its numbers.
        if let ExprKind::Apply { function, args } = &a.kind {
            if head_name(function) == Some("$sent") && args.len() == 1 {
                return self.fits(&args[0].value, ty, bound).into_iter().map(|g| match g.kind {
                    ExprKind::Binary { op, left, right } => bin(op, apply_e("$sent", vec![*left], a.span), *right),
                    _ => g,
                }).collect();
            }
        }
        if ty == "Natural" {
            return vec![bin(BinaryOp::Le, a.clone(), name_e(NUMBERS, a.span))];
        }
        let (Some(alts), ExprKind::Apply { function, args }) = (self.sums.get(ty), &a.kind) else { return Vec::new() };
        let Some(alt) = head_name(function).and_then(|c| alts.iter().find(|x| x.name.text == c)) else { return Vec::new() };
        alt.payload.iter().zip(args).flat_map(|(p, x)| p.ty.as_ref().map(|t| self.fits(&x.value, &t.name.text, bound)).unwrap_or_default()).collect()
    }

    // ---- Queues (PRIN-12) ------------------------------------------------------------------------

    /// A queue's message type, capacity and full policy, as the composition binds them.
    fn queue_shape(&self, q: &str) -> Result<QueueShape, String> {
        let i = &self.instances[q];
        let message = match i.args.get("T") {
            Some(Bound::Type(t)) => t.clone(),
            _ => return Err(format!("`{q}`: a queue names the type of message it carries (`queue(Request, capacity := bounded(8))`)")),
        };
        let capacity = match i.args.get("capacity") {
            Some(Bound::Value(Expr { kind: ExprKind::Number(n), .. })) => Some(n.parse::<u64>().map_err(|_| format!("`{q}`: capacity `{n}` is not a whole number"))?),
            Some(Bound::Value(Expr { kind: ExprKind::Name(n), .. })) if n == "unbounded" => None,
            // `bounded(8)` (2026-12-14: `Capacity = bounded(n) | unbounded`, stop 8).
            Some(Bound::Value(e @ Expr { kind: ExprKind::Apply { .. }, .. })) if head_name(e) == Some("bounded") => match call_args(e).as_slice() {
                [Arg { value: Expr { kind: ExprKind::Number(n), .. }, .. }] => Some(n.parse::<u64>().map_err(|_| format!("`{q}`: capacity `bounded({n})` is not a whole number"))?),
                _ => return Err(format!("`{q}`: capacity is `bounded(n)`, with `n` a whole number, or `unbounded`")),
            },
            Some(Bound::Value(e)) => return Err(format!("`{q}`: capacity is `bounded(n)` or `unbounded` (a whole number is the earlier form), found `{}`", printer::expr(e))),
            Some(_) => return Err(format!("`{q}`: capacity is `bounded(n)` or `unbounded`")),
            None => return Err(format!("`{q}`: a queue states its capacity (PRIN-12)")),
        };
        let core = std::ptr::eq(i.comp, &self.lib.core_queue);
        let full = match i.args.get("full") {
            _ if core => "wait".to_string(),
            Some(Bound::Value(Expr { kind: ExprKind::Name(n), .. })) if matches!(n.as_str(), "block" | "reject" | "drop-newest" | "drop-oldest") => n.clone(),
            _ => return Err(format!("`{q}`: a queue states its full policy: `block`, `reject`, `drop-newest` or `drop-oldest` (PRIN-12)")),
        };
        let pull = match i.args.get("delivery") {
            // The core queue has no delivery setting (withdrawn 2026-12-18).
            _ if core => false,
            Some(Bound::Value(Expr { kind: ExprKind::Name(n), .. })) if n == "push" => false,
            Some(Bound::Value(Expr { kind: ExprKind::Name(n), .. })) if n == "pull" => true,
            _ => return Err(format!("`{q}`: {DELIVERY}")),
        };
        if pull && capacity == Some(0) && full != "block" {
            return Err(format!("`{q}`: a pull rendezvous (capacity 0, delivery: pull) holds nothing, so a send waits for the consumer's take; its full policy is `block`, not `{full}`"));
        }
        Ok(QueueShape { message, capacity, full, pull, core })
    }

    /// Each queue's state, its guarantee, and what it rests on.
    fn queues(&mut self) {
        let qs: Vec<String> = self.instances.values().filter(|i| i.kind == Kind::Queue).map(|i| i.name.clone()).collect();
        let span = self.comp.span;
        for q in qs {
            let shape = match self.queue_shape(&q) {
                Ok(x) => x,
                Err(m) => {
                    self.error(span, "the deployment", m);
                    continue;
                }
            };
            let seq = |t: &str| TypeExpr { name: nm("$List", span), args: vec![super::msg_e(t, span)], labelled: Vec::new(), maybe: false, to: None, span };
            let add = |this: &mut Self, name: &str, ty: TypeExpr, start: Expr, ghost: bool| {
                let flat = format!("{q}.{name}");
                this.states.insert(flat.clone(), StateRole { owner: Some(q.clone()), ghost, ..Default::default() });
                this.members.push(Member::State(State { ghost, store: None, name: nm(&flat, span), params: None, result: Some(ty), start: Some(start), span }));
            };
            if shape.capacity != Some(0) {
                add(self, "held", seq(&shape.message), name_e("$nil", span), false);
                // What it delivered and may deliver again (queue 2 and 3: `redelivers`).
                if self.queue_does(&q, "redelivers") {
                    add(self, "redeliverable", seq(&shape.message), name_e("$nil", span), false);
                }
            }
            if shape.pull && !shape.core {
                add(self, "asked", TypeExpr::named(nm("Natural", span)), ex(ExprKind::Number("0".into()), span), false);
            }
            if shape.core {
                self.core_queue_states(&q, &shape);
                continue;
            }
            if shape.full == "block" && !shape.rendezvous() {
                add(self, "granted", TypeExpr::named(nm("Natural", span)), ex(ExprKind::Number("0".into()), span), false);
                add(self, "sent-without-room", TypeExpr::named(nm("Boolean", span)), name_e("false", span), true);
                let name = format!("{q}.sends-only-with-room");
                self.claims.insert(name.clone(), ClaimOwner::Provider { binding: q.clone(), provider: "Queue".into() });
                self.claim_texts.insert(name.clone(), "every send uses room the queue granted and that is not yet used".into());
                self.members.push(Member::Claim(Claim {
                    kind: ClaimKind::Guarantee,
                    name: nm(&name, span),
                    body: Some(bin(BinaryOp::Eq, name_e(&format!("{q}.sent-without-room"), span), name_e("false", span))),
                    by: Vec::new(),
                    span,
                }));
            }
            if shape.full == "reject" && shape.capacity != Some(0) {
                add(self, "refusing", seq(&shape.message), name_e("$nil", span), false);
            }
            let cap = match shape.capacity {
                Some(0) if shape.pull => "capacity 0, delivery: pull (a rendezvous: a send happens only together with a take the consumer has made, and waits for one otherwise)".to_string(),
                Some(0) => "capacity 0, delivery: push (the consumer takes part in the send itself, and cannot refuse it)".to_string(),
                Some(n) => format!("capacity {n}, full: {}, delivery: {}", shape.full, if shape.pull { "pull (it delivers only what the consumer has taken)" } else { "push" }),
                None => format!("unbounded, delivery: {}", if shape.pull { "pull" } else { "push" }),
            };
            if shape.capacity.is_none() {
                self.basis.provider_asserts.entry(q.clone()).or_default().push(format!("`{q}` is an unbounded queue (PRIN-12: unbounded is a declared simplification)"));
            }
            self.note(NoteKind::Assumed, span, format!(
                "`{q}` ({}): a queue of `{}`, {cap}; run as the tool's own model of library `queue` (its bodies are placeholders, read as stated there)",
                self.instances[&q].describe(), shape.message
            ));
        }
    }

    /// A core queue's own state, the check of its law where a claim reads its histories, and what
    /// every verdict resting on it rests on (2026-12-17).
    fn core_queue_states(&mut self, q: &str, shape: &QueueShape) {
        let span = self.comp.span;
        let seq = |t: &str| TypeExpr { name: nm("$List", span), args: vec![super::msg_e(t, span)], labelled: Vec::new(), maybe: false, to: None, span };
        let add = |this: &mut Self, name: &str, ty: TypeExpr, start: Expr, ghost: bool| {
            let flat = format!("{q}.{name}");
            this.states.insert(flat.clone(), StateRole { owner: Some(q.to_string()), ghost, ..Default::default() });
            this.members.push(Member::State(State { ghost, store: None, name: nm(&flat, span), params: None, result: Some(ty), start: Some(start), span }));
        };
        // Carried by a link that may lose: the link's one loss budget, shared by every queue it
        // carries (A1, 2026-12-19).
        if let Some((link, _)) = self.carried_loss(q) {
            let spent = format!("{link}.lost");
            if !self.states.contains_key(&spent) {
                self.states.insert(spent.clone(), StateRole { owner: Some(link.clone()), ..Default::default() });
                self.members.push(Member::State(State { ghost: false, store: None, name: nm(&spent, span), params: None, result: Some(TypeExpr::named(nm("Natural", span))), start: Some(ex(ExprKind::Number("0".into()), span)), span }));
            }
        }
        // What it holds is kept by `queues` (`held`), as for every queue.
        // The law (2026-12-17): the items received are a prefix of the items sent, with the same
        // content. Checked, never assumed: the queue keeps, apart from what it holds, what was sent
        // and not yet received, and each receive must take the first of those.
        if self.laws.contains(q) {
            add(self, "unreceived", seq(&shape.message), name_e("$nil", span), true);
            add(self, "out-of-order", TypeExpr::named(nm("Boolean", span)), name_e("false", span), true);
            let name = format!("{q}.received-is-a-prefix-of-sent");
            self.claims.insert(name.clone(), ClaimOwner::Provider { binding: q.to_string(), provider: super::CORE_QUEUE.into() });
            self.claim_texts.insert(name.clone(), format!("the items `{q}` received are a prefix of the items sent into it, with the same content (the core queue's law, 2026-12-17)"));
            self.members.push(Member::Claim(Claim {
                kind: ClaimKind::Guarantee,
                name: nm(&name, span),
                body: Some(bin(BinaryOp::Eq, name_e(&format!("{q}.out-of-order"), span), name_e("false", span))),
                by: Vec::new(),
                span,
            }));
        }
        let cap = match shape.capacity {
            Some(0) => "capacity 0 (a rendezvous: a send happens together with its receive, and waits for a reader otherwise; it holds nothing)".to_string(),
            Some(n) => format!("capacity {n} (full, it takes nothing more: a send waits for room)"),
            None => "unbounded".to_string(),
        };
        if shape.capacity.is_none() {
            self.basis.provider_asserts.entry(q.to_string()).or_default().push(format!("`{q}` is an unbounded queue (PRIN-12: unbounded is a declared simplification)"));
        }
        // A perfect queue whose ends are in different failure domains is a stated simplification.
        let host = |this: &Self, u: &str| this.wirings.iter().find(|w| w.member == u).map(|w| w.host.clone());
        let mut ends: Vec<(String, Option<String>)> = Vec::new();
        for u in self.instances.values().filter(|i| i.kind == Kind::User && !self.composites.contains(&i.name)) {
            if u.args.values().any(|b| matches!(b, Bound::Inst(j) if j == q)) {
                ends.push((u.name.clone(), host(self, &u.name)));
            }
        }
        let domains: BTreeSet<Option<String>> = ends.iter().map(|(_, h)| h.clone()).collect();
        // Both ends on one machine: the queue is in that machine's memory and is lost with it
        // (decided 2026-12-18, "where a queue lives follows from its ends"; transient queues are
        // lost in a crash, Achronic A2). Storage that survives comes from a library.
        if ends.len() >= 2 && shape.capacity != Some(0) {
            if let [Some(h)] = domains.iter().collect::<Vec<_>>().as_slice() {
                self.lost_with.push((q.to_string(), h.clone()));
            }
        }
        let carrier = self.carried.iter().find(|(x, _)| x == q).map(|(_, l)| l.clone());
        if domains.len() > 1 {
            let shown: Vec<String> = ends.iter().map(|(u, h)| match h {
                Some(h) => format!("`{u}` (on `{h}`)"),
                None => format!("`{u}` (on no host)"),
            }).collect();
            // With a world (decided 2026-12-18, rule 5's queue half; check-rules Q4, built with the
            // world record 2026-12-19): a queue between two machines of the world crosses a link,
            // and says which.
            let world_machine = |h: &Option<String>| h.as_ref().is_some_and(|h| self.world_insts.contains(h) && self.is_host(h));
            if let Some(link) = &carrier {
                let loss = match self.carried_loss(q) {
                    Some((_, n)) => format!("may lose any item it holds, at most {n} over the whole run, shared by every queue `{link}` carries"),
                    None => "loses nothing (its loss dial is 0)".to_string(),
                };
                self.basis.provider_asserts.entry(q.to_string()).or_default().push(format!(
                    "`{q}` runs between {}, carried by `{link}`: it {loss}; otherwise it never duplicates, reorders or corrupts what crosses (A1, 2026-12-19)",
                    crate::system::and_list(&shown)
                ));
                return;
            }
            // Only where every end is on a machine of the world: an end placed nowhere (a library
            // contract wired in, such as a Kafka cluster over its brokers) keeps the stated
            // simplification (open, check-rules Q4).
            if ends.iter().all(|(_, h)| world_machine(h)) {
                self.error(span, &format!("queue `{q}`"), format!(
                    "`{q}` runs between {}, on different machines of the world: a queue between machines crosses a link, written `queue(...) |> carried-by(world.<link>)` (decided 2026-12-18, rule 5; 2026-12-19)",
                    crate::system::and_list(&shown)
                ));
                return;
            }
            self.basis.provider_asserts.entry(q.to_string()).or_default().push(format!(
                "`{q}` is a perfect queue between {}, in different failure domains: it never loses, duplicates, reorders or corrupts what crosses between them (a stated simplification, 2026-12-17; a rough connection is a library process between queues)",
                crate::system::and_list(&shown)
            ));
        }
        self.note(NoteKind::Assumed, span, format!(
            "`{q}` (the core queue): a queue of `{}`, {cap}; perfect: it never loses, duplicates, reorders, corrupts or invents (2026-12-17)",
            shape.message,
        ));
    }

    /// The name of the state keeping what queue `q` delivered (a library queue's `delivered`) or
    /// received (a core queue's `received`).
    fn received_state(&self, q: &str) -> String {
        if self.is_core_queue(q) { format!("{q}.received") } else { format!("{q}.delivered") }
    }

    /// What a send into a core queue does, as the queue's part of the sender's step: a send into
    /// a full queue waits (it is not enabled); a rendezvous is the reader's receive, in the same
    /// step, by one of its readers.
    fn core_send(&mut self, q: &str, m: &Expr, shape: &QueueShape, decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
        let held = || name_e(&format!("{q}.held"), span);
        let snoc = |l: Expr, x: &Expr| apply_e("$snoc", vec![l, x.clone()], span);
        let law = self.laws.contains(q);
        let unreceived = || name_e(&format!("{q}.unreceived"), span);
        let piece = |effects: Vec<Effect>, label: &str| {
            let mut reads = BTreeSet::new();
            let mut writes = BTreeSet::new();
            for e in &effects {
                if let Effect::Assign { target, value } = e {
                    if let Some(h) = head_name(target) {
                        writes.insert(h.to_string());
                    }
                    for n in names_in(value) {
                        if n.starts_with(&format!("{q}.")) {
                            reads.insert(n);
                        }
                    }
                }
            }
            Piece { effects, labels: vec![format!("{PART}{q} {label}")], reads, writes, parts: [q.to_string()].into_iter().collect(), ..Default::default() }
        };
        let mut out = Vec::new();
        match shape.capacity {
            Some(0) => {
                let mut effects = Vec::new();
                if law {
                    // Sent and received in one event: the item received must be the first unreceived.
                    let after = snoc(unreceived(), m);
                    effects.push(assign(name_e(&format!("{q}.out-of-order"), span), bin(BinaryOp::Or, name_e(&format!("{q}.out-of-order"), span), bin(BinaryOp::NotEq, apply_e("$first", vec![after.clone()], span), apply_e("some", vec![m.clone()], span)))));
                    effects.push(assign(unreceived(), apply_e("$tail", vec![after], span)));
                }
                let takes = self.delivered_now(q, m, decl, span)?;
                if takes.is_empty() {
                    // No reader: the send waits for ever.
                    let mut p = piece(Vec::new(), "waits for a reader");
                    p.waits.push((name_e("false", span), Trailing::Wait(q.to_string())));
                    out.push(p);
                }
                for t in takes {
                    let mut p = piece(effects.clone(), "hands it over");
                    if self.delivered.contains_key(q) {
                        p.appended.push((self.received_state(q), m.clone()));
                    }
                    out.push(p.join(&t));
                }
            }
            None => {
                let mut effects = vec![assign(held(), snoc(held(), m))];
                if law {
                    effects.push(assign(unreceived(), snoc(unreceived(), m)));
                }
                out.push(piece(effects, "takes it"));
            }
            Some(n) => {
                let mut effects = vec![assign(held(), snoc(held(), m))];
                if law {
                    effects.push(assign(unreceived(), snoc(unreceived(), m)));
                }
                let mut p = piece(effects, "takes it");
                p.reads.insert(format!("{q}.held"));
                p.waits.push((bin(BinaryOp::Lt, apply_e("$length", vec![held()], span), ex(ExprKind::Number(n.to_string()), span)), Trailing::Wait(q.to_string())));
                out.push(p);
            }
        }
        Ok(out)
    }

    /// What a send into queue `q` does, as the queue's part of the producer's step.
    fn queue_send(&mut self, q: &str, m: &Expr, decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
        let shape = self.queue_shape(q).map_err(|x| err(span, decl, x))?;
        if shape.core {
            return self.core_send(q, m, &shape, decl, span);
        }
        let held = || name_e(&format!("{q}.held"), span);
        let granted = || name_e(&format!("{q}.granted"), span);
        let num = |n: u64| ex(ExprKind::Number(n.to_string()), span);
        let snoc = |l: Expr, x: &Expr| apply_e("$snoc", vec![l, x.clone()], span);
        let length = |l: Expr| apply_e("$length", vec![l], span);
        let piece = |guards: Vec<Expr>, effects: Vec<Effect>, label: &str| {
            let mut reads = BTreeSet::new();
            let mut writes = BTreeSet::new();
            for g in &guards {
                for n in names_in(g) {
                    if n.starts_with(&format!("{q}.")) {
                        reads.insert(n);
                    }
                }
            }
            for e in &effects {
                if let Effect::Assign { target, value } = e {
                    if let Some(h) = head_name(target) {
                        writes.insert(h.to_string());
                    }
                    for n in names_in(value) {
                        if n.starts_with(&format!("{q}.")) {
                            reads.insert(n);
                        }
                    }
                }
            }
            Piece { guards, effects, labels: vec![format!("{PART}{q} {label}")], reads, writes, parts: [q.to_string()].into_iter().collect(), ..Default::default() }
        };
        let mut out = Vec::new();
        // A pull rendezvous: the send happens with a take the consumer has made, in one event,
        // and waits for one otherwise (CSP). The wait is the step's last condition.
        if shape.rendezvous() {
            let asked = || name_e(&format!("{q}.asked"), span);
            for t in self.delivered_now(q, m, decl, span)? {
                let mut p = piece(Vec::new(), vec![assign(asked(), bin(BinaryOp::Sub, asked(), num(1)))], "hands it over to the consumer's take");
                p.reads.insert(format!("{q}.asked"));
                p.waits.push((bin(BinaryOp::Gt, asked(), num(0)), Trailing::Wait(q.to_string())));
                out.push(p.join(&t));
            }
            return Ok(out);
        }
        // Block: the producer must hold room; a send without breaks the queue's protocol.
        let room = shape.full == "block";
        let (with_room, without_room) = if room {
            (
                vec![bin(BinaryOp::Gt, granted(), num(0))],
                vec![bin(BinaryOp::Eq, granted(), num(0))],
            )
        } else {
            (Vec::new(), Vec::new())
        };
        let take_room = || if room { vec![assign(granted(), bin(BinaryOp::Sub, granted(), num(1)))] } else { Vec::new() };
        let broken = || vec![assign(name_e(&format!("{q}.sent-without-room"), span), name_e("true", span))];
        match shape.capacity {
            Some(0) => {
                // A rendezvous: the consumer takes it in the same event (its content was fixed
                // by the sender, `expand`).
                let takes = self.delivered_now(q, m, decl, span)?;
                for t in takes {
                    let mut p = piece(with_room.clone(), take_room(), "hands it over");
                    p = p.join(&t);
                    out.push(p);
                    if room {
                        let mut p = piece(without_room.clone(), broken(), "hands it over, with no room held");
                        p = p.join(&t);
                        out.push(p);
                    }
                }
                return Ok(out);
            }
            None => {
                out.push(piece(Vec::new(), vec![assign(held(), snoc(held(), m))], "takes it"));
                return Ok(out);
            }
            Some(n) => {
                let fits = bin(BinaryOp::Lt, length(held()), num(n));
                let full = bin(BinaryOp::Ge, length(held()), num(n));
                match shape.full.as_str() {
                    "block" => {
                        // Room granted guarantees space; a send without it is still taken (so the
                        // run goes on) and breaks `sends-only-with-room`.
                        let mut e = take_room();
                        e.push(assign(held(), snoc(held(), m)));
                        out.push(piece(with_room.clone(), e, "takes it"));
                        let mut e = broken();
                        e.push(assign(held(), snoc(held(), m)));
                        out.push(piece(without_room.clone(), e, "takes it, with no room held"));
                    }
                    "reject" => {
                        out.push(piece(vec![fits], vec![assign(held(), snoc(held(), m))], "takes it"));
                        let refusing = name_e(&format!("{q}.refusing"), span);
                        out.push(piece(vec![full], vec![assign(refusing.clone(), snoc(refusing, m))], "is full: it will reject it"));
                    }
                    "drop-newest" => {
                        out.push(piece(vec![fits], vec![assign(held(), snoc(held(), m))], "takes it"));
                        out.push(piece(vec![full], Vec::new(), "is full: it drops it"));
                    }
                    _ => {
                        out.push(piece(vec![fits], vec![assign(held(), snoc(held(), m))], "takes it"));
                        out.push(piece(vec![full], vec![assign(held(), snoc(apply_e("$tail", vec![held()], span), m))], "is full: it drops the oldest"));
                    }
                }
            }
        }
        Ok(out)
    }

    /// `m` with each part that reads state (outside the constructors that build it) marked as
    /// read when it is sent, `$sent(...)`: what the output causes reads it as the sender did, in
    /// the state before the step, whatever an earlier part of the step changes.
    fn freeze_message(&mut self, m: &Expr) -> Expr {
        if let ExprKind::Apply { function, args } = &m.kind {
            if head_name(function).is_some_and(|c| self.is_constructor(c) || c == "some") {
                let args = args.iter().map(|a| Arg { label: a.label.clone(), value: self.freeze_message(&a.value) }).collect();
                return ex(ExprKind::Apply { function: function.clone(), args }, m.span);
            }
        }
        let mut reads = BTreeSet::new();
        self.state_names(m, &mut reads);
        if reads.is_empty() {
            return m.clone();
        }
        apply_e("$sent", vec![m.clone()], m.span)
    }

    /// A rendezvous: the consumer's handler of `q.deliver` for message `m`, as part of the
    /// producer's step. The message's shape must decide which handler takes it.
    fn delivered_now(&mut self, q: &str, m: &Expr, decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
        let core = self.is_core_queue(q);
        let event = if core { "receive" } else { "deliver" };
        let hs: Vec<Handler> = self.handlers.iter().filter(|h| h.inst == q && h.event == event).cloned().collect();
        if hs.is_empty() {
            // A core rendezvous with no reader: nothing takes the item, so the send waits.
            return Ok(if core { Vec::new() } else { vec![Piece::default()] });
        }
        // Every component that handles the queue's deliveries takes part (I/O automata: an
        // output reaches every component it is an input of), each through its first handler
        // whose pattern takes the message.
        let comps: Vec<String> = hs.iter().map(|h| h.comp.clone()).fold(Vec::new(), |mut v, c| {
            if !v.contains(&c) {
                v.push(c);
            }
            v
        });
        let mut lists = Vec::new();
        for c in comps {
            let mut found = None;
            for h in hs.iter().filter(|h| h.comp == c) {
                let pats: Vec<Expr> = call_args(h.action.on.as_ref().unwrap()).iter().map(|a| a.value.clone()).collect();
                let [pat] = pats.as_slice() else { continue };
                let Some(binds) = self.match_static(m, pat) else { continue };
                found = Some((h.clone(), binds));
                break;
            }
            let Some((h, binds)) = found else {
                return Err(err(span, decl, format!("a rendezvous on `{q}`: which handler of `{c}` takes `{}` is not decided by its shape; this is not yet supported", printer::expr(m))));
            };
            let f = |n: &str| binds.get(n).cloned();
            let effects: Vec<Effect> = h.action.effect_list().iter().map(|e| self.subst_effect(e, &mut Vec::new(), &f)).collect();
            let a = Action { params: Vec::new(), effects: Some(effects), on: None, with: None, guard: Vec::new(), ..h.action.clone() };
            let bdecl = format!("`on {}.{event}` of `{}`", h.via, h.comp);
            let mut takes = self.body(&h.comp, &a, &[], &bdecl)?;
            for t in takes.iter_mut() {
                t.parts.insert(h.comp.clone());
                if t.changes_nothing() {
                    t.labels.insert(0, format!("{PART}{} ignores it", h.comp));
                    t.ignored.push(format!("`{}` ignores `{q}.{event}` where its handler takes a `()` arm", h.comp));
                } else {
                    t.labels.insert(0, format!("{PART}{}", h.comp));
                }
            }
            lists.push(takes);
        }
        // A receiver ignoring the message does not make the sender's step one that does nothing.
        // A core queue's readers compete (2026-12-17): one of them receives each item.
        let mut out = if core { lists.into_iter().flatten().collect() } else { product(lists, decl, span)? };
        for p in out.iter_mut() {
            p.nothing = false;
        }
        Ok(out)
    }

    /// Does the queue library bound to `q` model `action` (`lose`, `redelivers`: queue 2 and 3),
    /// with no extension narrowing it away?
    fn queue_does(&self, q: &str, action: &str) -> bool {
        self.instances[q].action(action).is_some() && !self.is_narrowed(q, action)
    }

    /// A queue's own events: delivering its first message, granting room (block), rejecting
    /// (reject). Written in flat terms.
    /// The link carrying queue `q` and its loss budget over the whole run, when it may lose
    /// anything (`loss := at-most(n, whole-run)`, n > 0).
    fn carried_loss(&self, q: &str) -> Option<(String, u64)> {
        let (_, link) = self.carried.iter().find(|(x, _)| x == q)?;
        let Some(Bound::Value(v)) = self.instances.get(link)?.args.get("loss") else { return None };
        let v = self.world_value(v, 0);
        let ExprKind::Apply { function, args } = &v.kind else { return None };
        if head_name(function) != Some("at-most") {
            return None;
        }
        let ExprKind::Number(n) = &args.first()?.value.kind else { return None };
        let n: u64 = n.parse().ok()?;
        (n > 0).then(|| (link.clone(), n))
    }

    fn queue_events(&self, q: &str) -> Vec<Action> {
        let Ok(shape) = self.queue_shape(q) else { return Vec::new() };
        let span = self.comp.span;
        let m = || name_e("m", span);
        let param = || vec![Param { name: nm("m", span), ty: None }];
        let num = |n: u64| ex(ExprKind::Number(n.to_string()), span);
        let mk = |name: &str, params: Vec<Param>, guard: Vec<Expr>, effects: Vec<Effect>| Action { readiness: None, name: nm(name, span), params, on: None, with: None, guard, effects: Some(effects), span };
        let mut out = Vec::new();
        let held = name_e(&format!("{q}.held"), span);
        if shape.core {
            if shape.capacity != Some(0) {
                let guard = vec![bin(BinaryOp::Eq, apply_e("$first", vec![held.clone()], span), apply_e("some", vec![m()], span))];
                let mut effects = vec![assign(held.clone(), apply_e("$tail", vec![held.clone()], span))];
                if self.laws.contains(q) {
                    let un = name_e(&format!("{q}.unreceived"), span);
                    let ooo = name_e(&format!("{q}.out-of-order"), span);
                    effects.push(assign(ooo.clone(), bin(BinaryOp::Or, ooo, bin(BinaryOp::NotEq, apply_e("$first", vec![un.clone()], span), apply_e("some", vec![m()], span)))));
                    effects.push(assign(un.clone(), apply_e("$tail", vec![un], span)));
                }
                out.push(mk("receive", param(), guard, effects));
                // Carried by a link whose loss budget is not spent: any item held may be lost,
                // drawing on the one budget every queue on that link shares (A1; whole-run only).
                if let Some((link, most)) = self.carried_loss(q) {
                    let spent = name_e(&format!("{link}.lost"), span);
                    let guard = vec![apply_e("$has", vec![held.clone(), m()], span), bin(BinaryOp::Lt, spent.clone(), num(most))];
                    let mut effects = vec![assign(held.clone(), apply_e("$remove-first", vec![held.clone(), m()], span)), assign(spent.clone(), bin(BinaryOp::Add, spent, num(1)))];
                    if self.laws.contains(q) {
                        let un = name_e(&format!("{q}.unreceived"), span);
                        effects.push(assign(un.clone(), apply_e("$remove-first", vec![un, m()], span)));
                    }
                    out.push(mk("lose", param(), guard, effects));
                }
            }
            return out;
        }
        if shape.capacity != Some(0) {
            let mut guard = vec![bin(BinaryOp::Eq, apply_e("$first", vec![held.clone()], span), apply_e("some", vec![m()], span))];
            let mut effects = vec![assign(held.clone(), apply_e("$tail", vec![held.clone()], span))];
            // Pull: only what the consumer has taken is delivered.
            if shape.pull {
                let asked = name_e(&format!("{q}.asked"), span);
                guard.push(bin(BinaryOp::Gt, asked.clone(), num(0)));
                effects.push(assign(asked.clone(), bin(BinaryOp::Sub, asked, num(1))));
            }
            if self.queue_does(q, "redelivers") {
                let pool = name_e(&format!("{q}.redeliverable"), span);
                effects.push(assign(pool.clone(), apply_e("$snoc", vec![pool], span)));
                if let Some(Effect::Assign { value, .. }) = effects.last_mut() {
                    if let ExprKind::Apply { args, .. } = &mut value.kind {
                        args.push(Arg { label: None, value: m() });
                    }
                }
            }
            out.push(mk("deliver", param(), guard, effects));
            // Queue 2 and 3 model loss of any message held and delivery again of any message
            // delivered (`lose`, `redelivers`), unless an extension bound here narrows them away.
            // Messages are kept by content: a message delivered again goes to the front of what is
            // held (the library puts it back at its own position, lower than any held after it).
            if self.queue_does(q, "lose") {
                out.push(mk("lose", param(), vec![apply_e("$has", vec![held.clone(), m()], span)], vec![assign(held.clone(), apply_e("$remove-first", vec![held.clone(), m()], span))]));
            }
            if self.queue_does(q, "redelivers") {
                let pool = name_e(&format!("{q}.redeliverable"), span);
                out.push(mk(
                    "redelivers",
                    param(),
                    vec![apply_e("$has", vec![pool.clone(), m()], span)],
                    vec![assign(pool.clone(), apply_e("$remove-first", vec![pool, m()], span)), assign(held.clone(), apply_e("$cons", vec![m(), held.clone()], span))],
                ));
            }
        }
        if shape.full == "block" && !shape.rendezvous() {
            let granted = name_e(&format!("{q}.granted"), span);
            let used = match shape.capacity {
                Some(0) => granted.clone(),
                _ => bin(BinaryOp::Add, apply_e("$length", vec![held.clone()], span), granted.clone()),
            };
            let room = match shape.capacity {
                Some(0) => vec![bin(BinaryOp::Lt, used, num(1))],
                Some(n) => vec![bin(BinaryOp::Lt, used, num(n))],
                // Unbounded and blocking: room whenever none is held.
                None => vec![bin(BinaryOp::Lt, granted.clone(), num(1))],
            };
            out.push(mk("room", Vec::new(), room, vec![assign(granted.clone(), bin(BinaryOp::Add, granted, num(1)))]));
        }
        if shape.full == "reject" && shape.capacity != Some(0) {
            let refusing = name_e(&format!("{q}.refusing"), span);
            out.push(mk(
                "rejected",
                param(),
                vec![bin(BinaryOp::Eq, apply_e("$first", vec![refusing.clone()], span), apply_e("some", vec![m()], span))],
                vec![assign(refusing.clone(), apply_e("$tail", vec![refusing], span))],
            ));
        }
        out
    }

    // ---- Stores ---------------------------------------------------------------------------------

    /// Each store's own actions, firing on their own (METHOD-6): a restart puts what is placed in
    /// the store back to its start values where its model says so.
    fn store_steps(&mut self) {
        let stores: Vec<Inst<'a>> = self.instances.values().filter(|i| i.kind == Kind::Store).cloned().collect();
        for s in stores {
            let placed = self.placed.get(&s.name).cloned().unwrap_or_default();
            let decl = format!("`{}` ({})", s.name, s.comp.name.text);
            // A store that lands writes (its sealed model holds `pending` and `landed`, and an
            // action moves a pending write to `landed`): each write to a value placed there lands
            // by its own step, in any order, and a restart keeps only what had landed; a read sees
            // the latest write, landed or not. As the call-form composition reads it.
            let lands = s.comp.members.iter().find_map(|m| match m {
                Member::Action(a) if a.effect_list().iter().any(|x| matches!(x, Effect::Assign { target, .. } if head_name(target) == Some("landed"))) => Some(a.name.text.clone()),
                _ => None,
            });
            if let Some(lands) = lands.as_ref().filter(|l| !self.is_narrowed(&s.name, l)) {
                for f in &placed {
                    let st = self.declared[f].clone();
                    let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                    let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                    let target = if args.is_empty() { name_e(f, st.span) } else { apply_e(f, args.clone(), st.span) };
                    let landed = format!("{}.landed-{f}", s.name);
                    let kept = if args.is_empty() { name_e(&landed, st.span) } else { apply_e(&landed, args.clone(), st.span) };
                    self.states.insert(landed.clone(), StateRole { internal: true, start_from: Some(f.clone()), placed: Some(s.name.clone()), ..Default::default() });
                    self.members.push(Member::State(State { ghost: false, store: None, name: nm(&landed, st.name.span), params: st.params.clone(), result: st.result.clone(), start: st.start.clone(), span: st.span }));
                    let name = format!("{}.{lands}-{f}", s.name);
                    let piece = Piece {
                        params: ps.clone(),
                        guards: vec![bin(BinaryOp::NotEq, target.clone(), kept.clone())],
                        effects: vec![assign(kept, target)],
                        parts: [s.name.clone()].into_iter().collect(),
                        ..Default::default()
                    };
                    self.add_step(name, piece, StepRole::Lands { action: ProviderAction { binding: s.name.clone(), provider: s.comp.name.text.clone(), action: lands.clone() }, field: f.clone() }, st.span);
                }
                self.note(NoteKind::Assumed, s.comp.span, format!(
                    "`{}` ({}) lands writes one at a time: each write to a value placed there lands by its own step `{}.{lands}`, in any order, and a restart keeps only what had landed; a read sees the latest write, landed or not (the sealed model's comment)",
                    s.name, s.comp.name.text, s.name
                ));
            }
            for m in &s.comp.members {
                let Member::Action(a) = m else { continue };
                // Writes are what the components placing state there do; an input to a store
                // is not one of its own steps. A landing is read above.
                if a.name.text == "write" || a.is_input() || lands.as_deref() == Some(a.name.text.as_str()) {
                    continue;
                }
                if self.is_narrowed(&s.name, &a.name.text) {
                    continue;
                }
                // The faults of a store that lands writes (store 4's `DurableStore`): read by shape.
                if lands.is_some() {
                    if let Some(fault) = store_fault(a) {
                        self.store_fault_steps(&s, a, fault, &placed);
                        continue;
                    }
                }
                let Some((effects, placeholders, what)) = self.store_restart(&s, a, lands.is_some(), &placed, &decl) else { continue };
                let name = format!("{}.{}", s.name, a.name.text);
                let piece = Piece {
                    effects,
                    placeholders,
                    labels: if what.is_empty() { vec!["nothing changes".into()] } else { Vec::new() },
                    parts: [s.name.clone()].into_iter().collect(),
                    ..Default::default()
                };
                self.note(NoteKind::Assumed, a.span, format!(
                    "`{name}` ({}) happens on its own, whenever it may (METHOD-6): it {}",
                    s.describe(),
                    if what.is_empty() { "changes nothing the tool can read".to_string() } else { what.join("; ") }
                ));
                self.add_step(name, piece, StepRole::Provider(ProviderAction { binding: s.name.clone(), provider: s.comp.name.text.clone(), action: a.name.text.clone() }), a.span);
            }
        }
    }

    /// What a store's restart-like action or input does (`process-restarts`, or `on crash` of
    /// `Crashable`) to the state placed in it: its effects, the placeholders read as no effect,
    /// and what it does in words. None where it is not read (an error is recorded).
    fn store_restart(&mut self, s: &Inst<'a>, a: &Action, lands: bool, placed: &[String], decl: &str) -> Option<(Vec<Effect>, Vec<String>, Vec<String>)> {
        if !a.guard.is_empty() || a.with.is_some() {
            self.error(a.span, decl, format!("the store action `{}` has a guard or takes part in another's action; only restarts and, in a store that lands writes, its faults (a pending write dropped, torn or a landed one lost) are read so far", a.name.text));
            return None;
        }
        let mut effects = Vec::new();
        let mut placeholders = Vec::new();
        let mut what = Vec::new();
        let mut drops_pending = false;
        for e in a.effect_list() {
            match e {
                Effect::Nothing(_) => {}
                Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                    self.note(NoteKind::NotYetExpressible, *span, format!("in {} `{}`: `<placeholder: {t}>` is read as no effect, never as code; every verdict whose run takes it rests on it", s.comp.name.text, a.name.text));
                    placeholders.push(format!("in {} `{}`: <placeholder: {t}>", s.comp.name.text, a.name.text));
                }
                // `every s. held(s) := none`: every slot forgets (provisional form).
                // `every s. pending(s) := none` (store 4): a restart drops what has not
                // landed; what it keeps is added below.
                Effect::Every { effect, .. } if lands && matches!(&**effect, Effect::Assign { target, value } if head_name(target) == Some("pending") && printer::expr(value) == "none") => drops_pending = true,
                Effect::Every { effect, .. } if matches!(&**effect, Effect::Assign { target, value } if head_name(target) == Some("held") && printer::expr(value) == "none") => {
                    for f in placed {
                        let st = self.declared[f].clone();
                        let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                        let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                        let assign = Effect::Assign { target: apply_e(f, args, st.span), value: st.start.clone().unwrap() };
                        effects.push(if ps.is_empty() { assign } else { Effect::Every { binders: ps, effect: Box::new(assign) } });
                    }
                    what.push(format!("puts {} back to their start values", if placed.is_empty() { "nothing (nothing is placed there)".to_string() } else { crate::system::and_list(&placed.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>()) }));
                }
                other => {
                    self.error(a.span, decl, format!("the store action `{}`: `{}` is not read yet (a restart is `Slot |> all(s -> held(s) := none)`, a placeholder, or `nothing changes`)", a.name.text, printer::effect(other)));
                }
            }
        }
        // A restart of a store that lands writes, dropping what is pending, keeps what had landed.
        if lands && drops_pending {
            for f in placed {
                let st = self.declared[f].clone();
                let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                let landed = format!("{}.landed-{f}", s.name);
                let (target, kept) = if args.is_empty() { (name_e(f, st.span), name_e(&landed, st.span)) } else { (apply_e(f, args.clone(), st.span), apply_e(&landed, args, st.span)) };
                let assign = Effect::Assign { target, value: kept };
                effects.push(if ps.is_empty() { assign } else { Effect::Every { binders: ps, effect: Box::new(assign) } });
            }
            what.push(format!("keeps only the landed writes of {}", if placed.is_empty() { "nothing (nothing is placed there)".to_string() } else { crate::system::and_list(&placed.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>()) }));
        }
        Some((effects, placeholders, what))
    }

    /// One step per placed state for a fault of a store that lands writes (store 4), in terms of
    /// the value as read and its landed copy (a pending write is one that differs from it).
    fn store_fault_steps(&mut self, s: &Inst<'a>, a: &Action, fault: StoreFault, placed: &[String]) {
        for f in placed {
            let st = self.declared[f].clone();
            let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
            let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
            let at = |n: &str| if args.is_empty() { name_e(n, st.span) } else { apply_e(n, args.clone(), st.span) };
            let value = at(f);
            let landed = at(&format!("{}.landed-{f}", s.name));
            let start = st.start.clone().unwrap();
            let mut params = ps.clone();
            let (guards, effects) = match fault {
                StoreFault::DropsPending => (vec![bin(BinaryOp::NotEq, value.clone(), landed.clone())], vec![assign(value.clone(), landed.clone())]),
                StoreFault::Tears => {
                    let v = format!("{}-torn", f.replace('.', "-"));
                    params.push(Param { name: nm(&v, st.span), ty: st.result.clone() });
                    let v = name_e(&v, st.span);
                    (vec![bin(BinaryOp::NotEq, value.clone(), landed.clone())], vec![assign(landed.clone(), v.clone()), assign(value.clone(), v)])
                }
                StoreFault::LosesLanded => {
                    let span = st.span;
                    let reads_start = assign(
                        value.clone(),
                        ex(
                            ExprKind::Match {
                                scrutinee: Box::new(bin(BinaryOp::Eq, value.clone(), landed.clone())),
                                arms: vec![ExprArm { pattern: name_e("true", span), body: start.clone() }, ExprArm { pattern: name_e("false", span), body: value.clone() }],
                            },
                            span,
                        ),
                    );
                    (vec![bin(BinaryOp::NotEq, landed.clone(), start.clone())], vec![assign(landed.clone(), start.clone()), reads_start])
                }
            };
            let name = format!("{}.{}-{f}", s.name, a.name.text);
            let piece = Piece { params, guards, effects, parts: [s.name.clone()].into_iter().collect(), ..Default::default() };
            self.add_step(name, piece, StepRole::Provider(ProviderAction { binding: s.name.clone(), provider: s.comp.name.text.clone(), action: a.name.text.clone() }), a.span);
        }
        let what = match fault {
            StoreFault::DropsPending => "drops one pending write (the value read goes back to what had landed)",
            StoreFault::Tears => "lands a pending write torn, as any value of its type",
            StoreFault::LosesLanded => "loses one landed write (a read with nothing pending then gives the start value)",
        };
        self.note(NoteKind::Assumed, a.span, format!(
            "`{}.{}` ({}) happens on its own, whenever it may (METHOD-6): it {what}, for each value placed there. A write is read as pending while the value differs from what had landed, so a pending write equal to the landed value is not torn, and a landed write lost under it reads as the start value (the tool's reading of store 4)",
            s.name, a.name.text, s.describe()
        ));
    }

    /// Failure domains (decided 2026-12-13; placement as a library function, 2026-12-16 and
    /// 2026-12-17, question 2). A member wired to a host's event by a library function takes its
    /// own input in the same step, by its own handler (`on crash` of `Crashable`), each in its own
    /// way. The default is stated, never silent: the members stop cleanly and together, and nothing
    /// finer is modelled. A member still fails on its own (its own steps, where it has them), and
    /// keeps taking steps while its host is down (no member yet promises silence until it
    /// recovers). Everything placed on no host fails alone, listed (METHOD-6).
    fn failure_domains(&mut self) {
        let span = self.comp.span;
        let hosts: Vec<String> = self.wirings.iter().map(|w| w.host.clone()).collect::<BTreeSet<_>>().into_iter().collect();
        for h in &hosts {
            let events: Vec<String> = self.wirings.iter().filter(|w| &w.host == h).map(|w| w.event.clone()).collect::<BTreeSet<_>>().into_iter().collect();
            let mut said = Vec::new();
            let mut members_all: BTreeSet<String> = BTreeSet::new();
            let mut functions: BTreeSet<String> = BTreeSet::new();
            for ev in &events {
                let step = format!("{h}.{ev}");
                let ws: Vec<Wiring> = self.wirings.iter().filter(|w| &w.host == h && &w.event == ev).cloned().collect();
                // Every step of the host's event: one, or one per path where components handle it
                // too (`machine.crashes / monitor`).
                let host_steps: BTreeSet<String> = self.steps.iter().filter(|(_, r)| matches!(r, StepRole::Provider(pa) if &pa.binding == h && &pa.action == ev)).map(|(n, _)| n.clone()).collect();
                if host_steps.is_empty() {
                    self.error(span, "the deployment", format!(
                        "`{h}` ({}) is a host things are placed on through `{}`, whose `{}` handles `{h}.{ev}`; `{h}` has no step `{ev}` here",
                        self.instances[h].describe(), ws[0].function, ws[0].component
                    ));
                    continue;
                }
                let mut effects = Vec::new();
                let mut how = Vec::new();
                for w in &ws {
                    functions.insert(w.function.clone());
                    members_all.insert(w.member.clone());
                    // The machine running again (decided 2026-12-18, "the component promises, the
                    // world interferes"): the member restarts by itself, in a step of its own.
                    if matches!(w.readiness, Some(Readiness::Starts { .. })) && self.stoppable.contains(&w.member) {
                        effects.extend(self.readiness_effects(w, span));
                        how.push(format!("`{}` ({}) may restart by itself from then on", w.member, self.instances[&w.member].comp.name.text));
                        continue;
                    }
                    match self.member_input(&w.member, &w.input, w.arg.as_ref()) {
                        Ok((es, what)) => {
                            effects.extend(es);
                            how.push(format!("`{}` ({}) {what}", w.member, self.instances[&w.member].comp.name.text));
                        }
                        Err(e) => {
                            self.error(span, "the deployment", e);
                        }
                    }
                    effects.extend(self.readiness_effects(w, span));
                }
                // A queue whose ends are both on this machine is in its memory: the crash
                // empties it, and what it held is never received.
                if ws.iter().any(|w| matches!(w.readiness, Some(Readiness::Stops))) {
                    for (q, _) in self.lost_with.iter().filter(|(_, m)| m == h) {
                        effects.push(Effect::Assign { target: name_e(&format!("{q}.held"), span), value: name_e("$nil", span) });
                        // What was lost will never be received: the law's ghost of what was sent and
                        // not yet received drops it too, so later receives are checked in order.
                        if self.laws.contains(q) {
                            effects.push(Effect::Assign { target: name_e(&format!("{q}.unreceived"), span), value: name_e("$nil", span) });
                        }
                        how.push(format!("`{q}` (a queue with both ends on `{h}`, in its memory) loses what it holds"));
                    }
                }
                for x in self.members.iter_mut() {
                    if let Member::Action(a) = x {
                        if host_steps.contains(&a.name.text) {
                            a.effects.get_or_insert_with(Vec::new).extend(effects.clone());
                        }
                    }
                }
                for st in &host_steps {
                    if let Some(ps) = self.basis.participants.get_mut(st) {
                        ps.extend(ws.iter().map(|w| w.member.clone()));
                    }
                }
                let inputs: BTreeSet<String> = ws.iter().map(|w| format!("`{}`", w.input)).collect();
                said.push(format!(
                    "In the step `{step}` happens, each takes its own {}: {}",
                    crate::system::and_list(&inputs.into_iter().collect::<Vec<_>>()),
                    crate::system::and_list(&how)
                ));
            }
            // Downtime (decided 2026-12-18, R2): what stops each member and what starts it again.
            let downtime = self.downtime_words(h);
            // Without "together" (R1's re-check): each member may also stop on its own.
            if dropped() == Some(Dropped::Together(h.clone())) {
                self.stops_alone(h, span);
            }
            let line = format!(
                "failure domain `{h}` ({}), placed with {}: components on `{h}` stop cleanly and together; no gray failure, no fail-slow, no pauses (the fail-stop default, decided 2026-12-17). {}; {downtime}",
                self.instances[h].describe(),
                crate::system::and_list(&functions.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>()),
                said.join("; ")
            );
            let x = format!(
                "components on `{h}` ({}) stop cleanly and together; no gray failure, no fail-slow, no pauses (the fail-stop default, decided 2026-12-17)",
                crate::system::and_list(&members_all.iter().map(|m| format!("`{m}`")).collect::<Vec<_>>())
            );
            // R1: "together" can be dropped (each member may stop on its own); dropping "cleanly"
            // or "no gray failure, no fail-slow, no pauses" needs a finer model nothing here gives.
            if self.wirings.iter().any(|w| &w.host == h && matches!(w.readiness, Some(Readiness::Stops))) {
                self.basis.droppable.push((format!("failure model (the default, stated): {x}"), Dropped::Together(h.clone())));
            }
            self.basis.fail_stop.insert(h.clone(), (members_all.iter().cloned().collect(), x));
            self.note(NoteKind::Assumed, span, line.clone());
            self.basis.failure_domains.push(line);
        }
        self.restarts_by_themselves(span);
        // Opt-in restart bounds, each an assumption a verdict rests on (2026-12-18).
        {
            for b in self.restart_bounds.clone() {
                if !self.stoppable.contains(&b.member) || dropped() == Some(Dropped::RestartBound(b.member.clone())) {
                    continue;
                }
                let x = format!(
                    "`{}` restarts within {} of `{}.{}` while its machine runs (its own promise, assuming a perfect environment; stated by `{}`: `{}`; not kept by anything in the model)",
                    b.member, printer::expr(&b.bound), b.instance, b.event, b.contract, b.written
                );
                self.basis.droppable.push((format!("restart bound (opt-in): {x}"), Dropped::RestartBound(b.member.clone())));
                self.basis.restart_bounds.push((b.member.clone(), x));
            }
        }
        let alone: Vec<String> = self
            .instances
            .values()
            .filter(|i| !self.composites.contains(&i.name) && !self.is_core_queue(&i.name) && !hosts.contains(&i.name) && !self.wirings.iter().any(|w| w.member == i.name))
            .filter(|i| i.kind != Kind::User || !hosts.is_empty())
            // The world's machines and links are the world, not components placed in it.
            .filter(|i| !self.world_insts.contains(&i.name))
            .map(|i| format!("`{}`", i.name))
            .collect();
        if !hosts.is_empty() && !alone.is_empty() {
            let line = format!("failing alone (placed on no host; METHOD-6): {}", alone.join(", "));
            self.note(NoteKind::Assumed, span, line.clone());
            self.basis.failure_domains.push(line);
        }
        self.placement_required(&hosts, span);
        self.no_restart_path(span);
    }

    /// The contracts a placement function asks of what it places (`fails-with(host, member :
    /// Crashable)`): a component taking one on can crash. Read from the libraries by no name
    /// (PRIN-14).
    fn placement_contracts(&self) -> BTreeSet<String> {
        self.lib.defs.values().filter_map(|d| d.params.last().and_then(|p| p.ty.as_ref())).map(|t| t.name.text.clone()).filter(|n| self.lib.contracts.contains_key(n)).collect()
    }

    /// The instances that can crash: each takes on a contract a placement function asks for.
    fn crashable(&self) -> Vec<String> {
        let wanted = self.placement_contracts();
        self.instances
            .values()
            .filter(|i| !self.composites.contains(&i.name) && !self.is_core_queue(&i.name))
            .filter(|i| std::iter::once(i.comp).chain(i.exts.iter().copied()).any(|c| c.satisfies.iter().any(|s| wanted.iter().any(|w| self.contract_reaches(&s.name.text, w, 0)))))
            .map(|i| i.name.clone())
            .collect()
    }

    /// Crash placement is required where the spec has a world (decided 2026-12-18, cold review
    /// Q1 and Q2; `fails-alone` deleted the same evening, a machine written inline failing with
    /// nothing else): a component that can crash and is placed on no machine is an error.
    /// Without a world the spec runs without placement, and the report says what is not
    /// modelled (decided 2026-12-18: the world is opt-in; nothing left out is silent).
    fn placement_required(&mut self, hosts: &[String], span: Span) {
        let crashable = self.crashable();
        let unplaced: Vec<String> = crashable.iter().filter(|n| !hosts.contains(n) && !self.wirings.iter().any(|w| &w.member == *n)).cloned().collect();
        if unplaced.is_empty() {
            return;
        }
        let shown = |this: &Self, n: &str| format!("`{n}` ({})", this.instances[n].comp.name.text);
        if hosts.is_empty() {
            let line = format!(
                "no world: no machine is modelled and nothing is placed on one, so nothing crashes; {} can crash and {} run without placement (decided 2026-12-18: the world is opt-in)",
                crate::system::and_list(&unplaced.iter().map(|n| shown(self, n)).collect::<Vec<_>>()),
                if unplaced.len() == 1 { "is" } else { "are" }
            );
            self.note(NoteKind::Assumed, span, line.clone());
            self.basis.failure_domains.push(line);
            return;
        }
        for n in unplaced {
            let what = shown(self, &n);
            self.error(span, "the deployment", format!(
                "{what} can crash and is placed on no machine, while this design places others on machines: place it beside its instance (`|> fails-with(machine)`, a machine from the world, or one written inline, which fails with nothing else). Forgetting placement is an error (decided 2026-12-18)"
            ));
        }
    }

    /// The events of a host that start a member again: for each placement definition
    /// (`recovers-with(host, member) = RecoversWith(...)`), the host events its component handles
    /// by giving the member an input the member's contract says starts it (`on recover starts`).
    fn host_start_events(&self) -> BTreeSet<String> {
        let starts: BTreeSet<String> = self
            .lib
            .contracts
            .values()
            .flat_map(|(k, _)| k.members.iter())
            .filter_map(|m| match m {
                Member::Action(a) if matches!(a.readiness, Some(Readiness::Starts { .. })) => Some(a.name.text.clone()),
                _ => None,
            })
            .collect();
        let mut out = BTreeSet::new();
        for d in self.lib.defs.values() {
            let Some(c) = head_name(&d.body).and_then(|h| self.component(h)).map(|(c, _)| c) else { continue };
            for m in &c.members {
                let Member::Action(a) = m else { continue };
                let Some((_, ev, _)) = a.on.as_ref().and_then(split_call) else { continue };
                let mut outs = Vec::new();
                outputs_in(a.effect_list(), &mut outs);
                if outs.iter().any(|(_, y)| starts.contains(y)) {
                    out.insert(ev);
                }
            }
        }
        out
    }

    /// A component that can crash with nothing to start it again stays down for the rest of the
    /// run (decided 2026-12-18, Build B's questions): the tool says so, as something noticed, not
    /// only inside its failure domain's line. Specimen 04's desk is the example.
    fn no_restart_path(&mut self, span: Span) {
        let stopped: BTreeSet<String> = self.wirings.iter().filter(|w| matches!(w.readiness, Some(Readiness::Stops))).map(|w| w.member.clone()).collect();
        for m in stopped {
            if self.wirings.iter().any(|w| w.member == m && matches!(w.readiness, Some(Readiness::Starts { .. }))) {
                continue;
            }
            let Some(stop) = self.wirings.iter().find(|w| w.member == m && matches!(w.readiness, Some(Readiness::Stops))).cloned() else { continue };
            // Where the machine itself comes back, say that it does and the member does not (the
            // cold review of 14: "recovers" occurred thousands of times beside this line).
            // The host's starting event, read from the library's placements (layering audit B6):
            // an event of the host that a placement turns into a member's input that starts it.
            let starting = self.host_start_events();
            let recovers = self.instances.get(&stop.host).and_then(|h| h.comp.members.iter().find_map(|x| match x {
                Member::Action(a) if a.on.is_none() && starting.contains(&a.name.text) => Some(a.name.text.clone()),
                _ => None,
            }));
            let machine = match &recovers {
                Some(r) => format!(", even after `{}.{r}`, which brings the machine back but not `{m}`", stop.host),
                None => String::new(),
            };
            self.note(NoteKind::Finding, span, format!(
                "`{m}` ({}) can crash and has no restart path: after `{}.{}` it stays down for the rest of the run{machine}, as nothing wired gives it an input that starts it; restarting it is outside every verdict here (decided 2026-12-18)",
                self.instances[&m].comp.name.text, stop.host, stop.event
            ));
        }
    }

    /// The readiness a wired input sets (decided 2026-12-18, R2): a stopping input marks the member
    /// not ready (and restarts its bound's count), a starting one ready again.
    fn readiness_effects(&self, w: &Wiring, span: Span) -> Vec<Effect> {
        let m = &w.member;
        let ready = name_e(&format!("{m}.$ready"), span);
        let running = name_e(&format!("{}.$running", w.host), span);
        let machine_restarts = self.wirings.iter().any(|x| x.host == w.host && matches!(x.readiness, Some(Readiness::Starts { .. })) && self.stoppable.contains(&x.member));
        match &w.readiness {
            Some(Readiness::Stops) => {
                let mut out = vec![Effect::Assign { target: ready, value: name_e("false", span) }];
                if machine_restarts {
                    out.push(Effect::Assign { target: running, value: name_e("false", span) });
                }
                if self.restart_bounds.iter().any(|b| &b.member == m) && dropped() != Some(Dropped::RestartBound(m.clone())) {
                    out.push(Effect::Assign { target: name_e(&format!("{m}.$waited"), span), value: ex(ExprKind::Number("0".into()), span) });
                }
                out
            }
            // The machine runs again; the bound's count starts again from here.
            Some(Readiness::Starts { .. }) if self.stoppable.contains(m) => {
                let mut out = vec![Effect::Assign { target: running, value: name_e("true", span) }];
                if self.restart_bounds.iter().any(|b| &b.member == m) && dropped() != Some(Dropped::RestartBound(m.clone())) {
                    out.push(Effect::Assign { target: name_e(&format!("{m}.$waited"), span), value: ex(ExprKind::Number("0".into()), span) });
                }
                out
            }
            _ => Vec::new(),
        }
    }

    /// The downtime of the members placed on `h`, in words: what stops each, what starts it again
    /// and how long that may take (decided 2026-12-18: unknown by default, possibly for ever).
    fn downtime_words(&self, h: &str) -> String {
        let ws: Vec<&Wiring> = self.wirings.iter().filter(|w| w.host == h).collect();
        let members: BTreeSet<String> = ws.iter().map(|w| w.member.clone()).collect();
        let mut stopped: Vec<String> = Vec::new();
        let mut parts: Vec<String> = Vec::new();
        for m in &members {
            let Some(stop) = self.wirings.iter().find(|w| &w.member == m && matches!(w.readiness, Some(Readiness::Stops))) else { continue };
            stopped.push(format!("`{m}`"));
            let start = self.wirings.iter().find(|w| &w.member == m && matches!(w.readiness, Some(Readiness::Starts { .. })));
            let bound = self.restart_bounds.iter().find(|b| &b.member == m).filter(|_| dropped() != Some(Dropped::RestartBound(m.clone())));
            parts.push(match (start, bound) {
                (None, _) => format!("`{m}` is never started again (nothing wired gives it an input that starts it): after its `{}` it stays down for the rest of the run", stop.input),
                (Some(s), None) => format!("`{m}` restarts by itself with its `{}` once `{}` runs again (`{}.{}`): eventually while `{}` runs, its promise read as fairness (a liveness check assumes it; a run within a scope may end before it); while `{}` is down it cannot (decided 2026-12-19)", s.input, s.host, s.host, s.event, s.host, s.host),
                (Some(s), Some(b)) => format!("`{m}` restarts by itself with its `{}` within {} of `{}.{}` once `{}` runs again (`{}.{}`): its own promise, assuming a perfect environment (an opt-in restart bound stated by `{}`: `{}`); `{}` interferes from outside, delaying the restart while it is down, or preventing it", s.input, printer::expr(&b.bound), b.instance, b.event, s.host, s.host, s.event, b.contract, b.written, s.host),
            });
        }
        if stopped.is_empty() {
            return "each member keeps taking steps while the host is down (no contract it takes on says its crash stops it)".to_string();
        }
        let who = if stopped.len() == 1 { stopped[0].clone() } else { format!("each of {}", crate::system::and_list(&stopped)) };
        // What a full queue does to its sender, for the queues the stopped members take from: a
        // core queue takes nothing more, so its sender waits; a library queue refuses (2026-12-19).
        let taking: BTreeSet<String> = self.wirings.iter().filter(|w| w.host == h && matches!(w.readiness, Some(Readiness::Stops))).map(|w| w.member.clone()).collect();
        let queues: BTreeSet<String> = self.handlers.iter().filter(|x| taking.contains(&x.comp) && self.instances.get(&x.inst).is_some_and(|i| i.kind == Kind::Queue)).map(|x| x.inst.clone()).collect();
        let (core, library) = (queues.iter().any(|q| self.is_core_queue(q)), queues.iter().any(|q| !self.is_core_queue(q)));
        let inputs = match (core, library) {
            (true, false) => "its inputs wait in their queues, and a sender to a full bounded queue waits for room (a core queue takes nothing more when full)",
            (false, true) => "its inputs wait in their queues (or are refused when a bounded queue is full)",
            (true, true) => "its inputs wait in their queues; a sender to a full core queue waits for room, and a full library queue refuses what it cannot take",
            (false, false) => "its inputs wait in their queues",
        };
        format!(
            "from its crash until something starts it, {who} is on but not ready: it takes no steps, {inputs}, and it misses other components' events, while the rest of the system carries on (downtime, decided 2026-12-18). {}",
            parts.join("; ")
        )
    }

    /// Each stopped member with an input that starts it restarts by itself (decided 2026-12-18:
    /// "the component promises, the world interferes"), in a step of its own, while every machine
    /// it is placed to restart with runs: a machine that stays down delays the restart, or prevents
    /// it. When, it does not say (unknown by default, possibly never), unless it states a bound.
    fn restarts_by_themselves(&mut self, span: Span) {
        let starts: Vec<Wiring> = self.wirings.iter().filter(|w| matches!(w.readiness, Some(Readiness::Starts { .. })) && self.stoppable.contains(&w.member)).cloned().collect();
        let members: BTreeSet<String> = starts.iter().map(|w| w.member.clone()).collect();
        for m in members {
            let ws: Vec<&Wiring> = starts.iter().filter(|w| w.member == m).collect();
            let input = ws[0].input.clone();
            let arg = ws[0].arg.clone();
            let Ok((mut effects, _)) = self.member_input(&m, &input, arg.as_ref()) else { continue };
            effects.push(Effect::Assign { target: name_e(&format!("{m}.$ready"), span), value: name_e("true", span) });
            let mut guards = vec![bin(BinaryOp::Eq, name_e(&format!("{m}.$ready"), span), name_e("false", span))];
            for h in ws.iter().map(|w| w.host.clone()).collect::<BTreeSet<_>>() {
                guards.push(bin(BinaryOp::Eq, name_e(&format!("{h}.$running"), span), name_e("true", span)));
            }
            let inst = &self.instances[&m];
            let role = StepRole::Provider(ProviderAction { binding: m.clone(), provider: inst.comp.name.text.clone(), action: input.clone() });
            let name = format!("{m}.{input} (restarts)");
            let piece = Piece { guards, effects, ..Default::default() };
            self.add_step(name.clone(), piece, role, span);
            if let Some(ps) = self.basis.participants.get_mut(&name) {
                ps.push(m.clone());
            }
        }
    }

    /// R1's re-check without "together": each member a wired input stops may also stop on its own,
    /// in a step of its own, taking the same input by its own handler.
    fn stops_alone(&mut self, h: &str, span: Span) {
        let ws: Vec<Wiring> = self.wirings.iter().filter(|w| w.host == h && matches!(w.readiness, Some(Readiness::Stops))).cloned().collect();
        for w in ws {
            let Ok((mut effects, _)) = self.member_input(&w.member, &w.input, w.arg.as_ref()) else { continue };
            effects.extend(self.readiness_effects(&w, span));
            let inst = &self.instances[&w.member];
            let role = StepRole::Provider(ProviderAction { binding: w.member.clone(), provider: inst.comp.name.text.clone(), action: w.input.clone() });
            let piece = Piece { effects, parts: [w.member.clone()].into_iter().collect(), ..Default::default() };
            self.add_step(format!("{}.{} (alone)", w.member, w.input), piece, role, span);
        }
    }

    /// What a member's own input does when it is wired (`crash`), by the member's own handler:
    /// the effects, in flat terms, and what it does in words.
    fn member_input(&mut self, m: &str, input: &str, arg: Option<&Expr>) -> Result<(Vec<Effect>, String), String> {
        let inst = self.instances[m].clone();
        let decl = format!("`{m}.{input}`");
        let no_handler = || format!(
            "`{m}` ({}) is wired to take `{input}`, and has no `on {input}` saying what it does: every input is handled (decided 2026-12-16)",
            inst.comp.name.text
        );
        let pieces = match inst.kind {
            Kind::Store => {
                let a = inst.comp.members.iter().find_map(|x| match x {
                    Member::Action(a) if a.is_input() && a.name.text == input => Some(a.clone()),
                    _ => None,
                }).ok_or_else(no_handler)?;
                let placed = self.placed.get(m).cloned().unwrap_or_default();
                let lands = inst.comp.members.iter().any(|x| matches!(x, Member::Action(a) if a.effect_list().iter().any(|e| matches!(e, Effect::Assign { target, .. } if head_name(target) == Some("landed")))));
                let a = match arg {
                    Some(v) => self.arm_for(&a, v, m)?,
                    None => single_unit_arm(&a),
                };
                let (effects, _, what) = self.store_restart(&inst, &a, lands, &placed, &decl).ok_or_else(|| format!("{decl}: not read"))?;
                let what = if what.is_empty() { "changes nothing".to_string() } else { what.join("; ") };
                return Ok((effects, what));
            }
            Kind::User => {
                let a = self.own_inputs.iter().find(|(u, y, _)| u == m && y == input).map(|(_, _, a)| a.clone()).ok_or_else(no_handler)?;
                let a = match arg {
                    Some(v) => self.arm_for(&a, v, m)?,
                    None => a,
                };
                self.body(m, &a, &[], &decl).map_err(|e| e.message)?
            }
            _ => {
                let a = inst.action(input).filter(|a| a.is_input()).cloned().ok_or_else(no_handler)?;
                let a = match arg {
                    Some(v) => self.arm_for(&a, v, m)?,
                    None => a,
                };
                self.provider_body(m, &a, &HashMap::new(), &[], &decl).map_err(|e| e.message)?
            }
        };
        match pieces.as_slice() {
            [p] if p.guards.is_empty() => {
                let effects: Vec<Effect> = p.effects.iter().filter(|e| !matches!(e, Effect::Nothing(_))).cloned().collect();
                let what = if effects.is_empty() {
                    "changes nothing".to_string()
                } else {
                    let mut w: BTreeSet<String> = BTreeSet::new();
                    for e in &effects {
                        if let Effect::Assign { target, .. } = e {
                            if let Some(n) = head_name(target) {
                                w.insert(format!("`{n}`"));
                            }
                        } else if let Effect::Every { effect, .. } = e {
                            if let Effect::Assign { target, .. } = &**effect {
                                if let Some(n) = head_name(target) {
                                    w.insert(format!("`{n}`"));
                                }
                            }
                        }
                    }
                    format!("changes {}", if w.is_empty() { "its state".to_string() } else { crate::system::and_list(&w.into_iter().collect::<Vec<_>>()) })
                };
                Ok((effects, what))
            }
            _ => Err(format!("{decl}: a wired input with a condition or several arms is not read yet; write its handler as one arm, `() -> ...`")),
        }
    }

    /// The arm of a wired input's handler that takes the value the library passes (the kind of
    /// crash, decided 2026-12-18: `on crash` receives it and may match on it): the arm whose
    /// pattern matches, its names bound; a handler written `() -> ...` takes any value and
    /// ignores it.
    fn arm_for(&self, a: &Action, v: &Expr, m: &str) -> Result<Action, String> {
        let no_arm = || format!(
            "`{m}`'s `{}` has no arm for `{}`, which it is given: every input is handled (decided 2026-12-16)",
            printer::expr(a.on.as_ref().unwrap_or(&ex(ExprKind::Name(a.name.text.clone()), a.span))),
            printer::expr(v)
        );
        // One arm is read into the handler itself, its pattern a name among its parameters.
        let [Effect::Match(mm)] = a.effect_list() else {
            return match a.params.as_slice() {
                [p] if self.ctor_sum.contains_key(&p.name.text) => match self.match_static(v, &name_e(&p.name.text, p.name.span)) {
                    Some(_) => Ok(Action { params: Vec::new(), ..a.clone() }),
                    None => Err(no_arm()),
                },
                [p] => {
                    let n = p.name.text.clone();
                    let effects = a.effect_list().iter().map(|e| self.subst_effect(e, &mut Vec::new(), &|x: &str| (x == n).then(|| v.clone()))).collect();
                    Ok(Action { params: Vec::new(), effects: Some(effects), ..a.clone() })
                }
                _ => Ok(a.clone()),
            };
        };
        for arm in &mm.arms {
            if matches!(&arm.pattern.kind, ExprKind::Tuple(xs) if xs.is_empty()) || printer::expr(&arm.pattern) == "()" {
                return Ok(Action { effects: Some(arm.effects.clone()), ..a.clone() });
            }
            if let Some(binds) = self.match_static(v, &arm.pattern) {
                let effects = arm.effects.iter().map(|e| self.subst_effect(e, &mut Vec::new(), &|n: &str| binds.get(n).cloned())).collect();
                return Ok(Action { effects: Some(effects), ..a.clone() });
            }
        }
        Err(no_arm())
    }

    /// The providers' guarantees: placeholders are recorded as not yet expressible; the rest are
    /// read from their models.
    fn provider_notes(&mut self) {
        let insts: Vec<Inst<'a>> = self.instances.values().filter(|i| i.kind != Kind::User).cloned().collect();
        for i in insts {
            let contracts: Vec<&Component> = i.comp.satisfies.iter().filter_map(|s| self.lib.contracts.get(&s.name.text).map(|(k, _)| *k)).collect();
            for k in contracts {
                for m in &k.members {
                    let Member::Claim(c) = m else { continue };
                    let text = c.body.as_ref().map(printer::expr).unwrap_or_default();
                    self.note(NoteKind::NotYetExpressible, c.span, format!("guarantee `{}` of `{}` ({}, bound to `{}`): {text}", c.name.text, k.name.text, i.comp.name.text, i.name));
                }
            }
            // A queue's model is the tool's own; its placeholders say what it reads.
            if i.kind == Kind::Queue {
                continue;
            }
            for m in &i.comp.members {
                if let Member::Placeholder(p) = m {
                    self.note(NoteKind::NotYetExpressible, p.span, format!("in `{}`: <placeholder: {}>", i.comp.name.text, p.text));
                }
            }
        }
    }
}

/// `=` on events is identity (decided 2026-12-12): an entry of a log bound whole by a function's
/// parameter (`filter(e -> ...)`) is an event, and comparing it with a plain value (a message's
/// content) is a type error. Patterns match content.
fn event_compared_with_value(e: &Expr, logs: &HashMap<String, (String, String)>) -> Result<(), String> {
    fn walk(e: &Expr, events: &mut Vec<String>) -> Result<(), String> {
        if let ExprKind::ArmFn { pattern, body } = &e.kind {
            if let ExprKind::Name(x) = &pattern.kind {
                if x != "_" {
                    events.push(x.clone());
                    let r = walk(body, events);
                    events.pop();
                    return r;
                }
            }
        }
        if let ExprKind::Binary { op: BinaryOp::Eq | BinaryOp::NotEq, left, right } = &e.kind {
            let is_event = |x: &Expr| matches!(&x.kind, ExprKind::Name(n) if events.contains(n));
            let is_value = |x: &Expr| matches!(&x.kind, ExprKind::Apply { .. } | ExprKind::Number(_)) && head_name(x) != Some("id");
            for (a, b) in [(left, right), (right, left)] {
                if is_event(a) && is_value(b) {
                    return Err(format!(
                        "`{}` compares the event `{}` with the value `{}`: `==` on events is identity (decided 2026-12-12), so this is a type error. Match its content with a pattern (`filter({})`), or compare identities (`id(e) == id(f)`)",
                        printer::expr(e), printer::expr(a), printer::expr(b), printer::expr(b)
                    ));
                }
            }
        }
        for c in e.children() {
            walk(c, events)?;
        }
        Ok(())
    }
    let _ = logs;
    walk(e, &mut Vec::new())
}

/// The name of a step: the owner's action, then the arms it takes, then each part that took
/// part in it (`requests.deliver / server.handle [keep-for(_), none, true]`,
/// `timer.fires / desk ignores it`). Arms are shown only where the action has several paths.
fn step_name(owner: &str, p: &Piece, several: bool) -> String {
    let mut out = owner.to_string();
    let mut arms: Vec<String> = Vec::new();
    let flush = |out: &mut String, arms: &mut Vec<String>| {
        if !arms.is_empty() {
            out.push_str(&format!(" [{}]", arms.join(", ")));
            arms.clear();
        }
    };
    for l in &p.labels {
        if let Some(part) = l.strip_prefix(PART) {
            flush(&mut out, &mut arms);
            out.push_str(&format!(" / {part}"));
        } else if several || l == "nothing changes" {
            arms.push(l.clone());
        }
    }
    flush(&mut out, &mut arms);
    out
}

/// `x.y(args)`: the parameter, the action and the arguments.
/// A handler written as one arm taking nothing (`on crash () -> effects end`), read as an action
/// whose effects are that arm's: as a store's own restart is read.
fn single_unit_arm(a: &Action) -> Action {
    if let [Effect::Match(m)] = a.effect_list() {
        if let [arm] = m.arms.as_slice() {
            if matches!(&arm.pattern.kind, ExprKind::Tuple(xs) if xs.is_empty()) || printer::expr(&arm.pattern) == "()" {
                return Action { effects: Some(arm.effects.clone()), ..a.clone() };
            }
        }
    }
    a.clone()
}

/// `on crash`: an input named bare, not through what delivers it (`on requests.deliver`).
fn own_input_name(on: &Expr) -> Option<String> {
    match &on.kind {
        ExprKind::Name(y) => Some(y.clone()),
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Name(y) => Some(y.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn split_call(e: &Expr) -> Option<(String, String, Vec<Expr>)> {
    let (function, args) = match &e.kind {
        ExprKind::Apply { function, args } => (&**function, args.iter().map(|a| a.value.clone()).collect()),
        ExprKind::Field { .. } => (e, Vec::new()),
        _ => return None,
    };
    let ExprKind::Field { target, field } = &function.kind else { return None };
    let ExprKind::Name(x) = &target.kind else { return None };
    Some((x.clone(), field.clone(), args))
}

/// The changes an effect under `every` makes, as (target, value) pairs: a change itself, or a
/// `match` whose arms make changes or do nothing, read as one change per target whose value is
/// chosen by the same match (an arm that does not change the target keeps its old value).
fn every_as_assigns(e: &Effect) -> Option<Vec<(Expr, Expr)>> {
    match e {
        Effect::Assign { target, value } => Some(vec![(target.clone(), value.clone())]),
        Effect::Match(m) => {
            let mut arms: Vec<Vec<(Expr, Expr)>> = Vec::new();
            for arm in &m.arms {
                let mut here = Vec::new();
                for x in &arm.effects {
                    match x {
                        Effect::Nothing(_) => {}
                        other => here.extend(every_as_assigns(other)?),
                    }
                }
                arms.push(here);
            }
            let mut targets: Vec<Expr> = Vec::new();
            for (t, _) in arms.iter().flatten() {
                if !targets.contains(t) {
                    targets.push(t.clone());
                }
            }
            let out = targets
                .into_iter()
                .map(|t| {
                    let arms = m
                        .arms
                        .iter()
                        .zip(&arms)
                        .map(|(arm, here)| ExprArm { pattern: arm.pattern.clone(), body: here.iter().find(|(x, _)| *x == t).map(|(_, v)| v.clone()).unwrap_or_else(|| t.clone()) })
                        .collect();
                    let value = Expr { kind: ExprKind::Match { scrutinee: Box::new(m.scrutinee.clone()), arms }, span: m.span };
                    (t, value)
                })
                .collect();
            Some(out)
        }
        _ => None,
    }
}

/// An output among effects: `requests.append(pay(p))`.
fn output_of(e: &Expr) -> Option<(String, String, Vec<Expr>)> {
    split_call(e)
}

/// The outputs an action's effects make, through every arm, each with its arguments.
fn outputs_with_args(effects: &[Effect], out: &mut Vec<(String, String, Vec<Expr>)>) {
    for e in effects {
        match e {
            Effect::Bare(x) => {
                if let Some(o) = output_of(x) {
                    out.push(o);
                }
            }
            Effect::Match(m) => {
                for arm in &m.arms {
                    outputs_with_args(&arm.effects, out);
                }
            }
            Effect::Every { effect, .. } => outputs_with_args(std::slice::from_ref(&**effect), out),
            _ => {}
        }
    }
}

/// The outputs an action's effects make, through every arm.
fn outputs_in(effects: &[Effect], out: &mut Vec<(String, String)>) {
    for e in effects {
        match e {
            Effect::Bare(x) => {
                if let Some((t, a, _)) = output_of(x) {
                    out.push((t, a));
                }
            }
            Effect::Match(m) => {
                for arm in &m.arms {
                    outputs_in(&arm.effects, out);
                }
            }
            Effect::Every { effect, .. } => outputs_in(std::slice::from_ref(&**effect), out),
            _ => {}
        }
    }
}

/// `a and b and c` as its conditions.
fn split_and(e: &Expr) -> Vec<Expr> {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::And, left, right } => {
            let mut v = split_and(left);
            v.extend(split_and(right));
            v
        }
        _ => vec![e.clone()],
    }
}

/// The names a pattern binds: the names among a constructor's arguments, `_` aside.
/// Does a claim say that something eventually happens? `eventually` is withdrawn (decided
/// 2026-12-13): an error pointing to `responds`.
fn is_liveness(e: &Expr) -> bool {
    names_in(e).contains("eventually")
}

/// What a fairness promise must name (2026-12-13; spellings provisional).
const FAIRNESS_KINDS: &str = "a fairness promise names its kind (decided 2026-12-13): `fair(weak)` or `fair(strong)` (qualitative: an action that stays enabled, or is enabled again and again, is taken), `fair(within(frame, n))` (bounded in a named frame) or `fair(probabilistic)` (every outcome of the component's own random choices as likely as it says)";

fn is_wildcard_e(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == "_")
}

/// Is `p` a parameter of type `Order`, which a call need not give (SYNTAX-NOW: "stated in the
/// header, inferred at the call")?
/// A value `none` given for a parameter whose type is a sum (not a maybe): resolved by that type
/// (S-7, constructors by expected type; scoping stock-take SC-4), through the internal
/// `$typed(none, T)`. Other values are as written.
fn typed_constructor(b: Bound, p: &Param) -> Bound {
    match (b, &p.ty) {
        (Bound::Value(v), Some(t)) if matches!(&v.kind, ExprKind::Name(n) if n == "none") && !t.maybe && t.args.is_empty() && t.to.is_none() => {
            let span = v.span;
            Bound::Value(apply_e("$typed", vec![v, name_e(&t.name.text, span)], span))
        }
        (b, _) => b,
    }
}

/// An inferred `Order` argument, in words (S-12: the ledger reports every inferred argument).
fn inferred_order(instance: &str, param: &str) -> String {
    format!("`{instance}`'s `{param}` (Order) is inferred: the order of the logs it is given")
}

fn is_order(p: &Param) -> bool {
    p.ty.as_ref().is_some_and(|t| t.name.text == "Order" && t.args.is_empty())
}

/// A pattern with each `_` replaced by a name of its own (`_1'4`, ...), so that two wildcards in
/// one step never stand for one value.
fn fresh_wildcards(p: &Expr, suffix: &str, n: &mut usize) -> Expr {
    match &p.kind {
        ExprKind::Name(x) if x == "_" => {
            *n += 1;
            name_e(&format!("_{n}{suffix}"), p.span)
        }
        ExprKind::Apply { function, args } => ex(
            ExprKind::Apply { function: function.clone(), args: args.iter().map(|a| Arg { label: a.label.clone(), value: fresh_wildcards(&a.value, suffix, n) }).collect() },
            p.span,
        ),
        _ => p.clone(),
    }
}

fn pattern_names(p: &Expr) -> Vec<String> {
    match &p.kind {
        ExprKind::Apply { args, .. } => args
            .iter()
            .flat_map(|a| match &a.value.kind {
                ExprKind::Name(n) if n != "_" => vec![n.clone()],
                ExprKind::Apply { .. } => pattern_names(&a.value),
                _ => Vec::new(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// The pattern of a predicate (`P` of `P -> condition`, or of a test written out, `x -> match x
/// P -> b _ -> false end`), or `e` itself.
fn arm_pattern(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::ArmFn { pattern, body } => crate::sequences::test_pattern(pattern, body).unwrap_or(pattern),
        _ => e,
    }
}

/// Each name `x` is compared with by `==` in `e` (either side).
fn compared_with(e: &Expr, x: &str, f: &mut dyn FnMut(&str)) {
    if let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &e.kind {
        match (&left.kind, &right.kind) {
            (ExprKind::Name(a), ExprKind::Name(b)) if b == x => f(a),
            (ExprKind::Name(a), ExprKind::Name(b)) if a == x => f(b),
            _ => {}
        }
    }
    for c in e.children() {
        compared_with(c, x, f);
    }
}

/// `e` without the constructors of merged views the tool wraps patterns in
/// (`sent-of-merged-1(pay(x)) -> x == p` is the author's `pay(x) -> x == p`).
fn unwrapped(e: &Expr, merged: &HashSet<String>) -> Expr {
    if let ExprKind::Apply { function, args } = &e.kind {
        if let (Some(c), [a]) = (head_name(function), args.as_slice()) {
            if merged.contains(c) {
                return unwrapped(&a.value, merged);
            }
        }
    }
    e.map_children(&mut |c| unwrapped(c, merged))
}

/// The view a pattern of a merged view's messages is about: `sent` for `sent-of-merged-1(x) -> ...`.
fn merged_source(e: &Expr, merged: &HashSet<String>) -> Option<String> {
    let p = arm_pattern(e);
    let c = head_name(p).filter(|c| merged.contains(*c) && matches!(p.kind, ExprKind::Apply { .. }))?;
    c.split_once("-of-merged-").map(|(v, _)| v.to_string())
}

/// `slot.try-receive`, the look (decided 2026-12-18; `try-receive` a working name): the slot
/// and where it is written.
fn look_slot(e: &Expr) -> Option<(String, Span)> {
    match &e.kind {
        ExprKind::Field { target, field } if field == super::LOOK => match &target.kind {
            ExprKind::Name(n) => Some((n.clone(), e.span)),
            _ => None,
        },
        _ => None,
    }
}

/// Does component `c` look at its slot `slot` (`match slot.try-receive`) in any action?
fn component_looks_at(c: &Component, slot: &str) -> bool {
    fn in_effects(es: &[Effect], slot: &str) -> bool {
        es.iter().any(|e| match e {
            Effect::Match(m) => look_slot(&m.scrutinee).is_some_and(|(s, _)| s == slot) || m.arms.iter().any(|a| in_effects(&a.effects, slot)),
            Effect::Every { effect, .. } => in_effects(std::slice::from_ref(effect.as_ref()), slot),
            _ => false,
        })
    }
    c.members.iter().any(|m| matches!(m, Member::Action(a) if in_effects(a.effect_list(), slot)))
}

/// `with(...)`, the record copy (A3).
fn is_with(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Name(f) if f == "with"))
}

/// `on each(set, b -> b.event)` with its patterns: the set's parameter, the name the first pattern
/// binds the element to (none for `_`), the event, and the remaining patterns.
fn each_form(on: &Expr) -> Option<(String, Option<String>, String, Vec<Expr>)> {
    let ExprKind::Apply { function, args: pats } = &on.kind else { return None };
    let ExprKind::Apply { function: f, args } = &function.kind else { return None };
    if head_name(f) != Some("each") {
        return None;
    }
    let [set, lam] = args.as_slice() else { return None };
    let ExprKind::Name(set_x) = &set.value.kind else { return None };
    let ExprKind::ArmFn { pattern, body } = &lam.value.kind else { return None };
    let ExprKind::Name(b) = &pattern.kind else { return None };
    let ExprKind::Field { target, field } = &body.kind else { return None };
    if !matches!(&target.kind, ExprKind::Name(t) if t == b) {
        return None;
    }
    let (first, rest) = pats.split_first()?;
    let binder = match &first.value.kind {
        ExprKind::Name(n) if n == "_" => None,
        ExprKind::Name(n) => Some(n.clone()),
        _ => return None,
    };
    Some((set_x.clone(), binder, field.clone(), rest.iter().map(|a| a.value.clone()).collect()))
}

/// `q |> carried-by(link)`, read as `carried-by(link, q)` once piped: the queue and the link.
fn carried_parts(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } if head_name(right) == Some("carried-by") => match &right.kind {
            ExprKind::Apply { args, .. } if args.len() == 1 => Some((&**left, &args[0].value)),
            _ => None,
        },
        ExprKind::Apply { function, args } if head_name(function) == Some("carried-by") && args.len() == 2 => Some((&args[1].value, &args[0].value)),
        _ => None,
    }
}

/// `x |> with(f := v, ...)`, read as `with(f := v, ..., x)` once piped: the base and the changes.
fn with_parts(e: &Expr) -> Option<(&Expr, Vec<&Arg>)> {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } if is_with(right) => match &right.kind {
            ExprKind::Apply { args, .. } => Some((&**left, args.iter().collect())),
            _ => None,
        },
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(f) if f == "with") => {
            let (last, rest) = args.split_last()?;
            if last.label.is_some() || rest.iter().any(|a| a.label.is_none()) {
                return None;
            }
            Some((&last.value, rest.iter().collect()))
        }
        _ => None,
    }
}

/// The names a pattern binds: plain names, and the names among a constructor's arguments.
fn binders_of(p: &Expr, out: &mut Vec<String>) {
    match &p.kind {
        ExprKind::Name(n) if n != "_" => out.push(n.clone()),
        ExprKind::Apply { args, .. } => args.iter().for_each(|a| binders_of(&a.value, out)),
        ExprKind::Tuple(xs) => xs.iter().for_each(|x| binders_of(x, out)),
        _ => {}
    }
}

/// `n` written `n'lib` throughout `e`.
fn rename_name(e: &Expr, from: &[String]) -> Expr {
    match &e.kind {
        ExprKind::Name(n) if from.contains(n) => Expr { kind: ExprKind::Name(format!("{n}'lib")), span: e.span },
        _ => e.map_children(&mut |c| rename_name(c, from)),
    }
}

fn rename_name_effect(e: &Effect, from: &[String]) -> Effect {
    match e {
        Effect::Assign { target, value } => Effect::Assign { target: rename_name(target, from), value: rename_name(value, from) },
        Effect::Becomes { target, value } => Effect::Becomes { target: rename_name(target, from), value: rename_name(value, from) },
        Effect::Bare(x) => Effect::Bare(rename_name(x, from)),
        Effect::Every { binders, effect } => Effect::Every { binders: binders.clone(), effect: Box::new(rename_name_effect(effect, from)) },
        Effect::Match(m) => Effect::Match(Match {
            scrutinee: rename_name(&m.scrutinee, from),
            arms: m.arms.iter().map(|a| Arm { pattern: rename_name(&a.pattern, from), effects: a.effects.iter().map(|x| rename_name_effect(x, from)).collect() }).collect(),
            span: m.span,
        }),
        Effect::Nothing(s) => Effect::Nothing(*s),
    }
}

/// A library's text read in the library's scope (hygiene): every name its patterns and functions
/// bind that the spec also declares is renamed apart, so it binds rather than meaning the spec's.
fn hygienic_expr(e: &Expr, spec: &HashSet<String>) -> Expr {
    let clash = |p: &Expr| {
        let mut bs = Vec::new();
        binders_of(p, &mut bs);
        bs.retain(|b| spec.contains(b));
        bs
    };
    match &e.kind {
        ExprKind::ArmFn { pattern, body } => {
            let bs = clash(pattern);
            let body = hygienic_expr(body, spec);
            Expr { kind: ExprKind::ArmFn { pattern: Box::new(rename_name(pattern, &bs)), body: Box::new(rename_name(&body, &bs)) }, span: e.span }
        }
        ExprKind::Match { scrutinee, arms } => Expr {
            kind: ExprKind::Match {
                scrutinee: Box::new(hygienic_expr(scrutinee, spec)),
                arms: arms.iter().map(|a| {
                    let bs = clash(&a.pattern);
                    let body = hygienic_expr(&a.body, spec);
                    ExprArm { pattern: rename_name(&a.pattern, &bs), body: rename_name(&body, &bs) }
                }).collect(),
            },
            span: e.span,
        },
        _ => e.map_children(&mut |c| hygienic_expr(c, spec)),
    }
}

fn hygienic_effect(e: &Effect, spec: &HashSet<String>) -> Effect {
    match e {
        Effect::Assign { target, value } => Effect::Assign { target: hygienic_expr(target, spec), value: hygienic_expr(value, spec) },
        Effect::Becomes { target, value } => Effect::Becomes { target: hygienic_expr(target, spec), value: hygienic_expr(value, spec) },
        Effect::Bare(x) => Effect::Bare(hygienic_expr(x, spec)),
        Effect::Every { binders, effect } => {
            let bs: Vec<String> = binders.iter().map(|b| b.name.text.clone()).filter(|b| spec.contains(b)).collect();
            let inner = rename_name_effect(&hygienic_effect(effect, spec), &bs);
            let binders = binders.iter().map(|b| if bs.contains(&b.name.text) { Param { name: Name { text: format!("{}'lib", b.name.text), span: b.name.span }, ty: b.ty.clone() } } else { b.clone() }).collect();
            Effect::Every { binders, effect: Box::new(inner) }
        }
        Effect::Match(m) => Effect::Match(Match {
            scrutinee: hygienic_expr(&m.scrutinee, spec),
            arms: m.arms.iter().map(|a| {
                let mut bs = Vec::new();
                binders_of(&a.pattern, &mut bs);
                bs.retain(|b| spec.contains(b));
                Arm { pattern: rename_name(&a.pattern, &bs), effects: a.effects.iter().map(|x| rename_name_effect(&hygienic_effect(x, spec), &bs)).collect() }
            }).collect(),
            span: m.span,
        }),
        Effect::Nothing(s) => Effect::Nothing(*s),
    }
}

/// `[b1, b2, b3] |> contains(x -> x == b)`, the list known when composing (a set of machines
/// given as `brokers := [world.b1, ...]`), written as `b == b1 or b == b2 or b == b3`: the same
/// test, without a function applied over the list at every step (the K1 slowdown, 2026-12-20).
fn known_membership(e: &Expr, all: &dyn Fn(&[String]) -> bool) -> Expr {
    let e = e.map_children(&mut |c| known_membership(c, all));
    // `xs |> contains(f)`, or `contains(f, xs)` once piped.
    let (test, list): (&Expr, &Expr) = match &e.kind {
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } => match &right.kind {
            ExprKind::Apply { function, args } if head_name(function) == Some("contains") && args.len() == 1 => (&args[0].value, &**left),
            _ => return e,
        },
        ExprKind::Apply { function, args } if head_name(function) == Some("contains") && args.len() == 2 => (&args[0].value, &args[1].value),
        _ => return e,
    };
    let ExprKind::ArmFn { pattern, body } = &test.kind else { return e };
    let ExprKind::Name(x) = &pattern.kind else { return e };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &body.kind else { return e };
    let other = match (&left.kind, &right.kind) {
        (ExprKind::Name(l), _) if l == x => right,
        (_, ExprKind::Name(r)) if r == x => left,
        _ => return e,
    };
    if names_in(other).contains(x) {
        return e;
    }
    let ExprKind::Apply { function: lf, args: items } = &list.kind else { return e };
    if head_name(lf) != Some("$list") || !items.iter().all(|i| matches!(i.value.kind, ExprKind::Name(_))) {
        return e;
    }
    let span = e.span;
    // Every value of the type: always a member.
    let names: Vec<String> = items.iter().filter_map(|i| match &i.value.kind { ExprKind::Name(n) => Some(n.clone()), _ => None }).collect();
    if all(&names) {
        return name_e("true", span);
    }
    items
        .iter()
        .map(|i| bin(BinaryOp::Eq, (**other).clone(), i.value.clone()))
        .reduce(|a, b| bin(BinaryOp::Or, a, b))
        .unwrap_or_else(|| name_e("false", span))
}

/// The ends of the intervals a claim bounds over the items of a sequence (D6): `xs |> all(c -> match c  k(.., s, .., h)
/// -> h <= s + n ...)`, where `xs` is a queue slot's `sent` (directly or through a contract parameter `map` names). Each
/// is the slot, the constructor, the end's place among its fields and its name.
fn interval_ends(e: &Expr, map: &HashMap<String, Expr>, out: &mut Vec<(String, String, usize, String)>) {
    if let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &e.kind {
        if let ExprKind::Apply { function, args } = &right.kind {
            if head_name(function) == Some("all") && args.len() == 1 {
                if let ExprKind::ArmFn { pattern, body } = &args[0].value.kind {
                    let xs = match &left.kind {
                        ExprKind::Name(n) => map.get(n).cloned().unwrap_or((**left).clone()),
                        _ => (**left).clone(),
                    };
                    if let (ExprKind::Field { target, field }, ExprKind::Name(c), ExprKind::Match { scrutinee, arms }) = (&xs.kind, &pattern.kind, &body.kind) {
                        if let (ExprKind::Name(q), ExprKind::Name(sc), "sent") = (&target.kind, &scrutinee.kind, field.as_str()) {
                            if sc == c {
                                for arm in arms {
                                    let (Some(ctor), fields) = (head_name(&arm.pattern), call_args(&arm.pattern)) else { continue };
                                    let names: Vec<Option<&str>> = fields.iter().map(|a| if let ExprKind::Name(n) = &a.value.kind { Some(n.as_str()) } else { None }).collect();
                                    let mut ends = Vec::new();
                                    upper_bounds(&arm.body, &mut ends);
                                    for (end, start) in ends {
                                        if let (Some(i), true) = (names.iter().position(|n| *n == Some(end.as_str())), names.contains(&Some(start.as_str()))) {
                                            out.push((q.clone(), ctor.to_string(), i, end));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for c in e.children() {
        interval_ends(c, map, out);
    }
}

/// `h <= s + n`, `h < s + n` or `h - s <= n`: the end `h` and the start `s`.
fn upper_bounds(e: &Expr, out: &mut Vec<(String, String)>) {
    if let ExprKind::Binary { op: BinaryOp::Le | BinaryOp::Lt, left, right } = &e.kind {
        let name = |x: &Expr| if let ExprKind::Name(n) = &x.kind { Some(n.clone()) } else { None };
        match (&left.kind, &right.kind) {
            (ExprKind::Name(h), ExprKind::Binary { op: BinaryOp::Add, left: a, right: b }) => {
                if let Some(s) = name(a).or_else(|| name(b)) {
                    out.push((h.clone(), s));
                }
            }
            (ExprKind::Binary { op: BinaryOp::Sub, left: a, right: b }, _) => {
                if let (Some(h), Some(s)) = (name(a), name(b)) {
                    out.push((h, s));
                }
            }
            _ => {}
        }
    }
    for c in e.children() {
        upper_bounds(c, out);
    }
}

/// The parameter an `on p.receive(...)` handler takes from.
fn receive_param(on: &Expr) -> Option<String> {
    let f = match &on.kind {
        ExprKind::Apply { function, .. } => function,
        _ => on,
    };
    match &f.kind {
        ExprKind::Field { target, field } if field == "receive" => match &target.kind {
            ExprKind::Name(p) => Some(p.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// Does `effects` send on parameter `p`?
fn sends_on(effects: &[Effect], p: &str) -> bool {
    effects.iter().any(|e| match e {
        Effect::Bare(x) => matches!(&x.kind, ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Field { target, field } if field == "send" && matches!(&target.kind, ExprKind::Name(n) if n == p))),
        Effect::Match(m) => m.arms.iter().any(|a| sends_on(&a.effects, p)),
        Effect::Every { effect, .. } => sends_on(std::slice::from_ref(&**effect), p),
        _ => false,
    })
}

/// Where action `a` sends `ctor(...)` on `q`: the expression in place `at`, and the names a handler's arm bound from what
/// it heard, with the parameter heard on.
fn sends_of(a: &Action, q: &str, ctor: &str, at: usize, out: &mut Vec<(Expr, Vec<(String, String)>)>) {
    let heard_on = a.on.as_ref().and_then(receive_param);
    let msg = a.on.as_ref().and_then(|o| call_args(o).first().and_then(|x| if let ExprKind::Name(n) = &x.value.kind { Some(n.clone()) } else { None }));
    fn walk(effects: &[Effect], q: &str, ctor: &str, at: usize, heard_on: &Option<String>, msg: &Option<String>, bound: &mut Vec<(String, String)>, out: &mut Vec<(Expr, Vec<(String, String)>)>) {
        for e in effects {
            match e {
                Effect::Bare(x) => {
                    if let ExprKind::Apply { function, args } = &x.kind {
                        if matches!(&function.kind, ExprKind::Field { target, field } if field == "send" && matches!(&target.kind, ExprKind::Name(n) if n == q)) {
                            if let Some(m) = args.first() {
                                if head_name(&m.value) == Some(ctor) {
                                    if let Some(v) = call_args(&m.value).get(at) {
                                        out.push((v.value.clone(), bound.clone()));
                                    }
                                }
                            }
                        }
                    }
                }
                Effect::Match(m) => {
                    let from_msg = matches!((&m.scrutinee.kind, msg), (ExprKind::Name(n), Some(x)) if n == x);
                    for arm in &m.arms {
                        let n = bound.len();
                        if let (true, Some(p)) = (from_msg, heard_on) {
                            for v in call_args(&arm.pattern) {
                                if let ExprKind::Name(x) = &v.value.kind {
                                    bound.push((x.clone(), p.clone()));
                                }
                            }
                        }
                        walk(&arm.effects, q, ctor, at, heard_on, msg, bound, out);
                        bound.truncate(n);
                    }
                }
                Effect::Every { effect, .. } => walk(std::slice::from_ref(&**effect), q, ctor, at, heard_on, msg, bound, out),
                _ => {}
            }
        }
    }
    walk(a.effects.as_deref().unwrap_or(&[]), q, ctor, at, &heard_on, &msg, &mut Vec::new(), out);
}

/// The parameters a value put in a message was heard on: a name a handler bound from what it heard, or a state the
/// component sets from one (one step back). Each with how, for the warning.
fn reading_sources(comp: &Component, put: &Expr, heard: &[(String, String)]) -> Vec<(String, String)> {
    let ExprKind::Name(v) = &put.kind else { return Vec::new() };
    if let Some((_, p)) = heard.iter().rev().find(|(x, _)| x == v) {
        return vec![(p.clone(), String::new())];
    }
    // A state the component keeps (a field placed in a store is written `store.name`).
    let is_state = comp.members.iter().any(|m| matches!(m, Member::State(s) if s.name.text == *v || s.name.text.ends_with(&format!(".{v}"))));
    if !is_state {
        return Vec::new();
    }
    let mut out = Vec::new();
    for a in comp.members.iter().filter_map(|m| if let Member::Action(a) = m { Some(a) } else { None }) {
        let heard_on = a.on.as_ref().and_then(receive_param);
        let msg = a.on.as_ref().and_then(|o| call_args(o).first().and_then(|x| if let ExprKind::Name(n) = &x.value.kind { Some(n.clone()) } else { None }));
        fn walk(effects: &[Effect], v: &str, heard_on: &Option<String>, msg: &Option<String>, bound: &mut Vec<String>, out: &mut Vec<(String, String)>) {
            for e in effects {
                match e {
                    Effect::Assign { target, value } => {
                        if let (ExprKind::Name(t), ExprKind::Name(w), Some(p)) = (&target.kind, &value.kind, heard_on) {
                            if t == v && bound.contains(w) {
                                out.push((p.clone(), format!(" (set from `{w}`, heard on `{p}`)")));
                            }
                        }
                    }
                    Effect::Match(m) => {
                        let from_msg = matches!((&m.scrutinee.kind, msg), (ExprKind::Name(n), Some(x)) if n == x);
                        for arm in &m.arms {
                            let n = bound.len();
                            if from_msg {
                                for x in call_args(&arm.pattern) {
                                    if let ExprKind::Name(x) = &x.value.kind {
                                        bound.push(x.clone());
                                    }
                                }
                            }
                            walk(&arm.effects, v, heard_on, msg, bound, out);
                            bound.truncate(n);
                        }
                    }
                    Effect::Every { effect, .. } => walk(std::slice::from_ref(&**effect), v, heard_on, msg, bound, out),
                    _ => {}
                }
            }
        }
        walk(a.effects.as_deref().unwrap_or(&[]), v, &heard_on, &msg, &mut Vec::new(), &mut out);
    }
    out.sort();
    out.dedup();
    out
}
