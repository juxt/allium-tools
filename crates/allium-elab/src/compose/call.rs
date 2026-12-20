//! Composition of the form of 2026-12-11: the world declared outside the component, a header
//! that is a telescope of typed parameters, state declared through the store that holds it, logs
//! typed by their messages, and a call-style deployment.
//!
//! ```text
//! component PaymentIntake(source : DurableLog, ack-point : AckPoint, ledger : RecordStore,
//!                         replies : AppendLog(Reply), dead-letters : AppendLog(source.Record))
//!   state ledger.answer(k : IdempotencyKey) : Answer? = none
//!   ...
//! deploy
//!   ledger-db = VolatileStore | DurableStore | TransactionalStore
//!   out       = payments-out | Outbox(ledger-db, payments-out)
//!   intake    = PaymentIntake(source: Kafka-3-7-1(...), ack-point: on-take | on-applied, ...)
//! end
//! ```
//!
//! The rules, each from the decisions of 2026-12-11 (allium-rnd `DECISIONS.md`):
//!
//! * **Parameters.** A parameter typed by a contract is bound to a provider instance: a named
//!   binding (`ledger-db`, shared by every argument that names it) or a call written in place
//!   (named after the parameter: `source`). A parameter typed by a sum (`ack-point : AckPoint`) is
//!   a design choice, a setting: fixed where the call gives one alternative, explored where it
//!   gives several (`on-take | on-applied`). A binding with alternatives is an axis of the design
//!   space; each point is one flat component.
//! * **A log** (`AppendLog`) keeps its contents: its history of appends, in order (PRIN-9). Each
//!   instance has one sequence of contents, shared by every view bound to it, so an observer of
//!   one log sees one order (and there is no order between two logs, PRIN-8). A component's
//!   append is a message its process has sent and the log has not yet taken (`unsent`): the log
//!   takes it by its own `append`, in the order sent, as a later step, and a restart of the
//!   process loses what it had not yet sent. So a write to a store and an append to a log are
//!   never atomic together (the store library).
//! * **An outbox** (a provider that is itself an `AppendLog` and takes a store and a log) keeps
//!   what is appended to it in its store, so the messages land with the same action's other
//!   writes to that store; a relay appends the first waiting message to the log, then marks it
//!   relayed, and a restart between the two relays it again (at least once).
//! * **A store**'s behaviour comes from its sealed model, read from its restart action: one that
//!   empties every slot (`held(s) := none`) loses what is placed there; one that drops pending
//!   writes (`pending(s) := none`) keeps only what had landed, each write landing by its own step;
//!   one that changes nothing keeps everything. A restart named `restarts` is the store's own
//!   (it stands alone); `process-restarts` happens when its user's process restarts.
//! * **The process.** The component instance is a process. Its restart (`intake.restarts`) takes
//!   down everything it was given that lives inside it: stores restarting with it, its consumer
//!   position in every log it requires (requiring a log gives the component its own consumer), the
//!   messages it had not yet sent, and the outbox relays it runs.
//! * **Matches** among an action's effects become one action per path through the arms, each
//!   with the arms' patterns as conditions; a match must cover every case.
//! * **The ownership rule.** A store instance given to two component instances that declare the
//!   same state through it is a second writer, and is reported.

use super::*;
use std::collections::{BTreeMap, HashMap, HashSet};

/// A log of one design, for the ledger: its contents, and the views bound to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogInstance {
    /// The instance: `payments-out`.
    pub name: String,
    pub provider: String,
    /// The state holding its contents: `payments-out.contents`.
    pub contents: String,
    /// The component's parameters whose messages end up here, each with its message type and
    /// the outbox it goes through, if any.
    pub views: Vec<(String, String, Option<String>)>,
    /// The states holding messages the design has committed to append here and the log has not
    /// yet taken: the process's unsent messages (`payments-out.unsent`), an outbox's waiting
    /// messages (`out.waiting`). A proof of a claim about the log reasons about these too
    /// (allium-elab src/pending.rs).
    pub queues: Vec<String>,
}

/// Text with the composition's generated wrappers taken off: `$payments-out:Reply(answered(t, a))`
/// reads `answered(t, a)` (the kind of message a log carrying several kinds holds).
pub fn shown(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find('$') {
        out.push_str(&rest[..i]);
        let after = &rest[i..];
        let Some(open) = after.find('(') else {
            out.push_str(after);
            return out;
        };
        let name = &after[..open];
        if !name.contains(':') || name.contains(' ') {
            out.push_str(&after[..1]);
            rest = &after[1..];
            continue;
        }
        // The wrapper's closing parenthesis.
        let mut depth = 0usize;
        let mut close = None;
        for (j, c) in after[open..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close = Some(open + j);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(close) = close else {
            out.push_str(after);
            return out;
        };
        out.push_str(&shown(&after[open + 1..close]));
        rest = &after[close + 1..];
    }
    out.push_str(rest);
    out
}

/// Is this spec written in the form of 2026-12-11 (a component with a header)?
pub fn is_call_form(spec: &Spec) -> bool {
    spec.items.iter().any(|i| matches!(i, Item::Component(c) if c.kind == ComponentKind::Component && c.params.is_some()))
}

fn named(text: &str, span: Span) -> TypeExpr {
    TypeExpr::named(nm(text, span))
}

fn field_e(target: &str, field: &str, span: Span) -> Expr {
    ex(ExprKind::Field { target: Box::new(name_e(target, span)), field: field.to_string() }, span)
}

pub(super) fn assign(target: Expr, value: Expr) -> Effect {
    Effect::Assign { target, value }
}

/// What a store's restart does to what is placed in it, from its sealed model.
#[derive(Clone, Debug, PartialEq, Eq)]
enum StoreKind {
    /// Every slot is emptied: what is placed there goes back to its start value.
    Empties,
    /// Pending writes are dropped; what had landed is kept. Each write lands by its own step.
    DropsPending { lands: String },
    /// Nothing changes.
    Keeps,
}

#[derive(Clone, Debug)]
struct Store {
    instance: String,
    provider: String,
    kind: StoreKind,
    /// The restart is the store's own (`restarts`: it stands alone), not its user's.
    own: bool,
    restart: String,
    placed: Vec<String>,
    /// Placeholders in its restart, read as no effect (never as code): every verdict whose run
    /// takes that restart rests on them (PRIN-11).
    placeholders: Vec<String>,
}

/// A provider instance of one design.
#[derive(Clone, Debug)]
struct Inst<'a> {
    provider: String,
    call: &'a Expr,
    /// For a provider with a header (an outbox): each parameter's instance.
    params: Vec<(String, String)>,
}

/// Where one view's messages go.
#[derive(Clone, Debug)]
struct View {
    /// The state a component's append adds to: the process's unsent messages for a log, an
    /// outbox's waiting messages.
    queue: String,
    /// The log instance whose contents a reader sees.
    log: String,
    message: String,
}

/// The order a sequence's messages stand in: a header's order index shared by the logs given
/// for it, or one log's own order.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Order {
    Index(String),
    Own(String),
}

impl Order {
    fn shown(&self, of: &str) -> String {
        match self {
            Order::Index(o) => format!("`{of}` in the order `{o}`"),
            Order::Own(p) => format!("`{p}` in an order of its own"),
        }
    }
}

/// A log instance: where views publish.
#[derive(Clone, Debug)]
struct Log {
    provider: String,
    /// The message types it carries, in the order first met.
    messages: Vec<String>,
    /// Its entry type: the one message type, or a generated sum with one alternative per type.
    entry: String,
}

impl Log {
    fn contents(name: &str) -> String {
        format!("{name}.contents")
    }

    /// The generated alternative that carries messages of type `message`, where the log carries
    /// several types.
    fn injection(&self, name: &str, message: &str) -> Option<String> {
        (self.messages.len() > 1).then(|| format!("${name}:{}", message.replace('.', "-")))
    }
}

/// An outbox instance: its store and its log.
#[derive(Clone, Debug)]
struct Outbox {
    store: String,
    log: String,
    provider: String,
}

/// One path through an action's matches.
#[derive(Clone, Debug, Default)]
struct Path {
    labels: Vec<String>,
    guards: Vec<Expr>,
    effects: Vec<Effect>,
    placeholders: Vec<String>,
}

/// A deployment binding's name and its alternatives.
struct Binding<'a> {
    name: &'a Name,
    alternatives: &'a [Expr],
    span: Span,
}

pub fn compose(spec: &Spec, libs: &[LibraryFile]) -> Result<Vec<Composition>, Errs> {
    let mut errors = Vec::new();
    let lib = Lib::new(spec, libs, &mut errors);
    // Contracts are the public API (2026-12-11): what relies on a private item is refused, and a
    // contract states only what an outsider can observe.
    errors.extend(contracts::privacy_errors(spec, &lib));
    let mut known: Vec<(&String, &(&Component, usize))> = lib.contracts.iter().collect();
    known.sort_by_key(|(n, (_, i))| (*i, (*n).clone()));
    for (_, (k, i)) in known {
        // What the contracts it extends declare (their views, actions, types) is its own too,
        // read through the name it gives them (`c.delivered`, S-11), at any depth.
        let mut inherited = HashSet::new();
        let mut todo: Vec<&str> = k.extends.iter().map(|x| x.text.as_str()).collect();
        let mut seen: HashSet<&str> = HashSet::new();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some((e, _)) = lib.contracts.get(x) {
                inherited.extend(contracts::declared_names(&e.members));
                todo.extend(e.extends.iter().map(|y| y.text.as_str()));
            }
        }
        errors.extend(contracts::prin9_errors(k, &contracts::world_names(lib.specs[*i]), &inherited));
    }
    let designed: Vec<&Component> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component && c.params.is_some() => Some(c),
            _ => None,
        })
        .collect();
    let [comp] = designed.as_slice() else {
        errors.push(ElabError::at(Span::default(), None, "the spec must hold exactly one component with a header (the one being designed)"));
        return Err(errors);
    };
    let comp: &Component = comp;
    // `satisfies` binds each contract's parameters to the component's own.
    let satisfied = contracts::satisfied(comp, &lib).unwrap_or_else(|e| {
        errors.extend(e);
        Vec::new()
    });
    for i in &spec.items {
        if let Item::Component(c) = i {
            if c.kind == ComponentKind::Component && c.params.is_none() && c.extends.is_empty() {
                errors.push(err(c.span, &format!("component `{}`", c.name.text), "a component in the spec has a header (the one being designed) or extends a provider; providers come from libraries"));
            }
            if !c.extends.is_empty() {
                errors.extend(extension_errors(c, &lib));
            }
        }
    }
    let deploys: Vec<&Deploy> = spec.items.iter().filter_map(|i| match i { Item::Deploy(d) => Some(d), _ => None }).collect();
    let [deploy] = deploys.as_slice() else {
        errors.push(err(comp.span, &format!("component `{}`", comp.name.text), "the spec needs exactly one `deploy` binding the component's parameters"));
        return Err(errors);
    };
    let mut binds: Vec<Binding> = Vec::new();
    let mut notes = Vec::new();
    for m in &deploy.members {
        match m {
            DeployMember::Binding(b) => {
                if b.names.len() != 1 {
                    errors.push(err(b.span, "the deployment", "a call-style deployment binds one name at a time"));
                    continue;
                }
                binds.push(Binding { name: &b.names[0], alternatives: &b.alternatives, span: b.span });
            }
            DeployMember::Placeholder(p) => notes.push((NoteKind::NotYetExpressible, p.span, format!("<placeholder: {}>", p.text))),
            DeployMember::Claim(c) => notes.push((NoteKind::NotElaborated, c.span, format!(
                "guarantee `{}` at the deployment: read for what it relies on (nothing private), not yet checked",
                c.name.text
            ))),
        }
    }
    // The calls of the designed component.
    let calls: Vec<&Binding> = binds
        .iter()
        .filter(|b| b.alternatives.iter().any(|a| head_name(a) == Some(comp.name.text.as_str())))
        .collect();
    let Some(call) = calls.first() else {
        errors.push(err(deploy.span, "the deployment", format!("the deployment does not call `{}`", comp.name.text)));
        return Err(errors);
    };
    if call.alternatives.len() != 1 {
        errors.push(err(call.span, "the deployment", format!("`{}` has alternatives; give the design choices as alternatives of its arguments", call.name.text)));
    }
    errors.extend(ownership(comp, &calls, &binds));
    if calls.len() > 1 && errors.is_empty() {
        errors.push(err(calls[1].span, "the deployment", format!("`{}` is called twice; one instance of the designed component is explored for now", comp.name.text)));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    // The design space: every binding the call reaches with more than one alternative.
    let mut reached = Vec::new();
    reach(&call.alternatives[0], &binds, &mut reached);
    let axes: Vec<usize> = (0..binds.len()).filter(|i| reached.contains(&binds[*i].name.text) && binds[*i].alternatives.len() > 1).collect();
    let mut points: Vec<Vec<(usize, usize)>> = vec![vec![]];
    for &i in &axes {
        let n = binds[i].alternatives.len();
        points = points.iter().flat_map(|p| (0..n).map(move |j| { let mut q = p.clone(); q.push((i, j)); q })).collect();
    }
    let mut out = Vec::new();
    for point in &points {
        let mut d = Design::new(spec, comp, &lib, &binds, call, point, &satisfied);
        d.f.notes.extend(notes.iter().cloned());
        d.run();
        if !d.f.errors.is_empty() {
            errors.extend(d.f.errors);
            break;
        }
        out.push(d.finish());
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(out)
}

/// The bindings an expression reaches, through names and call arguments.
fn reach(e: &Expr, binds: &[Binding], out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Name(n) => {
            if let Some(b) = binds.iter().find(|b| &b.name.text == n) {
                if !out.contains(n) {
                    out.push(n.clone());
                    for a in b.alternatives {
                        reach(a, binds, out);
                    }
                }
            }
        }
        ExprKind::Apply { args, .. } => {
            for a in args {
                reach(&a.value, binds, out);
            }
        }
        ExprKind::Choice(alts) => {
            for a in alts {
                reach(a, binds, out);
            }
        }
        _ => {}
    }
}

/// The ownership rule (2026-12-11): a store instance given to two calls whose component declares
/// state through it is a second writer of that state.
fn ownership(comp: &Component, calls: &[&Binding], binds: &[Binding]) -> Errs {
    let mut errors = Vec::new();
    // The store parameters through which the component declares state, and what it declares.
    let mut through: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for m in &comp.members {
        if let Member::State(s) = m {
            if let Some(st) = &s.store {
                through.entry(st.text.clone()).or_default().push(s.name.text.clone());
            }
        }
    }
    // Which named store each call gives to each such parameter.
    let mut writers: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
    for c in calls {
        for a in call_args(&c.alternatives[0]) {
            let (Some(l), ExprKind::Name(n)) = (&a.label, &a.value.kind) else { continue };
            let Some(states) = through.get(l) else { continue };
            if binds.iter().any(|b| &b.name.text == n) {
                writers.entry(n.clone()).or_default().push((c.name.text.clone(), states.clone()));
            }
        }
    }
    for (store, ws) in writers {
        if ws.len() > 1 {
            let who: Vec<String> = ws.iter().map(|(c, _)| format!("`{c}`")).collect();
            let states: BTreeSet<&String> = ws.iter().flat_map(|(_, s)| s).collect();
            errors.push(err(
                calls[1].span,
                "the deployment",
                format!(
                    "`{store}` is given to {}, which each write {} through it: a second writer (ownership rule, 2026-12-11: a component is the sole writer of the state it declares unless the deployment shares it)",
                    crate::system::and_list(&who),
                    crate::system::and_list(&states.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>())
                ),
            ));
        }
    }
    errors
}

/// An extension only adds (SEAL-2, 2026-12-11): a member whose name the extended component
/// already has is an override, and two extended components that share a name clash.
fn extension_errors(c: &Component, lib: &Lib) -> Errs {
    let decl = format!("component `{}`", c.name.text);
    let mut errors = Vec::new();
    let mut seen: HashMap<String, String> = HashMap::new();
    for x in &c.extends {
        let Some((pc, _)) = lib.providers.get(&x.text).or_else(|| lib.contracts.get(&x.text)) else {
            errors.push(err(x.span, &decl, format!("`{}` extends `{}`, which no loaded library declares (the libraries loaded know {})", c.name.text, x.text, lib.known())));
            continue;
        };
        let mut names: Vec<String> = published_names(pc);
        for s in &pc.satisfies {
            if let Some((k, _)) = lib.contracts.get(&s.name.text) {
                names.extend(published_names(k));
            }
        }
        for n in names {
            if let Some(prev) = seen.insert(n.clone(), x.text.clone()) {
                if prev != x.text {
                    errors.push(err(x.span, &decl, format!("`{n}` is declared by both `{prev}` and `{}`, which `{}` extends: a name clash", x.text, c.name.text)));
                }
            }
        }
    }
    for m in &c.members {
        let name = match m {
            Member::Action(a) => &a.name,
            Member::State(s) => &s.name,
            Member::Claim(k) => &k.name,
            Member::Given(g) => &g.name,
            Member::Type(t) => &t.name,
            Member::Entity(e) => &e.name,
            _ => continue,
        };
        if let Some(from) = seen.get(&name.text) {
            errors.push(err(
                name.span,
                &decl,
                format!("`{}` is already declared by `{from}`: an extension only adds (SEAL-2), so redefining it is an override; a library spec that is wrong is corrected upstream", name.text),
            ));
        }
    }
    errors
}

/// What a component publishes by name: its actions, guarantees and declarations (its sealed
/// state is hidden, SEAL-1, but its name still clashes).
pub(crate) fn published_names(c: &Component) -> Vec<String> {
    c.members
        .iter()
        .filter_map(|m| match m {
            Member::Action(a) => Some(a.name.text.clone()),
            Member::Claim(k) => Some(k.name.text.clone()),
            Member::State(s) => Some(s.name.text.clone()),
            Member::Given(g) => Some(g.name.text.clone()),
            Member::Type(t) => Some(t.name.text.clone()),
            Member::Entity(e) => Some(e.name.text.clone()),
            _ => None,
        })
        .collect()
}

/// One point of the design space, being flattened.
struct Design<'a> {
    f: Flattener<'a>,
    spec: &'a Spec,
    comp: &'a Component,
    lib: &'a Lib<'a>,
    binds: &'a [Binding<'a>],
    call: &'a Binding<'a>,
    point: &'a [(usize, usize)],
    /// The component instance: the call's binding (`intake`).
    process: String,
    instances: BTreeMap<String, Inst<'a>>,
    /// Each sum the world declares, by name, and each constructor's sum.
    sums: HashMap<String, Vec<Alternative>>,
    ctor_sum: HashMap<String, String>,
    /// Parameters bound to a durable log (each with its own consumer).
    record_logs: Vec<String>,
    /// Store parameter → instance.
    store_params: HashMap<String, String>,
    stores: Vec<Store>,
    views: HashMap<String, View>,
    /// Each log parameter's order index: the header's `Order` parameter it names
    /// (`replies : AppendLog(Reply, order)`), or none (a log in an order of its own).
    view_orders: HashMap<String, Option<String>>,
    /// The header's `Order` parameters (read from the logs bound, never passed).
    order_params: Vec<String>,
    logs: BTreeMap<String, Log>,
    outboxes: BTreeMap<String, Outbox>,
    /// Types the setting parameters declare (their sums are declared as settings).
    setting_types: HashSet<String>,
    choice: Vec<(String, String)>,
    /// Steps of the process restart.
    restart_effects: Vec<Effect>,
    restart_parts: Vec<String>,
    /// Placeholders in the stores' restarts that the process restart takes.
    restart_placeholders: Vec<String>,
    claim_texts: HashMap<String, String>,
    /// The contracts the component satisfies, their parameters bound to its own.
    satisfied: &'a [contracts::Satisfied<'a>],
    /// The proofs that satisfy `Invariant` for the component, and the promises linked to them.
    proofs: Vec<crate::invariant::ProofSpec>,
    links: Vec<crate::invariant::LinkSpec>,
}

impl<'a> Design<'a> {
    fn new(
        spec: &'a Spec,
        comp: &'a Component,
        lib: &'a Lib<'a>,
        binds: &'a [Binding<'a>],
        call: &'a Binding<'a>,
        point: &'a [(usize, usize)],
        satisfied: &'a [contracts::Satisfied<'a>],
    ) -> Design<'a> {
        let mut sums = HashMap::new();
        let mut ctor_sum = HashMap::new();
        for i in &spec.items {
            if let Item::Member(Member::Type(t)) = i {
                if let Some(TypeDef::Sum(alts)) = &t.definition {
                    for a in alts {
                        ctor_sum.insert(a.name.text.clone(), t.name.text.clone());
                    }
                    sums.insert(t.name.text.clone(), alts.clone());
                }
            }
        }
        let mut f = Flattener::new(spec, comp, lib, &[], &[], &[]);
        f.boundaries = comp
            .header()
            .iter()
            .filter(|p| p.ty.as_ref().is_some_and(|t| lib.contracts.contains_key(&t.name.text)))
            .map(|p| p.name.text.clone())
            .collect();
        let choice = point
            .iter()
            .map(|(i, j)| (binds[*i].name.text.clone(), head_name(&binds[*i].alternatives[*j]).unwrap_or("?").to_string()))
            .collect();
        Design {
            f,
            spec,
            comp,
            lib,
            binds,
            call,
            point,
            process: call.name.text.clone(),
            instances: BTreeMap::new(),
            sums,
            ctor_sum,
            record_logs: Vec::new(),
            store_params: HashMap::new(),
            stores: Vec::new(),
            views: HashMap::new(),
            view_orders: HashMap::new(),
            order_params: Vec::new(),
            logs: BTreeMap::new(),
            outboxes: BTreeMap::new(),
            setting_types: HashSet::new(),
            choice,
            restart_effects: Vec::new(),
            restart_parts: Vec::new(),
            restart_placeholders: Vec::new(),
            claim_texts: HashMap::new(),
            satisfied,
            proofs: Vec::new(),
            links: Vec::new(),
        }
    }

    fn error(&mut self, span: Span, decl: &str, msg: impl Into<String>) {
        self.f.errors.push(err(span, decl, msg));
    }

    fn note(&mut self, kind: NoteKind, span: Span, text: impl Into<String>) {
        self.f.note(kind, span, text);
    }

    fn finish(self) -> Composition {
        let mut c = self.f.finish();
        c.choice = self.choice;
        c.strict_types = true;
        c.claim_texts = self.claim_texts;
        c.contracts = self.satisfied.iter().map(|s| s.contract.name.text.clone()).collect();
        c.proofs = self.proofs.clone();
        c.links = self.links.clone();
        c.logs = self
            .logs
            .iter()
            .map(|(name, l)| LogInstance {
                name: name.clone(),
                provider: l.provider.clone(),
                contents: Log::contents(name),
                views: self
                    .views
                    .iter()
                    .filter(|(_, v)| &v.log == name)
                    .map(|(p, v)| (p.clone(), v.message.clone(), self.outboxes.keys().find(|o| v.queue.starts_with(&format!("{o}."))).cloned()))
                    .collect(),
                queues: {
                    let mut q: Vec<String> = self.views.values().filter(|v| &v.log == name).map(|v| v.queue.clone()).collect();
                    q.sort();
                    q.dedup();
                    q
                },
            })
            .collect();
        c
    }

    /// The alternative this point chooses for a binding.
    fn chosen(&self, b: usize) -> &'a Expr {
        let j = self.point.iter().find(|(i, _)| *i == b).map(|(_, j)| *j).unwrap_or(0);
        &self.binds[b].alternatives[j]
    }

    fn run(&mut self) {
        self.parameters();
        if !self.f.errors.is_empty() {
            return;
        }
        self.world();
        self.consumers();
        self.component_members();
        self.proof_members();
        if !self.f.errors.is_empty() {
            return;
        }
        // Logs before stores: an outbox's waiting messages are placed in its store.
        self.log_steps();
        self.store_steps();
        self.f.provider_actions();
        self.process_restart();
        self.library_notes();
        self.f.library_placeholders();
    }

    // ---- Parameters and instances ---------------------------------------------------------

    /// The instance an argument resolves to, named after the binding (or `default`, for a call
    /// written in place).
    fn resolve(&mut self, e: &'a Expr, default: &str) -> Option<String> {
        let decl = "the deployment";
        if let ExprKind::Name(n) = &e.kind {
            if let Some(i) = self.binds.iter().position(|b| &b.name.text == n) {
                let alt = self.chosen(i);
                let name = self.binds[i].name.text.clone();
                return self.resolve_alternative(alt, &name);
            }
        }
        let Some(p) = head_name(e) else {
            self.error(e.span, decl, format!("expected a provider or a binding, found `{}`", printer::expr(e)));
            return None;
        };
        if !self.lib.providers.contains_key(p) {
            self.error(e.span, decl, format!("unknown provider `{p}` (the libraries loaded know {})", self.lib.known()));
            return None;
        }
        self.resolve_alternative(e, default)
    }

    fn resolve_alternative(&mut self, alt: &'a Expr, name: &str) -> Option<String> {
        if let ExprKind::Name(n) = &alt.kind {
            if self.binds.iter().any(|b| &b.name.text == n) {
                return self.resolve(alt, n);
            }
        }
        if self.instances.contains_key(name) {
            return Some(name.to_string());
        }
        let p = head_name(alt)?.to_string();
        let Some((pc, _)) = self.lib.providers.get(&p).copied() else {
            self.error(alt.span, "the deployment", format!("unknown provider `{p}` (the libraries loaded know {})", self.lib.known()));
            return None;
        };
        let mut params = Vec::new();
        if let Some(header) = &pc.params {
            let args = call_args(alt);
            if args.len() != header.len() {
                self.error(alt.span, "the deployment", format!("`{p}` takes {} argument(s), found {}", header.len(), args.len()));
                return None;
            }
            for (hp, a) in header.iter().zip(args) {
                let inst = self.resolve(&a.value, &format!("{name}.{}", hp.name.text))?;
                params.push((hp.name.text.clone(), inst));
            }
        }
        self.instances.insert(name.to_string(), Inst { provider: p, call: alt, params });
        Some(name.to_string())
    }

    /// Does provider `p` satisfy contract `c`?
    fn satisfies(&self, p: &str, c: &str) -> bool {
        self.lib.providers.get(p).is_some_and(|(pc, _)| pc.name.text == c || pc.satisfies.iter().any(|s| s.name.text == c))
    }

    fn parameters(&mut self) {
        let comp = self.comp;
        let cdecl = format!("component `{}`", comp.name.text);
        let call = &self.call.alternatives[0];
        let args = call_args(call);
        for a in &args {
            match &a.label {
                None => self.error(a.value.span, "the deployment", format!("give `{}`'s arguments by parameter name (`source: ...`)", comp.name.text)),
                Some(l) if !comp.header().iter().any(|p| &p.name.text == l) => {
                    self.error(a.value.span, "the deployment", format!("`{}` has no parameter `{l}`", comp.name.text))
                }
                _ => {}
            }
        }
        for p in comp.header() {
            let Some(ty) = &p.ty else {
                self.error(p.name.span, &cdecl, format!("the parameter `{}` needs a type", p.name.text));
                continue;
            };
            // An order index (`order : Order`): read from the logs bound, never passed.
            if self.is_order_type(&ty.name.text) {
                if let Some(arg) = args.iter().find(|a| a.label.as_deref() == Some(p.name.text.as_str())) {
                    self.error(arg.value.span, "the deployment", format!(
                        "`{}` is not passed: it is the order the logs given for it share, read from them (`order` is inferred at the call)",
                        p.name.text
                    ));
                }
                self.order_params.push(p.name.text.clone());
                continue;
            }
            let Some(arg) = args.iter().find(|a| a.label.as_deref() == Some(p.name.text.as_str())) else {
                self.error(call.span, "the deployment", format!("`{}` needs `{}`", comp.name.text, p.name.text));
                continue;
            };
            let arg: &'a Expr = &arg.value;
            let pname = p.name.text.clone();
            // A design choice: a sum declared in the world.
            if let Some(alts) = self.sums.get(&ty.name.text).cloned() {
                self.setting(p, ty, &alts, arg);
                continue;
            }
            let Some((contract, _)) = self.lib.contracts.get(&ty.name.text).copied() else {
                self.error(ty.span, &cdecl, format!("unknown type `{}` for the parameter `{pname}`: a contract from a library, or a sum declared in the world (PRIN-1)", ty.name.text));
                continue;
            };
            let Some(inst) = self.resolve(arg, &pname) else { continue };
            let provider = self.instances[&inst].provider.clone();
            if !self.satisfies(&provider, &contract.name.text) {
                self.error(arg.span, "the deployment", format!("`{provider}` does not satisfy `{}`, which `{pname}` requires", contract.name.text));
                continue;
            }
            match contract.name.text.as_str() {
                "DurableLog" => {
                    if inst != pname {
                        self.note(NoteKind::Assumed, arg.span, format!("`{pname}` is bound to the instance `{inst}`; its declarations are named through `{pname}`"));
                    }
                    let call_e = self.instances[&inst].call;
                    self.f.provider(&pname, call_e, ty);
                    self.record_logs.push(pname);
                }
                "RecordStore" => {
                    self.store_params.insert(pname, inst);
                }
                "AppendLog" => {
                    let Some(message) = ty.args.first().map(printer::expr) else {
                        self.error(ty.span, &cdecl, format!("`{pname} : AppendLog` needs the type of message the log carries: `AppendLog(Reply)`"));
                        continue;
                    };
                    let order = match ty.args.get(1).map(|a| &a.kind) {
                        None => None,
                        Some(ExprKind::Name(o)) if self.order_params.contains(o) => Some(o.clone()),
                        Some(_) => {
                            self.error(ty.args[1].span, &cdecl, format!(
                                "the order of `{pname}` is an `Order` parameter declared earlier in the header (`order : Order`, then `AppendLog(Reply, order)`); found `{}`",
                                printer::expr(&ty.args[1])
                            ));
                            continue;
                        }
                    };
                    self.view_orders.insert(pname.clone(), order);
                    self.view(&pname, &inst, &message, arg.span);
                }
                other => self.error(ty.span, &cdecl, format!("a parameter of contract `{other}` is not yet supported")),
            }
        }
        self.shared_orders(call);
        // Stores: one per instance a store parameter or an outbox names.
        let mut store_insts: Vec<String> = self.store_params.values().cloned().collect();
        store_insts.extend(self.outboxes.values().map(|o| o.store.clone()));
        store_insts.sort();
        store_insts.dedup();
        for s in store_insts {
            self.store(&s);
        }
    }

    /// Is `t` the type of a log's order index (`Order`, the type of `AppendLog`'s second
    /// parameter in the log library)?
    fn is_order_type(&self, t: &str) -> bool {
        self.lib.contracts.get("AppendLog").is_some_and(|(c, _)| c.header().iter().skip(1).any(|p| p.ty.as_ref().is_some_and(|ty| ty.name.text == t)))
    }

    /// Logs that share an order index must be bound to logs in one order: here, one log (PRIN-8).
    fn shared_orders(&mut self, call: &Expr) {
        let comp = self.comp;
        for o in self.order_params.clone() {
            let mut sharing: Vec<(String, String)> = comp
                .header()
                .iter()
                .filter(|p| self.view_orders.get(&p.name.text).is_some_and(|x| x.as_deref() == Some(o.as_str())))
                .filter_map(|p| self.views.get(&p.name.text).map(|v| (p.name.text.clone(), v.log.clone())))
                .collect();
            sharing.dedup();
            let mut logs: Vec<&String> = sharing.iter().map(|(_, l)| l).collect();
            logs.sort();
            logs.dedup();
            if logs.len() > 1 {
                let bound = sharing.iter().map(|(p, l)| format!("`{p}` to `{l}`")).collect::<Vec<_>>();
                let params = sharing.iter().map(|(p, _)| format!("`{p}`")).collect::<Vec<_>>();
                let span = call_args(call).iter().find(|a| a.label.as_deref() == Some(sharing[1].0.as_str())).map(|a| a.value.span).unwrap_or(call.span);
                self.error(span, "the deployment", format!(
                    "{} share the order `{o}` in `{}`'s header, so they must be bound to logs in one order; here {} binds {}, logs with no order between them (PRIN-8: there is no global order, so which came first is not something an observer of the two can see)",
                    crate::system::and_list(&params),
                    comp.name.text,
                    self.process,
                    crate::system::and_list(&bound)
                ));
            }
        }
    }

    /// `ack-point : AckPoint`, given `on-take | on-applied`: a setting.
    fn setting(&mut self, p: &Param, ty: &TypeExpr, alts: &[Alternative], arg: &Expr) {
        let given: Vec<&Expr> = match &arg.kind {
            ExprKind::Choice(xs) => xs.iter().collect(),
            _ => vec![arg],
        };
        for g in &given {
            let n = printer::expr(g);
            if !alts.iter().any(|a| a.name.text == n) {
                self.error(g.span, "the deployment", format!("`{n}` is not an alternative of `{}` ({})", ty.name.text, alts.iter().map(|a| a.name.text.as_str()).collect::<Vec<_>>().join(" | ")));
                return;
            }
        }
        if given.len() == 1 {
            self.f.pinned.push((p.name.text.clone(), printer::expr(given[0])));
        } else if given.len() < alts.len() {
            self.error(arg.span, "the deployment", format!("exploring only some alternatives of `{}` is not yet supported; give one, or all", ty.name.text));
            return;
        }
        self.setting_types.insert(ty.name.text.clone());
        self.f.members.push(Member::Setting(Setting { name: p.name.clone(), ty: ty.clone(), alternatives: alts.to_vec(), span: p.name.span }));
    }

    /// A log view: the parameter `param`, bound to `inst`, carrying `message`.
    fn view(&mut self, param: &str, inst: &str, message: &str, span: Span) {
        let i = self.instances[inst].clone();
        let pc = self.lib.providers[&i.provider].0;
        // An outbox: a provider that is itself a log, with a store and a log of its own.
        if pc.params.is_some() {
            let header = pc.header();
            let store = header.iter().position(|h| h.ty.as_ref().is_some_and(|t| t.name.text == "RecordStore"));
            let log = header.iter().position(|h| h.ty.as_ref().is_some_and(|t| t.name.text == "AppendLog"));
            let (Some(s), Some(l)) = (store, log) else {
                self.error(span, "the deployment", format!("`{}` takes parameters but is not read as an outbox (a store and a log); not yet supported", i.provider));
                return;
            };
            let (store, log) = (i.params[s].1.clone(), i.params[l].1.clone());
            let target = self.instances[&log].clone();
            if self.lib.providers[&target.provider].0.params.is_some() {
                self.error(span, "the deployment", format!("an outbox relaying into another outbox (`{log}`) is not yet supported"));
                return;
            }
            self.outboxes.entry(inst.to_string()).or_insert(Outbox { store, log: log.clone(), provider: i.provider.clone() });
            self.carry(&log, &target.provider, message);
            self.views.insert(param.to_string(), View { queue: format!("{inst}.waiting"), log, message: message.to_string() });
            return;
        }
        self.carry(inst, &i.provider, message);
        self.views.insert(param.to_string(), View { queue: format!("{inst}.unsent"), log: inst.to_string(), message: message.to_string() });
    }

    fn carry(&mut self, log: &str, provider: &str, message: &str) {
        let l = self.logs.entry(log.to_string()).or_insert(Log { provider: provider.to_string(), messages: Vec::new(), entry: String::new() });
        if !l.messages.iter().any(|m| m == message) {
            l.messages.push(message.to_string());
        }
    }

    // ---- Stores ---------------------------------------------------------------------------

    /// Read a store's behaviour from its sealed model's restart.
    fn store(&mut self, inst: &str) {
        let provider = self.instances[inst].provider.clone();
        let pc = self.lib.providers[&provider].0;
        let decl = format!("component `{provider}`");
        let restarts: Vec<&Action> = pc.members.iter().filter_map(|m| match m { Member::Action(a) if a.name.text == "restarts" || a.name.text == "process-restarts" => Some(a), _ => None }).collect();
        let [restart] = restarts.as_slice() else {
            self.error(pc.span, &decl, format!("`{provider}` is used as a store but has no single `restarts` or `process-restarts` action, so the tool cannot tell what a restart does to what is placed in it"));
            return;
        };
        let mut effects = Vec::new();
        let mut placeholders = Vec::new();
        for e in restart.effect_list() {
            match e {
                // A placeholder is text the author marked as not yet a construct: never read as
                // code. It is read as no effect, and every verdict resting on it lists it.
                Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                    self.note(NoteKind::NotYetExpressible, *span, format!("in `{provider}` `{}`: `<placeholder: {t}>` is read as no effect; every verdict whose run takes it rests on it", restart.name.text));
                    placeholders.push(t.clone());
                }
                Effect::Nothing(_) => {}
                other => effects.push(other.clone()),
            }
        }
        let target = |e: &Effect| -> Option<(String, String)> {
            let Effect::Every { effect, .. } = e else { return None };
            let (Effect::Assign { target, value } | Effect::Becomes { target, value }) = &**effect else { return None };
            Some((head_name(target)?.to_string(), printer::expr(value)))
        };
        let kind = match effects.as_slice() {
            [] => StoreKind::Keeps,
            [e] => match target(e) {
                Some((s, v)) if v == "none" && s == "held" => StoreKind::Empties,
                Some((s, v)) if v == "none" && s == "pending" => {
                    // The landing action: the one that moves a pending write to `landed`.
                    let lands = pc.members.iter().find_map(|m| match m {
                        Member::Action(a) if a.effect_list().iter().any(|x| matches!(x, Effect::Assign { target, .. } if head_name(target) == Some("landed"))) => Some(a.name.text.clone()),
                        _ => None,
                    });
                    match lands {
                        Some(lands) => StoreKind::DropsPending { lands },
                        None => {
                            self.error(pc.span, &decl, format!("`{provider}` drops pending writes on a restart but has no action that lands one (`landed(s) := ...`)"));
                            return;
                        }
                    }
                }
                _ => {
                    self.error(restart.span, &decl, "the tool reads a store's restart as emptying every slot (`every s. held(s) := none`), dropping pending writes (`every s. pending(s) := none`), or changing nothing");
                    return;
                }
            },
            _ => {
                self.error(restart.span, &decl, "the tool reads a store's restart as one effect on every slot, or none");
                return;
            }
        };
        let own = restart.name.text == "restarts";
        for c in published_guarantees(pc, self.lib, "RecordStore") {
            let text = c.body.as_ref().map(printer::expr).unwrap_or_default();
            self.note(NoteKind::NotElaborated, c.span, format!(
                "guarantee `{}` of `{provider}` (bound to `{inst}`) : {text}: published in words; the tool runs the sealed model instead (each action's writes to it are one step{})",
                c.name.text,
                if matches!(kind, StoreKind::DropsPending { .. }) { ", landing one write at a time" } else { "" }
            ));
        }
        self.f.providers.push(ProviderUse {
            local: false,
            binding: inst.to_string(),
            provider: provider.clone(),
            library: self.lib.version_of(&provider),
            contract: pc.satisfies.first().map(|s| s.name.text.clone()),
            role: format!("store `{inst}`"),
            holds_state: true,
        });
        self.stores.push(Store { instance: inst.to_string(), provider, kind, own, restart: restart.name.text.clone(), placed: Vec::new(), placeholders });
    }

    /// The pure definition `f`: the component's own, or one declared outside it.
    fn definition(&self, f: &str) -> Option<&'a Definition> {
        let own = self.comp.members.iter();
        let world = self.spec.items.iter().filter_map(|i| match i {
            Item::Member(m) => Some(m),
            _ => None,
        });
        own.chain(world).find_map(|m| match m {
            Member::Definition(d) if d.name.text == f => Some(d),
            _ => None,
        })
    }

    fn store_of(&self, inst: &str) -> Option<usize> {
        self.stores.iter().position(|s| s.instance == inst)
    }

    // ---- The world and the component ------------------------------------------------------

    fn world(&mut self) {
        for i in &self.spec.items {
            if let Item::Member(m) = i {
                if matches!(m, Member::Type(t) if self.setting_types.contains(&t.name.text)) {
                    continue;
                }
                match m {
                    Member::Given(g) if g.where_clause.as_ref().is_some_and(|w| !quantifies(w)) => self.error(
                        g.where_clause.as_ref().map_or(g.span, |w| w.span),
                        &format!("given `{}`", g.name.text),
                        format!(
                            "a condition on one value of `{}` is a filter on its type (2026-12-11): `given {}{} : {} |> filter(v -> ...)`; `where` is kept for a condition across values (`where U |> all(u -> ...)`)",
                            g.name.text,
                            g.name.text,
                            crate::elab::params_text(g.params.as_deref()),
                            printer::type_expr(&g.result)
                        ),
                    ),
                    Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_) => self.f.members.push(m.clone()),
                    // A scope is configuration for the explorer, read by it (2026-12-11).
                    Member::Definition(d) if is_scope_value(&d.body, self.spec) => {}
                    Member::Definition(d) => {
                        let decl = format!("definition `{}`", d.name.text);
                        match self.sequences_in(&d.body, &decl) {
                            Ok(body) => self.f.members.push(Member::Definition(Definition { body, ..d.clone() })),
                            Err(e) => self.f.errors.push(e),
                        }
                    }
                    // Read with the proofs (`Design::proof_members`).
                    Member::Link(_) => {}
                    // A named assumption of the world (core forms Q10).
                    Member::Claim(k) if k.kind == ClaimKind::Asserts && k.body.is_some() => self.f.members.extend(assumption_given(k)),
                    other => self.error(Span::default(), "the world", format!("`{}` belongs inside a component", printer_member_kind(other))),
                }
            }
        }
    }

    /// Requiring a durable log gives the component its own consumer of it (2026-12-11): a given
    /// the composition declares, `source.me`.
    fn consumers(&mut self) {
        for p in self.record_logs.clone() {
            let span = self.comp.span;
            self.f.members.push(Member::Given(Given { name: nm(&format!("{p}.me"), span), params: None, result: named(&format!("{p}.Consumer"), span), narrowed: Vec::new(), where_clause: None, fact: None, span }));
            self.note(NoteKind::Assumed, span, format!(
                "`{p}.me` is `{}`'s own consumer of `{p}` (requiring a log gives the component its own consumer's view, 2026-12-11): `{p}.hand(r)` reads `{p}.hand({p}.me, r)`, and it restarts with `{}`",
                self.comp.name.text, self.process
            ));
            // The component's own consumer restarts only with its process.
            let restart = format!("{p}.consumer-restarts");
            self.f.extra_parts.push((restart, vec![name_e(&format!("{p}.me"), span)]));
        }
    }

    fn component_members(&mut self) {
        let comp = self.comp;
        let cdecl = format!("component `{}`", comp.name.text);
        let bounds = self.f.boundaries.clone();
        // States first: actions read them.
        for m in &comp.members {
            if let Member::State(s) = m {
                let mut role = StateRole { ghost: s.ghost, ..Default::default() };
                if let Some(st) = &s.store {
                    match self.store_params.get(&st.text).cloned() {
                        Some(inst) => {
                            let si = self.store_of(&inst).unwrap();
                            self.stores[si].placed.push(s.name.text.clone());
                            role.placed = Some(inst);
                        }
                        None => {
                            self.error(st.span, &format!("state `{}`", s.name.text), format!("`{}` is not a store parameter of `{}`", st.text, comp.name.text));
                            continue;
                        }
                    }
                } else if !s.ghost {
                    self.note(NoteKind::Finding, s.span, format!("`{}` is not declared through a store: the tool keeps it across every restart", s.name.text));
                }
                if s.start.is_none() {
                    self.error(s.span, &format!("state `{}`", s.name.text), "a state's start value is given where it is declared (`= ...`; decided 2026-12-11)");
                }
                self.f.states.insert(s.name.text.clone(), role);
                let mut q = qualify_state(s, &bounds);
                q.store = None;
                self.f.members.push(Member::State(q));
            }
        }
        // The public promises first, then the component's own (private) members.
        self.contract_claims();
        for m in &comp.members {
            match m {
                Member::State(_) | Member::Requires(_) => {}
                Member::Given(g) => self.f.members.push(Member::Given(Given {
                    name: g.name.clone(),
                    params: g.params.as_ref().map(|ps| ps.iter().map(|p| qualify_param(p, &bounds)).collect()),
                    result: qualify_type(&g.result, &bounds),
                    narrowed: g.narrowed.iter().map(|x| qualify_fields(x, &bounds)).collect(),
                    where_clause: g.where_clause.as_ref().map(|w| qualify_fields(w, &bounds)),
                    fact: g.fact.as_ref().map(|w| qualify_fields(w, &bounds)),
                    span: g.span,
                })),
                Member::Action(a) => {
                    let branches = match self.branches(a) {
                        Ok(b) => b,
                        Err(e) => {
                            self.f.errors.push(e);
                            continue;
                        }
                    };
                    for b in branches {
                        let b = self.consumer_view_action(&b);
                        self.f.component_action(&b);
                    }
                }
                // Kept as the contract states it: checked below, under the contract's name.
                Member::Claim(c) if c.body.is_none() && self.satisfied.iter().any(|s| s.claims().iter().any(|k| k.name.text == c.name.text)) => {}
                Member::Claim(c) => self.component_claim(c, ClaimOwner::Component),
                Member::Definition(d) => {
                    let decl = format!("definition `{}`", d.name.text);
                    match self.sequences_in(&qualify_fields(&d.body, &bounds), &decl) {
                        Ok(body) => self.f.members.push(Member::Definition(Definition { body, ..d.clone() })),
                        Err(e) => self.f.errors.push(e),
                    }
                }
                Member::Placeholder(p) => self.note(NoteKind::NotYetExpressible, p.span, format!("<placeholder: {}>", p.text)),
                // Read with the proofs (`crate::invariant`).
                Member::Supply(_) | Member::Link(_) => {}
                Member::Instance(i) => self.error(i.span, &cdecl, format!("`{}` is an instance of another component: a composition is explored from a deployment that calls it (compose/system.rs)", i.name.text)),
                Member::Open(o) => self.error(o.span, &cdecl, format!("`def {}` has no body: a definition is left open only by a contract, for whatever satisfies it to supply", o.name.text)),
                Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Setting(_) => {
                    self.error(Span::default(), &cdecl, "the world's types are declared outside the component (2026-12-11), so its header can refer to them")
                }
            }
        }
    }

    /// What `satisfies` checks: each contract's guarantees and watches, in the component's terms,
    /// under the contract's name.
    fn contract_claims(&mut self) {
        for s in self.satisfied {
            for c in s.claims() {
                self.component_claim(&c, ClaimOwner::Contract { contract: s.contract.name.text.clone() });
            }
        }
    }

    // ---- Proofs (2026-12-12) -----------------------------------------------------------------

    /// The proofs that satisfy `Invariant` for the component, each `holds` a private claim owned
    /// by its proof; the promises linked to proofs; and the blocks the component itself supplies
    /// to the contracts it satisfies.
    fn proof_members(&mut self) {
        let comp = self.comp;
        let cname = comp.name.text.clone();
        let shape = crate::invariant::invariant_shape();
        // The component's own blocks: names a contract it satisfies guarantees or leaves open.
        for m in &comp.members {
            let Member::Supply(b) = m else { continue };
            let decl = format!("component `{cname}`");
            let shapes: Vec<crate::invariant::Shape> = self.satisfied.iter().map(|s| crate::invariant::shape_of(s.contract)).collect();
            let known = shapes.iter().any(|sh| sh.opens.iter().chain(&sh.guarantees).any(|(n, _)| n == &b.name.text));
            if !known {
                let asks: Vec<String> = shapes.iter().map(|sh| format!("`{}` asks for {}", sh.contract, sh.asks_for())).collect();
                let asks = if asks.is_empty() { format!("`{cname}` satisfies no contract, so there is nothing to supply") } else { asks.join("; ") };
                self.error(b.span, &decl, format!("`{}` is not something a contract `{cname}` satisfies leaves open or guarantees: {asks}", b.name.text));
                continue;
            }
            if !matches!(&b.body.kind, ExprKind::Name(n) if n == "auto") {
                self.error(b.body.span, &decl, format!("a component's block for `{}` is `auto` for now (its obligations go to automation as they would unsupplied); a proof by cases is written in a `proof` that satisfies `Invariant`", b.name.text));
            }
        }
        // The proofs.
        for i in &self.spec.items {
            let Item::Proof(p) = i else { continue };
            let decl = format!("proof `{}`", p.name.text);
            if p.satisfies.name.text != shape.contract {
                self.error(p.satisfies.span, &decl, format!("a proof satisfies the library contract `{}` (the only proof contract so far); `{}` is not one", shape.contract, p.satisfies.name.text));
                continue;
            }
            let [sys, promise] = p.satisfies.args.as_slice() else {
                self.error(p.satisfies.span, &decl, format!("`{}` takes the component and the promise: `{}({cname}, promise)`", shape.contract, shape.contract));
                continue;
            };
            let (ExprKind::Name(sys_n), ExprKind::Name(promise_n)) = (&sys.kind, &promise.kind) else {
                self.error(p.satisfies.span, &decl, format!("`{}` takes the component and the promise by name: `{}({cname}, promise)`", shape.contract, shape.contract));
                continue;
            };
            if sys_n != &cname {
                self.error(sys.span, &decl, format!("`{sys_n}` is not the component being designed (`{cname}`): a proof is checked against the system of each design cell"));
                continue;
            }
            if !self.f.claims.contains_key(promise_n) || matches!(self.f.claims.get(promise_n), Some(ClaimOwner::Proof { .. })) {
                self.error(promise.span, &decl, format!("`{promise_n}` is not a guarantee of `{cname}`"));
                continue;
            }
            if self.f.claims.contains_key(&p.name.text) || self.proofs.iter().any(|q| q.name == p.name.text) {
                self.error(p.name.span, &decl, format!("`{}` is already the name of a claim or a proof of `{cname}`", p.name.text));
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
            let s = holds.params.first().map(|x| x.name.text.clone()).unwrap_or_default();
            let body = crate::invariant::strip_state(&holds.body, &s);
            let before = self.f.errors.len();
            self.component_claim(
                &Claim { kind: ClaimKind::Guarantee, name: p.name.clone(), body: Some(body), by: Vec::new(), span: holds.span },
                ClaimOwner::Proof { proof: p.name.text.clone() },
            );
            if self.f.errors.len() > before {
                continue;
            }
            self.claim_texts.insert(p.name.text.clone(), printer::expr(&holds.body));
            self.proofs.push(crate::invariant::ProofSpec {
                name: p.name.text.clone(),
                component: cname.clone(),
                promise: promise_n.clone(),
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
        // The links, at the top level and in the component.
        let top = self.spec.items.iter().filter_map(|i| match i {
            Item::Member(Member::Link(l)) => Some(l),
            _ => None,
        });
        let inner = comp.members.iter().filter_map(|m| match m {
            Member::Link(l) => Some(l),
            _ => None,
        });
        for l in top.chain(inner).cloned().collect::<Vec<_>>() {
            let decl = format!("`{} by {}`", l.promise.text, l.proof.text);
            if !self.f.claims.contains_key(&l.promise.text) || matches!(self.f.claims.get(&l.promise.text), Some(ClaimOwner::Proof { .. })) {
                self.error(l.promise.span, &decl, format!("`{}` is not a guarantee of `{cname}`", l.promise.text));
                continue;
            }
            let proof_declared = self.spec.items.iter().any(|i| matches!(i, Item::Proof(p) if p.name.text == l.proof.text));
            if !proof_declared {
                self.error(l.proof.span, &decl, format!("there is no proof `{}`", l.proof.text));
                continue;
            }
            if self.links.iter().any(|x| x.promise == l.promise.text) {
                self.error(l.span, &decl, format!("`{}` is already linked to a proof", l.promise.text));
                continue;
            }
            self.links.push(crate::invariant::LinkSpec { promise: l.promise.text.clone(), proof: l.proof.text.clone(), span: l.span });
        }
    }

    // ---- Matches ---------------------------------------------------------------------------

    /// One action per path through its matches, each with the arms' patterns as conditions.
    fn branches(&mut self, a: &Action) -> Result<Vec<Action>, ElabError> {
        let decl = format!("action `{}`", a.name.text);
        let paths = self.expand(a.effect_list(), &decl)?;
        let several = paths.len() > 1;
        let mut out = Vec::new();
        for p in paths {
            let mut b = a.clone();
            if several {
                b.name = nm(&format!("{} [{}]", a.name.text, p.labels.join(", ")), a.name.span);
            }
            b.guard.extend(p.guards);
            let effects = self.appends(&p.effects, &decl)?;
            b.effects = if a.effects.is_none() && effects.is_empty() { None } else { Some(effects) };
            if !p.placeholders.is_empty() {
                self.f.step_placeholders.entry(b.name.text.clone()).or_default().extend(p.placeholders);
            }
            out.push(b);
        }
        Ok(out)
    }

    /// Every path through the effects: the arms taken, their conditions, the effects, and the
    /// placeholders read as no effect on the way.
    fn expand(&mut self, effects: &[Effect], decl: &str) -> Result<Vec<Path>, ElabError> {
        let mut paths: Vec<Path> = vec![Path::default()];
        for e in effects {
            match e {
                Effect::Match(m) => {
                    self.exhaustive(m, decl)?;
                    let mut next = Vec::new();
                    for arm in &m.arms {
                        let cond = arm_condition(&m.scrutinee, &arm.pattern);
                        for inner in self.expand(&arm.effects, decl)? {
                            for p in &paths {
                                let mut q = p.clone();
                                q.labels.push(printer::expr(&arm.pattern));
                                q.labels.extend(inner.labels.iter().cloned());
                                q.guards.push(cond.clone());
                                q.guards.extend(inner.guards.iter().cloned());
                                q.effects.extend(inner.effects.iter().cloned());
                                q.placeholders.extend(inner.placeholders.iter().cloned());
                                next.push(q);
                            }
                        }
                    }
                    paths = next;
                }
                Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                    self.note(NoteKind::NotYetExpressible, *span, format!("in {decl}: `<placeholder: {t}>` is read as no effect; every verdict whose run takes it rests on it"));
                    for p in paths.iter_mut() {
                        p.placeholders.push(format!("in {decl}: <placeholder: {t}>"));
                    }
                }
                // `()`: changes nothing.
                Effect::Nothing(_) => {}
                other => {
                    for p in paths.iter_mut() {
                        p.effects.push(other.clone());
                    }
                }
            }
        }
        Ok(paths)
    }

    /// A match must cover every case, once (2026-12-11).
    fn exhaustive(&self, m: &Match, decl: &str) -> Result<(), ElabError> {
        let ctor = |p: &Expr| -> Option<String> { head_name(p).map(str::to_string) };
        let heads: Vec<String> = m.arms.iter().filter_map(|a| ctor(&a.pattern)).collect();
        if heads.len() != m.arms.len() {
            return Err(err(m.span, decl, "each arm of a match is a constructor, alone or applied to names"));
        }
        for a in &m.arms {
            if let ExprKind::Apply { args, .. } = &a.pattern.kind {
                if args.iter().any(|x| !matches!(x.value.kind, ExprKind::Name(_))) {
                    return Err(err(a.pattern.span, decl, format!("`{}`: a pattern in a match binds names (nested patterns are not yet supported)", printer::expr(&a.pattern))));
                }
            }
        }
        let first = &heads[0];
        let all: Vec<String> = if first == "true" || first == "false" {
            vec!["true".into(), "false".into()]
        } else if first == "some" || first == "none" {
            vec!["some".into(), "none".into()]
        } else if let Some(sum) = self.ctor_sum.get(first) {
            self.sums[sum].iter().map(|a| a.name.text.clone()).collect()
        } else {
            return Err(err(m.arms[0].pattern.span, decl, format!("`{first}` is not a constructor of a declared type, `some`, `none`, `true` or `false`")));
        };
        for (i, h) in heads.iter().enumerate() {
            if !all.contains(h) {
                return Err(err(m.arms[i].pattern.span, decl, format!("`{h}` is not a case of the match on `{}`, whose cases are {}", printer::expr(&m.scrutinee), all.join(", "))));
            }
            if heads[..i].contains(h) {
                return Err(err(m.arms[i].pattern.span, decl, format!("`{h}` is covered twice in the match on `{}`", printer::expr(&m.scrutinee))));
            }
        }
        let missing: Vec<&String> = all.iter().filter(|c| !heads.contains(c)).collect();
        if !missing.is_empty() {
            return Err(err(
                m.span,
                decl,
                format!(
                    "the match on `{}` does not cover {}: a match must cover every case",
                    printer::expr(&m.scrutinee),
                    missing.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")
                ),
            ));
        }
        Ok(())
    }

    // ---- Logs -----------------------------------------------------------------------------

    /// A view's appends, in the order written, become one change of its queue per action.
    fn appends(&mut self, effects: &[Effect], decl: &str) -> Result<Vec<Effect>, ElabError> {
        let mut out: Vec<Effect> = Vec::new();
        let mut queued: Vec<(String, Expr)> = Vec::new();
        for e in effects {
            let Effect::Bare(x) = e else {
                out.push(e.clone());
                continue;
            };
            let ExprKind::Apply { function, args } = &x.kind else {
                out.push(e.clone());
                continue;
            };
            let ExprKind::Field { target, field } = &function.kind else {
                out.push(e.clone());
                continue;
            };
            let ExprKind::Name(view) = &target.kind else {
                out.push(e.clone());
                continue;
            };
            if field != "append" || !self.views.contains_key(view) {
                out.push(e.clone());
                continue;
            }
            let [m] = args.as_slice() else {
                return Err(err(x.span, decl, format!("`{view}.append` takes one message")));
            };
            let v = self.views[view].clone();
            let msg = self.inject(&v.log, &v.message, m.value.clone());
            match queued.iter_mut().find(|(q, _)| q == &v.queue) {
                Some((_, acc)) => *acc = apply_e("$snoc", vec![acc.clone(), msg], x.span),
                None => queued.push((v.queue.clone(), apply_e("$snoc", vec![name_e(&v.queue, x.span), msg], x.span))),
            }
        }
        for (q, value) in queued {
            out.push(assign(name_e(&q, value.span), value));
        }
        Ok(out)
    }

    /// A message of type `message`, as an entry of `log`.
    fn inject(&self, log: &str, message: &str, m: Expr) -> Expr {
        match self.logs.get(log).and_then(|l| l.injection(log, message)) {
            Some(c) => {
                let span = m.span;
                apply_e(&c, vec![m], span)
            }
            None => m,
        }
    }

    /// The log contents, the unsent messages and the outboxes' state, with their steps.
    fn log_steps(&mut self) {
        let span = self.comp.span;
        let logs: Vec<(String, Log)> = self.logs.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        for (name, mut log) in logs {
            // The entry type: the one message type, or a sum of them.
            log.entry = if log.messages.len() == 1 {
                log.messages[0].clone()
            } else {
                let t = format!("${name}.messages");
                let alts = log
                    .messages
                    .iter()
                    .map(|m| Alternative { name: nm(&log.injection(&name, m).unwrap(), span), payload: vec![Param { name: nm("m", span), ty: Some(named(m, span)) }] })
                    .collect();
                self.f.members.push(Member::Type(TypeDecl { name: nm(&t, span), params: vec![], definition: Some(TypeDef::Sum(alts)), span }));
                t
            };
            self.logs.insert(name.clone(), log.clone());
            let seq = TypeExpr { name: nm("$List", span), args: vec![name_e(&log.entry, span)], labelled: Vec::new(), maybe: false, to: None, span };
            let nil = name_e("$nil", span);
            let contents = Log::contents(&name);
            self.state(&contents, seq.clone(), nil.clone(), StateRole { owner: Some(name.clone()), ..Default::default() });
            let pa = ProviderAction { binding: name.clone(), provider: log.provider.clone(), action: "append".into() };
            self.f.providers.push(ProviderUse {
            local: false,
                binding: name.clone(),
                provider: log.provider.clone(),
                library: self.lib.version_of(&log.provider),
                contract: Some("AppendLog".into()),
                role: format!("log `{name}`"),
                holds_state: false,
            });
            self.note(NoteKind::Assumed, span, format!(
                "`{name}` ({}) is read as a log that takes appends: its contents are its history of appends, in order; its record-level behaviour (replication, acknowledgement, a broker failing) is not explored for it, as `kept` with the deployment's settings says an appended record is never lost",
                log.provider
            ));
            // The process's messages not yet taken by the log, when it sends to it directly.
            if self.views.values().any(|v| v.queue == format!("{name}.unsent")) {
                let unsent = format!("{name}.unsent");
                self.state(&unsent, seq, nil.clone(), StateRole::default());
                let m = Param { name: nm("m", span), ty: None };
                let guard = bin(BinaryOp::Eq, apply_e("$first", vec![name_e(&unsent, span)], span), apply_e("some", vec![name_e("m", span)], span));
                let step = format!("{name}.append");
                self.f.steps.insert(step.clone(), StepRole::Provider(pa.clone()));
                self.f.members.push(Member::Action(Action { readiness: None,
                    name: nm(&step, span),
                    params: vec![m],
                    on: None, with: None,
                    guard: vec![guard],
                    effects: Some(vec![
                        assign(name_e(&contents, span), apply_e("$snoc", vec![name_e(&contents, span), name_e("m", span)], span)),
                        assign(name_e(&unsent, span), apply_e("$tail", vec![name_e(&unsent, span)], span)),
                    ]),
                    span,
                }));
                self.restart_effects.push(assign(name_e(&unsent, span), nil.clone()));
                self.restart_parts.push(format!("the messages it had not yet sent to `{name}` are lost"));
            }
        }
        for (o, ob) in self.outboxes.clone() {
            self.outbox(&o, &ob);
        }
    }

    /// Message identity through an outbox (PRIN-10, decided 2026-12-12): the relay appends each
    /// message with the identity it was appended to the outbox with, so a message relayed again
    /// (a restart between relaying it and marking it) is the same event delivered twice. Where a
    /// claim says `distinct-by(id)`, the tool keeps `{log}.distinct`, the log's contents with
    /// every such redelivery left out, exactly: `{o}.first-sent` says whether the first waiting
    /// message has been relayed at least once. It is placed in the outbox's store beside
    /// `waiting`, so a restart that loses `waiting` loses it too, and the relay step splits in
    /// two, the first relay of a message and a relay again.
    fn distinct_relay(&mut self, o: &str, ob: &Outbox) {
        let span = self.comp.span;
        let entry = self.logs[&ob.log].entry.clone();
        let seq = TypeExpr { name: nm("$List", span), args: vec![name_e(&entry, span)], labelled: Vec::new(), maybe: false, to: None, span };
        let distinct = format!("{}.distinct", ob.log);
        let first_sent = format!("{o}.first-sent");
        let contents = Log::contents(&ob.log);
        if !self.f.states.contains_key(&distinct) {
            self.state(&distinct, seq, name_e("$nil", span), StateRole { owner: Some(ob.log.clone()), ghost: true, ..Default::default() });
        }
        let si = self.store_of(&ob.store).unwrap();
        self.stores[si].placed.push(first_sent.clone());
        self.state(&first_sent, named("Boolean", span), name_e("false", span), StateRole { owner: Some(o.to_string()), placed: Some(ob.store.clone()), ghost: true, ..Default::default() });
        let relay = format!("{o}.relay");
        let mark = format!("{o}.mark-relayed");
        let snoc_contents = |e: &Effect| matches!(e, Effect::Assign { target, .. } if head_name(target) == Some(contents.as_str()));
        let mut extra = Vec::new();
        for m in self.f.members.iter_mut() {
            let Member::Action(a) = m else { continue };
            let again_base = (a.name.text == relay).then(|| a.clone());
            let name = a.name.text.clone();
            if name == relay {
                a.guard.push(bin(BinaryOp::Eq, name_e(&first_sent, span), name_e("false", span)));
            }
            let effects = a.effects.get_or_insert_with(Vec::new);
            if let Some(mut again) = again_base {
                // The first relay of this message: a new entry of the distinct contents.
                effects.push(assign(name_e(&distinct, span), apply_e("$snoc", vec![name_e(&distinct, span), name_e("m", span)], span)));
                effects.push(assign(name_e(&first_sent, span), name_e("true", span)));
                // Relayed again: the same identity, so the distinct contents are unchanged.
                again.name = nm(&format!("{relay} [again]"), span);
                again.guard.push(bin(BinaryOp::Eq, name_e(&first_sent, span), name_e("true", span)));
                extra.push(again);
            } else if name == mark {
                effects.push(assign(name_e(&first_sent, span), name_e("false", span)));
            } else if name.starts_with(&format!("{o}.")) {
                // The outbox's own other steps (a message no longer waiting): unchanged.
            } else if effects.iter().any(snoc_contents) {
                // Any other append to the log is a new event.
                let m = effects.iter().find_map(|e| match e {
                    Effect::Assign { target, value } if head_name(target) == Some(contents.as_str()) => match &value.kind {
                        ExprKind::Apply { args, .. } if args.len() == 2 => Some(args[1].value.clone()),
                        _ => None,
                    },
                    _ => None,
                });
                if let Some(m) = m {
                    effects.push(assign(name_e(&distinct, span), apply_e("$snoc", vec![name_e(&distinct, span), m], span)));
                }
            }
        }
        for a in extra {
            let role = self.f.steps.get(&relay).cloned();
            if let Some(r) = role {
                self.f.steps.insert(a.name.text.clone(), r);
            }
            self.f.members.push(Member::Action(a));
        }
        self.note(NoteKind::Assumed, span, format!(
            "`distinct-by(id)` over `{}`: the tool keeps `{distinct}`, its contents with every message `{o}` relays again left out (the same identity delivered twice, PRIN-10), exactly",
            ob.log
        ));
    }

    fn state(&mut self, name: &str, ty: TypeExpr, start: Expr, role: StateRole) {
        let span = self.comp.span;
        self.f.states.insert(name.to_string(), role);
        self.f.members.push(Member::State(State { ghost: false, store: None, name: nm(name, span), params: None, result: Some(ty), start: Some(start), span }));
    }

    /// An outbox: what is appended waits in its store; a relay appends the first waiting message
    /// to the log, and then marks it relayed, at least once.
    fn outbox(&mut self, o: &str, ob: &Outbox) {
        let span = self.comp.span;
        let entry = self.logs[&ob.log].entry.clone();
        let seq = TypeExpr { name: nm("$List", span), args: vec![name_e(&entry, span)], labelled: Vec::new(), maybe: false, to: None, span };
        let waiting = format!("{o}.waiting");
        let relayed = format!("{o}.relayed");
        let si = self.store_of(&ob.store).unwrap();
        self.stores[si].placed.push(waiting.clone());
        self.state(&waiting, seq, name_e("$nil", span), StateRole { owner: Some(o.to_string()), placed: Some(ob.store.clone()), ..Default::default() });
        self.state(&relayed, TypeExpr { maybe: true, ..named(&entry, span) }, name_e("none", span), StateRole { owner: Some(o.to_string()), ..Default::default() });
        let contents = Log::contents(&ob.log);
        let pa = |a: &str| ProviderAction { binding: o.to_string(), provider: ob.provider.clone(), action: a.to_string() };
        let m = || name_e("m", span);
        let first_is_m = || bin(BinaryOp::Eq, apply_e("$first", vec![name_e(&waiting, span)], span), apply_e("some", vec![m()], span));
        let relayed_is_m = || bin(BinaryOp::Eq, name_e(&relayed, span), apply_e("some", vec![m()], span));
        let param = || vec![Param { name: nm("m", span), ty: None }];
        let action = |this: &mut Self, name: String, role: &str, guard: Vec<Expr>, effects: Vec<Effect>| {
            this.f.steps.insert(name.clone(), StepRole::Provider(pa(role)));
            this.f.members.push(Member::Action(Action { readiness: None, name: nm(&name, span), params: param(), on: None, with: None, guard, effects: Some(effects), span }));
        };
        action(
            self,
            format!("{o}.relay"),
            "relay",
            vec![bin(BinaryOp::Eq, name_e(&relayed, span), name_e("none", span)), first_is_m()],
            vec![
                assign(name_e(&contents, span), apply_e("$snoc", vec![name_e(&contents, span), m()], span)),
                assign(name_e(&relayed, span), apply_e("some", vec![m()], span)),
            ],
        );
        action(
            self,
            format!("{o}.mark-relayed"),
            "mark-relayed",
            vec![relayed_is_m(), first_is_m()],
            vec![assign(name_e(&waiting, span), apply_e("$tail", vec![name_e(&waiting, span)], span)), assign(name_e(&relayed, span), name_e("none", span))],
        );
        // The message relayed is no longer first: the store lost it (a restart of a store that
        // forgets). Nothing is marked.
        action(
            self,
            format!("{o}.mark-relayed [no longer waiting]"),
            "mark-relayed",
            vec![relayed_is_m(), ex(ExprKind::Not(Box::new(first_is_m())), span)],
            vec![assign(name_e(&relayed, span), name_e("none", span))],
        );
        self.restart_effects.push(assign(name_e(&relayed, span), name_e("none", span)));
        self.restart_parts.push(format!("`{o}` ({}) forgets the message it was relaying", ob.provider));
        if uses_distinct_by_id(self.spec) {
            self.distinct_relay(o, ob);
        }
        self.f.providers.push(ProviderUse {
            local: false,
            binding: o.to_string(),
            provider: ob.provider.clone(),
            library: self.lib.version_of(&ob.provider),
            contract: Some("AppendLog".into()),
            role: format!("outbox `{o}`, keeping its messages in `{}` and relaying them to `{}`", ob.store, ob.log),
            holds_state: false,
        });
        self.note(NoteKind::Assumed, span, format!(
            "`{o}` ({}): its sealed model's bodies are placeholders (a sequence held in a store has no surface yet); read as stated there: an append adds the message at the end of `{waiting}`, kept in `{}` with the same action's other writes to it; `{o}.relay` appends the first waiting message to `{}` and remembers it (`{relayed}`), and `{o}.mark-relayed` then stops it waiting where it is still first; a restart in between relays it again",
            ob.provider, ob.store, ob.log
        ));
    }

    // ---- Stores: landing and restarts -------------------------------------------------------

    fn store_steps(&mut self) {
        let decls: HashMap<String, State> = self.f.members.iter().filter_map(|m| match m { Member::State(s) => Some((s.name.text.clone(), s.clone())), _ => None }).collect();
        let span = self.comp.span;
        for si in 0..self.stores.len() {
            let s = self.stores[si].clone();
            let mut effects = Vec::new();
            let mut what = String::new();
            for f in &s.placed {
                let st = decls[f].clone();
                let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                let target = apply_e(f, args.clone(), st.span);
                let every = |e: Effect| if ps.is_empty() { e } else { Effect::Every { binders: ps.clone(), effect: Box::new(e) } };
                match &s.kind {
                    StoreKind::Keeps => {}
                    StoreKind::Empties => {
                        let start = st.start.clone().unwrap_or_else(|| name_e("none", span));
                        effects.push(every(assign(target, start)));
                    }
                    StoreKind::DropsPending { lands } => {
                        let landed = format!("{}.landed-{f}", s.instance);
                        let kept = apply_e(&landed, args.clone(), st.span);
                        effects.push(every(assign(target.clone(), kept.clone())));
                        // The landed copy, and the step landing one pending write.
                        self.f.states.insert(landed.clone(), StateRole { internal: true, start_from: Some(f.clone()), placed: Some(s.instance.clone()), ..Default::default() });
                        self.f.members.push(Member::State(State { ghost: false, store: None, name: nm(&landed, st.name.span), params: st.params.clone(), result: st.result.clone(), start: None, span: st.span }));
                        let name = format!("{}.{lands}-{f}", s.instance);
                        self.f.labels.insert(name.clone(), (format!("{}.{lands}", s.instance), f.clone()));
                        self.f.steps.insert(name.clone(), StepRole::Lands { action: ProviderAction { binding: s.instance.clone(), provider: s.provider.clone(), action: lands.clone() }, field: f.clone() });
                        self.f.members.push(Member::Action(Action { readiness: None,
                            name: nm(&name, st.span),
                            params: ps.clone(),
                            on: None, with: None,
                            guard: vec![bin(BinaryOp::NotEq, target.clone(), kept.clone())],
                            effects: Some(vec![assign(kept, target)]),
                            span: st.span,
                        }));
                    }
                }
            }
            match &s.kind {
                StoreKind::Empties => what = format!("loses {} (back to their start values)", list_or_nothing(&s.placed)),
                StoreKind::DropsPending { lands } => {
                    what = format!("keeps only the landed writes of {}", list_or_nothing(&s.placed));
                    self.note(NoteKind::Assumed, Span::default(), format!(
                        "`{}` ({}) lands writes one at a time: each write to a value placed there lands by its own step `{}.{lands}`, in any order, and a restart keeps only what had landed; a read sees the latest write, landed or not (the sealed model's comment)",
                        s.instance, s.provider, s.instance
                    ));
                }
                StoreKind::Keeps => {}
            }
            if s.own {
                let name = format!("{}.{}", s.instance, s.restart);
                if effects.is_empty() {
                    // A restart that changes nothing is no step; what it rests on is the design's.
                    self.f.design_placeholders.extend(s.placeholders.iter().map(|t| format!("in {} `{}`: <placeholder: {t}>", s.provider, s.restart)));
                }
                if !effects.is_empty() {
                    self.f.step_placeholders.entry(name.clone()).or_default().extend(s.placeholders.iter().map(|t| format!("in {} `{}`: <placeholder: {t}>", s.provider, s.restart)));
                    self.note(NoteKind::Assumed, Span::default(), format!("`{}` ({}) stands alone: it restarts by itself (`{name}`), and {}'s restart leaves it untouched", s.instance, s.provider, self.process));
                    self.f.steps.insert(name.clone(), StepRole::Provider(ProviderAction { binding: s.instance.clone(), provider: s.provider.clone(), action: s.restart.clone() }));
                    self.f.members.push(Member::Action(Action { readiness: None, name: nm(&name, span), params: vec![], on: None, with: None, guard: vec![], effects: Some(effects), span }));
                }
            } else if !effects.is_empty() {
                self.restart_placeholders.extend(s.placeholders.iter().map(|t| format!("in {} `{}`: <placeholder: {t}>", s.provider, s.restart)));
                self.restart_effects.extend(effects);
                self.restart_parts.insert(0, format!("`{}` ({}) {what}", s.instance, s.provider));
            } else {
                self.restart_placeholders.extend(s.placeholders.iter().map(|t| format!("in {} `{}`: <placeholder: {t}>", s.provider, s.restart)));
                let how = if s.placeholders.is_empty() { "keeps" } else { "is read as keeping (its restart is a placeholder)" };
                self.restart_parts.push(format!("`{}` ({}) {how} {}", s.instance, s.provider, list_or_nothing(&s.placed)));
            }
        }
    }

    // ---- The process ------------------------------------------------------------------------

    fn process_restart(&mut self) {
        let span = self.call.span;
        let mut effects = std::mem::take(&mut self.restart_effects);
        let mut parts = std::mem::take(&mut self.restart_parts);
        for p in self.record_logs.clone() {
            let an = "consumer-restarts";
            let provider = self.f.provider_members[&p].provider.clone();
            let Some(pact) = self.f.provider_members[&p].actions.iter().find(|x| x.name.text == an).copied() else {
                let process = self.process.clone();
                self.error(span, "the deployment", format!("`{p}` ({provider}) has no action `{an}`, so the tool cannot tell what restarting `{process}` does to its consumer"));
                continue;
            };
            let me = name_e(&format!("{p}.me"), span);
            let rest: Vec<Param> = pact.params[1..].iter().map(|x| Param { name: x.name.clone(), ty: None }).collect();
            let mut args = vec![me];
            args.extend(rest.iter().map(|x| name_e(&x.name.text, x.name.span)));
            let (_, pe) = self.f.provider_body(&p, pact, &args);
            for e in pe {
                effects.push(if rest.is_empty() { e } else { Effect::Every { binders: rest.clone(), effect: Box::new(e) } });
            }
            parts.push(format!("{provider} `{an}` for `{p}.me`"));
        }
        let name = format!("{}.restarts", self.process);
        let tainted = std::mem::take(&mut self.restart_placeholders);
        if !tainted.is_empty() {
            self.f.step_placeholders.entry(name.clone()).or_default().extend(tainted);
        }
        self.note(NoteKind::Assumed, span, format!("process `{}` restarts as one step `{name}`: {}", self.process, parts.join("; ")));
        self.f.steps.insert(name.clone(), StepRole::Restart { process: self.process.clone(), parts });
        self.f.members.push(Member::Action(Action { readiness: None, name: nm(&name, span), params: vec![], on: None, with: None, guard: vec![], effects: Some(effects), span }));
    }

    /// The published guarantees of the logs and outboxes, recorded.
    fn library_notes(&mut self) {
        let mut seen = HashSet::new();
        let providers: Vec<String> = self.logs.values().map(|l| l.provider.clone()).chain(self.outboxes.values().map(|o| o.provider.clone())).collect();
        for p in providers {
            if !seen.insert(p.clone()) {
                continue;
            }
            let pc = self.lib.providers[&p].0;
            if pc.params.is_none() {
                if let Some((c, _)) = self.lib.contracts.get("AppendLog") {
                    for m in &c.members {
                        if let Member::Claim(k) = m {
                            self.note(NoteKind::NotElaborated, k.span, format!(
                                "guarantee `{}` of `AppendLog` ({p}) : {}: published in words; the tool keeps each log's contents in the order of its appends",
                                k.name.text,
                                k.body.as_ref().map(printer::expr).unwrap_or_default()
                            ));
                        }
                    }
                }
                continue;
            }
            for k in published_guarantees(pc, self.lib, "AppendLog") {
                self.note(NoteKind::NotElaborated, k.span, format!(
                    "guarantee `{}` of `{p}` : {}: published in words; the tool runs the outbox's model instead",
                    k.name.text,
                    k.body.as_ref().map(printer::expr).unwrap_or_default()
                ));
            }
            for m in &pc.members {
                if let Member::Placeholder(x) = m {
                    self.note(NoteKind::NotYetExpressible, x.span, format!("in `{p}`: <placeholder: {}>", x.text));
                }
            }
        }
    }

    // ---- Claims and the consumer's view -------------------------------------------------------

    fn component_claim(&mut self, c: &Claim, owner: ClaimOwner) {
        let comp = self.comp;
        if c.kind == ClaimKind::Guarantees || c.kind == ClaimKind::Asserts {
            self.error(c.span, &format!("component `{}`", comp.name.text), format!("`{}` belongs elsewhere: a component writes `guarantee`", c.kind.keyword()));
            return;
        }
        let Some(body) = &c.body else {
            self.error(c.span, &format!("guarantee `{}`", c.name.text), "this guarantee has no body");
            return;
        };
        let decl = format!("guarantee `{}`", c.name.text);
        if let Err(e) = self.order_of(body, &HashMap::new(), &decl, 0) {
            self.f.errors.push(e);
            return;
        }
        let body = match self.sequences_in(body, &decl) {
            Ok(b) => b,
            Err(e) => {
                self.f.errors.push(e);
                return;
            }
        };
        let body = self.consumer_view(&body);
        let bounds = self.f.boundaries.clone();
        let body = self.f.frame_bounds(&qualify_fields(&body, &bounds), &decl);
        self.f.claims.insert(c.name.text.clone(), owner);
        self.claim_texts.insert(c.name.text.clone(), printer::expr(c.body.as_ref().unwrap()));
        self.f.members.push(Member::Claim(Claim { kind: c.kind, name: c.name.clone(), body: Some(body), by: c.by.clone(), span: c.span }));
    }

    // ---- Orders: logs combine only in a shared order (2026-12-11) ---------------------------

    /// The order of a sequence a claim names, checking every `merge` inside it: a log parameter's
    /// order index (or its own order), carried through the combinators that keep a sequence's
    /// order and through definitions; none for anything that is not a sequence. `env` gives a
    /// definition's parameters the orders of its arguments.
    fn order_of(&self, e: &Expr, env: &HashMap<String, Order>, decl: &str, depth: usize) -> Result<Option<Order>, ElabError> {
        if depth > 32 {
            return Ok(None);
        }
        if let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &e.kind {
            if let Some(call) = right.piped(left) {
                return self.order_of(&call, env, decl, depth);
            }
        }
        match &e.kind {
            ExprKind::Name(n) => {
                if let Some(o) = env.get(n) {
                    return Ok(Some(o.clone()));
                }
                if let Some(o) = self.view_orders.get(n) {
                    return Ok(Some(match o {
                        Some(idx) => Order::Index(idx.clone()),
                        None => Order::Own(n.clone()),
                    }));
                }
                Ok(self.record_logs.contains(n).then(|| Order::Own(n.clone())))
            }
            ExprKind::Apply { function, args } => {
                let mut orders = Vec::new();
                for a in args {
                    orders.push(self.order_of(&a.value, env, decl, depth)?);
                }
                let ExprKind::Name(f) = &function.kind else { return Ok(None) };
                let def = self.definition(f);
                if let Some(d) = def {
                    let inner: HashMap<String, Order> =
                        d.params.iter().zip(&orders).filter_map(|(p, o)| o.clone().map(|o| (p.name.text.clone(), o))).collect();
                    return self.order_of(&d.body, &inner, &format!("definition `{}`", d.name.text), depth + 1);
                }
                match f.as_str() {
                    "merge" => {
                        let shown: Vec<String> = args.iter().map(|a| format!("`{}`", printer::expr(&a.value))).collect();
                        let mut first: Option<Order> = None;
                        for (a, o) in args.iter().zip(&orders) {
                            let Some(o) = o else {
                                return Err(err(a.value.span, decl, format!("`merge` combines logs; `{}` is not one", printer::expr(&a.value))));
                            };
                            match &first {
                                None => first = Some(o.clone()),
                                Some(f0) if f0 != o => {
                                    return Err(err(e.span, decl, format!(
                                        "`{}` is a type error: {} are in different orders ({} and {}), and there is no order between two logs (PRIN-8), so which came first is not something any observer can see. Logs combine only where their types share one order index, as amounts add only in one currency",
                                        printer::expr(e),
                                        crate::system::and_list(&shown),
                                        f0.shown(&printer::expr(&args[0].value)),
                                        o.shown(&printer::expr(&a.value)),
                                    )));
                                }
                                _ => {}
                            }
                        }
                        Ok(first)
                    }
                    "filter" | "map" | "take-while" | "distinct-by" => Ok(orders.last().cloned().flatten()),
                    _ => Ok(None),
                }
            }
            _ => {
                for c in e.children() {
                    self.order_of(c, env, decl, depth)?;
                }
                Ok(None)
            }
        }
    }

    /// `s |> distinct-by(id)` whose root is a view of a log an outbox relays to, with only
    /// per-event combinators between (`filter`, `map`, `take-while`): marked so that the root
    /// reads the distinct contents (see `distinct_relay`). Each of those combinators keeps one
    /// entry per event, so removing redeliveries first changes nothing else.
    fn distinct_by_id(&self, e: &Expr) -> Option<Expr> {
        let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &e.kind else { return None };
        let ExprKind::Apply { function, args } = &right.kind else { return None };
        if head_name(function) != Some("distinct-by") || !matches!(args.as_slice(), [a] if matches!(&a.value.kind, ExprKind::Name(n) if n == "id")) {
            return None;
        }
        fn root(e: &Expr) -> Option<&str> {
            match &e.kind {
                ExprKind::Name(n) => Some(n),
                ExprKind::Binary { op: BinaryOp::Pipe, left, right } => {
                    let ok = matches!(&right.kind, ExprKind::Apply { function, .. } if matches!(head_name(function), Some("filter" | "map" | "take-while" | "distinct-by")));
                    if ok { root(left) } else { None }
                }
                _ => None,
            }
        }
        let n = root(left)?;
        let v = self.views.get(n)?;
        if !self.outboxes.values().any(|o| o.log == v.log) || !uses_distinct_by_id(self.spec) {
            return None;
        }
        // Read the root through the marker `$distinct`; the rest is read as usual.
        let marked = mark_root(left, n);
        Some(ex(ExprKind::Binary { op: BinaryOp::Pipe, left: Box::new(marked), right: right.clone() }, e.span))
    }

    /// The log parameters in a claim become the sequences of what they carry, kept by the
    /// composition: a log's contents (one kind of message), the messages of one kind in it, or
    /// for `merge` of two logs in one order, the messages of either kind as they stand in it.
    fn sequences_in(&self, e: &Expr, decl: &str) -> Result<Expr, ElabError> {
        let span = e.span;
        // `l |> ... |> distinct-by(id)` over a log an outbox relays to: the distinct contents.
        if let Some(rewritten) = self.distinct_by_id(e) {
            return self.sequences_in(&rewritten, decl).map(|x| redirect_distinct(&x, &self.outboxes.values().map(|o| o.log.clone()).collect::<Vec<_>>()));
        }
        if let ExprKind::Apply { function, args } = &e.kind {
            if matches!(&function.kind, ExprKind::Name(n) if n == "merge") {
                let mut views = Vec::new();
                for a in args {
                    match &a.value.kind {
                        ExprKind::Name(n) if self.views.contains_key(n) => views.push(self.views[n].clone()),
                        _ => {
                            return Err(err(a.value.span, decl, format!(
                                "`merge` of `{}` is not yet supported: the tool merges logs the component is given, as they are",
                                printer::expr(&a.value)
                            )))
                        }
                    }
                }
                let log = views[0].log.clone();
                let mut kinds: Vec<String> = Vec::new();
                for v in &views {
                    if v.log != log {
                        return Err(err(span, decl, "internal error: merged logs in one order are bound to two logs"));
                    }
                    if !kinds.contains(&v.message) {
                        kinds.push(v.message.clone());
                    }
                }
                let contents = name_e(&Log::contents(&log), span);
                let all = &self.logs[&log].messages;
                if all.iter().all(|m| kinds.contains(m)) {
                    return Ok(contents);
                }
                let mut xs = vec![contents];
                xs.extend(kinds.iter().filter_map(|k| self.logs[&log].injection(&log, k)).map(|c| name_e(&c, span)));
                return Ok(apply_e("$merge", xs, span));
            }
        }
        if let ExprKind::Name(n) = &e.kind {
            if let Some(v) = n.strip_prefix("$distinct:").and_then(|x| self.views.get(x)) {
                let contents = name_e(&format!("{}.contents#distinct", v.log), span);
                return Ok(match self.logs[&v.log].injection(&v.log, &v.message) {
                    Some(c) => apply_e("$view", vec![contents, name_e(&c, span)], span),
                    None => contents,
                });
            }
            if let Some(v) = self.views.get(n) {
                let contents = name_e(&Log::contents(&v.log), span);
                return Ok(match self.logs[&v.log].injection(&v.log, &v.message) {
                    Some(c) => apply_e("$view", vec![contents, name_e(&c, span)], span),
                    None => contents,
                });
            }
        }
        // `replies.unsent` (2026-12-12): what the component has appended to `replies` that the log
        // has not yet taken: the process's unsent messages, or an outbox's waiting ones.
        if let ExprKind::Field { target, field } = &e.kind {
            if let ExprKind::Name(n) = &target.kind {
                if let Some(v) = self.views.get(n) {
                    if crate::invariant::is_queue_field(field) {
                        let queue = name_e(&v.queue, span);
                        return Ok(match self.logs[&v.log].injection(&v.log, &v.message) {
                            Some(c) => apply_e("$view", vec![queue, name_e(&c, span)], span),
                            None => queue,
                        });
                    }
                }
            }
        }
        // `a ++ b` of two views of one log: the view of the one sequence (so a claim reads the log
        // and what is pending for it as one, `contents ++ queue`).
        if let ExprKind::Binary { op: BinaryOp::Concat, left, right } = &e.kind {
            let (l, r) = (self.sequences_in(left, decl)?, self.sequences_in(right, decl)?);
            let view = |x: &Expr| -> Option<(Expr, Expr)> {
                match &x.kind {
                    ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(f) if f == "$view") && args.len() == 2 => Some((args[0].value.clone(), args[1].value.clone())),
                    _ => None,
                }
            };
            if let (Some((a, k1)), Some((b, k2))) = (view(&l), view(&r)) {
                if k1 == k2 {
                    let joined = ex(ExprKind::Binary { op: BinaryOp::Concat, left: Box::new(a), right: Box::new(b) }, span);
                    return Ok(apply_e("$view", vec![joined, k1], span));
                }
            }
            return Ok(ex(ExprKind::Binary { op: BinaryOp::Concat, left: Box::new(l), right: Box::new(r) }, span));
        }
        let mut failed = None;
        let out = e.map_children(&mut |c| match self.sequences_in(c, decl) {
            Ok(x) => x,
            Err(er) => {
                failed.get_or_insert(er);
                c.clone()
            }
        });
        match failed {
            Some(er) => Err(er),
            None => Ok(out),
        }
    }

    /// `source.hand(r)` → `source.hand(source.me, r)`, and `source.committed` →
    /// `source.committed(source.me)`: a durable log's actions and state, seen by the component's
    /// own consumer.
    fn consumer_view(&self, e: &Expr) -> Expr {
        let span = e.span;
        let me = |p: &str| field_e(p, "me", span);
        let kind = match &e.kind {
            ExprKind::Field { target, field } => {
                if let ExprKind::Name(p) = &target.kind {
                    if self.record_logs.contains(p) && self.consumer_first(p, field, 0) {
                        return ex(ExprKind::Apply { function: Box::new(e.clone()), args: vec![Arg { label: None, value: me(p) }] }, span);
                    }
                }
                e.kind.clone()
            }
            ExprKind::Apply { function, args } => {
                let args2: Vec<Arg> = args.iter().map(|a| Arg { label: a.label.clone(), value: self.consumer_view(&a.value) }).collect();
                if let ExprKind::Field { target, field } = &function.kind {
                    if let ExprKind::Name(p) = &target.kind {
                        if self.record_logs.contains(p) && self.consumer_first(p, field, args.len()) {
                            let mut all = vec![Arg { label: None, value: me(p) }];
                            all.extend(args2);
                            return ex(ExprKind::Apply { function: function.clone(), args: all }, span);
                        }
                    }
                }
                ExprKind::Apply { function: Box::new(self.consumer_view(function)), args: args2 }
            }
            ExprKind::Not(x) => ExprKind::Not(Box::new(self.consumer_view(x))),
            ExprKind::Binary { op, left, right } => ExprKind::Binary { op: *op, left: Box::new(self.consumer_view(left)), right: Box::new(self.consumer_view(right)) },
            ExprKind::Quantified { quantifier, binders, body } => ExprKind::Quantified { quantifier: *quantifier, binders: binders.clone(), body: Box::new(self.consumer_view(body)) },
            ExprKind::Before { answer, frame, bound } => ExprKind::Before {
                answer: Box::new(self.consumer_view(answer)),
                frame: Box::new(self.consumer_view(frame)),
                bound: Box::new(self.consumer_view(bound)),
            },
            _ => return e.map_children(&mut |c| self.consumer_view(c)),
        };
        ex(kind, span)
    }

    /// Is `p.x`, given `given` arguments, missing exactly its first argument, a consumer?
    fn consumer_first(&self, p: &str, x: &str, given: usize) -> bool {
        let Some(pm) = self.f.provider_members.get(p) else { return false };
        if let Some(s) = pm.states.iter().find(|s| s.name.text == x) {
            let ps = s.params.as_deref().unwrap_or(&[]);
            return ps.first().and_then(|q| q.ty.as_ref()).is_some_and(|t| t.name.text == "Consumer") && (given + 1 == ps.len() || given == 0);
        }
        if let Some(a) = pm.actions.iter().find(|a| a.name.text == x) {
            return given + 1 == a.params.len();
        }
        false
    }

    fn consumer_view_action(&self, a: &Action) -> Action {
        let mut b = a.clone();
        b.with = a.with.as_ref().map(|w| self.consumer_view(w));
        b
    }
}

/// A provider's guarantees beyond those of the contract `required` it is used as: its own
/// members' and those of the other contracts it satisfies (its published promises, 2026-12-11).
fn published_guarantees<'a>(pc: &'a Component, lib: &Lib<'a>, required: &str) -> Vec<&'a Claim> {
    let contracts = pc.satisfies.iter().filter(|s| s.name.text != required).filter_map(|s| lib.contracts.get(&s.name.text).map(|(k, _)| *k));
    pc.members
        .iter()
        .chain(contracts.flat_map(|k| k.members.iter()))
        .filter_map(|m| match m {
            Member::Claim(c) => Some(c),
            _ => None,
        })
        .collect()
}

/// Does a condition quantify (a condition across values, `every u. ...`)?
fn quantifies(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Quantified { .. }) || e.children().into_iter().any(quantifies)
}

/// Is this a scope value (2026-12-11): `scope(...)`, or a scope piped through steps that change
/// it (`quick |> deeper(20)`)? Scopes are the explorer's to read, never the elaborator's.
pub fn is_scope_value(e: &Expr, spec: &Spec) -> bool {
    fn at(e: &Expr, spec: &Spec, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        match &e.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, .. } => at(left, spec, depth + 1),
            ExprKind::Apply { function, .. } => matches!(&function.kind, ExprKind::Name(n) if n == "scope"),
            ExprKind::Name(n) => spec.items.iter().any(|i| matches!(i, Item::Member(Member::Definition(d)) if &d.name.text == n && d.params.is_empty() && at(&d.body, spec, depth + 1))),
            _ => false,
        }
    }
    at(e, spec, 0)
}

/// The condition under which an arm is taken: `true`, the scrutinee; `false`, its negation;
/// otherwise the scrutinee equals the pattern (which binds the pattern's names).
fn arm_condition(scrutinee: &Expr, pattern: &Expr) -> Expr {
    match head_name(pattern) {
        Some("true") => scrutinee.clone(),
        Some("false") => ex(ExprKind::Not(Box::new(scrutinee.clone())), scrutinee.span),
        _ => bin(BinaryOp::Eq, scrutinee.clone(), pattern.clone()),
    }
}

fn printer_member_kind(m: &Member) -> &'static str {
    match m {
        Member::State(_) => "state",
        Member::Action(_) => "action",
        Member::Claim(_) => "a claim",
        Member::Setting(_) => "setting",
        Member::Requires(_) => "requires",
        _ => "this declaration",
    }
}

// ---- Knowledge a team asserts about a provider ----------------------------------------------------

/// One extension's check: the extended provider's sealed model on its own, with the team's
/// assertions as claims (2026-12-11, SEAL-2): an assertion the provider's own behaviour
/// contradicts is reported.
#[derive(Clone, Debug)]
pub struct Bench {
    /// The extension: `TrustedCache`.
    pub component: String,
    /// What it extends: `VolatileStore`, with its library and version.
    pub extends: Vec<(String, Option<(String, u32)>)>,
    pub composition: Composition,
    /// Per assertion: the provider's own guarantees that speak of each of its actions (for
    /// naming what contradicts it).
    pub guarantees: Vec<(String, String)>,
}

/// The contract's `start(s)`, renamed in a bench away from the elaborator's `start` state.
const START: &str = "start-value";

/// The benches of every extension in the spec that asserts something.
pub fn benches(spec: &Spec, libs: &[LibraryFile]) -> Result<Vec<Bench>, Errs> {
    // `extends K as k` (S-11): read as the composition reads it.
    let mut spec = spec.clone();
    let mut read_libs: Vec<LibraryFile> = libs.to_vec();
    let errs = crate::scope::extension_aliases(&mut spec, &mut read_libs);
    if !errs.is_empty() {
        return Err(errs);
    }
    let (spec, libs) = (&spec, &read_libs[..]);
    let mut errors = Vec::new();
    let lib = Lib::new(spec, libs, &mut errors);
    let mut out = Vec::new();
    for item in &spec.items {
        let Item::Component(c) = item else { continue };
        if c.extends.is_empty() {
            continue;
        }
        errors.extend(extension_errors(c, &lib));
        if !errors.is_empty() {
            continue;
        }
        match bench(c, &lib) {
            Ok(b) => out.push(b),
            Err(e) => errors.extend(e),
        }
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors)
    }
}

fn bench(c: &Component, lib: &Lib) -> Result<Bench, Errs> {
    let decl = format!("component `{}`", c.name.text);
    let span = c.span;
    let [p] = c.extends.as_slice() else {
        return Err(vec![err(span, &decl, "checking an extension of several components is not yet supported")]);
    };
    let Some((pc, _)) = lib.providers.get(&p.text).copied() else {
        return Err(vec![err(p.span, &decl, format!("`{}` is not a provider a library declares", p.text))]);
    };
    // Everything it publishes: the contracts it satisfies (2026-12-11).
    let contracts: Vec<&Component> = pc.satisfies.iter().filter_map(|s| lib.contracts.get(&s.name.text).map(|(k, _)| *k)).collect();
    let contract = contracts.first().copied();
    let mut members: Vec<Member> = Vec::new();
    let mut notes = Vec::new();
    let mut steps = HashMap::new();
    let mut claims = HashMap::new();
    let mut states = HashMap::new();
    // The contract's world. An indexed open type (`type Value(s : Slot)`) is read with one set
    // of values for every index.
    let mut dropped: HashSet<String> = HashSet::new();
    let mut signatures: HashMap<String, Vec<Param>> = HashMap::new();
    for m in contracts.iter().flat_map(|k| k.members.iter()) {
        match m {
            Member::Type(t) if !t.params.is_empty() && t.definition.is_none() => {
                dropped.insert(t.name.text.clone());
                notes.push((NoteKind::Assumed, t.span, format!(
                    "in checking `{}`: `type {}{}` is read with one set of values for every {} (an open type indexed by values is not yet supported)",
                    c.name.text,
                    t.name.text,
                    crate::elab::params_text(Some(&t.params)),
                    t.params.iter().map(|x| format!("`{}`", x.name.text)).collect::<Vec<_>>().join(", ")
                )));
                members.push(Member::Type(TypeDecl { name: t.name.clone(), params: vec![], definition: None, span: t.span }));
            }
            Member::Type(_) | Member::Entity(_) | Member::Given(_) => members.push(m.clone()),
            Member::Action(a) => {
                signatures.entry(a.name.text.clone()).or_insert_with(|| a.params.clone());
            }
            _ => {}
        }
    }
    let drop_index = |t: &TypeExpr| -> TypeExpr {
        if dropped.contains(&t.name.text) {
            TypeExpr { name: t.name.clone(), args: vec![], labelled: Vec::new(), maybe: t.maybe, to: t.to.clone(), span: t.span }
        } else {
            t.clone()
        }
    };
    let drop_params = |ps: &[Param]| -> Vec<Param> { ps.iter().map(|x| Param { name: x.name.clone(), ty: x.ty.as_ref().map(drop_index) }).collect() };
    for m in members.iter_mut() {
        if let Member::Given(g) = m {
            g.result = drop_index(&g.result);
            g.params = g.params.as_ref().map(|ps| drop_params(ps));
            // `start` is a name the elaborator generates (the start state).
            if g.name.text == "start" {
                g.name.text = START.into();
                notes.push((NoteKind::Assumed, g.span, format!("in checking `{}`: the contract's `start(s)` is named `{START}(s)` here, as the elaborator uses `start` for the start state", c.name.text)));
            }
        }
    }
    // `never(a)` (2026-12-13): checked against the provider's own model through a flag `a` sets.
    let nevers: Vec<String> = c
        .members
        .iter()
        .filter_map(|m| match m {
            Member::Claim(k) if k.kind == ClaimKind::Asserts => match k.body.as_ref().map(|b| &b.kind) {
                Some(ExprKind::Apply { function, args }) if head_name(function) == Some("never") && args.len() == 1 => match &args[0].value.kind {
                    ExprKind::Name(a) => Some(a.clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        })
        .collect();
    for a in &nevers {
        let flag = format!("$took-{a}");
        states.insert(flag.clone(), StateRole { ghost: true, ..Default::default() });
        members.push(Member::State(State { ghost: true, store: None, name: nm(&flag, span), params: None, result: Some(named("Boolean", span)), start: Some(name_e("false", span)), span }));
    }
    // The provider's sealed model: its state, and its actions as the environment's steps.
    let mut model_states = Vec::new();
    for m in &pc.members {
        match m {
            Member::State(s) => {
                model_states.push(s.name.text.clone());
                states.insert(s.name.text.clone(), StateRole { owner: Some(p.text.clone()), ..Default::default() });
                members.push(Member::State(State { result: s.result.as_ref().map(drop_index), params: s.params.as_ref().map(|ps| drop_params(ps)), ..s.clone() }));
            }
            Member::Action(a) => {
                let mut a = a.clone();
                // Parameter types from the contract's signature of the same action.
                if let Some(sig) = signatures.get(&a.name.text) {
                    if sig.len() == a.params.len() {
                        a.params = drop_params(sig).into_iter().zip(&a.params).map(|(t, x)| Param { name: x.name.clone(), ty: t.ty }).collect();
                    }
                }
                let mut effects = Vec::new();
                for e in a.effect_list() {
                    match e {
                        // Never read as code: no effect, and said so.
                        Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                            notes.push((NoteKind::NotYetExpressible, *span, format!("in `{}` `{}`: `<placeholder: {t}>` is read as no effect; what `{}` is checked against rests on it", p.text, a.name.text, c.name.text)));
                        }
                        Effect::Nothing(_) => {}
                        other => effects.push(other.clone()),
                    }
                }
                // Bookkeeping the assertion's terms need, inferred by the tool: the last value
                // written to each slot.
                if a.name.text == "write" && a.params.len() == 2 {
                    effects.push(assign(
                        apply_e("last-written", vec![name_e(&a.params[0].name.text, span)], span),
                        name_e(&a.params[1].name.text, span),
                    ));
                }
                if nevers.contains(&a.name.text) {
                    effects.push(assign(name_e(&format!("$took-{}", a.name.text), span), name_e("true", span)));
                }
                a.effects = Some(effects);
                steps.insert(a.name.text.clone(), StepRole::Provider(ProviderAction { binding: p.text.clone(), provider: p.text.clone(), action: a.name.text.clone() }));
                members.push(Member::Action(a));
            }
            Member::Placeholder(x) => notes.push((NoteKind::NotYetExpressible, x.span, format!("in `{}`: <placeholder: {}>", p.text, x.text))),
            _ => {}
        }
    }
    // The extension's own additions: behaviour, and assertions.
    let version = lib.version_of(&p.text);
    let mut guarantees = Vec::new();
    for m in pc.members.iter().chain(contracts.iter().flat_map(|k| k.members.iter())) {
        if let Member::Claim(k) = m {
            guarantees.push((k.name.text.clone(), k.body.as_ref().map(printer::expr).unwrap_or_default()));
        }
    }
    let uses_written = c.members.iter().any(|m| matches!(m, Member::Claim(k) if k.body.as_ref().is_some_and(|b| names_in(b).contains("last-written"))));
    if uses_written {
        states.insert("last-written".into(), StateRole { ghost: true, ..Default::default() });
        members.push(Member::State(State {
            ghost: true,
            store: None,
            name: nm("last-written", span),
            params: Some(vec![Param { name: nm("s", span), ty: Some(named("Slot", span)) }]),
            result: Some(named("Value", span)),
            start: Some(apply_e(START, vec![name_e("s", span)], span)),
            span,
        }));
        notes.push((NoteKind::Assumed, span, format!(
            "in checking `{}`: `last-written(s)` is the last value written to `s`, or `start(s)` if none has been; the tool keeps it from `write`'s history (bookkeeping a claim needs, inferred, 2026-12-11)",
            c.name.text
        )));
    } else {
        // Without the assertion's bookkeeping, `write` must not name it.
        for m in members.iter_mut() {
            if let Member::Action(a) = m {
                if let Some(es) = &mut a.effects {
                    es.retain(|e| !matches!(e, Effect::Assign { target, .. } if head_name(target) == Some("last-written")));
                }
            }
        }
    }
    for m in &c.members {
        match m {
            Member::Action(a) => {
                steps.insert(a.name.text.clone(), StepRole::Provider(ProviderAction { binding: c.name.text.clone(), provider: c.name.text.clone(), action: a.name.text.clone() }));
                members.push(m.clone());
            }
            Member::Claim(k) if k.kind == ClaimKind::Asserts => {
                let Some(body) = &k.body else { continue };
                if has_placeholder(body) {
                    return Err(vec![err(k.span, &format!("asserts `{}` of `{}`", k.name.text, c.name.text), super::system::PLACEHOLDER_ASSERTS)]);
                }
                // `never(a)`: the flag `a` sets stays unset.
                let never = match &body.kind {
                    ExprKind::Apply { function, args } if head_name(function) == Some("never") && args.len() == 1 => match &args[0].value.kind {
                        ExprKind::Name(a) => Some(bin(BinaryOp::Eq, name_e(&format!("$took-{a}"), span), name_e("false", span))),
                        _ => None,
                    },
                    _ => None,
                };
                let body = never.as_ref().unwrap_or(body);
                let body = map_names(body, &mut Vec::new(), &|n| (n == "start").then(|| name_e(START, span)));
                let mut model_states = model_states.clone();
                model_states.extend(nevers.iter().map(|a| format!("$took-{a}")));
                let body = reads(&body, &model_states).map_err(|m| vec![err(k.span, &format!("asserts `{}`", k.name.text), m)])?;
                claims.insert(k.name.text.clone(), ClaimOwner::Asserted { provider: p.text.clone(), version: version.as_ref().map(|v| v.1).unwrap_or(0), binding: c.name.text.clone(), loaded: version.as_ref().map(|v| v.1) });
                members.push(Member::Claim(Claim { kind: ClaimKind::Guarantee, name: k.name.clone(), body: Some(body), by: vec![], span: k.span }));
            }
            Member::Claim(k) => notes.push((NoteKind::NotElaborated, k.span, format!("`{}` in `{}`: an extension adds behaviour and assertions; its `{}` is not checked here", k.name.text, c.name.text, k.kind.keyword()))),
            Member::Placeholder(x) => notes.push((NoteKind::NotYetExpressible, x.span, format!("<placeholder: {}>", x.text))),
            _ => members.push(m.clone()),
        }
    }
    let flat = Spec {
        items: vec![Item::Component(Component {
            kind: ComponentKind::Component,
            name: c.name.clone(),
            params: None,
            satisfies: Vec::new(),
            extends: Vec::new(),
            extends_args: Vec::new(),
            extends_as: Vec::new(),
            members,
            span,
        })],
        surface: 0,
    };
    let composition = Composition {
        component: c.name.text.clone(),
        flat,
        choice: Vec::new(),
        steps,
        states,
        claims,
        pinned: Vec::new(),
        notes,
        providers: vec![ProviderUse { local: false, binding: c.name.text.clone(), provider: p.text.clone(), library: version.clone(), contract: contract.map(|k| k.name.text.clone()), role: format!("extended by `{}`", c.name.text), holds_state: false }],
        labels: HashMap::new(),
        strict_types: true,
        logs: Vec::new(),
        claim_texts: c.members.iter().filter_map(|m| match m { Member::Claim(k) => Some((k.name.text.clone(), k.body.as_ref().map(printer::expr).unwrap_or_default())), _ => None }).collect(),
        contracts: Vec::new(),
        proofs: Vec::new(),
        links: Vec::new(),
        basis: Basis::default(),
    };
    Ok(Bench { component: c.name.text.clone(), extends: vec![(p.text.clone(), version)], composition, guarantees })
}

/// PROVISIONAL `read(s)`, in a store's published terms: what a read of slot `s` returns, from the
/// sealed model (its comment: the held value, or `start(s)`; for a store whose writes land, the
/// pending write, then the landed one). Only `read(s) = e` (or `e = read(s)`) is read.
fn reads(e: &Expr, model: &[String]) -> Result<Expr, String> {
    let span = e.span;
    let is_read = |x: &Expr| -> Option<Expr> {
        match &x.kind {
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "read") && args.len() == 1 => Some(args[0].value.clone()),
            _ => None,
        }
    };
    let has = |n: &str| model.iter().any(|m| m == n);
    let read_is = |s: Expr, v: Expr| -> Result<Expr, String> {
        let st = |f: &str| apply_e(f, vec![s.clone()], span);
        let some = |x: Expr| apply_e("some", vec![x], span);
        let none = || name_e("none", span);
        let start_is = bin(BinaryOp::Eq, v.clone(), apply_e(START, vec![s.clone()], span));
        if has("held") {
            Ok(bin(BinaryOp::Or, bin(BinaryOp::Eq, st("held"), some(v.clone())), bin(BinaryOp::And, bin(BinaryOp::Eq, st("held"), none()), start_is)))
        } else if has("pending") && has("landed") {
            let landed = bin(BinaryOp::Or, bin(BinaryOp::Eq, st("landed"), some(v.clone())), bin(BinaryOp::And, bin(BinaryOp::Eq, st("landed"), none()), start_is));
            Ok(bin(BinaryOp::Or, bin(BinaryOp::Eq, st("pending"), some(v)), bin(BinaryOp::And, bin(BinaryOp::Eq, st("pending"), none()), landed)))
        } else {
            Err("`read(s)` is read from a store's model holding `held`, or `pending` and `landed`; this one has neither".into())
        }
    };
    let kind = match &e.kind {
        ExprKind::Binary { op: BinaryOp::Eq, left, right } => {
            if let Some(s) = is_read(left) {
                return read_is(s, (**right).clone());
            }
            if let Some(s) = is_read(right) {
                return read_is(s, (**left).clone());
            }
            e.kind.clone()
        }
        ExprKind::Binary { op, left, right } => ExprKind::Binary { op: *op, left: Box::new(reads(left, model)?), right: Box::new(reads(right, model)?) },
        ExprKind::Not(x) => ExprKind::Not(Box::new(reads(x, model)?)),
        ExprKind::Quantified { quantifier, binders, body } => ExprKind::Quantified { quantifier: *quantifier, binders: binders.clone(), body: Box::new(reads(body, model)?) },
        ExprKind::At { expr, context } => ExprKind::At { expr: Box::new(reads(expr, model)?), context: context.clone() },
        other => other.clone(),
    };
    if names_in(&ex(kind.clone(), span)).contains("read") {
        return Err("`read(s)` is read only on one side of `=` (`read(s) = last-written(s)`)".into());
    }
    Ok(ex(kind, span))
}

/// Does any claim in the spec say `distinct-by(id)`?
fn uses_distinct_by_id(spec: &Spec) -> bool {
    fn has(e: &Expr) -> bool {
        if let ExprKind::Apply { function, args } = &e.kind {
            if head_name(function) == Some("distinct-by") && matches!(args.as_slice(), [a] if matches!(&a.value.kind, ExprKind::Name(n) if n == "id")) {
                return true;
            }
        }
        e.children().into_iter().any(has)
    }
    spec.items.iter().any(|i| match i {
        Item::Component(c) => c.members.iter().any(|m| matches!(m, Member::Claim(k) if k.body.as_ref().is_some_and(has))),
        _ => false,
    })
}

/// The root view `n` of a pipeline renamed to `$distinct:n`, read below as the log's distinct
/// contents.
fn mark_root(e: &Expr, n: &str) -> Expr {
    match &e.kind {
        ExprKind::Name(x) if x == n => name_e(&format!("$distinct:{n}"), e.span),
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } => ex(ExprKind::Binary { op: BinaryOp::Pipe, left: Box::new(mark_root(left, n)), right: right.clone() }, e.span),
        _ => e.clone(),
    }
}

/// After the views are read: `X.contents` reached through a `$distinct:` marker becomes
/// `X.distinct`.
fn redirect_distinct(e: &Expr, _logs: &[String]) -> Expr {
    match &e.kind {
        ExprKind::Name(n) if n.ends_with(".contents#distinct") => name_e(&n.replace(".contents#distinct", ".distinct"), e.span),
        _ => e.map_children(&mut |c| redirect_distinct(c, _logs)),
    }
}
