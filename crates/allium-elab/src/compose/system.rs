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

use super::call::{LogInstance, is_scope_value};
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Is this spec a composition of its own components (a component holding instances)?
pub fn is_system_form(spec: &Spec) -> bool {
    spec.items.iter().any(|i| matches!(i, Item::Component(c) if c.members.iter().any(|m| matches!(m, Member::Instance(_)))))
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
}

impl Inst<'_> {
    fn describe(&self) -> String {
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
}

impl Piece {
    /// This piece followed by `next`, another component's part of the same step: `next` must not
    /// read what this piece writes (the parts of a step are applied together).
    fn then(&self, next: &Piece, decl: &str, span: Span) -> Result<Piece, ElabError> {
        let clash: Vec<&String> = next.reads.intersection(&self.writes).collect();
        if !clash.is_empty() {
            return Err(err(span, decl, format!(
                "one step here reads {} after an earlier part of the same step writes it; events chained in one step are applied together, so this is not yet supported",
                clash.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")
            )));
        }
        Ok(self.join(next))
    }

    /// This piece followed by `next`, a later part of the same action: every part of one action
    /// reads the state before it (Event-B), so nothing is checked.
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
        p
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
    /// For each store instance: the flat states placed in it.
    placed: BTreeMap<String, Vec<String>>,
    /// Declared state, by flat name, for restarts.
    declared: HashMap<String, State>,
    contracts: Vec<String>,
}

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
            placed: BTreeMap::new(),
            declared: HashMap::new(),
            contracts: Vec::new(),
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

    fn finish(self) -> Composition {
        let choice = self.choice();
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
            })
            .collect();
        let mut items = vec![Item::Component(Component {
            kind: ComponentKind::Component,
            name: self.comp.name.clone(),
            params: None,
            satisfies: Vec::new(),
            extends: Vec::new(),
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
            flat: Spec { items },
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
            proofs: Vec::new(),
            links: Vec::new(),
            basis: self.basis,
        }
    }

    fn run(&mut self, call: &'a Expr) {
        self.instantiate(call);
        if !self.errors.is_empty() {
            return;
        }
        self.world();
        self.claims_of_contracts();
        self.decide_kinds();
        self.state();
        if !self.errors.is_empty() {
            return;
        }
        self.events();
        self.store_steps();
        self.kept_logs();
        self.provider_notes();
    }

    // ---- Instances ----------------------------------------------------------------------------

    /// The component or provider a name refers to: the spec's own, or a library's.
    fn component(&self, n: &str) -> Option<(&'a Component, Option<(String, u32)>)> {
        if let Some(c) = self.local.get(n) {
            return Some((c, None));
        }
        self.lib.providers.get(n).map(|(c, _)| (*c, self.lib.version_of(n)))
    }

    fn instantiate(&mut self, call: &'a Expr) {
        let comp = self.comp;
        let decl = format!("component `{}`", comp.name.text);
        // The composition's parameters, bound by the deployment's call.
        let args = self.bind_args(comp, call, &self.system.clone(), "the deployment");
        let Some(args) = args else { return };
        self.contracts.extend(comp.satisfies.iter().map(|s| s.name.text.clone()));
        // Each instance it holds.
        for m in &comp.members {
            match m {
                Member::Instance(i) => {
                    let Some(head) = head_name(&i.call) else {
                        self.error(i.span, &decl, format!("`{} = ...`: expected a component called with its parameters", i.name.text));
                        continue;
                    };
                    let Some(uc) = self.local.get(head).copied() else {
                        self.error(i.call.span, &decl, format!("`{head}` is not a component of this spec"));
                        continue;
                    };
                    if uc.members.iter().any(|m| matches!(m, Member::Instance(_))) {
                        self.error(i.call.span, &decl, "a composition inside a composition is not yet supported");
                        continue;
                    }
                    let mut bound = BTreeMap::new();
                    let given = call_args(&i.call);
                    for p in uc.header() {
                        let Some(a) = given.iter().find(|a| a.label.as_deref() == Some(p.name.text.as_str())) else {
                            self.error(i.call.span, &decl, format!("`{}` needs `{}`", head, p.name.text));
                            continue;
                        };
                        let b = match &a.value.kind {
                            ExprKind::Name(n) if args.contains_key(n) => args[n].clone(),
                            ExprKind::Placeholder(t) => Bound::Placeholder(t.clone()),
                            _ => Bound::Value(a.value.clone()),
                        };
                        bound.insert(p.name.text.clone(), b);
                    }
                    for a in &given {
                        if !a.label.as_ref().is_some_and(|l| uc.header().iter().any(|p| &p.name.text == l)) {
                            self.error(a.value.span, &decl, format!("`{head}` has no parameter `{}`", a.label.clone().unwrap_or_else(|| printer::expr(&a.value))));
                        }
                    }
                    self.contracts.extend(uc.satisfies.iter().map(|s| s.name.text.clone()));
                    self.instances.insert(i.name.text.clone(), Inst { name: i.name.text.clone(), comp: uc, library: None, local: true, args: bound, kind: Kind::User });
                }
                Member::State(s) => self.error(s.span, &decl, "a composition holds instances and promises; its state belongs to the components it holds"),
                Member::Action(a) => self.error(a.span, &decl, "a composition holds instances and promises; its actions belong to the components it holds"),
                _ => {}
            }
        }
        // The composition's own parameters, for its contracts.
        self.instances.insert(
            self.system.clone(),
            Inst { name: self.system.clone(), comp, library: None, local: true, args, kind: Kind::User },
        );
    }

    /// The arguments of a call of `c`, each bound to an instance, a value or a type. Instances a
    /// call creates are named after the binding or the parameter (`requests`, `desk-scratch`).
    fn bind_args(&mut self, c: &'a Component, call: &'a Expr, path: &str, decl: &str) -> Option<BTreeMap<String, Bound>> {
        let given = call_args(call);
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
                self.error(call.span, decl, format!("`{}` needs `{}`", c.name.text, p.name.text));
                return None;
            };
            let sub = if path == self.system && a.label.is_some() { p.name.text.clone() } else { format!("{path}.{}", a.label.clone().unwrap_or_else(|| (i + 1).to_string())) };
            let is_type = p.ty.as_ref().is_some_and(|t| t.name.text == "Type");
            let b = if is_type {
                match &a.value.kind {
                    ExprKind::Name(n) => Bound::Type(n.clone()),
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
                    let pc = self.instances[inst].comp;
                    if pc.name.text != ty.name.text && !pc.satisfies.iter().any(|s| s.name.text == ty.name.text) {
                        self.error(a.value.span, decl, format!("`{}` does not satisfy `{}`, which `{}` of `{}` requires", pc.name.text, ty.name.text, p.name.text, c.name.text));
                        return None;
                    }
                }
            }
            out.insert(p.name.text.clone(), b);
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
                        let args = if pc.params.is_some() { self.bind_args(pc, e, path, decl)? } else {
                            if !call_args(e).is_empty() {
                                self.error(e.span, decl, format!("`{}` takes no arguments", pc.name.text));
                                return None;
                            }
                            BTreeMap::new()
                        };
                        let local = self.local.contains_key(&pc.name.text);
                        let kind = if pc.satisfies.iter().any(|s| s.name.text == "RecordStore") { Kind::Store } else { Kind::Model };
                        self.instances.insert(inst_name.to_string(), Inst { name: inst_name.to_string(), comp: pc, library, local, args, kind });
                        Some(Bound::Inst(inst_name.to_string()))
                    }
                    _ => Some(Bound::Value(e.clone())),
                }
            }
        }
    }

    /// A provider is run only where some component takes part in one of its actions; otherwise
    /// its own steps cannot change anything a claim or a component reads (its inputs cannot be
    /// refused, PRIN-10), and it is left out (cone of influence).
    fn decide_kinds(&mut self) {
        let mut received: HashSet<String> = HashSet::new();
        for u in self.instances.values().filter(|i| i.kind == Kind::User) {
            for m in &u.comp.members {
                let Member::Action(a) = m else { continue };
                if let Some((x, _, _)) = a.with.as_ref().and_then(split_call) {
                    if let Some(Bound::Inst(j)) = u.args.get(&x) {
                        received.insert(j.clone());
                    }
                }
            }
        }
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
            let why = format!(
                "`{n}` ({}) is not run: no component takes part in any of its actions, none of its guarantees can be checked, and it cannot refuse an input (PRIN-10), so its own steps (faults included) change nothing a claim or a component reads. What is appended to it is kept",
                i.describe()
            );
            self.basis.not_run.push(why.clone());
            self.note(NoteKind::Assumed, i.comp.span, why);
            self.instances.get_mut(&n).unwrap().kind = Kind::NotRun;
        }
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

    fn rename(&self, inst: &str, e: &Expr, bound: &[String]) -> Expr {
        let f = self.renamer(inst);
        let mut b = bound.to_vec();
        map_names(e, &mut b, &f)
    }

    fn rename_type(&self, inst: &str, t: &TypeExpr) -> TypeExpr {
        let i = &self.instances[inst];
        let mut out = TypeExpr { args: t.args.iter().map(|a| self.rename(inst, a, &[])).collect(), ..t.clone() };
        if let Some(Bound::Type(n)) = i.args.get(&t.name.text) {
            out.name = nm(n, t.name.span);
        }
        out
    }

    fn rename_effect(&self, inst: &str, e: &Effect, bound: &[String]) -> Effect {
        let f = self.renamer(inst);
        let mut b = bound.to_vec();
        map_effect(e, &mut b, &f)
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
                    _ => self.error(Span::default(), "the world", "only declarations of the world belong outside a component"),
                }
            }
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

    /// The guarantees of the contracts each component satisfies, in flat terms: a contract
    /// parameter typed as a log is the sequence of appends the instance bound to it takes part
    /// in.
    fn claims_of_contracts(&mut self) {
        let users: Vec<String> = self.instances.values().filter(|i| i.kind == Kind::User).map(|i| i.name.clone()).collect();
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
                // Each contract parameter: the sequence it names, a value, or a placeholder.
                let mut sub: HashMap<String, Expr> = HashMap::new();
                let mut placeholders: HashMap<String, String> = HashMap::new();
                for (p, a) in header.iter().zip(&s.args) {
                    let target = match &a.kind {
                        ExprKind::Name(n) => inst.args.get(n).cloned(),
                        ExprKind::Placeholder(t) => Some(Bound::Placeholder(t.clone())),
                        _ => None,
                    };
                    match target {
                        Some(Bound::Inst(j)) => {
                            // A log no guarantee reads is not kept: its contents would only
                            // multiply the states.
                            let read = k.members.iter().any(|m| matches!(m, Member::Claim(c) if c.body.as_ref().is_some_and(|b| names_in(b).contains(&p.name.text))));
                            let is_log = read && p.ty.as_ref().is_some_and(|t| t.name.text == "AppendLog");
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
                                match self.logs.get(&j) {
                                    Some(m0) if m0 != &msg => {
                                        self.error(a.span, &decl, format!("`{j}` is read as a log of `{m0}` and of `{msg}`; one log, one kind of message, for now"));
                                        continue;
                                    }
                                    _ => {
                                        self.logs.insert(j.clone(), msg);
                                    }
                                }
                                sub.insert(p.name.text.clone(), name_e(&format!("{j}.contents"), a.span));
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
                        _ => self.error(a.span, &decl, format!("`{}` is not a parameter of `{}`", printer::expr(a), inst.comp.name.text)),
                    }
                }
                for m in &k.members {
                    let Member::Claim(c) = m else { continue };
                    let name = if self.claims.contains_key(&c.name.text) { format!("{u}.{}", c.name.text) } else { c.name.text.clone() };
                    let Some(body) = &c.body else { continue };
                    let f = |n: &str| sub.get(n).cloned();
                    let flat = map_names(body, &mut Vec::new(), &f);
                    let mentions = names_in(body);
                    let resting: Vec<String> = placeholders.iter().filter(|(p, _)| mentions.contains(*p)).map(|(p, t)| format!("`{}` of `{}` is bound to <placeholder: {t}>", p, k.name.text)).collect();
                    if !resting.is_empty() {
                        self.basis.claim_placeholders.insert(name.clone(), resting);
                    }
                    self.claims.insert(name.clone(), ClaimOwner::Contract { contract: k.name.text.clone() });
                    self.claim_texts.insert(name.clone(), printer::expr(body));
                    self.members.push(Member::Claim(Claim { kind: c.kind, name: nm(&name, c.name.span), body: Some(flat), by: c.by.clone(), span: c.span }));
                }
            }
            // A component's own guarantees, in no contract: private.
            for m in &inst.comp.members {
                let Member::Claim(c) = m else { continue };
                let Some(body) = &c.body else { continue };
                let name = format!("{u}.{}", c.name.text);
                let flat = self.rename(&u, body, &[]);
                self.claims.insert(name.clone(), ClaimOwner::Component);
                self.claim_texts.insert(name.clone(), printer::expr(body));
                self.members.push(Member::Claim(Claim { kind: c.kind, name: nm(&name, c.name.span), body: Some(flat), by: c.by.clone(), span: c.span }));
            }
        }
    }

    /// Each kept log: its contents, and the append events added to them.
    fn kept_logs(&mut self) {
        let span = self.comp.span;
        for (name, msg) in self.logs.clone() {
            let contents = format!("{name}.contents");
            let ty = TypeExpr { name: nm("$List", span), args: vec![name_e(&msg, span)], maybe: false, to: None, span };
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
                        if a.with.is_some() {
                            continue;
                        }
                        self.own_event(n, a);
                    }
                }
                Kind::Model => {
                    for m in &inst.comp.members {
                        let Member::Action(a) = m else { continue };
                        if inputs.contains(&(n.clone(), a.name.text.clone())) {
                            continue;
                        }
                        self.provider_event(n, a);
                    }
                }
                Kind::Store | Kind::NotRun => {}
            }
        }
    }

    /// A component's own action, with what its outputs cause.
    fn own_event(&mut self, u: &str, a: &'a Action) {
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
    fn provider_event(&mut self, j: &str, a: &'a Action) {
        let decl = format!("`{j}.{}`", a.name.text);
        let inst = self.instances[j].clone();
        let role = StepRole::Provider(ProviderAction { binding: j.to_string(), provider: inst.comp.name.text.clone(), action: a.name.text.clone() });
        // The receivers: component actions written `with x.y(...)`, x bound to `j`, y this action.
        let mut receivers: Vec<(String, &'a Action, Vec<Expr>)> = Vec::new();
        for u in self.instances.values().filter(|i| i.kind == Kind::User) {
            for m in &u.comp.members {
                let Member::Action(b) = m else { continue };
                let Some((x, y, args)) = b.with.as_ref().and_then(split_call) else { continue };
                if y == a.name.text && matches!(u.args.get(&x), Some(Bound::Inst(k)) if k == j) {
                    receivers.push((u.name.clone(), b, args));
                }
            }
        }
        if receivers.len() > 1 {
            self.error(a.span, &decl, "more than one component taking part in one provider action is not yet supported");
            return;
        }
        let Some((u, b, pats)) = receivers.pop() else {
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
        };
        let bdecl = format!("action `{}` of `{u}`", b.name.text);
        if pats.len() != a.params.len() {
            self.error(b.span, &bdecl, format!("`{j}.{}` takes {} argument(s), found {}", a.name.text, a.params.len(), pats.len()));
            return;
        }
        // The receiver's parameters, renamed apart from the provider's.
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
        // Each provider parameter is given by the receiver's pattern, which must take every
        // message (a refutable pattern would leave some deliveries to nobody).
        let mut sub: HashMap<String, Expr> = HashMap::new();
        for (p, pat) in a.params.iter().zip(&pats) {
            if !self.irrefutable(pat, &b.params) {
                self.error(pat.span, &bdecl, format!("`with {j}.{}(...)`: the pattern `{}` does not take every message; taking part in only some of a provider's events is not yet supported", a.name.text, printer::expr(pat)));
                return;
            }
            sub.insert(p.name.text.clone(), map_names(pat, &mut Vec::new(), &rf));
        }
        let provider_params: Vec<String> = Vec::new();
        let owner = match self.provider_body(j, a, &sub, &provider_params, &decl) {
            Ok(p) => p,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let bparams: Vec<String> = b.params.iter().map(|p| ren[&p.name.text].clone()).collect();
        // The receiver's body, its parameters renamed.
        let renamed = Action {
            params: b.params.iter().map(|p| Param { name: nm(&ren[&p.name.text], p.name.span), ty: p.ty.clone() }).collect(),
            guard: b.guard.iter().map(|g| map_names(g, &mut Vec::new(), &rf)).collect(),
            effects: b.effects.as_ref().map(|es| es.iter().map(|e| map_effect(e, &mut Vec::new(), &rf)).collect()),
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
        for t in takes.iter_mut() {
            t.labels.insert(0, format!("{u}.{}", b.name.text));
        }
        // Where the receiver's `when` does not hold, it ignores the input (PRIN-10).
        if !renamed.guard.is_empty() {
            let guards: Vec<Expr> = renamed.guard.iter().map(|g| self.rename(&u, g, &bparams)).collect();
            let negated = ex(ExprKind::Not(Box::new(conj(guards.clone()).unwrap())), b.span);
            let mut reads = BTreeSet::new();
            for g in &guards {
                self.state_names(g, &mut reads);
            }
            takes.push(Piece {
                guards: vec![negated],
                labels: vec![format!("{u} ignores it")],
                ignored: vec![format!("`{u}` ignores `{j}.{}` where `{}` does not hold (`{}`)", a.name.text, b.guard.iter().map(printer::expr).collect::<Vec<_>>().join(", "), b.name.text)],
                reads,
                ..Default::default()
            });
        }
        let combos = match product(vec![owner, takes], &decl, a.span) {
            Ok(c) => c,
            Err(e) => {
                self.errors.push(e);
                return;
            }
        };
        let several = combos.len() > 1;
        for mut p in combos {
            p.params = b.params.iter().map(|x| Param { name: nm(&ren[&x.name.text], x.name.span), ty: None }).collect();
            p.parts.insert(j.to_string());
            p.parts.insert(u.clone());
            let name = step_name(&format!("{j}.{}", a.name.text), &p, several);
            self.add_step(name, p, role.clone(), a.span);
        }
    }

    /// Does `pat` take every value of its type? A name bound by the receiver, `_`, or a
    /// constructor of a sum with one alternative applied to such patterns.
    fn irrefutable(&self, pat: &Expr, params: &[Param]) -> bool {
        match &pat.kind {
            ExprKind::Name(n) if n == "_" => true,
            ExprKind::Name(n) => params.iter().any(|p| &p.name.text == n),
            ExprKind::Apply { function, args } => {
                let Some(c) = head_name(function) else { return false };
                let Some(sum) = self.ctor_sum.get(c) else { return false };
                self.sums[sum].len() == 1 && args.iter().all(|a| self.irrefutable(&a.value, params))
            }
            _ => false,
        }
    }

    /// A provider action's guard and effects as the pieces of one step, its parameters replaced
    /// by `sub` where given (and kept as `params` otherwise).
    fn provider_body(&mut self, j: &str, a: &Action, sub: &HashMap<String, Expr>, params: &[String], decl: &str) -> Result<Vec<Piece>, ElabError> {
        if a.with.is_some() {
            return Err(err(a.span, decl, "a provider taking part in another's action is not yet supported"));
        }
        let f = |n: &str| sub.get(n).cloned();
        let substituted = Action {
            guard: a.guard.iter().map(|g| map_names(g, &mut Vec::new(), &f)).collect(),
            effects: a.effects.as_ref().map(|es| es.iter().map(|e| map_effect(e, &mut Vec::new(), &f)).collect()),
            ..a.clone()
        };
        let mut pieces = self.body(j, &substituted, params, decl)?;
        if a.effects.is_some() && a.effect_list().is_empty() {
            for p in pieces.iter_mut() {
                p.labels.push("nothing changes".into());
            }
        }
        Ok(pieces)
    }

    /// An action's guard and effects, in flat terms, one piece per path through its matches; each
    /// output adds what it causes in the receiving instance.
    fn body(&mut self, inst: &str, a: &Action, params: &[String], decl: &str) -> Result<Vec<Piece>, ElabError> {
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
        let paths = self.expand(inst, a.effect_list(), params, decl)?;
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

    /// Guards with the settings decided: `keep-for(8) = keep-for(n)` holds and binds `n` to 8;
    /// `off = keep-for(n)` is false. None where the guard is false in this design.
    fn decide_guards(&self, guards: Vec<Expr>, decl: &str, span: Span) -> Result<Option<Vec<Expr>>, ElabError> {
        let mut out: Vec<Expr> = Vec::new();
        let mut binds: HashMap<String, Expr> = HashMap::new();
        for g in guards {
            let g = map_names(&g, &mut Vec::new(), &|n: &str| binds.get(n).cloned());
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
        let mut paths = vec![Piece::default()];
        for e in effects {
            match e {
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
                        let effects: Vec<Effect> = arm.effects.iter().map(|x| map_effect(x, &mut Vec::new(), &f)).collect();
                        for inner in self.expand(inst, &effects, params, decl)? {
                            for p in &paths {
                                let mut q = p.join(&inner);
                                q.labels.insert(p.labels.len(), printer::expr(&arm.pattern));
                                next.push(q);
                            }
                        }
                        paths = next;
                        continue;
                    }
                    self.exhaustive(m, decl)?;
                    let mut earlier: Vec<Expr> = Vec::new();
                    for arm in &m.arms {
                        let cond = self.arm_condition(&scrutinee, &arm.pattern, &earlier, decl, m.span)?;
                        earlier.push(arm.pattern.clone());
                        let mut reads = BTreeSet::new();
                        self.state_names(&cond, &mut reads);
                        let head = Piece { guards: vec![cond], labels: vec![printer::expr(&arm.pattern)], reads, ..Default::default() };
                        let mut bound = params.to_vec();
                        bound.extend(pattern_names(&arm.pattern));
                        for inner in self.expand(inst, &arm.effects, &bound, decl)? {
                            for p in &paths {
                                next.push(p.join(&head).join(&inner));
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
                Effect::Bare(x) if output_of(x).is_some() => {
                    let (target, action, args) = output_of(x).unwrap();
                    let inputs = self.input(inst, &target, &action, &args, params, decl, x.span)?;
                    let mut next = Vec::new();
                    for p in &paths {
                        for i in &inputs {
                            next.push(p.then(i, decl, x.span)?);
                        }
                    }
                    paths = next;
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
                        if !self.states.contains_key(h) || !h.starts_with(&format!("{inst}.")) {
                            return Err(err(Span::default(), decl, format!("`{}` changes `{h}`, which is not state of `{inst}`: a component changes only its own state; another's changes through its own actions", printer::effect(other))));
                        }
                    }
                    let piece = Piece { effects: vec![r], reads, writes, ..Default::default() };
                    for p in paths.iter_mut() {
                        // Effects of one action all read the state before it (Event-B): no
                        // read-after-write check within one action.
                        p.effects.extend(piece.effects.iter().cloned());
                        p.writes.extend(piece.writes.iter().cloned());
                        p.reads.extend(piece.reads.iter().cloned());
                    }
                }
            }
        }
        Ok(paths)
    }

    /// What an output causes: the receiving instance's action, with its parameters given; where
    /// its `when` does not hold, it ignores the input (PRIN-10). An append to a kept log adds the
    /// message to its contents either way: the append is the sender's event.
    #[allow(clippy::too_many_arguments)]
    fn input(&mut self, inst: &str, target: &str, action: &str, args: &[Expr], params: &[String], decl: &str, span: Span) -> Result<Vec<Piece>, ElabError> {
        let Some(Bound::Inst(j)) = self.instances[inst].args.get(target).cloned() else {
            return Err(err(span, decl, format!("`{target}.{action}(...)`: `{target}` is not an instance `{inst}` is given")));
        };
        // The arguments read the state before the action, as every part of it does.
        let args: Vec<Expr> = args.iter().map(|a| self.rename(inst, a, params)).collect();
        let ji = self.instances[&j].clone();
        let mut appended = Vec::new();
        if action == "append" && self.logs.contains_key(&j) {
            let [m] = args.as_slice() else {
                return Err(err(span, decl, format!("`{target}.append` takes one message")));
            };
            appended.push((j.clone(), m.clone()));
        }
        let base = Piece { appended, parts: [j.clone()].into_iter().collect(), ..Default::default() };
        match ji.kind {
            Kind::NotRun => return Ok(vec![base]),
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
            let guards: Vec<Expr> = pa.guard.iter().map(|g| self.rename(&j, &map_names(g, &mut Vec::new(), &f), &[])).collect();
            let mut reads = BTreeSet::new();
            for g in &guards {
                self.state_names(g, &mut reads);
            }
            let ignore = Piece {
                guards: vec![ex(ExprKind::Not(Box::new(conj(guards).unwrap())), span)],
                labels: vec![format!("{j} ignores {action}")],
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
            return Err(err(m.span, decl, format!("the match on `{}` does not cover {}: a match must cover every case", printer::expr(&m.scrutinee), missing.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", "))));
        }
        Ok(())
    }

    /// The flat state an expression reads.
    fn state_names(&self, e: &Expr, out: &mut BTreeSet<String>) {
        for n in names_in(e) {
            if self.states.contains_key(&n) {
                out.insert(n);
            }
        }
    }

    /// One flat step, with the kept logs' contents extended by what it appends.
    fn add_step(&mut self, name: String, p: Piece, role: StepRole, span: Span) {
        let mut effects = p.effects;
        let mut by_log: BTreeMap<String, Expr> = BTreeMap::new();
        for (log, m) in &p.appended {
            let contents = format!("{log}.contents");
            let acc = by_log.remove(log).unwrap_or_else(|| name_e(&contents, span));
            by_log.insert(log.clone(), apply_e("$snoc", vec![acc, m.clone()], span));
        }
        for (log, v) in by_log {
            effects.push(Effect::Assign { target: name_e(&format!("{log}.contents"), span), value: v });
        }
        if self.steps.contains_key(&name) {
            self.error(span, &name, format!("two steps are named `{name}`"));
            return;
        }
        if !p.placeholders.is_empty() {
            self.basis.step_placeholders.insert(name.clone(), p.placeholders);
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
        self.basis.participants.insert(name.clone(), parts.into_iter().collect());
        self.steps.insert(name.clone(), role);
        self.members.push(Member::Action(Action { name: nm(&name, span), params: p.params, with: None, guard: p.guards, effects: Some(effects), span }));
    }

    // ---- Stores ---------------------------------------------------------------------------------

    /// Each store's own actions, firing on their own (METHOD-6): a restart puts what is placed in
    /// the store back to its start values where its model says so.
    fn store_steps(&mut self) {
        let stores: Vec<Inst<'a>> = self.instances.values().filter(|i| i.kind == Kind::Store).cloned().collect();
        for s in stores {
            let placed = self.placed.get(&s.name).cloned().unwrap_or_default();
            let decl = format!("`{}` ({})", s.name, s.comp.name.text);
            for m in &s.comp.members {
                let Member::Action(a) = m else { continue };
                if a.name.text == "write" {
                    continue;
                }
                if !a.guard.is_empty() || a.with.is_some() {
                    self.error(a.span, &decl, format!("the store action `{}` has a guard or takes part in another's action; only restarts are read so far", a.name.text));
                    continue;
                }
                let mut effects = Vec::new();
                let mut placeholders = Vec::new();
                let mut what = Vec::new();
                for e in a.effect_list() {
                    match e {
                        Effect::Bare(Expr { kind: ExprKind::Placeholder(t), span }) => {
                            self.note(NoteKind::NotYetExpressible, *span, format!("in {} `{}`: `<placeholder: {t}>` is read as no effect, never as code; every verdict whose run takes it rests on it", s.comp.name.text, a.name.text));
                            placeholders.push(format!("in {} `{}`: <placeholder: {t}>", s.comp.name.text, a.name.text));
                        }
                        // `every s. held(s) := none`: every slot forgets (provisional form).
                        Effect::Every { effect, .. } if matches!(&**effect, Effect::Assign { target, value } if head_name(target) == Some("held") && printer::expr(value) == "none") => {
                            for f in &placed {
                                let st = self.declared[f].clone();
                                let ps: Vec<Param> = st.params.clone().unwrap_or_default().iter().map(|p| Param { name: p.name.clone(), ty: None }).collect();
                                let args: Vec<Expr> = ps.iter().map(|p| name_e(&p.name.text, p.name.span)).collect();
                                let assign = Effect::Assign { target: apply_e(f, args, st.span), value: st.start.clone().unwrap() };
                                effects.push(if ps.is_empty() { assign } else { Effect::Every { binders: ps, effect: Box::new(assign) } });
                            }
                            what.push(format!("puts {} back to their start values", if placed.is_empty() { "nothing (nothing is placed there)".to_string() } else { crate::system::and_list(&placed.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>()) }));
                        }
                        other => {
                            self.error(a.span, &decl, format!("the store action `{}`: `{}` is not read yet (a restart is `every s. held(s) := none`, a placeholder, or `nothing changes`)", a.name.text, printer::effect(other)));
                        }
                    }
                }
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
            for m in &i.comp.members {
                if let Member::Placeholder(p) = m {
                    self.note(NoteKind::NotYetExpressible, p.span, format!("in `{}`: <placeholder: {}>", i.comp.name.text, p.text));
                }
            }
        }
    }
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
        if l.contains('.') || l.contains(" ignores ") {
            flush(&mut out, &mut arms);
            out.push_str(&format!(" / {l}"));
        } else if several || l == "nothing changes" {
            arms.push(l.clone());
        }
    }
    flush(&mut out, &mut arms);
    out
}

/// `x.y(args)`: the parameter, the action and the arguments.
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

/// An output among effects: `requests.append(pay(p))`.
fn output_of(e: &Expr) -> Option<(String, String, Vec<Expr>)> {
    split_call(e)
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
