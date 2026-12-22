//! The Allium elaborator, first cut: surface specs to proof-kernel declarations.
//!
//! It keeps proofs short and keeps the kernel hidden. A spec parsed by `allium-surface` is
//! elaborated into declarations the kernel (`allium-kernel`) checks: the world as open types and
//! axioms, money as a currency-indexed family, the state as a generated record, actions and the
//! environment's steps as transition relations of the verification library's `System`, and each
//! guarantee as a predicate with its proof obligations. A generated proof (checked by the kernel)
//! turns the obligations into the guarantee's verdict, so a proof of a guarantee is only the
//! argument: one term per obligation that needs one, the rest found by a small search.
//!
//! The world may hold sums whose alternatives carry values (`type Reply = accepted(t : Transfer) |
//! answered(t : Transfer, a : Answer)`, a later field's type depending on an earlier one), maybes
//! (`Answer?`, `some(x)`, `none`) and truth values (`Boolean`); each is an inductive type, and a
//! constructor in an action's guard binds the names it is applied to.
//!
//! Nothing from the kernel reaches a user: errors and obligations are printed in the spec's
//! words (METHOD-1a). Kernel names generated here are internal; the names a proof author may
//! use are the spec's own (`seen`, `apply.after`, `key.where`), resolved through
//! [`Elaborated::aliases`].
//!
//! Module map:
//! * [`core`]: the elaborator's terms (locals, metavariables), reduction via the kernel's
//!   evaluator, and first-order unification; re-exported from the proof engine's crate
//!   (`allium-prover`, split out on 2026-12-16), which the elaborator shares it with.
//! * [`preterm`]: proofs as written, with holes and implicit arguments; [`implicits`] says which.
//! * [`search`]: the proof search for obligations (the proof engine, `allium-prover`; its state
//!   is a value of its own, never the core's); [`engine`] is how the elaborator runs it and
//!   records it.
//! * [`compose`]: a component, the providers its deployment binds, its state placement and its
//!   processes flattened into one component, one per point of the design space;
//!   [`compose::call`] for the form of 2026-12-11 (a header of typed parameters, state declared
//!   through its store, logs typed by their messages, matches, a call-style deployment), and the
//!   check of what a team asserts about a provider it extends.
//! * `sequences`: a log's contents as a sequence, the sequence combinators claims are written
//!   with (`filter`, `map`, `contains`, `take-while`, `not`, ...), patterns, `match` as a value, and pure
//!   definitions (`def`).
//! * [`elab`], [`expr`], [`behaviour`], [`system`]: the spec, from the world to the obligations.
//! * [`proofs`]: discharging obligations for a choice of settings, and the verdicts.
//! * [`report`]: the elaboration printed in the spec's words.

#![forbid(unsafe_code)]

pub mod behaviour;
pub mod computed;
pub mod compose;
pub mod core_names;
pub use allium_prover::core;
pub mod elab;
pub mod engine;
pub mod error;
pub mod expr;
mod filters;
pub mod implicits;
pub mod invariant;
mod sequences;
mod subst;
mod scope;
pub mod pending;
pub(crate) mod obligations;
pub mod preterm;
mod probability;
pub mod proofs;
pub mod record;
pub mod report;
pub use allium_prover::script;
pub use allium_prover::search;
pub mod system;

pub use behaviour::{ClaimInfo, ClaimRole, Origin, Transition};
pub use elab::{Note, NoteKind};
pub use error::ElabError;
pub use system::{GuaranteeInfo, Obligation};

use allium_surface::ast::{Item, Member, Spec, Span};
use std::collections::HashMap;

/// The kernel's logic library (`Eq`, `And`, `Or`, `Nat`, ...).
pub const LOGIC: &str = include_str!("../../allium-kernel/tests/std.kf");
/// The verification library (`System`, `reachable`, the inductive-invariant rule).
pub const VERIFICATION: &str = include_str!("../../allium-kernel/library/verification.kf");
/// The elaborator's prelude (decisions, order on numbers, rules with implicit arguments).
/// The error for `eventually(...)`, withdrawn from the surface (decided 2026-12-13).
pub const EVENTUALLY_WITHDRAWN: &str = "`eventually` is withdrawn (decided 2026-12-13): real software never promises it, it tries three times and then fails, or backs off and then raises it to a person. State a bounded response with its escape outcome: `view |> responds(trigger, outcome | failed(...) | escalated(...), within(frame, n))`, the bound counted in a named frame (a log's postings, a pattern of the view's messages, a count, a clock's readings; PRIN-8). The trigger is a pattern of the view's messages, or a condition (`emitted(requests) |> contains(r)`) where the obligation starts when it becomes true";

pub const PRELUDE: &str = include_str!("../library/prelude.kf");

thread_local! {
    static PRELUDE_OVERRIDE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// A quantified name, its 1-based line and column, and its type as the surface writes it.
type BinderType = (String, u32, u32, String);

thread_local! {
    /// The types inferred for quantified names written without one, when asked: the name, its
    /// 1-based line and column, and the type as the surface writes it (for the migration aid).
    static BINDER_TYPES: std::cell::RefCell<Option<Vec<BinderType>>> = const { std::cell::RefCell::new(None) };
}

/// Run `f`, and return with its result the type inferred for each quantified name written
/// without one (`every p. ...`, the form withdrawn 2026-12-16), as the surface writes it: what
/// the migration aid writes in `Payment |> all(p -> ...)`. A tool, not language.
pub fn inferring_binder_types<R>(f: impl FnOnce() -> R) -> (R, Vec<(String, u32, u32, String)>) {
    let saved = BINDER_TYPES.with(|b| b.replace(Some(Vec::new())));
    let r = f();
    let out = BINDER_TYPES.with(|b| b.replace(saved)).unwrap_or_default();
    (r, out)
}

pub(crate) fn note_binder_type(name: &allium_surface::ast::Name, ty: String) {
    BINDER_TYPES.with(|b| {
        if let Some(v) = b.borrow_mut().as_mut() {
            v.push((name.text.clone(), name.span.line, name.span.column, ty));
        }
    });
}

pub(crate) fn asking_binder_types() -> bool {
    BINDER_TYPES.with(|b| b.borrow().is_some())
}

/// Run `f` with the prelude replaced by `src` on this thread: what a run sees when a library fact
/// changes (the proof record's tests, 2026-12-12).
pub fn with_prelude<R>(src: &str, f: impl FnOnce() -> R) -> R {
    PRELUDE_OVERRIDE.with(|p| *p.borrow_mut() = Some(src.to_string()));
    let r = f();
    PRELUDE_OVERRIDE.with(|p| *p.borrow_mut() = None);
    r
}

/// An environment with the libraries loaded and the implicit-argument table installed.
pub fn base_core() -> core::Core {
    let mut env = allium_kernel::Environment::new();
    let prelude = PRELUDE_OVERRIDE.with(|p| p.borrow().clone()).unwrap_or_else(|| PRELUDE.to_string());
    for (what, src) in [
        ("logic library", LOGIC),
        ("verification library", VERIFICATION),
        ("prelude", prelude.as_str()),
    ] {
        env.add_source(src)
            .unwrap_or_else(|e| panic!("the {what} does not check: {e}"));
    }
    let mut c = core::Core::new(env);
    implicits::install(&mut c);
    c
}

/// A setting as the proofs see it.
#[derive(Clone, Debug)]
pub struct SettingView {
    pub name: String,
    pub alternatives: Vec<(String, String)>,
    /// The alternatives as the spec writes them: `forever | ttl(window)`.
    pub shown: String,
}

/// An elaborated spec: the kernel environment holding every generated declaration, and what
/// the elaborator recorded about it.
pub struct Elaborated {
    pub component: String,
    /// The settings record's name in the component's namespace (`Settings`, or `$Settings`).
    pub settings_name: String,
    pub core: core::Core,
    pub aliases: HashMap<String, String>,
    pub world: Vec<String>,
    pub notes: Vec<Note>,
    pub actions: Vec<Transition>,
    pub environment: Vec<Transition>,
    pub claims: Vec<ClaimInfo>,
    pub obligations: Vec<Obligation>,
    /// Every elaborated guarantee, the stronger claims of [`pending`] included.
    pub guarantees: Vec<GuaranteeInfo>,
    /// For a claim about a log, the stronger claims it may be proved through ([`pending`]).
    pub routes: Vec<pending::PendingRoute>,
    pub settings: Vec<SettingView>,
    pub state: Vec<String>,
    /// For each state component: kept by the composition for its own working (what a store
    /// has landed, a frame bound's record), not shown in traces.
    pub internal_state: Vec<bool>,
    /// For each state component: ghost (bookkeeping) state.
    pub ghost_state: Vec<bool>,
    /// Settings the deployment fixes: only these values are explored.
    pub pinned: Vec<(String, String)>,
    /// The composition this was flattened from, if any.
    pub composition: Option<compose::Composition>,
    /// The configuration local every obligation is stated over.
    pub cfg_local: u32,
    /// The proof checker's own messages when it rejects a proof, for developers only.
    pub internal: Vec<String>,
    /// The proof record for this cell (2026-12-12, src/record.rs): what automation used for
    /// each obligation of a proof that satisfies `Invariant`, and what this run found against it.
    pub record: record::Book,
    /// How each obligation of a proof's `holds` was discharged, by obligation index.
    pub proof_hows: std::collections::HashMap<usize, invariant::How>,
    /// For each obligation of a proof's `holds` the search left open, by headline: the fields of
    /// the state what was left to prove reads (for the counterexample to induction).
    pub open_reads: std::collections::HashMap<String, Vec<String>>,
    /// How the proof engine is run: off the defaults only in tests and measurements.
    pub engine: engine::EngineSettings,
    /// Proof searches that found nothing on exactly these inputs before (2026-12-19): skipped,
    /// their open obligation reported as it was. Off unless the caller fills it.
    pub failed: FailedProofs,
    /// The proof searches run, by their budgets in words, with how many ran with each (night plan
    /// item 40, H9).
    pub budgets: std::collections::BTreeMap<String, u64>,
    /// How many times the proofs were checked in this elaboration (names each run's proofs).
    pub proof_runs: usize,
}

/// Proof searches that found nothing, keyed so that a hit can only stand for the same search on
/// the same inputs: `key` hashes the spec, every library, the proof files, the engine's settings
/// and the program itself (its own executable), so any change to any of them misses; the
/// obligation's name (its cell and index) and its statement complete the key. A hit gives the
/// open obligation exactly as the search reported it; a proof is never taken from it.
#[derive(Clone, Debug, Default)]
pub struct FailedProofs {
    pub enabled: bool,
    pub key: String,
    /// Known failures: key and obligation, to the budgets the search ran with and the message it
    /// gave (night plan item 40, H9: every stored result states its budgets and caps).
    pub known: HashMap<String, (String, String)>,
    /// Failures found in this run, and hits, for the caller to keep: key, budgets, message.
    pub found: Vec<(String, String, String)>,
    pub hits: usize,
    /// Each obligation whose open result was taken from the file this run, by kernel name, with
    /// its permission (taken without searching: the run is not clean).
    pub reused: Vec<(String, allium_kernel::TrustedAdmission)>,
    /// The budgets the reused searches ran with when they found nothing, with how many of each.
    pub reused_budgets: std::collections::BTreeMap<String, u64>,
}

/// Elaborate one point of a composed design.
pub fn elaborate_composition(c: &compose::Composition) -> Result<Elaborated, Vec<ElabError>> {
    let mut e = elaborate_with(&c.flat, Some(c)).map_err(|es| state_as_written(c, es))?;
    e.pinned = c.pinned.clone();
    e.composition = Some(c.clone());
    // `promise by proof` is type-checked (2026-12-12).
    let errs = e.link_errors();
    if !errs.is_empty() {
        return Err(state_as_written(c, errs));
    }
    Ok(e)
}

/// One meaning for the dot (S-8; scoping stock-take SC-10): the composition names an instance's
/// state `desk.sends`, which reads as member `sends` of `desk`. An error about one instance's own
/// declaration names its state as the spec does, bare.
fn state_as_written(c: &compose::Composition, errs: Vec<ElabError>) -> Vec<ElabError> {
    let mut by_instance: std::collections::HashMap<&str, Vec<&str>> = std::collections::HashMap::new();
    for k in c.states.keys() {
        if let Some((u, s)) = k.split_once('.') {
            by_instance.entry(u).or_default().push(s);
        }
    }
    let word = |ch: char| ch.is_alphanumeric() || matches!(ch, '-' | '_' | '.' | '\'');
    errs.into_iter()
        .map(|mut e| {
            let Some(d) = e.declaration.clone() else { return e };
            let owners: Vec<&&str> = by_instance.keys().filter(|u| d.contains(&format!("`{u}."))).collect();
            let [u] = owners.as_slice() else { return e };
            for s in &by_instance[**u] {
                let from = format!("{u}.{s}");
                let mut out = String::new();
                let mut rest = e.message.as_str();
                while let Some(i) = rest.find(&from) {
                    let before = if i > 0 { rest[..i].chars().last() } else { out.chars().last() };
                    let after = rest[i + from.len()..].chars().next();
                    out.push_str(&rest[..i]);
                    if before.is_some_and(word) || after.is_some_and(word) {
                        out.push_str(&from);
                    } else {
                        out.push_str(s);
                    }
                    rest = &rest[i + from.len()..];
                }
                out.push_str(rest);
                e.message = out;
            }
            e
        })
        .collect()
}

/// Parse and elaborate.
pub fn elaborate_source(src: &str) -> Result<Elaborated, Vec<ElabError>> {
    match allium_surface::parse(src) {
        Ok(spec) => elaborate(&spec),
        Err(errs) => Err(errs
            .into_iter()
            .map(|e| ElabError {
                line: e.line,
                column: e.column,
                declaration: e.declaration,
                message: e.message,
                internal: None,
            })
            .collect()),
    }
}

/// The scoping rules checked on each library file as on a spec (S-1 to S-9 hold for a library as
/// for any file; scoping stock-take SC-6), each error naming the library's file.
pub fn check_libraries(libs: &[compose::LibraryFile]) -> Vec<ElabError> {
    let mut out = Vec::new();
    for l in libs {
        for mut e in scope::check(&l.spec, libs) {
            e.message = format!("in library file `{}`: {}", l.path, e.message);
            out.push(e);
        }
    }
    for (path, mut e) in scope::library_aliases(libs) {
        e.message = format!("in library file `{path}`: {}", e.message);
        out.push(e);
    }
    out
}

/// The scoping rules (2026-12-16) checked on `spec` as written; `libs` give their constructors.
pub fn check_scopes(spec: &Spec, libs: &[compose::LibraryFile]) -> Vec<ElabError> {
    scope::check(spec, libs)
}

/// Inside each component, `name = value` read as an instance where the value's type is a
/// component (decided 2026-12-17), against the spec's components and those of `libs`.
pub fn instances_by_type(spec: &mut Spec, libs: &[compose::LibraryFile]) {
    scope::instances_by_type(spec, libs)
}

/// `src` with every partial arm in `filter` written out as a total test (decided 2026-12-17), and
/// the lines rewritten (a migration aid).
pub fn total_filters(src: &str, libs: &[compose::LibraryFile]) -> Result<(String, Vec<usize>), String> {
    scope::total_filters(src, libs)
}

/// `src` with each pattern comparing with a name in scope rewritten as a predicate, and each
/// unused pattern name written `_` (a migration aid for the rule of 2026-12-16).
pub fn fix_scopes(src: &str, libs: &[compose::LibraryFile]) -> Result<String, String> {
    scope::fix_source(src, libs)
}

/// Elaborate a spec of one standalone component (one that requires no providers).
pub fn elaborate(spec: &Spec) -> Result<Elaborated, Vec<ElabError>> {
    let mut typed = spec.clone();
    scope::instances_by_type(&mut typed, &[]);
    let spec = &typed;
    let errs = scope::check(spec, &[]);
    if !errs.is_empty() {
        return Err(errs);
    }
    let mut spec = spec.clone();
    scope::qualified_core(&mut spec);
    let errs = scope::extension_aliases(&mut spec, &mut []);
    if !errs.is_empty() {
        return Err(errs);
    }
    world_into_component(&mut spec);
    elaborate_with(&spec, None).map_err(|errs| errs.into_iter().map(|e| parameter_unbound(&spec, e)).collect())
}

/// "unknown name `cap`" where `cap` is a value parameter of the one component, deployed directly
/// (`def production = Counter(cap := 1)`): nothing binds the parameter on this path, so the error
/// says what to write instead (2026-12-22): hold the component in a composition that gives it.
fn parameter_unbound(spec: &Spec, mut e: ElabError) -> ElabError {
    let Some(x) = e.message.strip_prefix("unknown name `").and_then(|r| r.strip_suffix('`')) else { return e };
    let comp = spec.items.iter().find_map(|i| match i {
        Item::Component(c) if c.kind == allium_surface::ast::ComponentKind::Component => Some(c),
        _ => None,
    });
    let Some(c) = comp.filter(|c| c.header().iter().any(|p| p.name.text == x)) else { return e };
    let inst = c.name.text.to_lowercase();
    e.message = format!(
        "unknown name `{x}`: `{x}` is a parameter of `{c}`, and a component deployed by itself has nothing to give it a value. Hold `{c}` in a composition that gives it, with `{inst} = {c}({x} := ...)` inside `component System ... end`, and deploy that: `def production = System`",
        c = c.name.text
    );
    e
}

/// The spec's world, written outside its one component (types, dimensions, entities, givens and
/// named assumptions), taken into the component as the composed forms take it (`compose::call`'s
/// and `compose::system`'s world). Before 2026-12-22 a spec of one plain component lost them
/// silently, so an assumption no world can meet (`assume impossible : Account |> all(a -> limit(a)
/// > 2 and limit(a) < 1)`) was found to have a world, while the same assumption beside a
/// composition was refused (gallery 01).
fn world_into_component(spec: &mut Spec) {
    let world: Vec<Member> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Member(m @ (Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_))) => Some(vec![m.clone()]),
            Item::Member(Member::Claim(k)) if k.kind == allium_surface::ast::ClaimKind::Asserts && k.body.is_some() => Some(compose::assumption_given(k).into_iter().collect()),
            _ => None,
        })
        .flatten()
        .collect();
    if world.is_empty() {
        return;
    }
    for i in spec.items.iter_mut() {
        if let Item::Component(c) = i {
            if c.kind == allium_surface::ast::ComponentKind::Component {
                let mut members = world.clone();
                members.append(&mut c.members);
                c.members = members;
                return;
            }
        }
    }
}

thread_local! {
    /// Elaborate without the proof obligations (decided 2026-12-21, CLI2: the save hook runs only
    /// parsing and type checking): set by [`without_obligations`].
    static NO_OBLIGATIONS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `f` with every elaboration in it leaving out the proof obligations, which only a proof needs
/// (the save hook's elaborate-only run, CLI2). What is elaborated is otherwise the same.
pub fn without_obligations<R>(f: impl FnOnce() -> R) -> R {
    let before = NO_OBLIGATIONS.with(|c| c.replace(true));
    let r = f();
    NO_OBLIGATIONS.with(|c| c.set(before));
    r
}
fn elaborate_with(spec: &Spec, info: Option<&compose::Composition>) -> Result<Elaborated, Vec<ElabError>> {
    let comps: Vec<_> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == allium_surface::ast::ComponentKind::Component => Some(c),
            _ => None,
        })
        .collect();
    let [comp] = comps.as_slice() else {
        return Err(vec![ElabError::at(
            Span::default(),
            None,
            "the elaborator reads a spec with exactly one component for now",
        )]);
    };
    let mut el = elab::Elab::new(base_core(), spec, comp, info);
    if let Some(c) = info {
        for (kind, span, text) in &c.notes {
            el.note(*kind, *span, text.clone());
        }
    }
    el.elaborate_world();
    if !el.errors.is_empty() {
        return Err(el.errors);
    }
    el.elaborate_state();
    let mut actions = el.elaborate_actions(false);
    let mut env = el.elaborate_actions(true);
    let mut claims = el.elaborate_claims();
    if !el.errors.is_empty() {
        return Err(el.errors);
    }
    el.apply_markers(&mut actions);
    el.apply_markers(&mut env);
    let all: Vec<Transition> = actions.iter().chain(&env).cloned().collect();
    if !el.check_solved(&all, &claims) {
        return Err(el.errors);
    }
    let Some(map) = el.declare_state() else {
        return Err(el.errors);
    };
    if !el.declare_transitions(&map, &mut actions, &mut env)
        || !el.declare_claims(&map, &mut claims)
    {
        return Err(el.errors);
    }
    // Proof first: for each claim about a log, the stronger claims the tool proves it through.
    let (stronger, routes) = el.pending_claims(&claims);
    let all_claims: Vec<ClaimInfo> = claims.iter().cloned().chain(stronger).collect();
    let (obligations, guarantees) = if NO_OBLIGATIONS.with(|c| c.get()) { (Vec::new(), Vec::new()) } else { el.obligations(&actions, &env, &all_claims) };
    if !el.errors.is_empty() {
        return Err(el.errors);
    }
    let settings = el
        .settings
        .iter()
        .map(|s| SettingView {
            name: s.name.clone(),
            alternatives: s
                .alts
                .iter()
                .map(|a| (a.name.clone(), a.kname.clone()))
                .collect(),
            shown: s.shown.clone(),
        })
        .collect();
    let state = el.states.iter().map(|s| s.name.clone()).collect();
    let internal_state = el.states.iter().map(|s| s.internal).collect();
    let ghost_state = el.states.iter().map(|s| s.ghost).collect();
    let cfg_local = el.cfg_local;
    Ok(Elaborated {
        component: el.comp.clone(),
        settings_name: el.settings_name.clone(),
        aliases: el.aliases,
        world: el.world,
        notes: el.notes,
        core: el.core,
        actions,
        environment: env,
        claims,
        obligations,
        guarantees,
        routes,
        settings,
        state,
        internal_state,
        ghost_state,
        pinned: Vec::new(),
        composition: None,
        cfg_local,
        internal: Vec::new(),
        record: record::Book::default(),
        failed: FailedProofs::default(),
        budgets: std::collections::BTreeMap::new(),
        proof_runs: 0,
        proof_hows: HashMap::new(),
        open_reads: HashMap::new(),
        engine: engine::EngineSettings::default(),
    })
}
