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
//! Nothing from the kernel reaches a user: errors and obligations are printed in the spec's
//! words (METHOD-1a). Kernel names generated here are internal; the names a proof author may
//! use are the spec's own (`seen`, `apply.after`, `key.where`), resolved through
//! [`Elaborated::aliases`].
//!
//! Module map:
//! * [`core`]: the elaborator's terms (locals, metavariables), reduction via the kernel's
//!   evaluator, and first-order unification.
//! * [`preterm`]: proofs as written, with holes and implicit arguments; [`implicits`] says which.
//! * `auto`: the small proof search for bookkeeping obligations.
//! * [`elab`], [`expr`], [`behaviour`], [`system`]: the spec, from the world to the obligations.
//! * [`proofs`]: discharging obligations for a choice of settings, and the verdicts.
//! * [`report`]: the elaboration printed in the spec's words.

#![forbid(unsafe_code)]

mod auto;
pub mod behaviour;
pub mod core;
pub mod elab;
pub mod error;
pub mod expr;
pub mod implicits;
pub mod preterm;
pub mod proofs;
pub mod report;
pub mod system;

pub use behaviour::{ClaimInfo, ClaimRole, Origin, Transition};
pub use elab::{Note, NoteKind};
pub use error::ElabError;
pub use system::{GuaranteeInfo, Obligation};

use allium_surface::ast::{Item, Spec, Span};
use std::collections::HashMap;

/// The kernel's logic library (`Eq`, `And`, `Or`, `Nat`, ...).
pub const LOGIC: &str = include_str!("../../allium-kernel/tests/std.kf");
/// The verification library (`System`, `reachable`, the inductive-invariant rule).
pub const VERIFICATION: &str = include_str!("../../allium-kernel/library/verification.kf");
/// The elaborator's prelude (decisions, order on numbers, rules with implicit arguments).
pub const PRELUDE: &str = include_str!("../library/prelude.kf");

/// An environment with the libraries loaded and the implicit-argument table installed.
pub fn base_core() -> core::Core {
    let mut env = allium_kernel::Environment::new();
    for (what, src) in [
        ("logic library", LOGIC),
        ("verification library", VERIFICATION),
        ("prelude", PRELUDE),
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
    pub core: core::Core,
    pub aliases: HashMap<String, String>,
    pub world: Vec<String>,
    pub notes: Vec<Note>,
    pub actions: Vec<Transition>,
    pub environment: Vec<Transition>,
    pub claims: Vec<ClaimInfo>,
    pub obligations: Vec<Obligation>,
    pub guarantees: Vec<GuaranteeInfo>,
    pub settings: Vec<SettingView>,
    pub state: Vec<String>,
    /// For each state component: kept by a contract for its own behaviour, not nameable by the
    /// spec (a `MessageSource`'s record of what it has delivered).
    pub internal_state: Vec<bool>,
    /// The configuration local every obligation is stated over.
    pub cfg_local: u32,
    /// The proof checker's own messages when it rejects a proof, for developers only.
    pub internal: Vec<String>,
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

pub fn elaborate(spec: &Spec) -> Result<Elaborated, Vec<ElabError>> {
    let comps: Vec<_> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) => Some(c),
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
    let mut el = elab::Elab::new(base_core(), spec, comp);
    el.elaborate_world();
    if !el.errors.is_empty() {
        return Err(el.errors);
    }
    el.elaborate_state();
    let mut actions = el.elaborate_actions();
    let mut claims = el.elaborate_claims();
    let mut env = el.elaborate_environment();
    if !el.errors.is_empty() {
        return Err(el.errors);
    }
    if !el.check_solved(&actions, &claims) {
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
    let (obligations, guarantees) = el.obligations(&actions, &env, &claims);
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
    let cfg_local = el.cfg_local;
    Ok(Elaborated {
        component: el.comp.clone(),
        aliases: el.aliases,
        world: el.world,
        notes: el.notes,
        core: el.core,
        actions,
        environment: env,
        claims,
        obligations,
        guarantees,
        settings,
        state,
        internal_state,
        cfg_local,
        internal: Vec::new(),
    })
}
