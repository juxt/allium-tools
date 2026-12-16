//! Allium's proof engine (internal crate; allium-rnd
//! frontier/increments/proof-engine-architecture.md, working answer 8).
//!
//! The engine is untrusted: every proof it finds is a term the kernel (`allium-kernel`) checks
//! before anything reports it. It depends on the kernel and on nothing of the elaborator, which
//! drives it through a narrow interface: a goal and its hypotheses as terms of [`core`], the
//! search's options, and what it found ([`search::run`]).
//!
//! Module map:
//! * [`core`]: the term language the engine and the elaborator share (locals, metavariables),
//!   reduction by the kernel's evaluator with a declared transparency, and first-order
//!   unification.
//! * [`search`]: the proof search for obligations; its state is a value of its own, never the
//!   core's.
//! * [`build`]: every proof term the engine makes, built by typed builders that check their own
//!   applications in debug builds.
//! * [`gate`]: the only way a proof becomes a result: the kernel's check.
//! * [`diagnose`]: why an obligation stayed open (a budget ran out, or no rule applied) and what
//!   was left to prove, in the spec's words.
//! * [`script`]: what a proof used, as data (rule applications in order), with the prose derived
//!   from it and the facts each application applies.

#![forbid(unsafe_code)]

pub mod build;
pub mod core;
pub mod diagnose;
pub mod gate;
pub mod script;
pub mod search;
