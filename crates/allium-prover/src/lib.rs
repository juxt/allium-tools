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

#![forbid(unsafe_code)]

pub mod core;
pub mod search;
