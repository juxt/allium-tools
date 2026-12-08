//! Allium's explorer, rely-against-hazard check and verdict ledger (increment 1, provisional).
//!
//! The explorer runs the definitions the proof kernel checked (VISION.md element 2, growth
//! check 6 of `kernel-design.md`: one term language for proof and execution). It reads an
//! elaborated spec's kernel declarations, enumerates every instance of the world up to a scope
//! (engine configuration, kept apart from the spec), and searches every reachable state of each
//! instance for every choice of the spec's settings. The ledger combines what the search found
//! with what the elaborator's proofs establish for every size, one entry per claim, with
//! nothing silent.
//!
//! Module map:
//! * [`exec`]: the executable reading of kernel terms (compiled code, a call-by-value machine,
//!   deciding propositions over finite instances).
//! * [`model`]: what the explorer reads from an elaborated spec.
//! * [`instance`]: the scope and every instance within it, up to renaming.
//! * [`explore`]: explicit-state search per instance and settings value, folded per cell.
//! * [`ledger`]: the design-space table, the rely-against-hazard check and the ledger, in the
//!   spec's words and as JSON.
//! * [`render`]: values, instances and steps in the spec's terms.

#![forbid(unsafe_code)]

pub mod exec;
pub mod explore;
pub mod instance;
pub mod json;
pub mod ledger;
pub mod model;
pub mod render;
