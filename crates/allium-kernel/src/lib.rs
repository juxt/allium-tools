//! The Allium proof kernel (milestone 1).
//!
//! A small dependent type checker: the only trusted component (growth check 3). Everything
//! else (parser, elaborator, decision procedures, AI assistance) produces terms for it to
//! check. Milestone 1 covers Π types, a predicative `Prop` and the unbounded hierarchy
//! `Type n`, axioms and definitions, and conversion by normalisation by evaluation with β, δ
//! and `let`. Inductive families and their recursors (ι) are milestone 2.
//!
//! Module map:
//! * [`level`]: universe levels as expressions; closed levels only for now.
//! * [`term`]: de Bruijn-indexed terms, immutable and shared.
//! * [`value`]: the semantic domain (closures, neutrals, de Bruijn levels) and evaluation.
//! * [`conv`]: δ unfolding (the ι hook), whnf, conversion and readback.
//! * [`check`]: `infer` and `check` in a context of binders.
//! * [`env`]: the global environment of checked declarations; axiom dependencies.
//! * [`format`]: the versioned textual format (S-expressions).
//! * [`error`]: errors that print terms and name the failing declaration.

pub mod check;
pub mod conv;
pub mod env;
pub mod error;
pub mod format;
pub mod level;
pub mod name;
pub mod term;
pub mod value;

pub use env::{Decl, Environment, PropRule};
pub use error::{ErrorKind, KernelError};
pub use format::{parse_file, parse_term, print_file, print_term};
pub use level::Level;
pub use name::Name;
pub use term::{Term, TermKind};
