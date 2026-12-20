//! The Allium proof kernel (milestone 2).
//!
//! A small dependent type checker: the only trusted component (growth check 3). Everything
//! else (parser, elaborator, decision procedures, AI assistance) produces terms for it to
//! check. It covers Π types, an impredicative `Prop` (predicative available as an option)
//! and the unbounded hierarchy `Type n`, axioms and definitions, inductive families with
//! kernel-generated recursors, and conversion by normalisation by evaluation with β, δ, ι
//! and `let`. Pattern matching stays outside the kernel.
//!
//! Module map:
//! * [`level`]: universe levels as expressions; closed levels only for now.
//! * [`term`]: de Bruijn-indexed terms, immutable and shared.
//! * [`nat`]: number literals and the native operations on them; [`natural`] their numbers.
//! * [`value`]: the semantic domain (closures, neutrals, de Bruijn levels) and evaluation.
//! * [`conv`]: δ unfolding (the ι hook), whnf, conversion and readback.
//! * [`check`]: `infer` and `check` in a context of binders.
//! * [`inductive`]: inductive families: positivity, universe checks, recursor generation.
//! * [`env`]: the global environment of checked declarations; axiom dependencies.
//! * [`trust`]: how each item entered (checked, assumed, trusted), and the one permission to
//!   take anything without the kernel.
//! * [`format`]: the versioned textual format (S-expressions).
//! * [`error`]: errors that print terms and name the failing declaration.

pub mod check;
pub mod conv;
pub mod env;
pub mod error;
pub mod format;
pub mod inductive;
pub mod lean;
pub mod level;
pub mod name;
pub mod nat;
pub mod natural;
pub mod term;
pub mod trust;
pub mod value;

pub use env::{Decl, Environment, PropRule};
pub use error::{ErrorKind, KernelError};
pub use format::{parse_file, parse_term, print_file, print_term};
pub use inductive::{InductiveDecl, InductiveType};
pub use level::Level;
pub use name::Name;
pub use nat::{NatOp, NatResult};
pub use natural::Natural;
pub use term::{Term, TermKind};
pub use trust::{Admission, TrustedAdmission};
