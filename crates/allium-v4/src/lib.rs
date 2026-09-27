//! Allium v4 front end: a standalone lexer, parser, AST and diagnostics for the
//! v4 surface. Parallel to `allium-parser` (v3); it shares no grammar code, so the
//! v4 grammar can be reshaped freely. The CLI dispatches to this crate when a
//! check-set is all v4.

pub mod analyse;
pub mod arith;
pub mod ast;
pub mod check;
pub mod composition;
pub mod consistency;
pub mod diagnostic;
pub mod expr;
pub mod lexer;
pub mod monitor;
pub mod lra;
pub mod parser;
pub mod sat;
pub mod span;
#[cfg(feature = "z3-solver")]
pub mod z3_spike;
#[cfg(feature = "z3-solver")]
pub mod z3check;
#[cfg(feature = "z3-solver")]
pub mod z3epr;
pub mod types;

#[cfg(feature = "z3-solver")]
pub use z3epr::{i_confluence, schedule_independence, CommuteFinding, ConfVerdict, ConfluenceFinding};

pub use analyse::{analyse, analyse_with_imports, anomaly_surface, commute, coordination_diagnostics, footprints, footprints_conflict, guarantee_weakening, guarantee_weakening_check, rename_footprint, route_json, Access, AnomalyReport, Commutativity, Footprint, PairConflict};
pub use ast::Module;
pub use monitor::{monitor, monitor_schedule};
pub use check::check;
pub use diagnostic::{Diagnostic, Severity};
pub use expr::{parse_predicate, Expr};
pub use parser::{detect_version, parse, ParseResult};
pub use span::Span;
