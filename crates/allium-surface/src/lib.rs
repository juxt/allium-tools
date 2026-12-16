//! Parser and canonical printer for Allium's new surface syntax.
//!
//! Provisional: covers the subset used by `PaymentIntakeOnLibrary.allium` (frontier/showcase), in
//! its earlier form and as it stands after the decisions of 2026-12-11, and the library files it
//! is composed with (frontier/library). Layout is significant in one place only: the arms of a
//! `match` start at one column. Elsewhere indentation and line breaks only separate tokens, and a
//! `.` is field access only when written against the name after it (`source.hand`).

#![forbid(unsafe_code)]

pub mod ast;
pub mod error;
pub mod forms;
pub mod lexer;
pub mod migrate;
pub mod parser;
pub mod printer;

pub use error::ParseError;
pub use parser::{parse, parse_with_recovery, Parsed};
pub use printer::print;
