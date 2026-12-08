//! Parser and canonical printer for Allium's new surface syntax.
//!
//! Provisional: covers the subset used by `PaymentIntake.allium` (frontier/showcase). Layout is
//! never significant: indentation and line breaks only separate tokens.

#![forbid(unsafe_code)]

pub mod ast;
pub mod error;
pub mod lexer;
pub mod parser;
pub mod printer;

pub use error::ParseError;
pub use parser::{parse, parse_with_recovery, Parsed};
pub use printer::print;
