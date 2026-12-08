//! Parse errors, worded in the spec's terms.

use std::fmt;

/// One problem found while reading a spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    /// 1-based line of the offending token.
    pub line: u32,
    /// 1-based column (in characters) of the offending token.
    pub column: u32,
    /// The declaration being read when the problem was found, e.g. "action `apply`".
    pub declaration: Option<String>,
    /// What was expected, in Allium words, and what was found.
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.column, self.message)
    }
}

impl std::error::Error for ParseError {}
