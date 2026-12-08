//! Elaboration errors, worded in the spec's terms.
//!
//! An error never shows kernel vocabulary (METHOD-1a): it names the declaration, points at the
//! spec, and describes types as the spec writes them (`Money(ccy(to(t)))`). If the kernel ever
//! rejects a declaration the elaborator produced, that is a bug in the elaborator; it is
//! reported as such, with the kernel's own message kept out of the text and available only
//! to developers in [`ElabError::internal`].

use allium_surface::ast::Span;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElabError {
    pub line: u32,
    pub column: u32,
    /// The declaration being elaborated, e.g. "action `apply`".
    pub declaration: Option<String>,
    pub message: String,
    /// For an internal error only: the kernel's message, for developers.
    pub internal: Option<String>,
}

impl ElabError {
    pub fn at(span: Span, declaration: Option<&str>, message: impl Into<String>) -> ElabError {
        ElabError {
            line: span.line,
            column: span.column,
            declaration: declaration.map(str::to_string),
            message: message.into(),
            internal: None,
        }
    }
}

impl fmt::Display for ElabError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: ", self.line, self.column)?;
        if let Some(d) = &self.declaration {
            write!(f, "in {d}: ")?;
        }
        write!(f, "{}", self.message)
    }
}

impl std::error::Error for ElabError {}
