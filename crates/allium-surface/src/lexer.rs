//! Tokens for the new surface. Whitespace and line breaks only separate tokens; nothing
//! downstream sees them. Comments run from `--` to the end of the line.
//!
//! Names are kebab-case (decision of the authority, 2026-12-08): a name may contain `-`
//! between letters or digits, so `steps-since-seen` is one name and `a - b` (with spaces) is
//! a subtraction.

use crate::ast::Span;
use crate::error::ParseError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    /// A name or keyword; the parser decides which.
    Ident(String),
    Number(String),
    /// `<placeholder: ...>`, carrying the whitespace-normalised text after the colon.
    Placeholder(String),
    Sym(&'static str),
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

/// Words reserved by the subset this crate reads. They cannot be used as names. The withdrawn
/// words (`hazard`, `rely`, `withdraws`, `tolerates`, `assuming`) stay reserved so that a spec
/// using them gets an error that says where the behaviour now belongs.
pub const KEYWORDS: &[&str] = &[
    "component", "contract", "deploy", "reopen", "end", "requires", "satisfies", "type",
    "dimension", "entity", "given", "ghost", "state", "setting", "action", "guarantee",
    "guarantees", "watch", "with", "when", "then", "becomes", "where", "by", "within", "over",
    "before", "passes", "every", "some", "no", "not", "and", "or", "implies",
    // 2026-12-11 (provisional): matching, extension, asserted knowledge
    "match", "extends", "asserts", "assume", "def",
    // 2026-12-12 (provisional): proofs as blocks that satisfy a contract
    "proof", "do",
    // rejected (2026-12-11): `x in log`, `every m in log.`; reserved so the error says what replaces it
    "in",
    // withdrawn (claim semantics, 2026-12-08)
    "hazard", "rely", "withdraws", "tolerates", "assuming",
];

/// Withdrawn words, with where their content now lives.
pub fn withdrawn(s: &str) -> Option<&'static str> {
    Some(match s {
        "hazard" | "withdraws" => {
            "hazards are withdrawn (2026-12-08): a failure is an action of the provider that has it. \
             Put it in that provider's spec (a store's `process-restarts`, a log's `consumer-restarts`) \
             and bind the provider in `deploy`"
        }
        "rely" => {
            "`rely` is withdrawn (2026-12-08): what a component may count on is a guarantee of a provider \
             it `requires`. Find or write the provider that guarantees it, or reopen a provider version \
             to add what your team knows about it"
        }
        "tolerates" => {
            "`tolerates` is withdrawn (2026-12-08): what a guarantee survives or fails under is computed \
             from the providers' actions and reported in the ledger"
        }
        "assuming" => {
            "`assuming` is withdrawn (2026-12-08): state a condition on settings inside the guarantee \
             (`guarantee g : ack-point = on-applied implies ...`); a condition on the environment is a \
             guarantee of a provider the component requires"
        }
        _ => return None,
    })
}

pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

const PLACEHOLDER_OPEN: &str = "<placeholder:";
const BARE_PLACEHOLDER: &str = "<placeholder>";

const SYMBOLS: &[&str] = &[
    "==", "!=", "<>", "<=", ">=", "<-", "..", "->", ":=", "|>", "++", "(", ")", ",", ":", "=", "<", ">", "+", "-", "*", "/",
    ".", "@", "|", "?", "{", "}", "[", "]", ";",
];

pub fn lex(src: &str) -> (Vec<Token>, Vec<ParseError>) {
    let mut lx = Lexer { src, pos: 0, line: 1, column: 1, tokens: Vec::new(), errors: Vec::new() };
    lx.run();
    (lx.tokens, lx.errors)
}

struct Lexer<'a> {
    src: &'a str,
    pos: usize,
    line: u32,
    column: u32,
    tokens: Vec<Token>,
    errors: Vec<ParseError>,
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        if c == '\n' {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        Some(c)
    }

    fn span_from(&self, start: usize, line: u32, column: u32) -> Span {
        Span { start, end: self.pos, line, column }
    }

    fn push(&mut self, tok: Tok, start: usize, line: u32, column: u32) {
        let span = self.span_from(start, line, column);
        self.tokens.push(Token { tok, span });
    }

    fn run(&mut self) {
        loop {
            let (start, line, column) = (self.pos, self.line, self.column);
            let Some(c) = self.peek() else {
                self.push(Tok::Eof, start, line, column);
                return;
            };
            if c.is_whitespace() {
                self.bump();
            } else if self.rest().starts_with("--") {
                while let Some(c) = self.peek() {
                    if c == '\n' {
                        break;
                    }
                    self.bump();
                }
            } else if self.rest().starts_with(BARE_PLACEHOLDER) {
                // `<placeholder>`, with no text: a placeholder that says nothing (2026-12-12).
                for _ in 0..BARE_PLACEHOLDER.len() {
                    self.bump();
                }
                self.push(Tok::Placeholder(String::new()), start, line, column);
            } else if self.rest().starts_with(PLACEHOLDER_OPEN) {
                self.placeholder(start, line, column);
            } else if c.is_ascii_alphabetic() || c == '_' {
                // A name may contain `-` between letters or digits (`ack-point`, `on-delivery`).
                // So `a-b` is one name, and subtraction needs spaces: `a - b`. A `-` that ends
                // the name, or starts `--`, is not part of it.
                loop {
                    match self.peek() {
                        Some(c) if c.is_ascii_alphanumeric() || c == '_' => {
                            self.bump();
                        }
                        Some('-') if matches!(self.rest()[1..].chars().next(), Some(d) if d.is_ascii_alphanumeric()) => {
                            self.bump();
                        }
                        _ => break,
                    }
                }
                let text = self.src[start..self.pos].to_string();
                // `todo`, or `todo("a note")` (decided 2026-12-18; Lean's `sorry`): "not yet
                // written", read as a placeholder whose text is the form as written.
                if text == "todo" {
                    self.todo(start, line, column);
                    continue;
                }
                self.push(Tok::Ident(text), start, line, column);
            } else if c.is_ascii_digit() {
                while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                    self.bump();
                }
                // A decimal point only when a digit follows, so `1..3` stays a range.
                let mut ahead = self.rest().chars();
                if ahead.next() == Some('.') && matches!(ahead.next(), Some(d) if d.is_ascii_digit()) {
                    self.bump();
                    while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                        self.bump();
                    }
                }
                let text = self.src[start..self.pos].to_string();
                self.push(Tok::Number(text), start, line, column);
            } else if let Some(sym) = SYMBOLS.iter().find(|s| self.rest().starts_with(**s)) {
                for _ in 0..sym.len() {
                    self.bump();
                }
                self.push(Tok::Sym(sym), start, line, column);
            } else {
                self.bump();
                self.errors.push(ParseError {
                    line,
                    column,
                    declaration: None,
                    message: format!("unexpected character `{c}`"),
                });
            }
        }
    }

    /// After `todo`: an optional note, `("...")`, a quoted string with no line break.
    fn todo(&mut self, start: usize, line: u32, column: u32) {
        let rest = self.rest();
        let trimmed = rest.trim_start_matches([' ', '\t']);
        if let Some(after) = trimmed.strip_prefix('(') {
            let after = after.trim_start_matches([' ', '\t']);
            if let Some(body) = after.strip_prefix('"') {
                if let Some(close) = body.find(['"', '\n']).filter(|i| body[*i..].starts_with('"')) {
                    let note = &body[..close];
                    let tail = body[close + 1..].trim_start_matches([' ', '\t']);
                    if tail.starts_with(')') {
                        let consumed = rest.len() - tail.len() + 1;
                        for _ in 0..rest[..consumed].chars().count() {
                            self.bump();
                        }
                        self.push(Tok::Placeholder(format!("todo(\"{}\")", normalise(note))), start, line, column);
                        return;
                    }
                }
                self.errors.push(ParseError { line, column, declaration: None, message: "`todo(\"...\")`: the note is a quoted string on one line, closed by `\"` and then `)`".to_string() });
            }
        }
        self.push(Tok::Placeholder("todo".to_string()), start, line, column);
    }

    fn placeholder(&mut self, start: usize, line: u32, column: u32) {
        for _ in 0..PLACEHOLDER_OPEN.len() {
            self.bump();
        }
        let body_start = self.pos;
        // A `>` inside the text does not end it when it is part of the prose's own notation:
        // an arrow (`->`), a pipeline (`|>`), a comparison (`e > epoch`, `t >= n`), or the close of a `<` the text
        // opened (`a <> b`, `<x>`; a `<` before a space or `=` is a comparison and opens
        // nothing). Any other `>` ends the placeholder (2026-12-12).
        let mut open = 0usize;
        while let Some(c) = self.peek() {
            if c == '<' && !matches!(self.rest()[1..].chars().next(), Some(d) if d.is_whitespace() || d == '=') {
                open += 1;
            } else if c == '>' && open > 0 {
                open -= 1;
            } else if c == '>' && !self.is_prose_gt(body_start) {
                let text = normalise(&self.src[body_start..self.pos]);
                self.bump();
                self.push(Tok::Placeholder(text), start, line, column);
                return;
            }
            self.bump();
        }
        self.errors.push(ParseError {
            line,
            column,
            declaration: None,
            message: "this placeholder is never closed: expected `>` to end `<placeholder: ...` (a `>` written with a space on each side, after `-` or `|`, or before `=` is read as part of the text)"
                .to_string(),
        });
        let text = normalise(&self.src[body_start..self.pos]);
        self.push(Tok::Placeholder(text), start, line, column);
    }
}

impl Lexer<'_> {
    /// Is the `>` at the current position part of a placeholder's prose rather than its end?
    /// `->` (an arrow), `|>` (a pipeline), `>=` (a comparison), and `>` with whitespace on both
    /// sides (`e > epoch`) are prose.
    fn is_prose_gt(&self, body_start: usize) -> bool {
        let before = self.src[body_start..self.pos].chars().next_back();
        let after = self.rest()[1..].chars().next();
        before == Some('-')
            || before == Some('|')
            || after == Some('=')
            || (before.is_some_and(char::is_whitespace) && after.is_some_and(char::is_whitespace))
    }
}

/// Collapse every run of whitespace (line breaks included) to one space.
pub fn normalise(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}
