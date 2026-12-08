//! The textual kernel format, version 1.
//!
//! An S-expression format for declarations and terms, used by tests and, later, for storing
//! proofs beside a specification. It is *not* the Allium surface language (growth check 7):
//! it is versioned so stored proofs can be rechecked or migrated as the kernel grows.
//!
//! ```text
//! file   ::= (kernel-format 1) decl*
//! decl   ::= (axiom NAME term) | (def NAME term term)
//! term   ::= NAME                          ; bound variable (innermost wins) or constant
//!          | #N                            ; bound variable by de Bruijn index
//!          | Prop | Type | (Type N) | (sort level)
//!          | (const NAME level*)           ; constant, explicitly
//!          | (fun ((NAME term)+) term)     ; λ, one or more binders
//!          | (pi ((NAME term)+) term)      ; Π, one or more binders
//!          | (-> term+ term)               ; non-dependent Π
//!          | (let (NAME term term) term)
//!          | (term term+)                  ; application, left-nested
//! level  ::= N | NAME | (succ level) | (max level level) | (imax level level)
//! ```
//!
//! `Prop` is `Sort 0`, `Type` is `Type 0`, and `(Type n)` is `Sort (n+1)`. `_` is a binder
//! name that cannot be referred to by name. Comments run from `;` to the end of the line.
//!
//! Printing then parsing gives back the identical term, binder names included. The printer
//! falls back to `#N` for a variable whose name is shadowed (or anonymous) and to `(const c)`
//! for a constant hidden by a binder of the same name. Names that are not identifiers in this
//! grammar (containing spaces or parentheses, say) cannot be printed faithfully; the kernel
//! itself places no restriction on names.

use crate::env::Decl;
use crate::level::Level;
use crate::name::Name;
use crate::term::{Term, TermKind};
use std::fmt;

pub const FORMAT_VERSION: u64 = 1;

/// The largest numeral accepted for a level. Levels are unbounded in the kernel; this bounds
/// only how literal levels are written, since they are stored as chains of `succ`.
pub const MAX_LEVEL_LITERAL: u64 = 1024;

const TERM_KEYWORDS: &[&str] = &["fun", "pi", "->", "let", "sort", "Type", "Prop", "const"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub col: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "parse error at line {}, column {}: {}",
            self.line, self.col, self.message
        )
    }
}

// ---- S-expressions ------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Sexp {
    Atom(String, Pos),
    List(Vec<Sexp>, Pos),
}

#[derive(Clone, Copy, Debug)]
struct Pos {
    line: usize,
    col: usize,
}

impl Sexp {
    fn pos(&self) -> Pos {
        match self {
            Sexp::Atom(_, p) | Sexp::List(_, p) => *p,
        }
    }
}

fn err<T>(pos: Pos, message: impl Into<String>) -> Result<T, ParseError> {
    Err(ParseError {
        line: pos.line,
        col: pos.col,
        message: message.into(),
    })
}

struct Reader<'a> {
    chars: std::iter::Peekable<std::str::Chars<'a>>,
    line: usize,
    col: usize,
}

impl<'a> Reader<'a> {
    fn new(src: &'a str) -> Self {
        Reader {
            chars: src.chars().peekable(),
            line: 1,
            col: 1,
        }
    }

    fn pos(&self) -> Pos {
        Pos {
            line: self.line,
            col: self.col,
        }
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.chars.next()?;
        if c == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(c)
    }

    fn skip_space(&mut self) {
        while let Some(&c) = self.chars.peek() {
            if c.is_whitespace() {
                self.bump();
            } else if c == ';' {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    /// Read the next S-expression, or `None` at end of input.
    fn read(&mut self) -> Result<Option<Sexp>, ParseError> {
        self.skip_space();
        let pos = self.pos();
        match self.chars.peek() {
            None => Ok(None),
            Some(')') => err(pos, "unexpected `)`"),
            Some('(') => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_space();
                    match self.chars.peek() {
                        None => return err(pos, "unclosed `(`"),
                        Some(')') => {
                            self.bump();
                            return Ok(Some(Sexp::List(items, pos)));
                        }
                        Some(_) => items.push(self.read()?.expect("input is not empty")),
                    }
                }
            }
            Some(_) => {
                let mut s = String::new();
                while let Some(&c) = self.chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' || c == ';' {
                        break;
                    }
                    s.push(c);
                    self.bump();
                }
                Ok(Some(Sexp::Atom(s, pos)))
            }
        }
    }

    fn read_all(mut self) -> Result<Vec<Sexp>, ParseError> {
        let mut out = Vec::new();
        while let Some(s) = self.read()? {
            out.push(s);
        }
        Ok(out)
    }
}

// ---- Parsing ------------------------------------------------------------------------------

/// Is `s` an identifier in the format (usable as a constant, variable or binder name)?
pub fn is_ident(s: &str) -> bool {
    let Some(first) = s.chars().next() else {
        return false;
    };
    !first.is_ascii_digit()
        && first != '#'
        && s != "_"
        && !s
            .chars()
            .any(|c| c.is_whitespace() || c == '(' || c == ')' || c == ';')
        && !TERM_KEYWORDS.contains(&s)
}

fn parse_numeral(s: &str, pos: Pos) -> Result<u64, ParseError> {
    match s.parse::<u64>() {
        Ok(n) => Ok(n),
        Err(_) => err(pos, format!("expected a natural number, found `{s}`")),
    }
}

fn parse_level(s: &Sexp) -> Result<Level, ParseError> {
    match s {
        Sexp::Atom(a, pos) if a.starts_with(|c: char| c.is_ascii_digit()) => {
            let n = parse_numeral(a, *pos)?;
            if n > MAX_LEVEL_LITERAL {
                return err(
                    *pos,
                    format!("level literal {n} exceeds the format limit {MAX_LEVEL_LITERAL}"),
                );
            }
            Ok(Level::of_nat(n))
        }
        Sexp::Atom(a, _) if is_ident(a) => Ok(Level::param(Name::new(a))),
        Sexp::Atom(a, pos) => err(*pos, format!("expected a level, found `{a}`")),
        Sexp::List(items, pos) => match items.as_slice() {
            [Sexp::Atom(k, _), l] if k == "succ" => Ok(Level::succ(parse_level(l)?)),
            [Sexp::Atom(k, _), a, b] if k == "max" => {
                Ok(Level::max(parse_level(a)?, parse_level(b)?))
            }
            [Sexp::Atom(k, _), a, b] if k == "imax" => {
                Ok(Level::imax(parse_level(a)?, parse_level(b)?))
            }
            _ => err(
                *pos,
                "expected a level: a numeral, a name, (succ l), (max l l) or (imax l l)",
            ),
        },
    }
}

fn parse_name(s: &Sexp, allow_anonymous: bool) -> Result<Name, ParseError> {
    match s {
        Sexp::Atom(a, _) if is_ident(a) || (allow_anonymous && a == "_") => Ok(Name::new(a)),
        Sexp::Atom(a, pos) => err(*pos, format!("`{a}` is not a valid name")),
        Sexp::List(_, pos) => err(*pos, "expected a name, found a list"),
    }
}

/// Parse a list of binders `((x A) (y B) ...)`, extending `scope` as it goes.
fn parse_binders(s: &Sexp, scope: &mut Vec<Name>) -> Result<Vec<(Name, Term)>, ParseError> {
    let Sexp::List(items, pos) = s else {
        return err(s.pos(), "expected a binder list such as ((x A) (y B))");
    };
    if items.is_empty() {
        return err(*pos, "a binder list needs at least one binder");
    }
    let mut out = Vec::new();
    for b in items {
        match b {
            Sexp::List(xs, _) if xs.len() == 2 => {
                let x = parse_name(&xs[0], true)?;
                let ty = parse_term_in(&xs[1], scope)?;
                scope.push(x.clone());
                out.push((x, ty));
            }
            _ => return err(b.pos(), "expected a binder (name type)"),
        }
    }
    Ok(out)
}

fn parse_term_in(s: &Sexp, scope: &mut Vec<Name>) -> Result<Term, ParseError> {
    match s {
        Sexp::Atom(a, pos) => match a.as_str() {
            "Prop" => Ok(Term::prop()),
            "Type" => Ok(Term::type_(0)),
            _ if a.starts_with('#') => {
                let i = parse_numeral(&a[1..], *pos)?;
                match u32::try_from(i) {
                    Ok(i) => Ok(Term::var(i)),
                    Err(_) => err(*pos, "de Bruijn index too large"),
                }
            }
            _ if is_ident(a) => {
                let name = Name::new(a);
                match scope.iter().rposition(|n| *n == name) {
                    Some(p) => Ok(Term::var((scope.len() - 1 - p) as u32)),
                    None => Ok(Term::constant(name, vec![])),
                }
            }
            _ => err(*pos, format!("`{a}` is not a term")),
        },
        Sexp::List(items, pos) => {
            let Some(head) = items.first() else {
                return err(*pos, "empty list is not a term");
            };
            let keyword = match head {
                Sexp::Atom(k, _) if TERM_KEYWORDS.contains(&k.as_str()) => Some(k.as_str()),
                _ => None,
            };
            match (keyword, &items[1..]) {
                (Some(k @ ("fun" | "pi")), [binders, body]) => {
                    let depth = scope.len();
                    let bs = parse_binders(binders, scope)?;
                    let body = parse_term_in(body, scope);
                    scope.truncate(depth);
                    let mut t = body?;
                    for (x, ty) in bs.into_iter().rev() {
                        t = if k == "fun" {
                            Term::lam(x, ty, t)
                        } else {
                            Term::pi(x, ty, t)
                        };
                    }
                    Ok(t)
                }
                (Some("->"), parts) if parts.len() >= 2 => {
                    let depth = scope.len();
                    let mut doms = Vec::new();
                    let mut result = Ok(());
                    for p in &parts[..parts.len() - 1] {
                        match parse_term_in(p, scope) {
                            Ok(t) => doms.push(t),
                            Err(e) => {
                                result = Err(e);
                                break;
                            }
                        }
                        scope.push(Name::anonymous());
                    }
                    let cod = result.and_then(|_| parse_term_in(&parts[parts.len() - 1], scope));
                    scope.truncate(depth);
                    let mut t = cod?;
                    for d in doms.into_iter().rev() {
                        t = Term::pi(Name::anonymous(), d, t);
                    }
                    Ok(t)
                }
                (Some("let"), [Sexp::List(b, _), body]) if b.len() == 3 => {
                    let x = parse_name(&b[0], true)?;
                    let ty = parse_term_in(&b[1], scope)?;
                    let v = parse_term_in(&b[2], scope)?;
                    scope.push(x.clone());
                    let body = parse_term_in(body, scope);
                    scope.pop();
                    Ok(Term::let_(x, ty, v, body?))
                }
                (Some("sort"), [l]) => Ok(Term::sort(parse_level(l)?)),
                (Some("Type"), [Sexp::Atom(n, p)]) => {
                    let n = parse_numeral(n, *p)?;
                    if n >= MAX_LEVEL_LITERAL {
                        return err(*p, format!("`Type {n}` exceeds the format's level limit"));
                    }
                    Ok(Term::type_(n))
                }
                (Some("const"), [name, levels @ ..]) => {
                    let name = parse_name(name, false)?;
                    let levels = levels.iter().map(parse_level).collect::<Result<_, _>>()?;
                    Ok(Term::constant(name, levels))
                }
                (Some(k), _) => err(*pos, format!("malformed `{k}` form")),
                (None, []) => err(*pos, "an application needs at least one argument"),
                (None, args) => {
                    let mut t = parse_term_in(head, scope)?;
                    for a in args {
                        t = Term::app(t, parse_term_in(a, scope)?);
                    }
                    Ok(t)
                }
            }
        }
    }
}

fn read_one(src: &str) -> Result<Sexp, ParseError> {
    let mut items = Reader::new(src).read_all()?;
    match items.len() {
        1 => Ok(items.pop().unwrap()),
        0 => err(Pos { line: 1, col: 1 }, "expected a term, found nothing"),
        _ => err(items[1].pos(), "unexpected input after the term"),
    }
}

/// Parse a closed term (free names are constants).
pub fn parse_term(src: &str) -> Result<Term, ParseError> {
    parse_term_in(&read_one(src)?, &mut Vec::new())
}

/// Parse a level expression.
pub fn parse_level_str(src: &str) -> Result<Level, ParseError> {
    parse_level(&read_one(src)?)
}

fn parse_decl(s: &Sexp) -> Result<Decl, ParseError> {
    let Sexp::List(items, pos) = s else {
        return err(
            s.pos(),
            "expected a declaration: (axiom name type) or (def name type value)",
        );
    };
    match items.as_slice() {
        [Sexp::Atom(k, _), name, ty] if k == "axiom" => Ok(Decl::Axiom {
            name: parse_name(name, false)?,
            ty: parse_term_in(ty, &mut Vec::new())?,
        }),
        [Sexp::Atom(k, _), name, ty, value] if k == "def" => Ok(Decl::Definition {
            name: parse_name(name, false)?,
            ty: parse_term_in(ty, &mut Vec::new())?,
            value: parse_term_in(value, &mut Vec::new())?,
        }),
        _ => err(
            *pos,
            "expected a declaration: (axiom name type) or (def name type value)",
        ),
    }
}

/// Parse a file: the `(kernel-format 1)` header, then declarations.
pub fn parse_file(src: &str) -> Result<Vec<Decl>, ParseError> {
    let items = Reader::new(src).read_all()?;
    let Some(header) = items.first() else {
        return err(
            Pos { line: 1, col: 1 },
            "missing header `(kernel-format 1)`",
        );
    };
    match header {
        Sexp::List(h, pos) => match h.as_slice() {
            [Sexp::Atom(k, _), Sexp::Atom(v, vp)] if k == "kernel-format" => {
                let v = parse_numeral(v, *vp)?;
                if v != FORMAT_VERSION {
                    return err(
                        *vp,
                        format!(
                            "unsupported kernel format version {v} (this kernel reads version {FORMAT_VERSION})"
                        ),
                    );
                }
            }
            _ => return err(*pos, "missing header `(kernel-format 1)`"),
        },
        Sexp::Atom(_, pos) => return err(*pos, "missing header `(kernel-format 1)`"),
    }
    items[1..].iter().map(parse_decl).collect()
}

// ---- Printing -----------------------------------------------------------------------------

pub fn print_level(l: &Level) -> String {
    if let Some(n) = l.as_literal() {
        return n.to_string();
    }
    match l {
        Level::Zero => "0".into(),
        Level::Succ(a) => format!("(succ {})", print_level(a)),
        Level::Max(a, b) => format!("(max {} {})", print_level(a), print_level(b)),
        Level::IMax(a, b) => format!("(imax {} {})", print_level(a), print_level(b)),
        Level::Param(n) => n.to_string(),
    }
}

fn binder_name(x: &Name) -> &str {
    if is_ident(x.as_str()) {
        x.as_str()
    } else {
        "_"
    }
}

fn is_arrow(x: &Name, body: &Term) -> bool {
    x.is_anonymous() && !body.has_loose_var(0)
}

fn pr(t: &Term, scope: &mut Vec<Name>, out: &mut String) {
    match t.kind() {
        TermKind::Var(i) => {
            let i = *i as usize;
            let name = scope.len().checked_sub(i + 1).map(|p| &scope[p]);
            match name {
                Some(n) if is_ident(n.as_str()) && !scope[scope.len() - i..].contains(n) => {
                    out.push_str(n.as_str())
                }
                _ => out.push_str(&format!("#{i}")),
            }
        }
        TermKind::Sort(l) => match l.as_literal() {
            Some(0) => out.push_str("Prop"),
            Some(k) => out.push_str(&format!("(Type {})", k - 1)),
            None => out.push_str(&format!("(sort {})", print_level(l))),
        },
        TermKind::Const(c, ls) => {
            if ls.is_empty() && is_ident(c.as_str()) && !scope.contains(c) {
                out.push_str(c.as_str());
            } else {
                out.push_str("(const ");
                out.push_str(c.as_str());
                for l in ls {
                    out.push(' ');
                    out.push_str(&print_level(l));
                }
                out.push(')');
            }
        }
        TermKind::App(..) => {
            let mut args = Vec::new();
            let mut f = t;
            while let TermKind::App(g, a) = f.kind() {
                args.push(a);
                f = g;
            }
            out.push('(');
            pr(f, scope, out);
            for a in args.into_iter().rev() {
                out.push(' ');
                pr(a, scope, out);
            }
            out.push(')');
        }
        TermKind::Lam(..) => pr_binders(t, "fun", scope, out),
        TermKind::Pi(x, _, body) if is_arrow(x, body) => {
            let depth = scope.len();
            out.push_str("(->");
            let mut cur = t;
            while let TermKind::Pi(x, dom, body) = cur.kind() {
                if !is_arrow(x, body) {
                    break;
                }
                out.push(' ');
                pr(dom, scope, out);
                scope.push(Name::anonymous());
                cur = body;
            }
            out.push(' ');
            pr(cur, scope, out);
            out.push(')');
            scope.truncate(depth);
        }
        TermKind::Pi(..) => pr_binders(t, "pi", scope, out),
        TermKind::Let(x, ty, v, body) => {
            out.push_str("(let (");
            out.push_str(binder_name(x));
            out.push(' ');
            pr(ty, scope, out);
            out.push(' ');
            pr(v, scope, out);
            out.push_str(") ");
            scope.push(x.clone());
            pr(body, scope, out);
            scope.pop();
            out.push(')');
        }
    }
}

/// Print a run of λs (or of Πs that are not arrows) as one multi-binder form.
fn pr_binders(t: &Term, keyword: &str, scope: &mut Vec<Name>, out: &mut String) {
    let depth = scope.len();
    out.push('(');
    out.push_str(keyword);
    out.push_str(" (");
    let mut cur = t;
    let mut first = true;
    loop {
        let (x, dom, body) = match (keyword, cur.kind()) {
            ("fun", TermKind::Lam(x, d, b)) => (x, d, b),
            ("pi", TermKind::Pi(x, d, b)) if !is_arrow(x, b) => (x, d, b),
            _ => break,
        };
        if !first {
            out.push(' ');
        }
        first = false;
        out.push('(');
        out.push_str(binder_name(x));
        out.push(' ');
        pr(dom, scope, out);
        out.push(')');
        scope.push(x.clone());
        cur = body;
    }
    out.push_str(") ");
    pr(cur, scope, out);
    out.push(')');
    scope.truncate(depth);
}

/// Print a term under binders named `names` (outermost first).
pub fn print_term(t: &Term, names: &[Name]) -> String {
    let mut out = String::new();
    pr(t, &mut names.to_vec(), &mut out);
    out
}

pub fn print_decl(d: &Decl) -> String {
    match d {
        Decl::Axiom { name, ty } => format!("(axiom {name} {})", print_term(ty, &[])),
        Decl::Definition { name, ty, value } => format!(
            "(def {name} {} {})",
            print_term(ty, &[]),
            print_term(value, &[])
        ),
    }
}

/// Print a file in the textual format, with its version header.
pub fn print_file(decls: &[Decl]) -> String {
    let mut out = format!("(kernel-format {FORMAT_VERSION})\n");
    for d in decls {
        out.push_str(&print_decl(d));
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip(src: &str) -> String {
        let t = parse_term(src).unwrap();
        let printed = print_term(&t, &[]);
        assert_eq!(parse_term(&printed).unwrap(), t, "round trip of {src}");
        printed
    }

    #[test]
    fn names_resolve_to_innermost_binder() {
        let t = parse_term("(fun ((x Prop) (x Prop)) x)").unwrap();
        assert_eq!(
            t,
            Term::lam(
                "x",
                Term::prop(),
                Term::lam("x", Term::prop(), Term::var(0))
            )
        );
    }

    #[test]
    fn shadowed_variables_print_as_indices() {
        let t = Term::lam(
            "x",
            Term::prop(),
            Term::lam("x", Term::prop(), Term::var(1)),
        );
        assert_eq!(print_term(&t, &[]), "(fun ((x Prop) (x Prop)) #1)");
        assert_eq!(parse_term("(fun ((x Prop) (x Prop)) #1)").unwrap(), t);
    }

    #[test]
    fn arrows_are_non_dependent_pis() {
        let t = parse_term("(-> Prop Prop Prop)").unwrap();
        let expected = Term::pi("_", Term::prop(), Term::pi("_", Term::prop(), Term::prop()));
        assert_eq!(t, expected);
        assert_eq!(round_trip("(-> Prop Prop Prop)"), "(-> Prop Prop Prop)");
    }

    #[test]
    fn arrow_domains_see_outer_binders() {
        // (pi ((A Type)) (-> A A)) : the second A is under the anonymous binder.
        let t = parse_term("(pi ((A Type)) (-> A A))").unwrap();
        let expected = Term::pi(
            "A",
            Term::type_(0),
            Term::pi("_", Term::var(0), Term::var(1)),
        );
        assert_eq!(t, expected);
    }

    #[test]
    fn sorts_print_canonically() {
        assert_eq!(round_trip("Prop"), "Prop");
        assert_eq!(round_trip("Type"), "(Type 0)");
        assert_eq!(round_trip("(Type 3)"), "(Type 3)");
        assert_eq!(round_trip("(sort 0)"), "Prop");
        assert_eq!(round_trip("(sort (max 1 2))"), "(sort (max 1 2))");
        assert_eq!(
            round_trip("(sort (succ (imax 1 0)))"),
            "(sort (succ (imax 1 0)))"
        );
    }

    #[test]
    fn constants_hidden_by_binders_print_explicitly() {
        let t = Term::lam("c", Term::prop(), Term::constant("c", vec![]));
        assert_eq!(print_term(&t, &[]), "(fun ((c Prop)) (const c))");
        assert_eq!(parse_term("(fun ((c Prop)) (const c))").unwrap(), t);
    }

    #[test]
    fn parse_errors_have_positions() {
        let e = parse_term("(fun ((x Prop)) (x)").unwrap_err();
        assert_eq!((e.line, e.col), (1, 1));
        let e = parse_term("(f)").unwrap_err();
        assert!(e.message.contains("at least one argument"));
        let e = parse_file("(kernel-format 2)").unwrap_err();
        assert!(e.message.contains("unsupported kernel format version 2"));
        let e = parse_file("(axiom a Prop)").unwrap_err();
        assert!(e.message.contains("missing header"));
    }
}
