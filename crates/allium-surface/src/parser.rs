//! Recursive-descent parser for the new surface, with a precedence-climbing expression parser.
//!
//! Layout matters in one place only: the arms of a `match` (2026-12-11). The arms of one match
//! start at the same column, each on a line of its own, so a nested match ends where an arm of
//! an enclosing one begins. Everywhere else, every declaration starts with a keyword and runs
//! until its grammar is complete; the next token must then start another declaration, a
//! placeholder, or the `end` that closes the container. Lists inside a clause are separated by
//! commas, so a line break never changes meaning.
//!
//! On an error the parser records it and skips to the next declaration keyword, placeholder or
//! `end`, so one pass reports every broken declaration.

use crate::ast::*;
use crate::error::ParseError;
use crate::lexer::{is_keyword, lex, withdrawn, Tok, Token};

/// The result of a parse: the tree that could be built, and every problem found.
#[derive(Debug)]
pub struct Parsed {
    pub spec: Spec,
    pub errors: Vec<ParseError>,
}

/// Parse a whole file, recovering from errors.
pub fn parse_with_recovery(src: &str) -> Parsed {
    if let Some(date) = declared_surface(src) {
        // A reader asking for an earlier surface still gets it: the earlier of the two reads
        // every form either allows.
        let date = surface_now().map_or(date, |now| now.min(date));
        if surface_now() != Some(date) {
            return reading_surface_of(date, || parse_with_recovery(src));
        }
    }
    let (toks, mut errors) = lex(src);
    let mut p = Parser { toks, pos: 0, errors: Vec::new(), decl: None };
    let spec = p.spec();
    errors.extend(p.errors);
    errors.sort_by_key(|e| (e.line, e.column));
    Parsed { spec, errors }
}

/// Parse a whole file; any error fails the parse.
pub fn parse(src: &str) -> Result<Spec, Vec<ParseError>> {
    let parsed = parse_with_recovery(src);
    if parsed.errors.is_empty() {
        Ok(parsed.spec)
    } else {
        Err(parsed.errors)
    }
}

/// The SQL-like claim forms over a log's contents, rejected by the authority (2026-12-11).
const REJECTED_IN: &str = "`x in log`, `every pattern in log. P` and `sum(... for each ... in log)` are rejected (2026-12-11): \
     a log's contents are a sequence; state the claim with sequence combinators joined by `|>` \
     (`postings |> contains(entry(t, _, _, _))`, `replies |> filter(answered(t, _)) |> all-equal`)";

const MEMBER_KEYWORDS: &[&str] = &[
    "requires", "type", "dimension", "entity", "given", "ghost", "state", "setting", "action",
    "guarantee", "guarantees", "watch", "asserts", "assume", "def",
    // withdrawn: still recognised, so the error can say where the content now belongs
    "hazard", "rely",
];

thread_local! {
    /// The date of the surface being read, as `yyyymmdd`; 0 for the current surface.
    static SURFACE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// The surface of 2026-12-11, which still read `with`.
const WITH_SURFACE: u32 = 20261211;
/// The last surface that read `deploy` and `emitted(...)` (both withdrawn 2026-12-14).
const DEPLOY_SURFACE: u32 = 20261213;
/// The last surface that read commas between effects, commas between guard conditions and
/// `asserts` (withdrawn 2026-12-17 evening and 2026-12-18; night plan item 6).
pub const COMMA_SURFACE: u32 = 20261218;
/// The surface of today's forms, after the withdrawals of 2026-12-17 and 2026-12-18.
pub const CURRENT_SURFACE: u32 = 20261220;
/// The first surface read under the model of time (decided 2026-12-19, built 2026-12-20): a file
/// dated earlier keeps its clocks' joint steps and timers' upper bounds as written then.
pub const TIME_SURFACE: u32 = 20261220;

/// Is the withdrawal of these forms the default, for a file that declares no surface? Yes, since
/// 2026-12-19 (night plan item 39, the authority's yes): a file written before declares its
/// surface, `(surface: 2026-12-18)`, or is migrated (`allium-explore --migrate`).
const COMMAS_WITHDRAWN_BY_DEFAULT: bool = true;

/// Whether a file that declares no surface is read without the withdrawn forms (see above).
pub fn commas_withdrawn_by_default() -> bool {
    COMMAS_WITHDRAWN_BY_DEFAULT
}

/// Are the forms withdrawn on 2026-12-17 and 2026-12-18 read (a file of 2026-12-18 or earlier)?
fn reading_commas_now() -> bool {
    match surface_now() {
        Some(d) => d <= COMMA_SURFACE || old_forms(),
        None => !COMMAS_WITHDRAWN_BY_DEFAULT || old_forms(),
    }
}

/// A guard's conditions, each `and` at the top split out: `a and b` is the guard `a`, `b`, so a
/// guard reads the same however its conditions are joined (decided 2026-12-18, PRIN-15).
fn split_guard_and(guard: Vec<Expr>) -> Vec<Expr> {
    fn go(e: Expr, out: &mut Vec<Expr>) {
        match e.kind {
            ExprKind::Binary { op: BinaryOp::And, left, right } => {
                go(*left, out);
                go(*right, out);
            }
            kind => out.push(Expr { kind, span: e.span }),
        }
    }
    let mut out = Vec::new();
    for g in guard {
        go(g, &mut out);
    }
    out
}

/// Commas between effects withdrawn (decided 2026-12-17, evening).
pub const EFFECT_COMMA_WITHDRAWN: &str = "a comma between effects is withdrawn (decided 2026-12-17): a line break separates effects, each on its own line at the column of the first; `;` separates them on one line";

/// Run `f` with the withdrawn `with` clause read as it was before 2026-12-12 (`action receive(r)
/// with source.hand(r) then ...`), for the fixtures written in that surface (the payment intake
/// of 2026-12-08 and 2026-12-11 and the gates built on it). Everywhere else `with` is an error
/// pointing to `on`.
pub fn reading_withdrawn_with<R>(f: impl FnOnce() -> R) -> R {
    reading_surface_of(WITH_SURFACE, f)
}

/// Run `f` reading the surface of `date` (`yyyymmdd`): the forms withdrawn after it are read as
/// they were then. For files written before a withdrawal (dated fixtures, specimens copied as
/// written). A tool instruction, not language.
pub fn reading_surface_of<R>(date: u32, f: impl FnOnce() -> R) -> R {
    let before = SURFACE.with(|c| c.replace(date));
    let out = f();
    SURFACE.with(|c| c.set(before));
    out
}

/// A file written in an older surface says so in a comment (`(surface: 2026-12-11)`), and is read
/// in it: the dated fixtures of the payment intake and the gates built on them read the withdrawn
/// `with` clause; those of 2026-12-12 and 2026-12-13 read `deploy` and `emitted(...)`. A tool
/// instruction, not language.
fn declared_surface(src: &str) -> Option<u32> {
    src.lines().map(str::trim).filter(|l| l.starts_with("--")).find_map(|l| {
        let at = l.find("(surface: ")? + "(surface: ".len();
        let date: String = l[at..].chars().take_while(|c| c.is_ascii_digit() || *c == '-').filter(|c| *c != '-').collect();
        date.parse().ok()
    })
}

thread_local! {
    /// Are the core forms withdrawn on 2026-12-16 read (`=` as equality, `label: value`, `every
    /// x.`, layout-ended `match`, `action f(x) when ... then ...`, `<-` guards, `where`, `<>`)?
    /// Only for the migration aid ([`crate::migrate`]); everywhere else each is an error showing
    /// the decided form.
    static OLD_FORMS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Where the migration aid asked for them: the places the old forms were read, for rewriting.
    static MARKS: std::cell::RefCell<Option<Vec<Mark>>> = const { std::cell::RefCell::new(None) };
}

/// Run `f` reading the core forms withdrawn on 2026-12-16 as they were read before (core forms
/// Q2 to Q10). Only the migration aid asks for this.
pub fn reading_old_core_forms<R>(f: impl FnOnce() -> R) -> R {
    let before = OLD_FORMS.with(|c| c.replace(true));
    let out = f();
    OLD_FORMS.with(|c| c.set(before));
    out
}

/// Run `f` reading the old core forms, and return every place an old form was read.
pub fn marks_of_old_forms<R>(f: impl FnOnce() -> R) -> (R, Vec<Mark>) {
    let saved = MARKS.with(|m| m.replace(Some(Vec::new())));
    let out = reading_old_core_forms(f);
    let marks = MARKS.with(|m| m.replace(saved)).unwrap_or_default();
    (out, marks)
}

/// The combinator of ordered histories (decided 2026-12-18: `merge` keeps its name).
pub const MERGE: &str = "merge";

/// The message for `merge` written other than over a list.
pub const MERGE_TAKES_A_LIST: &str = "`merge` takes a list (decided 2026-12-18, minimalist D5): `merge([sent, heard, outcomes])`, the histories it combines in one list";

/// `merge`'s arguments as written: one list of at least two histories, kept as the histories
/// themselves. A file read in the old forms (the migration aid) keeps `merge(a, b)` as written.
fn merge_list(args: Vec<Arg>, at: Span) -> Result<Vec<Arg>, Span> {
    match args.as_slice() {
        [Arg { label: None, value: Expr { kind: ExprKind::Apply { function, args: xs }, .. } }] if matches!(&function.kind, ExprKind::Name(n) if n == "$list") && xs.len() >= 2 => Ok(xs.clone()),
        _ if old_forms() || reading_withdrawn_deploy_now() => Ok(args),
        [a] => Err(a.value.span),
        _ => Err(at),
    }
}

fn old_forms() -> bool {
    OLD_FORMS.with(|c| c.get())
}

fn mark(m: Mark) {
    MARKS.with(|ms| {
        if let Some(ms) = ms.borrow_mut().as_mut() {
            ms.push(m);
        }
    });
}

/// The `:` or `=` of a label at `t` (`capacity: 8`, `sent = x`) is rewritten `:=`; a space
/// goes before it where none was written.
fn mark_label(t: &Token, prev_end: usize) {
    let with = if prev_end == t.span.start { " :=" } else { ":=" };
    mark(Mark::Replace { start: t.span.start, end: t.span.end, with: with.into(), what: "label" });
}

/// The comparison marked between `from` and `to` is a label after all (`satisfies D(sent = x)`).
fn remark_as_label(from: usize, to: usize) {
    MARKS.with(|ms| {
        if let Some(ms) = ms.borrow_mut().as_mut() {
            for m in ms.iter_mut() {
                if let Mark::Replace { start, with, what, .. } = m {
                    if *start >= from && *start < to && *what == "comparison" {
                        *with = ":=".into();
                        *what = "label";
                    }
                }
            }
        }
    });
}

/// A place an old core form was read, by byte offsets into the source (for the migration aid).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mark {
    /// Replace the text `start..end` (a token) by `with`: `=` as a test becomes `==`, `<>` becomes
    /// `!=`, a label's `:` or `=` and a state's start `=` become `:=`, a premise's `,` `and`.
    Replace { start: usize, end: usize, with: String, what: &'static str },
    /// A `match` ended by layout: `end` goes after its last token, `end` at byte `last_end`.
    MatchEnd { match_start: usize, last_end: usize },
    /// `every x y : T. body` (or `some`, `no`, or `every k. effect`): the head is `start..dot_end`,
    /// the body ends at `body_end`; each binder with its written type, if any.
    Quantifier { quantifier: Quantifier, start: usize, dot_end: usize, body_end: usize, binders: Vec<(Name, Option<String>)>, effect: bool },
    /// `import l refer A, B` or `import core exclude a, b`: the names span `first..last_end`.
    ImportList { first: usize, last_end: usize },
    /// `action f(x, y) when ... then ...`: the parameters span `params` (none when there are
    /// none), the first clause starts at `first_clause`, the action ends at `last_end`.
    Action { action_start: usize, params: Option<(usize, usize)>, pattern: String, first_clause: usize, last_end: usize },
    /// `on write(s : Slot, v : Value(s))` or `action deliver(m : T)` with no clauses, in a
    /// contract: the event stated by typed names, `open..close_end` the parentheses; `single` the
    /// type's text where there is one name (it becomes `: T`), none where there are several (they
    /// become `: (s : Slot, v : Value(s))`).
    TypedEvent { open: usize, close_end: usize, single: Option<(usize, usize)> },
    /// `on e(p) then ...` (or `on e then ...`): the event's names span `args`, `then` spans
    /// `then_start..then_end`, the handler ends at `last_end`; it becomes the arm `pattern -> ...`
    /// of `on e ... end`.
    Handler { on_start: usize, args: Option<(usize, usize)>, pattern: String, then_start: usize, then_end: usize, last_end: usize },
    /// `some(t) <- e` in a guard, the conditions after it to the end of the guard.
    GuardBind { start: usize, end: usize, binder: Option<String>, value: (usize, usize), rest: Vec<(usize, usize, bool)> },
}

/// The label of the condition in `never(a) when c`, read as `never(a, $when := c)` (internal).
pub const NEVER_WHEN: &str = "$when";

/// The head of the pattern `(a, b)` over an event's parts in a handler's arm (internal).
pub const HANDLER_PARTS: &str = "$parts";

/// The handler form decided 2026-12-16, for messages.
pub const HANDLERS_DECIDED: &str = "handlers are functions of their event (decided 2026-12-16)";

/// The surface being read on this thread (0: the current one), to carry to a helper thread.
pub fn current_surface() -> u32 {
    SURFACE.with(|c| c.get())
}

fn surface_now() -> Option<u32> {
    Some(SURFACE.with(|c| c.get())).filter(|d| *d != 0)
}

fn reading_withdrawn_with_now() -> bool {
    surface_now().is_some_and(|d| d <= WITH_SURFACE)
}

/// Is `src` written in a surface of 2026-12-13 or earlier, by its own word or the reader's?
pub fn dated_before_core_forms(src: &str) -> bool {
    reading_withdrawn_deploy_now() || declared_surface(src).is_some_and(|d| d <= DEPLOY_SURFACE)
}

/// Are `deploy` and `emitted(...)` read (a file of 2026-12-13 or earlier)?
pub fn reading_withdrawn_deploy_now() -> bool {
    surface_now().is_some_and(|d| d <= DEPLOY_SURFACE)
}

/// `deploy` withdrawn (decided 2026-12-14, stop 8 of the close read of specimen 04).
pub const DEPLOY_WITHDRAWN: &str = "`deploy` is withdrawn (decided 2026-12-14): a deployment is an ordinary value, the composition applied to real providers, `def production = PaymentSystem(requests := Queue(...), ...)`; its scopes are attributes on it, `@[check fast := 12, thorough := 24]`";

/// `emitted(...)` withdrawn (decided 2026-12-13, no magic views; an error from 2026-12-14).
pub const EMITTED_WITHDRAWN: &str = "`emitted(...)` is withdrawn (decided 2026-12-13: no magic views): a log's and a queue's views are names its contract publishes, used as `postings.appended`, `requests.sent`, `requests.delivered`, `replies.sent`";

/// A contract's mapping, `satisfies Desk(sent := requests.sent)` (decided 2026-12-16, core forms
/// Q4), read into the record later stages read: each mapping a positional `sent = requests.sent`,
/// as the form before it was. In the old form the `=` was read as a comparison; the migration aid
/// rewrites it `:=`.
fn mapping_as_written(mut t: TypeExpr, from: usize) -> TypeExpr {
    if old_forms() {
        remark_as_label(from, t.span.end);
        return t;
    }
    for (l, v) in std::mem::take(&mut t.labelled) {
        let left = Expr { kind: ExprKind::Name(l.text.clone()), span: l.span };
        let span = Span { end: v.span.end, ..l.span };
        t.args.push(Expr { kind: ExprKind::Binary { op: BinaryOp::Eq, left: Box::new(left), right: Box::new(v) }, span });
    }
    t
}

/// A pattern guard `some(t) <- e` and the conditions after it (the old form, for the aid).
fn mark_guard_binds(guard: &[Expr]) {
    for (i, g) in guard.iter().enumerate() {
        let ExprKind::Apply { function, args } = &g.kind else { continue };
        if !matches!(&function.kind, ExprKind::Name(n) if n == BIND_GUARD) || args.len() != 2 {
            continue;
        }
        let binder = match &args[0].value.kind {
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "some") && args.len() == 1 => match &args[0].value.kind {
                ExprKind::Name(x) if x != "_" => Some(x.clone()),
                _ => None,
            },
            _ => None,
        };
        let rest = guard[i + 1..].iter().map(|c| (c.span.start, c.span.end, matches!(&c.kind, ExprKind::Binary { op, .. } if op.level() < BinaryOp::And.level()))).collect();
        let end = guard.last().map(|c| c.span.end).unwrap_or(g.span.end);
        let some = binder.is_some();
        mark(Mark::GuardBind { start: g.span.start, end, binder, value: (args[1].value.span.start, args[1].value.span.end), rest });
        if some {
            return;
        }
    }
}

/// `T` read as a type where it is written as one: a capitalised name (`Payment`), applied
/// (`Run(Self)`), or a type of a part (`source.Record`).
pub fn as_type(e: &Expr) -> Option<TypeExpr> {
    let upper = |n: &str| n.starts_with(|c: char| c.is_ascii_uppercase());
    match &e.kind {
        ExprKind::Name(n) if upper(n) => Some(TypeExpr::named(Name { text: n.clone(), span: e.span })),
        // A placeholder where a type goes (2026-12-12): an opaque type named by its text.
        ExprKind::Placeholder(p) => Some(TypeExpr::named(Name { text: placeholder_type_name(p), span: e.span })),
        ExprKind::Field { target, field } if upper(field) => match &target.kind {
            ExprKind::Name(t) => Some(TypeExpr::named(Name { text: format!("{t}.{field}"), span: e.span })),
            _ => None,
        },
        ExprKind::Apply { function, args } if args.iter().all(|a| a.label.is_none()) => {
            let mut t = as_type(function)?;
            if !t.args.is_empty() {
                return None;
            }
            t.args = args.iter().map(|a| a.value.clone()).collect();
            t.span = e.span;
            Some(t)
        }
        _ => None,
    }
}

/// The parameters of a function, `p`, `(p : T)`, `(p, q)`: their names and written types.
pub fn function_params(p: &Expr) -> Option<Vec<(Name, Option<TypeExpr>)>> {
    match &p.kind {
        ExprKind::Name(n) if n != "_" => Some(vec![(Name { text: n.clone(), span: p.span }, None)]),
        ExprKind::Typed { expr, ty } => match &expr.kind {
            ExprKind::Name(n) => Some(vec![(Name { text: n.clone(), span: expr.span }, Some((**ty).clone()))]),
            _ => None,
        },
        ExprKind::Tuple(xs) => xs.iter().map(|x| function_params(x).and_then(|v| v.into_iter().next())).collect(),
        _ => None,
    }
}

/// `Payment |> all(p -> body)`, `Node |> any(n -> body)` (decided 2026-12-16, core forms Q2 and
/// its follow-up): over a type, `all` and `any` range over its values (an entity type, its
/// existing entities), read into the quantifier record every later stage reads. Directly nested
/// ones of one kind are one record (`every r1, r2 : Run(Self).` as written before).
fn quantified_over_type(lhs: &Expr, rhs: &Expr, span: Span) -> Option<Expr> {
    quantified_over(as_type(lhs)?, rhs, span)
}

fn quantified_over(ty: TypeExpr, rhs: &Expr, span: Span) -> Option<Expr> {
    let ExprKind::Apply { function, args } = &rhs.kind else { return None };
    let ExprKind::Name(f) = &function.kind else { return None };
    let quantifier = match f.as_str() {
        "all" => Quantifier::Every,
        "any" => Quantifier::Some,
        _ => return None,
    };
    let [arg] = args.as_slice() else { return None };
    if arg.label.is_some() {
        return None;
    }
    let ExprKind::ArmFn { pattern, body } = &arg.value.kind else { return None };
    let params = function_params(pattern)?;
    let mut binders: Vec<Param> = params.into_iter().map(|(name, _)| Param { name, ty: Some(ty.clone()) }).collect();
    let mut body = (**body).clone();
    if let ExprKind::Quantified { quantifier: inner, binders: more, body: b } = &body.kind {
        if *inner == quantifier {
            binders.extend(more.iter().cloned());
            body = (**b).clone();
        }
    }
    Some(Expr { kind: ExprKind::Quantified { quantifier, binders, body: Box::new(body) }, span })
}

/// The names a pattern binds, read without knowing the constructors: every name in it but `_`
/// and the built-in constructors, outside a constructor's head. The elaborator drops any that
/// turn out to be constructors of a declared sum.
fn pattern_binders(p: &Expr) -> Vec<Name> {
    match &p.kind {
        ExprKind::Name(n) if n == "_" || matches!(n.as_str(), "none" | "true" | "false") => Vec::new(),
        ExprKind::Name(n) => vec![Name { text: n.clone(), span: p.span }],
        ExprKind::Apply { args, .. } => args.iter().flat_map(|a| pattern_binders(&a.value)).collect(),
        ExprKind::Choice(alts) => alts.first().map(pattern_binders).unwrap_or_default(),
        _ => Vec::new(),
    }
}

/// Do these arms need a `match` on the payload (anything but a single arm that only names the
/// payload's parts)?
pub(crate) fn arms_need_match(arms: &[Arm]) -> bool {
    !matches!(arms, [arm] if parts_named(&arm.pattern).is_some())
}

/// The parts a pattern names, when it only names them: `p`, `_`, `()`, `(s, v)`.
fn parts_named(p: &Expr) -> Option<Vec<Expr>> {
    match &p.kind {
        ExprKind::Name(_) => Some(vec![p.clone()]),
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == HANDLER_PARTS) => {
            args.iter().all(|a| matches!(&a.value.kind, ExprKind::Name(_))).then(|| args.iter().map(|a| a.value.clone()).collect())
        }
        _ => None,
    }
}

/// A handler read from its arms into the record every later stage reads: a single arm that only
/// names the payload's parts gives the event those patterns (`on timer.fires` with `p -> ...` is
/// the event `timer.fires(p)`); otherwise the body is a `match` on the payload, named `binder`.
pub(crate) fn handler_from_arms(head: Name, head_expr: Expr, arms: Vec<Arm>, binder: String, span: Span) -> Action {
    let call = |args: Vec<Expr>| Expr {
        kind: ExprKind::Apply { function: Box::new(head_expr.clone()), args: args.into_iter().map(|value| Arg { label: None, value }).collect() },
        span,
    };
    if let [arm] = arms.as_slice() {
        if let Some(parts) = parts_named(&arm.pattern) {
            let mut params: Vec<Param> = Vec::new();
            for p in &parts {
                match &p.kind {
                    ExprKind::Name(n) if n == "_" => params.push(Param { name: Name { text: "_".into(), span: p.span }, ty: None }),
                    _ => {
                        for n in pattern_binders(p) {
                            if !params.iter().any(|q| q.name.text == n.text) {
                                params.push(Param { name: n, ty: None });
                            }
                        }
                    }
                }
            }
            return Action { name: head, params, on: Some(call(parts)), with: None, guard: Vec::new(), effects: Some(arm.effects.clone()), readiness: None, span };
        }
    }
    // The match has the handler's span, which no written match has (its keyword comes first), so
    // a message can speak of the handler's arms.
    let m = Expr { kind: ExprKind::Name(binder.clone()), span: head.span };
    let effects = vec![Effect::Match(Match { scrutinee: m.clone(), arms, span })];
    Action {
        name: head,
        params: vec![Param { name: Name { text: binder, span: m.span }, ty: None }],
        on: Some(call(vec![m])),
        with: None,
        guard: Vec::new(),
        effects: Some(effects),
        readiness: None,
        span,
    }
}

/// Marker that an error has been recorded and the caller should recover.
struct Failed;
type PResult<T> = Result<T, Failed>;

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    errors: Vec<ParseError>,
    /// The declaration being read, e.g. "action `apply`", for error context.
    decl: Option<String>,
}

impl Parser {
    // ── token access ───────────────────────────────────────────────────────────────────────

    fn tok(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn tok_at(&self, n: usize) -> &Tok {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_end(&self) -> usize {
        if self.pos == 0 {
            0
        } else {
            self.toks[self.pos - 1].span.end
        }
    }

    fn span_from(&self, start: Span) -> Span {
        Span { end: self.prev_end().max(start.start), ..start }
    }

    fn advance(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn at_kw(&self, kw: &str) -> bool {
        matches!(self.tok(), Tok::Ident(s) if s == kw)
    }

    fn at_sym(&self, sym: &str) -> bool {
        matches!(self.tok(), Tok::Sym(s) if *s == sym)
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.at_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_sym(&mut self, sym: &str) -> bool {
        if self.at_sym(sym) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn at_member_start(&self) -> bool {
        match self.tok() {
            Tok::Ident(s) => (MEMBER_KEYWORDS.contains(&s.as_str()) && !self.end_is_name()) || self.at_input() || self.at_supply() || self.at_link() || self.at_instance() || (!old_forms() && self.at_bare_definition()),
            Tok::Placeholder(_) => true,
            _ => false,
        }
    }

    /// `name ... end` or `name(...) ... end`: a block supplying a name a contract leaves open
    /// (2026-12-12). The block's name is its head word; `do` is withdrawn from it (decided
    /// 2026-12-17, question 9: `do` has one meaning), and `name(...) do`, the earlier form, is
    /// still read so that it can be refused, or rewritten by the migration aid. Told from the
    /// other members by what follows the name and its parameters: after parameters, the start of
    /// an expression; after a bare name, only a proof's own forms (`auto`, `match`, `true`,
    /// `false`, a placeholder).
    fn at_supply(&self) -> bool {
        if !matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
            return false;
        }
        let mut i = self.pos + 1;
        let has_params = matches!(self.toks.get(i).map(|t| &t.tok), Some(Tok::Sym("(")));
        if has_params {
            let mut depth = 0usize;
            while i < self.toks.len() {
                match &self.toks[i].tok {
                    Tok::Sym("(") => depth += 1,
                    Tok::Sym(")") => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    Tok::Eof => return false,
                    _ => {}
                }
                i += 1;
            }
            i += 1;
        }
        // Without `do`, a block's name starts its line (so `match step(p)` is not one).
        let starts_line = self.pos == 0 || self.toks[self.pos - 1].span.line != self.toks[self.pos].span.line;
        match self.toks.get(i).map(|t| &t.tok) {
            Some(Tok::Ident(s)) if s == "do" => true,
            _ if !starts_line => false,
            // With parameters, any expression may follow (`holds(s) s.n >= 0 end`).
            Some(Tok::Ident(s)) if has_params => !is_keyword(s) || matches!(s.as_str(), "match" | "not" | "every" | "some" | "no"),
            Some(Tok::Number(_)) | Some(Tok::Sym("(")) if has_params => true,
            // Without, only a proof's own forms (`same-answer auto end`, `init true end`), so that
            // `invariant conserved : ...` is not read as a block.
            Some(Tok::Ident(s)) => matches!(s.as_str(), "auto" | "match" | "true" | "false"),
            Some(Tok::Placeholder(_)) => true,
            _ => false,
        }
    }

    /// `on event(...)`: an input handler (2026-12-12; `on` is a contextual word, provisional).
    fn at_input(&self) -> bool {
        self.at_contextual("on") || (matches!(self.tok(), Tok::Ident(s) if s == "on") && matches!(self.tok_at(1), Tok::Placeholder(_)))
    }

    /// `name = Component(...)`: an instance inside a composition (2026-12-12).
    fn at_instance(&self) -> bool {
        matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) && matches!(self.tok_at(1), Tok::Sym("="))
    }

    /// `promise by proof`: a promise linked to its proof (2026-12-12). The promise may be named
    /// through the contract that states it (`PaymentService.debited-at-most-once by ...`).
    fn at_link(&self) -> bool {
        let word = |t: &Tok| matches!(t, Tok::Ident(s) if !is_keyword(s));
        let by = |t: &Tok| matches!(t, Tok::Ident(s) if s == "by");
        word(self.tok()) && (by(self.tok_at(1)) || (matches!(self.tok_at(1), Tok::Sym(".")) && word(self.tok_at(2)) && by(self.tok_at(3))))
    }

    fn at_container_boundary(&self) -> bool {
        (self.at_kw("end") && !self.end_is_name()) || self.at_top_start() || *self.tok() == Tok::Eof
    }

    /// `component`, `contract`, `deploy`, `reopen`, `library NAME` or `import NAME` (the last two
    /// are contextual words: followed by a name, they start a declaration).
    fn at_top_start(&self) -> bool {
        self.at_kw("component")
            || self.at_kw("contract")
            || self.at_kw("deploy")
            || self.at_kw("reopen")
            || self.at_kw("proof")
            || self.at_contextual("library")
            || self.at_contextual("import")
    }

    /// A declaration of the world outside any component: `type`, `dimension`, `entity`, `given`,
    /// or a pure definition `def` (a scope is one, 2026-12-11).
    fn at_world_start(&self) -> bool {
        matches!(self.tok(), Tok::Ident(s) if matches!(s.as_str(), "type" | "dimension" | "entity" | "given" | "def"))
            || self.at_kw("asserts")
            || self.at_kw("assume")
    }

    /// The contextual word `word` followed by a name.
    fn at_contextual(&self, word: &str) -> bool {
        matches!(self.tok(), Tok::Ident(s) if s == word) && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s))
    }

    /// How the current token reads in a message.
    fn found(&self) -> String {
        describe(self.tok())
    }

    /// " in action `apply`", or nothing outside a declaration.
    fn in_decl(&self) -> String {
        match &self.decl {
            Some(d) => format!(" in {d}"),
            None => String::new(),
        }
    }

    fn decl_name(&self) -> String {
        self.decl.clone().unwrap_or_else(|| "this declaration".to_string())
    }

    fn fail(&mut self, message: String) -> Failed {
        let span = self.span();
        self.errors.push(ParseError {
            line: span.line,
            column: span.column,
            declaration: self.decl.clone(),
            message,
        });
        Failed
    }

    /// Record "expected {what}, found {token}" at the current token.
    fn expected(&mut self, what: &str) -> Failed {
        let found = self.found();
        self.fail(format!("expected {what}, found {found}"))
    }

    fn expect_sym(&mut self, sym: &str, what: &str) -> PResult<()> {
        if self.eat_sym(sym) {
            Ok(())
        } else {
            Err(self.expected(what))
        }
    }

    /// A reserved word read as a name where its reserved use cannot be meant (provisional,
    /// recorded for the authority in allium-rnd frontier/increments/provisional-names.md):
    /// * `end`, `before`, `within` or `given` written against a `(` (`end(p)`, a state of the Kafka
    ///   library; `before(log, y)`, a definition; `within(frame, n)`, a response's bound;
    ///   `given(r)`, a state of race gallery 11). The word that closes a container, the infixes
    ///   `answer before frame passes bound` and `P within W`, and a `given` declaration (`given
    ///   name ...`) are never followed directly by `(` (2026-12-12, `given` 2026-12-13).
    /// * `by` followed by `,`, `)` or `:` (`propose(by, tx, d)`, `by : Holder`), or matched on
    ///   (`match by`): the `by` of a proof (`promise by proof`, `guarantee g : ... by h`) always
    ///   follows a name or a claim and is followed by a name (2026-12-13).
    fn end_is_name(&self) -> bool {
        match self.tok() {
            Tok::Ident(s) if matches!(s.as_str(), "end" | "before" | "within" | "given") => {
                matches!(self.tok_at(1), Tok::Sym("("))
                    && self.toks[(self.pos + 1).min(self.toks.len() - 1)].span.start == self.toks[self.pos].span.end
            }
            Tok::Ident(s) if s == "by" => {
                matches!(self.tok_at(1), Tok::Sym(",") | Tok::Sym(")") | Tok::Sym(":"))
                    || (self.pos > 0 && matches!(&self.toks[self.pos - 1].tok, Tok::Ident(p) if p == "match"))
            }
            _ => false,
        }
    }

    /// A name that is not a reserved word.
    fn name(&mut self, what: &str) -> PResult<Name> {
        if let Tok::Ident(s) = self.tok() {
            if !is_keyword(s) || self.end_is_name() {
                let t = self.advance();
                let Tok::Ident(text) = t.tok else { unreachable!() };
                return Ok(Name { text, span: t.span });
            }
        }
        Err(self.expected(what))
    }

    // ── recovery ───────────────────────────────────────────────────────────────────────────

    fn sync_member(&mut self) {
        while !self.at_member_start() && !self.at_container_boundary() {
            self.advance();
        }
    }

    fn sync_top(&mut self) {
        while !(self.at_top_start() || self.at_world_start() || self.at_link() || matches!(self.tok(), Tok::Placeholder(_) | Tok::Eof)) {
            self.advance();
        }
    }

    // ── file and containers ────────────────────────────────────────────────────────────────

    fn spec(&mut self) -> Spec {
        let mut items = Vec::new();
        // Attributes read since the last item, in order, and where that item goes.
        let mut pending: Vec<Attribute> = Vec::new();
        let mut pending_at = 0;
        loop {
            // Attributes read before the last item belong to it (`@[check ...]`, `@[budget ...]`
            // then `def production`): placed before it, in the order written, with its name.
            if !pending.is_empty() && items.len() > pending_at {
                let target = items.get(pending_at).and_then(declared_name);
                for (k, mut attr) in std::mem::take(&mut pending).into_iter().enumerate() {
                    match &target {
                        Some(n) => {
                            attr.target = n.clone();
                            items.insert(pending_at + k, Item::Attribute(attr));
                        }
                        None => {
                            let span = attr.span;
                            self.errors.push(ParseError { message: format!("`@[{} ...]` belongs to a declaration (`type`, `dimension`, `entity`, `def`, `component`, `contract`)", attr.name.text), line: span.line, column: span.column, declaration: None });
                        }
                    }
                }
            }
            self.decl = None;
            match self.tok().clone() {
                Tok::Eof => {
                    for attr in pending.drain(..) {
                        let span = attr.span;
                        self.errors.push(ParseError { message: format!("`@[{} ...]` belongs to the declaration that follows it; none follows", attr.name.text), line: span.line, column: span.column, declaration: None });
                    }
                    break;
                }
                Tok::Placeholder(_) => items.push(Item::Placeholder(self.placeholder())),
                Tok::Ident(s) if s == "component" => {
                    items.push(Item::Component(self.component(ComponentKind::Component)))
                }
                Tok::Ident(s) if s == "contract" => {
                    items.push(Item::Component(self.component(ComponentKind::Contract)))
                }
                Tok::Ident(s) if s == "deploy" => {
                    if reading_withdrawn_deploy_now() {
                        items.push(Item::Deploy(self.deploy()));
                    } else {
                        let at = self.pos;
                        let d = self.deploy();
                        let after = self.pos;
                        self.pos = at;
                        self.decl = None;
                        self.fail(DEPLOY_WITHDRAWN.to_string());
                        self.pos = after;
                        drop(d);
                    }
                }
                Tok::Sym("@") if matches!(self.tok_at(1), Tok::Sym("[")) => {
                    let Some(attr) = self.attribute() else {
                        self.sync_top();
                        continue;
                    };
                    let before = items.len();
                    // The declaration it belongs to is the next item.
                    if matches!(self.tok(), Tok::Eof) {
                        let span = attr.span;
                        self.errors.push(ParseError { message: format!("`@[{} ...]` belongs to the declaration that follows it; none follows", attr.name.text), line: span.line, column: span.column, declaration: None });
                        continue;
                    }
                    if pending.is_empty() {
                        pending_at = before;
                    }
                    pending.push(attr);
                    continue;
                }
                Tok::Ident(s) if s == "proof" => items.push(Item::Proof(self.proof())),
                _ if self.at_link() => match self.link() {
                    Ok(l) => items.push(Item::Member(Member::Link(l))),
                    Err(Failed) => self.sync_top(),
                },
                Tok::Ident(s) if s == "reopen" => {
                    if let Some(r) = self.reopen() {
                        items.push(Item::Reopen(r));
                    }
                }
                _ if self.at_contextual("library") => {
                    if let Some(l) = self.library() {
                        items.push(Item::Library(l));
                    }
                }
                _ if self.at_contextual("import") => {
                    if let Some(i) = self.import() {
                        items.push(Item::Import(i));
                    }
                }
                _ if self.at_world_start() => match if self.at_kw("def") { self.def_member() } else { self.member() } {
                    Ok(m) => items.push(Item::Member(m)),
                    Err(Failed) => self.sync_top(),
                },
                _ => {
                    let found = self.found();
                    self.fail(format!(
                        "expected `component`, `contract`, `deploy`, `reopen`, `proof`, `library`, `import`, a declaration of the world (`type`, `dimension`, `entity`, `given`, `def`), a promise linked to its proof (`promise by proof`) or a placeholder at the top level, found {found}"
                    ));
                    self.advance();
                    self.sync_top();
                }
            }
        }
        let mut spec = Spec { items, surface: SURFACE.with(|c| c.get()) };
        if !old_forms() {
            crate::forms::read_as_before(&mut spec);
        }
        spec
    }

    /// `@[check fast: 2, thorough: 3]`: a tool instruction (2026-12-12; spelling open).
    fn attribute(&mut self) -> Option<Attribute> {
        let start = self.advance().span; // `@`
        self.advance(); // `[`
        self.decl = Some("an attribute".into());
        let name = self.name("the name of an attribute after `@[`").ok()?;
        let mut args = Vec::new();
        while !self.at_sym("]") {
            let label = match (self.tok().clone(), self.tok_at(1)) {
                (Tok::Ident(l), Tok::Sym(":=")) if !old_forms() => {
                    self.advance();
                    self.advance();
                    Some(l)
                }
                (Tok::Ident(l), Tok::Sym(":")) if old_forms() => {
                    let prev = self.span().end;
                    self.advance();
                    let t = self.advance();
                    mark_label(&t, prev);
                    Some(l)
                }
                (Tok::Ident(l), Tok::Sym(":")) => {
                    self.fail(format!("a named argument is written `{l} := ...` (decided 2026-12-16, core forms Q4: `:` only gives a type), also in `@[{} ...]`", name.text));
                    return None;
                }
                _ => None,
            };
            let value = self.expr(&format!("an argument of `@[{}]`", name.text)).ok()?;
            args.push(Arg { label, value });
            if !self.eat_sym(",") {
                break;
            }
        }
        if !self.eat_sym("]") {
            self.expected(&format!("`]` closing `@[{}` opened at {}:{}", name.text, start.line, start.column));
            return None;
        }
        let target = Name { text: String::new(), span: start };
        Some(Attribute { name, args, target, span: self.span_from(start) })
    }

    fn placeholder(&mut self) -> Placeholder {
        let t = self.advance();
        let Tok::Placeholder(text) = t.tok else { unreachable!() };
        Placeholder { text, span: t.span }
    }

    /// The name after `component` or `deploy`; on failure, a stand-in so the body can still be read.
    fn container_name(&mut self, keyword: &str) -> Name {
        let span = self.span();
        match self.name(&format!("a name after `{keyword}`")) {
            Ok(n) => n,
            Err(Failed) => Name { text: "?".to_string(), span },
        }
    }

    fn close_container(&mut self, what: &str) {
        self.decl = Some(what.to_string());
        if self.eat_kw("end") {
            return;
        }
        // Do not consume a following `component`/`deploy`: it starts the next item.
        self.expected(&format!("`end` to close {what}"));
    }

    /// `version N` after a library or a reopened provider.
    fn version(&mut self, what: &str) -> PResult<u32> {
        if !matches!(self.tok(), Tok::Ident(s) if s == "version") {
            return Err(self.expected(&format!("`version` and a whole number after {what}")));
        }
        self.advance();
        match self.tok().clone() {
            Tok::Number(n) if n.parse::<u32>().is_ok() => {
                self.advance();
                Ok(n.parse().unwrap())
            }
            _ => Err(self.expected(&format!("a whole number after `version` in {what}"))),
        }
    }

    /// `library NAME`, or the earlier `library NAME version N`.
    fn library(&mut self) -> Option<Library> {
        let start = self.advance().span;
        let name = self.container_name("library");
        self.decl = Some(format!("library `{}`", name.text));
        if !self.at_kw("version") {
            return Some(Library { name, version: None, span: self.span_from(start) });
        }
        match self.version(&format!("`library {}`", name.text)) {
            Ok(version) => Some(Library { name, version: Some(version), span: self.span_from(start) }),
            Err(Failed) => {
                self.sync_top();
                None
            }
        }
    }

    /// `import LIBRARY refer NAME [as LOCAL], ...`. `refer` and `as` are contextual words.
    fn import(&mut self) -> Option<Import> {
        let start = self.advance().span;
        let library = self.container_name("import");
        let what = format!("the import from `{}`", library.text);
        self.decl = Some(what.clone());
        // `import core exclude count, filter` (S-9, provisional 2026-12-16).
        if library.text == "core" && matches!(self.tok(), Tok::Ident(s) if s == "exclude") {
            self.advance();
            if !self.open_import_list("exclude") {
                self.sync_top();
                return None;
            }
            let first = self.span().start;
            let mut exclude = Vec::new();
            loop {
                match self.name("a core name to exclude") {
                    Ok(n) => exclude.push(n),
                    Err(Failed) => {
                        self.sync_top();
                        return None;
                    }
                }
                if !self.eat_sym(",") {
                    break;
                }
            }
            if !self.close_import_list(first) {
                self.sync_top();
                return None;
            }
            return Some(Import { library, names: Vec::new(), exclude, span: self.span_from(start) });
        }
        let result = (|| -> PResult<Vec<Referred>> {
            if !self.eat_kw("refer") {
                return Err(self.expected(&format!("`refer` and the names to take from library `{}`", library.text)));
            }
            if !self.open_import_list("refer") {
                return Err(Failed);
            }
            let first = self.span().start;
            let mut names = Vec::new();
            loop {
                let name = self.name(&format!("a name to take from library `{}`", library.text))?;
                let local = if self.eat_kw("as") {
                    Some(self.name(&format!("a local name after `{} as`", name.text))?)
                } else {
                    None
                };
                names.push(Referred { name, local });
                if !self.eat_sym(",") {
                    return if self.close_import_list(first) { Ok(names) } else { Err(Failed) };
                }
            }
        })();
        match result {
            Ok(names) => Some(Import { library, names, exclude: Vec::new(), span: self.span_from(start) }),
            Err(Failed) => {
                self.sync_top();
                None
            }
        }
    }

    /// The `[` opening an import list (decided 2026-12-16: `import queue refer [Queue, QueueIn]`).
    fn open_import_list(&mut self, word: &str) -> bool {
        if old_forms() {
            return true;
        }
        if self.eat_sym("[") {
            return true;
        }
        let d = self.decl_name();
        self.fail(format!("the names after `{word}` are a list (decided 2026-12-16): `{word} [A, B]`, in {d}"));
        false
    }

    /// The `]` closing an import list; in the old form, where it goes (`first` the first name).
    fn close_import_list(&mut self, first: usize) -> bool {
        if old_forms() {
            mark(Mark::ImportList { first, last_end: self.prev_end() });
            return true;
        }
        if self.eat_sym("]") {
            return true;
        }
        self.expected("`,` or `]` closing the import list");
        false
    }

    fn reopen(&mut self) -> Option<Reopen> {
        let start = self.advance().span;
        let provider = self.container_name("reopen");
        let what = format!("the reopening of `{}`", provider.text);
        self.decl = Some(what.clone());
        let version = match self.version(&format!("`reopen {}`", provider.text)) {
            Ok(v) => v,
            Err(Failed) => {
                self.sync_member();
                0
            }
        };
        let members = self.members(&what);
        self.close_container(&what);
        Some(Reopen { provider, version, members, span: self.span_from(start) })
    }

    fn component(&mut self, kind: ComponentKind) -> Component {
        let start = self.advance().span;
        let kw = kind.keyword();
        let name = self.container_name(kw);
        let what = format!("{kw} `{}`", name.text);
        self.decl = Some(what.clone());
        // The header: a telescope of typed parameters.
        let params = if self.at_sym("(") {
            match self.params() {
                Ok(ps) => Some(ps),
                Err(Failed) => {
                    self.sync_member();
                    None
                }
            }
        } else {
            None
        };
        let mut satisfies = Vec::new();
        let mut extends = Vec::new();
        let mut extends_args = Vec::new();
        let mut extends_as = Vec::new();
        // `extends B` may be followed by `satisfies C` (race gallery 03; 2026-12-13).
        let (mut read_satisfies, mut read_extends) = (false, false);
        while (!read_satisfies && self.at_kw("satisfies")) || (!read_extends && self.at_kw("extends")) {
            read_satisfies |= self.at_kw("satisfies");
            read_extends |= self.at_kw("extends");
            self.header_clause(&what, &mut satisfies, &mut extends, &mut extends_args, &mut extends_as);
        }
        let members = self.members(&what);
        self.close_container(&what);
        Component { kind, name, params, satisfies, extends, extends_args, extends_as, members, span: self.span_from(start) }
    }

    /// One `satisfies C, D` or `extends B(args) as b` clause of a component's header.
    fn header_clause(&mut self, what: &str, satisfies: &mut Vec<TypeExpr>, extends: &mut Vec<Name>, extends_args: &mut Vec<Vec<Expr>>, extends_as: &mut Vec<Option<Name>>) {
        if self.eat_kw("satisfies") {
            self.decl = Some(what.to_string());
            loop {
                let from = self.span().start;
                match self.type_expr(&format!("a contract after `satisfies` in {what}")) {
                    Ok(t) => satisfies.push(mapping_as_written(t, from)),
                    Err(Failed) => {
                        self.sync_member();
                        break;
                    }
                }
                if !self.eat_sym(",") {
                    break;
                }
            }
        } else if self.eat_kw("extends") {
            self.decl = Some(what.to_string());
            loop {
                match self.type_expr(&format!("a component after `extends` in {what}")) {
                    Ok(t) => {
                        // `extends Queue as q` (decided 2026-12-13, S-11).
                        let alias = if self.eat_kw("as") {
                            match self.name(&format!("a name for `{}` after `as`", t.name.text)) {
                                Ok(n) => Some(n),
                                Err(Failed) => {
                                    self.sync_member();
                                    break;
                                }
                            }
                        } else {
                            None
                        };
                        extends.push(t.name);
                        extends_args.push(t.args);
                        extends_as.push(alias);
                    }
                    Err(Failed) => {
                        self.sync_member();
                        break;
                    }
                }
                if !self.eat_sym(",") {
                    break;
                }
            }
        }
    }

    /// `proof NAME satisfies C(args)`, its blocks, `end` (2026-12-12; `proof` provisional).
    fn proof(&mut self) -> Proof {
        let start = self.advance().span;
        let name = self.container_name("proof");
        let what = format!("proof `{}`", name.text);
        self.decl = Some(what.clone());
        let satisfies = if self.eat_kw("satisfies") {
            match self.type_expr(&format!("a contract after `satisfies` in {what}")) {
                Ok(t) => t,
                Err(Failed) => {
                    self.sync_member();
                    TypeExpr::named(Name { text: "?".into(), span: start })
                }
            }
        } else {
            self.expected(&format!("`satisfies` and the contract {what} satisfies (`proof {} satisfies Invariant(C, promise)`)", name.text));
            self.sync_member();
            TypeExpr::named(Name { text: "?".into(), span: start })
        };
        let mut blocks = Vec::new();
        let mut placeholders = Vec::new();
        while !self.at_container_boundary() {
            if let Tok::Placeholder(_) = self.tok() {
                placeholders.push(self.placeholder());
                continue;
            }
            if !self.at_supply() {
                self.decl = Some(what.clone());
                self.expected(&format!("a block supplying what the contract leaves open (`holds(s) ... end`), or `end` closing {what}"));
                self.advance();
                self.sync_member();
                continue;
            }
            match self.supply() {
                Ok(b) => blocks.push(b),
                Err(Failed) => self.sync_member(),
            }
        }
        self.close_container(&what);
        Proof { name, satisfies, blocks, placeholders, span: self.span_from(start) }
    }

    /// `name(params) body end`: the block's name is its head word (decided 2026-12-17, question
    /// 9). `name(params) do body end`, the earlier form, is refused showing the decided one, and
    /// rewritten by the migration aid.
    fn supply(&mut self) -> PResult<Supply> {
        let start = self.span();
        let name = self.name("the name a block supplies")?;
        self.decl = Some(format!("the block `{}`", name.text));
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        if self.at_kw("do") {
            let d = self.span();
            let prev = self.prev_end();
            self.advance();
            if old_forms() {
                mark(Mark::Replace { start: prev, end: d.end, with: String::new(), what: "`do` in a proof block" });
            } else {
                let head = if params.is_empty() { name.text.clone() } else { format!("{}({})", name.text, params.iter().map(|p| p.name.text.clone()).collect::<Vec<_>>().join(", ")) };
                self.fail_at(d, format!(
                    "`do` is withdrawn from proof blocks (decided 2026-12-17, question 9: `do` has one meaning, a block of ordered steps): the block opens with its own name and closes with `end`, `{head} ... end`"
                ));
            }
        }
        let body = self.expr(&format!("the body of {} (an expression, `auto`, or `match`)", self.decl_name()))?;
        if !self.eat_kw("end") {
            return Err(self.expected(&format!("`end` closing {}", self.decl_name())));
        }
        Ok(Supply { name, params, body, span: self.span_from(start) })
    }

    /// `promise by proof`.
    fn link(&mut self) -> PResult<Link> {
        let start = self.span();
        let promise = self.qualified_name("a promise")?;
        self.decl = Some(format!("`{} by`", promise.text));
        self.advance(); // `by`
        let proof = self.name(&format!("the name of a proof after `{} by`", promise.text))?;
        Ok(Link { promise, proof, span: self.span_from(start) })
    }

    /// Members up to the end of the container.
    fn members(&mut self, what: &str) -> Vec<Member> {
        let what = what.to_string();
        let mut members = Vec::new();
        let mut last: Option<String> = None;
        while !self.at_container_boundary() {
            if let Tok::Placeholder(_) = self.tok() {
                members.push(Member::Placeholder(self.placeholder()));
                last = Some("a placeholder".to_string());
                continue;
            }
            if !self.at_member_start() {
                self.decl = Some(last.clone().unwrap_or_else(|| what.clone()));
                let found = self.found();
                let msg = match &last {
                    Some(prev) => format!(
                        "expected a new declaration or `end` after {prev}, found {found}"
                    ),
                    None => format!("expected a declaration or `end` in {what}, found {found}"),
                };
                self.fail(msg);
                self.advance();
                self.sync_member();
                last = None;
                continue;
            }
            let parsed = if self.at_kw("def") {
                // `def` heads a top-level definition (decided 2026-12-16, core forms Q7); inside a
                // container a definition is named bare. A file of a surface of 2026-12-13 or
                // earlier still reads it.
                let def = self.span();
                let next = self.toks[(self.pos + 1).min(self.toks.len() - 1)].span.start;
                let r = self.def_member();
                if old_forms() {
                    mark(Mark::Replace { start: def.start, end: next, with: String::new(), what: "`def` inside a container" });
                } else if !reading_withdrawn_deploy_now() {
                    if let Ok(m) = &r {
                        let shown = crate::printer::member_bare(m);
                        self.fail_at(def, format!(
                            "`def` heads a definition at the top level only (decided 2026-12-16, core forms Q7); inside {what} a definition is named bare: `{shown}`"
                        ));
                    }
                }
                r
            } else if !old_forms() && self.at_bare_definition() {
                self.bare_definition()
            } else if self.at_input() {
                self.input().map(Member::Action)
            } else if self.at_supply() {
                self.supply().map(Member::Supply)
            } else if self.at_link() {
                self.link().map(Member::Link)
            } else if self.at_instance() {
                self.named_value()
            } else {
                self.member()
            };
            match parsed {
                Ok(m) => {
                    members.push(m);
                    last = self.decl.clone();
                }
                Err(Failed) => {
                    self.sync_member();
                    last = None;
                }
            }
        }
        members
    }

    /// `desk = PaymentDesk(requests: requests, ...)` (2026-12-12).
    fn instance(&mut self) -> PResult<Instance> {
        let start = self.span();
        let name = self.name("the name of an instance")?;
        self.decl = Some(format!("instance `{}`", name.text));
        self.expect_sym("=", &format!("`=` after `{}`", name.text))?;
        let call = self.expr(&format!("a component after `{} =`", name.text))?;
        Ok(Instance { name, call, span: self.span_from(start) })
    }

    /// `name(params) : T = body`, `name : T = body`, `holds(s : State) : Boolean` (left open)
    /// inside a container: a definition named bare (decided 2026-12-16, core forms Q7). Not a
    /// supply (`name(...) do`), a link (`name by proof`) or an arm (`(...) ->`).
    fn at_bare_definition(&self) -> bool {
        if !matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
            return false;
        }
        match self.tok_at(1) {
            // `name : T = value`: an `=` at the outer level before the next declaration.
            Tok::Sym(":") => {
                let mut depth = 0usize;
                for i in self.pos + 2..self.toks.len() {
                    match &self.toks[i].tok {
                        Tok::Sym("(") | Tok::Sym("[") | Tok::Sym("{") => depth += 1,
                        Tok::Sym(")") | Tok::Sym("]") | Tok::Sym("}") => depth = depth.saturating_sub(1),
                        Tok::Sym("=") if depth == 0 => return true,
                        Tok::Ident(w) if depth == 0 && (w == "end" || MEMBER_KEYWORDS.contains(&w.as_str())) => return false,
                        Tok::Eof => return false,
                        _ => {}
                    }
                }
                false
            }
            Tok::Sym("(") => {
                let mut depth = 0usize;
                for i in self.pos + 1..self.toks.len() {
                    match &self.toks[i].tok {
                        Tok::Sym("(") => depth += 1,
                        Tok::Sym(")") => {
                            depth -= 1;
                            if depth == 0 {
                                return matches!(self.toks.get(i + 1).map(|t| &t.tok), Some(Tok::Sym(":") | Tok::Sym("=")));
                            }
                        }
                        Tok::Eof => return false,
                        _ => {}
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// A definition named bare inside a container, or `name = value` where the value is not a
    /// component (a component, or a `match` choosing one, is an instance).
    fn bare_definition(&mut self) -> PResult<Member> {
        let start = self.span();
        let name = self.name("the name of a definition")?;
        self.decl = Some(format!("definition `{}`", name.text));
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        let result = if self.eat_sym(":") {
            match self.tok().clone() {
                Tok::Placeholder(text) => {
                    self.advance();
                    ResultType::Placeholder(text)
                }
                _ => ResultType::Type(self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?),
            }
        } else {
            ResultType::Omitted
        };
        if !self.eat_sym("=") {
            if matches!(result, ResultType::Type(_)) {
                return Ok(Member::Open(Open { name, params, result, span: self.span_from(start) }));
            }
            return Err(self.expected(&format!("`=` and a body after {}", self.decl_name())));
        }
        let mut body = self.expr(&format!("the body of {} after `=`", self.decl_name()))?;
        if self.eat_sym("->") {
            let rhs = self.expr(&format!("a value after `->` in {}", self.decl_name()))?;
            let span = Span { end: self.prev_end(), ..body.span };
            body = Expr { kind: ExprKind::ArmFn { pattern: Box::new(body), body: Box::new(rhs) }, span };
        }
        Ok(Member::Definition(Definition { name, params, result, body, span: self.span_from(start) }))
    }

    /// `name = value` inside a container, read as a definition named bare (core forms Q7). Whether
    /// it is an instance of a component is decided by the value's type, once the components are
    /// known (decided 2026-12-17: never by how it is spelt), not by the parser.
    fn named_value(&mut self) -> PResult<Member> {
        let i = self.instance()?;
        Ok(Member::Definition(Definition { name: i.name, params: Vec::new(), result: ResultType::Omitted, body: i.call, span: i.span }))
    }

    fn deploy(&mut self) -> Deploy {
        let start = self.advance().span;
        // `deploy Name` (the earlier form) or `deploy` followed directly by its bindings.
        let named = matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) && !matches!(self.tok_at(1), Tok::Sym("=") | Tok::Sym(","));
        let name = if named { Some(self.container_name("deploy")) } else { None };
        let what = match &name {
            Some(n) => format!("deploy `{}`", n.text),
            None => "the deployment".to_string(),
        };
        let mut members = Vec::new();
        while !self.at_container_boundary() {
            self.decl = Some(what.clone());
            if let Tok::Placeholder(_) = self.tok() {
                members.push(DeployMember::Placeholder(self.placeholder()));
                continue;
            }
            // A claim about the instances the deployment binds.
            if self.at_kw("guarantee") {
                match self.member() {
                    Ok(Member::Claim(c)) => members.push(DeployMember::Claim(c)),
                    Ok(_) => unreachable!("`guarantee` reads a claim"),
                    Err(Failed) => {
                        self.advance();
                        while !(self.at_container_boundary() || self.at_binding_start() || self.at_kw("guarantee")) {
                            self.advance();
                        }
                    }
                }
                continue;
            }
            let result = self.binding(&what).and_then(|b| {
                if self.at_container_boundary() || self.at_binding_start() || self.at_kw("guarantee") {
                    Ok(b)
                } else {
                    let found = self.found();
                    let names: Vec<&str> = b.names.iter().map(|n| n.text.as_str()).collect();
                    Err(self.fail(format!(
                        "expected a new binding or `end` after `{}` in {what}, found {found}",
                        names.join(", ")
                    )))
                }
            });
            match result {
                Ok(b) => members.push(DeployMember::Binding(b)),
                Err(Failed) => {
                    // Skip to something that can start a binding again.
                    self.advance();
                    while !(self.at_container_boundary() || self.at_binding_start() || self.at_kw("guarantee")) {
                        self.advance();
                    }
                }
            }
        }
        self.close_container(&what);
        Deploy { name, members, span: self.span_from(start) }
    }

    fn at_binding_start(&self) -> bool {
        matches!(self.tok(), Tok::Placeholder(_))
            || (matches!(self.tok(), Tok::Ident(s) if !is_keyword(s))
                && matches!(self.tok_at(1), Tok::Sym("=") | Tok::Sym(",")))
    }

    fn binding(&mut self, what: &str) -> PResult<Binding> {
        let start = self.span();
        let mut names = vec![self.name(&format!("a binding or `end` in {what}"))?];
        while self.eat_sym(",") {
            names.push(self.name(&format!("a name after `,` in a binding in {what}"))?);
        }
        let shown: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
        let shown = shown.join(", ");
        self.expect_sym("=", &format!("`=` after `{shown}` in {what}"))?;
        // A right-hand side is a value such as `Kafka(retention: 7d)`. It is read without
        // top-level comparisons, so in `a = 3 b = X` the second `=` is an error, not a comparison.
        let mut alternatives = Vec::new();
        loop {
            let what_rhs = format!("what `{shown}` is bound to, after `=` or `|`, in {what}");
            if !self.can_start_expr() {
                return Err(self.expected(&what_rhs));
            }
            alternatives.push(self.expr_level(BinaryOp::Range.level())?);
            if !self.eat_sym("|") {
                break;
            }
        }
        Ok(Binding { names, alternatives, span: self.span_from(start) })
    }

    // ── component members ──────────────────────────────────────────────────────────────────

    fn member(&mut self) -> PResult<Member> {
        let Tok::Ident(mut kw) = self.tok().clone() else { unreachable!() };
        if let Some(why) = withdrawn(&kw) {
            self.decl = Some(format!("`{kw}`"));
            let f = self.fail(why.to_string());
            // Step past the word, so recovery moves on to the next declaration.
            self.advance();
            return Err(f);
        }
        let start = self.advance().span;
        let mut ghost = false;
        if kw == "ghost" {
            if !self.eat_kw("state") {
                self.decl = Some("`ghost`".into());
                return Err(self.expected("`state` after `ghost` (bookkeeping state)"));
            }
            ghost = true;
            kw = "state".into();
        }
        self.decl = Some(format!("`{kw}`"));
        let name = self.name(&format!("a name after `{kw}`"))?;
        self.decl = Some(format!("{kw} `{}`", name.text));
        let m = match kw.as_str() {
            "requires" => {
                self.expect_sym(":", &format!("`:` and a contract after `requires {}`", name.text))?;
                let contract = self.type_expr(&format!("a contract after `:` in {}", self.decl_name()))?;
                Member::Requires(Requires { name, contract, span: self.span_from(start) })
            }
            "type" => {
                let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
                let definition = if self.eat_sym("=") { Some(self.type_def()?) } else { None };
                Member::Type(TypeDecl { name, params, definition, span: self.span_from(start) })
            }
            "entity" => {
                // `entity Transfer(key : IdempotencyKey)`: its business identity (2026-12-12).
                let identity = if self.at_sym("(") { self.params()? } else { Vec::new() };
                if let Some(p) = identity.iter().find(|p| p.ty.is_none()) {
                    return Err(self.fail(format!(
                        "the business identity of {} names its type: `entity {}({} : K)`",
                        self.decl_name(), name.text, p.name.text
                    )));
                }
                Member::Entity(Entity { name, identity, span: self.span_from(start) })
            }
            "dimension" => {
                let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
                // `of Natural` (decided 2026-12-11), or the earlier `= decimal(2) where ...`.
                let of = matches!(self.tok(), Tok::Ident(s) if s == "of");
                if of {
                    self.advance();
                } else {
                    self.expect_sym(
                        "=",
                        &format!("`of` (or `=`) before the carrier type of {}", self.decl_name()),
                    )?;
                }
                let carrier = self.type_expr(&format!("a carrier type in {}", self.decl_name()))?;
                let where_clause = self.where_clause()?;
                Member::Dimension(Dimension { name, params, carrier, of, where_clause, span: self.span_from(start) })
            }
            "given" => {
                let params = if self.at_sym("(") { Some(self.params()?) } else { None };
                self.expect_sym(":", &format!("`:` before the result type of {}", self.decl_name()))?;
                // `given decodes-big-endian : every r. ...`: a fact taken as given (2026-12-13). A
                // result type never starts with a quantifier or `not`.
                if matches!(self.tok(), Tok::Ident(s) if matches!(s.as_str(), "every" | "some" | "no" | "not")) {
                    let fact = self.expr(&format!("a fact after `:` in {}", self.decl_name()))?;
                    let result = TypeExpr::named(Name { text: "Prop".into(), span: fact.span });
                    return Ok(Member::Given(Given { name, params, result, narrowed: Vec::new(), where_clause: None, fact: Some(fact), span: self.span_from(start) }));
                }
                let result = self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?;
                // `|> filter(p)`: the result type narrowed by the combinators used on logs.
                let mut narrowed = Vec::new();
                while self.eat_sym("|>") {
                    if !self.can_start_expr() {
                        return Err(self.expected(&format!("a step after `|>` (`filter(p)`) in {}", self.decl_name())));
                    }
                    narrowed.push(self.expr_level(BinaryOp::Pipe.level() + 1)?);
                }
                // `given decodes-big-endian : Record |> all(r -> ...)`: a fact (core forms Q2).
                if !old_forms() && narrowed.len() == 1 && result.args.is_empty() && !result.maybe {
                    if let Some(fact) = quantified_over(result.clone(), &narrowed[0], Span { end: self.prev_end(), ..result.span }) {
                        let result = TypeExpr::named(Name { text: "Prop".into(), span: fact.span });
                        return Ok(Member::Given(Given { name, params, result, narrowed: Vec::new(), where_clause: None, fact: Some(fact), span: self.span_from(start) }));
                    }
                }
                let where_clause = self.where_clause()?;
                Member::Given(Given { name, params, result, narrowed, where_clause, fact: None, span: self.span_from(start) })
            }
            "state" => {
                // `state ledger.balance(...)`: declared through the store that holds it.
                // A reserved word written against the dot is read by `name` (`scratch.given(r)`).
                let (store, name) = if self.at_sym(".") && matches!(self.tok_at(1), Tok::Ident(_)) && self.field_dot() {
                    self.advance();
                    let field = self.name(&format!("a state name after `{}.`", name.text))?;
                    self.decl = Some(format!("state `{}`", field.text));
                    (Some(name), field)
                } else {
                    (None, name)
                };
                let params = if self.at_sym("(") { Some(self.params()?) } else { None };
                let result = if self.eat_sym(":") {
                    Some(self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?)
                } else {
                    None
                };
                // `:= start` (decided 2026-12-16, core forms Q4: `:=` is a slot taking a value).
                let start_value = if !old_forms() && self.at_sym("=") {
                    return Err(self.fail(format!("a state's start value is written `:=` (decided 2026-12-16, core forms Q4): `state {} : ... := ...`{}", name.text, self.in_decl())));
                } else if self.at_sym(if old_forms() { "=" } else { ":=" }) {
                    let t = self.advance();
                    if old_forms() {
                        mark(Mark::Replace { start: t.span.start, end: t.span.end, with: ":=".into(), what: "start value" });
                    }
                    Some(self.expr(&format!("a start value after `:=` in {}", self.decl_name()))?)
                } else {
                    None
                };
                Member::State(State { ghost, store, name, params, result, start: start_value, span: self.span_from(start) })
            }
            "setting" => Member::Setting(self.setting(name, start)?),
            "action" => Member::Action(self.action(name, start)?),
            "guarantee" => Member::Claim(self.claim(ClaimKind::Guarantee, name, start)?),
            "guarantees" => Member::Claim(self.claim(ClaimKind::Guarantees, name, start)?),
            "watch" => Member::Claim(self.claim(ClaimKind::Watch, name, start)?),
            // `assume` replaces `asserts` (decided 2026-12-18, cold review Q10): an assumption,
            // listed in the report as one; `asserts` reads only in a file of an earlier surface.
            "assume" => Member::Claim(self.claim(ClaimKind::Asserts, name, start)?),
            "asserts" if !reading_commas_now() => {
                return Err(self.fail_at(start, format!("`asserts` is withdrawn (decided 2026-12-18, cold review Q10): an assumption is written `assume`{}", self.in_decl())));
            }
            "asserts" => Member::Claim(self.claim(ClaimKind::Asserts, name, start)?),
            _ => unreachable!("not a member keyword: {kw}"),
        };
        Ok(m)
    }

    /// A `def`: a definition, or, with a result type and no `=`, a definition a contract leaves
    /// open (`def holds(s : sys.State) : Prop`; 2026-12-12, provisional).
    fn def_member(&mut self) -> PResult<Member> {
        let start = self.span();
        let at = self.pos;
        // Look past the signature for `=`: without one, the definition is open.
        let d = self.definition_head()?;
        if self.at_sym("=") || !matches!(d.2, ResultType::Type(_)) {
            self.pos = at;
            return self.definition().map(Member::Definition);
        }
        Ok(Member::Open(Open { name: d.0, params: d.1, result: d.2, span: self.span_from(start) }))
    }

    /// `def name(params) : T`, up to (not including) any `=`.
    fn definition_head(&mut self) -> PResult<(Name, Vec<Param>, ResultType)> {
        self.advance(); // `def`
        self.decl = Some("`def`".into());
        let name = self.name("the name of a definition")?;
        self.decl = Some(format!("definition `{}`", name.text));
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        let result = if self.eat_sym(":") {
            match self.tok().clone() {
                Tok::Placeholder(text) => {
                    self.advance();
                    ResultType::Placeholder(text)
                }
                _ => ResultType::Type(self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?),
            }
        } else {
            ResultType::Omitted
        };
        Ok((name, params, result))
    }

    /// `def ledger-balance(a : Account, s) : T = body` (2026-12-11; spelling provisional). The
    /// result type may be a placeholder.
    fn definition(&mut self) -> PResult<Definition> {
        let start = self.advance().span; // `def`
        self.decl = Some("`def`".into());
        let name = self.name("the name of a definition")?;
        self.decl = Some(format!("definition `{}`", name.text));
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        let result = if self.eat_sym(":") {
            match self.tok().clone() {
                Tok::Placeholder(text) => {
                    self.advance();
                    ResultType::Placeholder(text)
                }
                _ => ResultType::Type(self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?),
            }
        } else {
            ResultType::Omitted
        };
        self.expect_sym("=", &format!("`=` and a body after {}", self.decl_name()))?;
        let mut body = self.expr(&format!("the body of {} after `=`", self.decl_name()))?;
        // `a -> ccy(a) = ccy(b)`: a definition whose value is a function.
        if self.eat_sym("->") {
            let rhs = self.expr(&format!("a value after `->` in {}", self.decl_name()))?;
            let span = Span { end: self.prev_end(), ..body.span };
            body = Expr { kind: ExprKind::ArmFn { pattern: Box::new(body), body: Box::new(rhs) }, span };
        }
        Ok(Definition { name, params, result, body, span: self.span_from(start) })
    }

    fn where_clause(&mut self) -> PResult<Option<Expr>> {
        // `where` withdrawn (decided 2026-12-16, core forms Q10); a file of a surface of
        // 2026-12-13 or earlier (`-- (surface: 2026-12-11)`) still reads it, as it reads `deploy`.
        if self.at_kw("where") && !old_forms() && !reading_withdrawn_deploy_now() {
            let d = self.decl_name();
            return Err(self.fail(format!(
                "`where` is withdrawn (decided 2026-12-16, core forms Q10): a condition on each value of a given is `|> filter(...)` on its type; a relation among its values is a named assumption in the world, `asserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)`, in {d}"
            )));
        }
        if self.eat_kw("where") {
            Ok(Some(self.expr(&format!("a condition after `where` in {}", self.decl_name()))?))
        } else {
            Ok(None)
        }
    }

    /// `( p, p, ... )` where each `p` is `name` or `name : Type`.
    fn params(&mut self) -> PResult<Vec<Param>> {
        self.advance(); // `(`
        let mut params = Vec::new();
        if self.eat_sym(")") {
            return Ok(params);
        }
        loop {
            // `by : Holder`, `answers(by, tx)`: see `end_is_name`.
            let name = self.name(&format!("a parameter name in {}", self.decl_name()))?;
            let ty = if self.eat_sym(":") {
                Some(self.type_expr(&format!(
                    "a type after `{} :` in {}",
                    name.text,
                    self.decl_name()
                ))?)
            } else {
                None
            };
            params.push(Param { name, ty });
            if self.eat_sym(",") {
                continue;
            }
            self.expect_sym(")", &format!("`)` to close the parameters of {}", self.decl_name()))?;
            return Ok(params);
        }
    }

    /// After `type Name =`: a sum (`paid | declined`, `accepted(t : Transfer) | ...`) or another
    /// type (`Account`). A single capitalised name is another type; anything else is a sum.
    fn type_def(&mut self) -> PResult<TypeDef> {
        let d = self.decl_name();
        if matches!(self.tok(), Tok::Placeholder(_)) {
            return Ok(TypeDef::Placeholder(self.placeholder()));
        }
        let alias = matches!(self.tok(), Tok::Ident(s) if s.starts_with(|c: char| c.is_ascii_uppercase()))
            && !matches!(self.tok_at(1), Tok::Sym("|"));
        if alias {
            return Ok(TypeDef::Alias(self.type_expr(&format!("a type after `=` in {d}"))?));
        }
        let mut alternatives = Vec::new();
        let mut after = "`=`";
        loop {
            let alt = self.name(&format!("an alternative after {after} in {d}"))?;
            let payload = if self.at_sym("(") { self.params()? } else { Vec::new() };
            alternatives.push(Alternative { name: alt, payload });
            if !self.eat_sym("|") {
                break;
            }
            after = "`|`";
        }
        Ok(TypeDef::Sum(alternatives))
    }

    fn type_expr(&mut self, what: &str) -> PResult<TypeExpr> {
        let start = self.span();
        // A placeholder where a type goes (2026-12-12, for the authority): an opaque type, named
        // by its text, that later stages read as an open type and list in what verdicts rest on.
        if matches!(self.tok(), Tok::Placeholder(_)) {
            let p = self.placeholder();
            let maybe = self.eat_sym("?");
            return Ok(TypeExpr { name: Name { text: placeholder_type_name(&p.text), span: p.span }, args: Vec::new(), labelled: Vec::new(), maybe, to: None, span: self.span_from(start) });
        }
        let mut name = self.name(what)?;
        // A qualified type: `source.Record`, a type of what `source` is bound to.
        // The dot of a qualified name is written against both sides; `every c : T. body` has a
        // space after its dot (2026-12-13).
        while self.at_sym(".")
            && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s))
            && self.toks[(self.pos + 1).min(self.toks.len() - 1)].span.start == self.toks[self.pos].span.end
        {
            self.advance();
            let part = self.name("a type name after `.`")?;
            name = Name { text: format!("{}.{}", name.text, part.text), span: self.span_from(name.span) };
        }
        let mut args = Vec::new();
        let mut labelled = Vec::new();
        if self.eat_sym("(") {
            loop {
                // `capacity: 8`: a labelled argument (2026-12-13), after the positional ones.
                let label_mark = if old_forms() { ":" } else { ":=" };
                if !old_forms() && matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) && matches!(self.tok_at(1), Tok::Sym(":") | Tok::Sym("=")) {
                    let l = self.name("a label")?;
                    return Err(self.fail_at(l.span, format!(
                        "a named argument is written `{} := ...` (decided 2026-12-16, core forms Q4: `:` only gives a type, `=` only defines) in the type `{}`{}",
                        l.text, name.text, self.in_decl()
                    )));
                }
                if matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) && matches!(self.tok_at(1), Tok::Sym(s) if *s == label_mark) {
                    let label = self.name("a label")?;
                    let t = self.advance(); // `:` (`:=`)
                    if old_forms() {
                        mark_label(&t, label.span.end);
                    }
                    let value = self.expr(&format!("a value after `{}:` in the type `{}`{}", label.text, name.text, self.in_decl()))?;
                    labelled.push((label, value));
                } else if !labelled.is_empty() {
                    return Err(self.expected(&format!(
                        "a labelled argument (`label := value`) after `{} :=` in the type `{}`: positional arguments come first{}",
                        labelled.last().map(|(l, _)| l.text.clone()).unwrap_or_default(),
                        name.text,
                        self.in_decl()
                    )));
                } else {
                    let arg = self.expr(&format!("a type argument of `{}`{}", name.text, self.in_decl()))?;
                    // `Distribution(DeskName?)`: a maybe as an argument (2026-12-13).
                    let arg = if self.at_sym("?") {
                        let q = self.advance().span;
                        let f = Expr { kind: ExprKind::Name(MAYBE_TYPE.into()), span: q };
                        let span = Span { end: q.end, ..arg.span };
                        Expr { kind: ExprKind::Apply { function: Box::new(f), args: vec![Arg { label: None, value: arg }] }, span }
                    } else {
                        arg
                    };
                    args.push(arg);
                }
                if self.eat_sym(",") {
                    continue;
                }
                self.expect_sym(
                    ")",
                    &format!("`)` to close the arguments of type `{}`{}", name.text, self.in_decl()),
                )?;
                break;
            }
        }
        let maybe = self.eat_sym("?");
        // `A -> B`: a function type (2026-12-12; a library contract's header).
        let to = if self.eat_sym("->") {
            Some(Box::new(self.type_expr(&format!("a result type after `->`{}", self.in_decl()))?))
        } else {
            None
        };
        Ok(TypeExpr { name, args, labelled, maybe, to, span: self.span_from(start) })
    }

    fn setting(&mut self, name: Name, start: Span) -> PResult<Setting> {
        self.expect_sym(":", &format!("`:` after the name of {}", self.decl_name()))?;
        let ty = self.type_expr(&format!("a type after `:` in {}", self.decl_name()))?;
        let mut alternatives = Vec::new();
        if self.eat_sym("=") {
            let mut after = "`=`";
            loop {
                let alt = self.name(&format!("an alternative after {after} in {}", self.decl_name()))?;
                let payload = if self.at_sym("(") { self.params()? } else { Vec::new() };
                alternatives.push(Alternative { name: alt, payload });
                if !self.eat_sym("|") {
                    break;
                }
                after = "`|`";
            }
        }
        Ok(Setting { name, ty, alternatives, span: self.span_from(start) })
    }

    fn action(&mut self, name: Name, start: Span) -> PResult<Action> {
        let d = self.decl_name();
        // `action deliver : T`, `action rejected : (m : T, n : Natural)`: an action a contract
        // publishes, stated by the type of its event (decided 2026-12-16).
        if self.eat_sym(":") {
            let params = if self.at_sym("(") {
                self.params()?
            } else {
                let ty = self.type_expr(&format!("the type of the event of {d} after `:`"))?;
                vec![Param { name: Name { text: "_".into(), span: ty.span }, ty: Some(ty) }]
            };
            return Ok(Action { name, params, on: None, with: None, guard: Vec::new(), effects: None, readiness: None, span: self.span_from(start) });
        }
        if !old_forms() {
            let at = self.pos;
            // An old head (`action f(k) when ...`, `action f = ...`) opens no arm: recovery skips
            // to the next declaration or the `end` closing the container, never past it.
            let old_head = (self.at_sym("(") && !self.paren_then_arrow()) || self.at_kw("when") || self.at_kw("then") || self.at_sym("=");
            let r = self.action_arms(name, start);
            if r.is_err() && self.pos >= at {
                self.skip_to_block_ends(if old_head { 0 } else { 2 });
            }
            return r;
        }
        let params_at = self.at_sym("(").then(|| self.span().start);
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        let params_span = params_at.map(|a| (a, self.prev_end()));
        let first_clause = self.span().start;
        if self.at_sym("=") {
            return Err(self.fail(format!(
                "no `=` after the name of {d} (decided 2026-12-08): an action is its clauses, \
                 `action {}{} when ... then ...`",
                name.text,
                if params.is_empty() { String::new() } else { format!("({})", params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>().join(", ")) }
            )));
        }
        // `with` and `when` in either order (the race gallery wrote both; 2026-12-12). `with` is
        // withdrawn (2026-12-12): an input is handled with `on`.
        let mut with = None;
        let mut guard = Vec::new();
        loop {
            if with.is_none() && self.at_kw("with") {
                let at = self.pos;
                self.advance();
                let w = self.expr(&format!("a provider's action after `with` in {d}"))?;
                if !reading_withdrawn_with_now() {
                    let after = self.pos;
                    self.pos = at;
                    let f = self.fail(with_withdrawn(&name.text, &w));
                    self.pos = after;
                    return Err(f);
                }
                with = Some(w);
                continue;
            }
            if guard.is_empty() && self.eat_kw("when") {
                guard.push(self.guard_condition(&format!("a condition after `when` in {d}"))?);
                while self.at_sym(",") || self.at_sym(";") {
                    if !reading_commas_now() {
                        return Err(self.fail(format!("a guard says \"and\" one way, `and` (decided 2026-12-18, PRIN-15): the comma and `;` no longer join guard conditions{}", self.in_decl())));
                    }
                    self.advance();
                    guard.push(self.guard_condition(&format!("a condition after `,` in the guard of {d}"))?);
                }
                guard = split_guard_and(guard);
                mark_guard_binds(&guard);
                let with_follows = with.is_none() && self.at_kw("with");
                if !self.at_kw("then") && !with_follows {
                    return Err(self.expected(&format!("`then` after the guard of {d}")));
                }
                continue;
            }
            break;
        }
        let effects = if self.eat_kw("then") {
            Some(self.then_effects(&d)?)
        } else if with.is_some() || self.at_member_start() || self.at_container_boundary() {
            // No clauses: an action a contract publishes, by its event's type (`action deliver :
            // T`); the form with typed names is withdrawn (2026-12-16).
            if with.is_none() && guard.is_empty() && !params.is_empty() && params.iter().all(|p| p.ty.is_some()) && old_forms() {
                // Read as `action f : T` or `action f : (m : T, n : N)` reads.
                let (open, close_end) = params_span.unwrap();
                let (params, single) = match params.as_slice() {
                    [p] => {
                        let ty = p.ty.clone().unwrap();
                        let sp = (ty.span.start, ty.span.end);
                        (vec![Param { name: Name { text: "_".into(), span: ty.span }, ty: Some(ty) }], Some(sp))
                    }
                    _ => (params, None),
                };
                mark(Mark::TypedEvent { open, close_end, single });
                return Ok(Action { name, params, on: None, with: None, guard: Vec::new(), effects: None, readiness: None, span: self.span_from(start) });
            }
            if with.is_none() && guard.is_empty() && !params.is_empty() && params.iter().all(|p| p.ty.is_some()) {
                let ty = |p: &Param| crate::printer::type_expr(p.ty.as_ref().unwrap());
                let shown = match params.as_slice() {
                    [p] => ty(p),
                    many => format!("({})", many.iter().map(|p| format!("{} : {}", p.name.text, ty(p))).collect::<Vec<_>>().join(", ")),
                };
                return Err(self.fail_at(start, format!(
                    "`action {}(...)` with typed names and no clauses is withdrawn: a contract states an event's type, not a name ({HANDLERS_DECIDED}). Write `action {} : {shown}`",
                    name.text, name.text
                )));
            }
            None
        } else {
            return Err(self.expected(&format!("`when` or `then` after the name of {d}")));
        };
        if effects.is_some() || with.is_some() {
            let pattern = match params.as_slice() {
                [] => "()".to_string(),
                [p] => crate::printer::param(p),
                ps => format!("({})", ps.iter().map(crate::printer::param).collect::<Vec<_>>().join(", ")),
            };
            mark(Mark::Action { action_start: start.start, params: params_span, pattern, first_clause, last_end: self.prev_end() });
        }
        Ok(Action { name, params, on: None, with, guard, effects, readiness: None, span: self.span_from(start) })
    }

    /// `action forget`, its arms `k -> when ... then ... end`, `end` (decided 2026-12-16, core
    /// forms Q5): an action is a family of guarded steps, one per value of its parameters. Its
    /// parameters are data, named only on the left of `->`: a name, `()` for none, `(m, n)` for
    /// several. Read into the same record as before (`params`, `guard`, `effects`).
    fn action_arms(&mut self, name: Name, start: Span) -> PResult<Action> {
        let d = self.decl_name();
        if self.at_sym("(") && !self.paren_then_arrow() {
            let at = self.pos;
            let ps = self.params().ok();
            let clauses_follow = self.at_kw("when") || self.at_kw("then") || self.at_sym("=");
            self.pos = at;
            // `action deliver(m : T)` with no clauses: a contract's event, stated by its type.
            if let Some(ps) = ps.as_ref().filter(|ps| !clauses_follow && !ps.is_empty() && ps.iter().all(|p| p.ty.is_some())) {
                let ty = |p: &Param| crate::printer::type_expr(p.ty.as_ref().unwrap());
                let shown = match ps.as_slice() {
                    [p] => ty(p),
                    many => format!("({})", many.iter().map(|p| format!("{} : {}", p.name.text, ty(p))).collect::<Vec<_>>().join(", ")),
                };
                return Err(self.fail_at(start, format!(
                    "`action {}(...)` with typed names and no clauses is withdrawn: a contract states an event's type, not a name ({HANDLERS_DECIDED}). Write `action {} : {shown}`",
                    name.text, name.text
                )));
            }
            let names = ps.map(|ps| ps.iter().map(|p| p.name.text.clone()).collect::<Vec<_>>()).unwrap_or_default();
            let pattern = match names.as_slice() {
                [] => "()".to_string(),
                [n] => n.clone(),
                ns => format!("({})", ns.join(", ")),
            };
            return Err(self.fail(format!(
                "an action's parameters are named on the left of `->` (decided 2026-12-16, core forms Q5: actions are written as arms): \
                 `action {} {pattern} -> when ... then ... end end`, or on lines of their own, `action {}`, `{pattern} -> when ... then ... end`, `end`",
                name.text, name.text
            )));
        }
        // `action suspects` alone: an action a contract publishes, with no payload (as `on take`).
        if self.at_member_start() || self.at_container_boundary() {
            return Ok(Action { name, params: Vec::new(), on: None, with: None, guard: Vec::new(), effects: None, readiness: None, span: self.span_from(start) });
        }
        if self.at_kw("when") || self.at_kw("then") {
            return Err(self.fail(format!(
                "an action is a list of arms closed by `end` (decided 2026-12-16, core forms Q5): `action {} () -> when ... then ... end end`, `()` where it takes no parameters",
                name.text
            )));
        }
        let mut arms: Vec<Action> = Vec::new();
        loop {
            let arm_start = self.span();
            let pattern = if self.at_sym("(") && matches!(self.tok_at(1), Tok::Sym(")")) {
                self.advance();
                self.advance();
                Ok(Expr { kind: ExprKind::Name("()".into()), span: self.span_from(arm_start) })
            } else {
                self.expr_level(BinaryOp::Pipe.level() + 1)
            };
            let pattern = match pattern {
                Ok(p) => p,
                Err(Failed) => return Err(Failed),
            };
            let params: Vec<Param> = match &pattern.kind {
                ExprKind::Name(n) if n == "()" => Vec::new(),
                _ => match function_params(&pattern) {
                    Some(ps) => ps.into_iter().map(|(name, ty)| Param { name, ty }).collect(),
                    None => {
                        return Err(self.fail_at(arm_start, format!(
                            "{d}: an action's arm names its parameters (`k ->`, `(m, n) ->`, `() ->`); a pattern that takes them apart is not yet read"
                        )))
                    }
                },
            };
            self.expect_sym("->", &format!("`->` after the parameters of an arm of {d}"))?;
            // `with` (withdrawn 2026-12-12), read only in a file of that surface.
            let with = if self.at_kw("with") {
                let at = self.pos;
                self.advance();
                let w = self.expr(&format!("a provider's action after `with` in {d}"))?;
                if !reading_withdrawn_with_now() {
                    let after = self.pos;
                    self.pos = at;
                    let f = self.fail(with_withdrawn(&name.text, &w));
                    self.pos = after;
                    return Err(f);
                }
                Some(w)
            } else {
                None
            };
            let mut guard = Vec::new();
            if self.eat_kw("when") {
                guard.push(self.guard_condition(&format!("a condition after `when` in {d}"))?);
                while self.at_sym(",") || self.at_sym(";") {
                    if !reading_commas_now() {
                        return Err(self.fail(format!("a guard says \"and\" one way, `and` (decided 2026-12-18, PRIN-15): the comma and `;` no longer join guard conditions{}", self.in_decl())));
                    }
                    self.advance();
                    guard.push(self.guard_condition(&format!("a condition after `,` in the guard of {d}"))?);
                }
                guard = split_guard_and(guard);
            }
            // The race gallery wrote `when` and `with` in either order (2026-12-12).
            let with = match with {
                None if reading_withdrawn_with_now() && self.eat_kw("with") => Some(self.expr(&format!("a provider's action after `with` in {d}"))?),
                w => w,
            };
            let effects = if with.is_some() && !self.at_kw("then") {
                None
            } else if !self.eat_kw("then") {
                return Err(self.expected(&format!("`then` and the effects of an arm of {d}")));
            } else {
                Some(self.then_effects(&d)?)
            };
            if !self.at_kw("end") || self.end_is_name() {
                return Err(self.expected(&format!("`,` or `end` closing the arm of {d} opened at {}:{} (core forms Q8: every block that opens is closed with `end`)", arm_start.line, arm_start.column)));
            }
            self.advance();
            arms.push(Action { name: name.clone(), params, on: None, with, guard, effects, readiness: None, span: self.span_from(start) });
            if self.at_kw("end") && !self.end_is_name() {
                self.advance();
                break;
            }
            if self.at_member_start() || self.at_container_boundary() {
                return Err(self.fail_at(start, format!("{d}: expected `end` closing the action opened at {}:{} (core forms Q8)", start.line, start.column)));
            }
        }
        if arms.len() > 1 {
            return Err(self.fail_at(start, format!("{d}: an action of several arms is not yet read; write one action per arm for now")));
        }
        let mut a = arms.pop().unwrap();
        a.span = self.span_from(start);
        Ok(a)
    }

    /// A guard condition, or a pattern guard `some(t) <- recorded-at(k)` (decided 2026-12-14,
    /// Haskell's form): the value must match the pattern, whose names are then bound for the rest
    /// of the action. Read as `$bind-guard(pattern, value)`; the printer shows the arrow.
    fn guard_condition(&mut self, what: &str) -> PResult<Expr> {
        let e = self.expr(what)?;
        // A file of a surface of 2026-12-13 or earlier still reads a pattern guard on a value
        // that is not a maybe (`keep-for(n) <- dedup`), which has no decided form yet.
        let dated_sum_guard = reading_withdrawn_deploy_now() && !matches!(&e.kind, ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Name(n) if n == "some"));
        if !old_forms() && self.at_sym("<-") && !dated_sum_guard {
            let pat = crate::printer::expr(&e);
            let inner = match &e.kind {
                ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "some") && args.len() == 1 => crate::printer::expr(&args[0].value),
                _ => "x".into(),
            };
            return Err(self.fail(format!(
                "`{pat} <- ...` in a guard is withdrawn (decided 2026-12-16, core forms Q9): a maybe is a collection of at most one, so write `when m |> any({inner} -> ...)`{}",
                self.in_decl()
            )));
        }
        if !self.eat_sym("<-") {
            return Ok(e);
        }
        let value = self.expr(&format!("a value after `<-` in the pattern guard `{} <- ...`{}", crate::printer::expr(&e), self.in_decl()))?;
        let span = Span { end: self.prev_end(), ..e.span };
        let f = Expr { kind: ExprKind::Name(BIND_GUARD.into()), span: e.span };
        Ok(Expr { kind: ExprKind::Apply { function: Box::new(f), args: vec![Arg { label: None, value: e }, Arg { label: None, value }] }, span })
    }

    /// `on event` and its arms (decided 2026-12-16: handlers are functions of their event; one
    /// form only): an input. The event is a name (`pay`, a request sent to the component) or an
    /// action of something the component is given (`source.hand`, `timer.fires`). Its body is a
    /// list of arms, as in `match`, closed by `end` (core forms Q8), each `pattern -> effects`: `p -> ...`
    /// (a plain name binds the payload), `answered(p, _) -> ...`, `_ -> ()`, `() -> ...` for an
    /// event with no payload and `(s, v) -> ...` for one with several parts. No guard: an input
    /// cannot be refused.
    ///
    /// In a contract, an input is declared by its type: `on send : T`, `on write : (s : Slot,
    /// v : Value(s))` (several parts, a later one's type may name an earlier part), or `on take`
    /// (no payload).
    ///
    /// Read into the same record as before: a single arm whose pattern only names parts (`p`,
    /// `_`, `()`, `(s, v)`) gives the event those patterns; any other body is a `match` on the
    /// payload, given a name of its own (`m`, or the first of `m1`, `m2`, ... the component does
    /// not use).
    fn input(&mut self) -> PResult<Action> {
        let start = self.advance().span; // `on`
        let at = self.pos - 1;
        self.decl = Some("`on`".into());
        // `on <placeholder: delivery from requests>`: an event the surface cannot yet name, read
        // as an input that never happens (2026-12-12, for the authority).
        let (head, head_expr) = if matches!(self.tok(), Tok::Placeholder(_)) {
            let p = self.placeholder();
            let head = Name { text: format!("<placeholder: {}>", p.text), span: p.span };
            (head, Expr { kind: ExprKind::Placeholder(p.text), span: p.span })
        } else {
            let head = self.qualified_name("the event after `on` (`on source.hand`, `on pay`)")?;
            let head_expr = Expr { kind: ExprKind::Name(head.text.clone()), span: head.span };
            // `source.hand` is field access on `source`, as everywhere else.
            let head_expr = match head.text.split_once('.') {
                Some((x, y)) => Expr {
                    kind: ExprKind::Field { target: Box::new(Expr { kind: ExprKind::Name(x.to_string()), span: head.span }), field: y.to_string() },
                    span: head.span,
                },
                None => head_expr,
            };
            (head, head_expr)
        };
        // `on each(brokers, b -> b.crashes)`: one handler over each machine of a set, the element
        // bound by its arms (decided 2026-12-18, evening tail, candidate B; provisional).
        let head_expr = if head.text == "each" && self.at_sym("(") {
            self.advance();
            let set = self.expr("the set after `on each(`, as `on each(brokers, b -> b.crashes)`")?;
            if !self.eat_sym(",") {
                return Err(self.expected("`,` and the event of each element, as `on each(brokers, b -> b.crashes)`"));
            }
            let mut event = self.expr("the event of each element, as `b -> b.crashes`")?;
            if self.eat_sym("->") {
                let body = self.expr("the event of each element after `->`, as `b -> b.crashes`")?;
                let span = Span { end: self.prev_end(), ..event.span };
                event = Expr { kind: ExprKind::ArmFn { pattern: Box::new(event), body: Box::new(body) }, span };
            }
            if !self.eat_sym(")") {
                return Err(self.expected("`)` to close `on each(...)`"));
            }
            let f = Expr { kind: ExprKind::Name("each".into()), span: head.span };
            Expr { kind: ExprKind::Apply { function: Box::new(f), args: vec![Arg { label: None, value: set }, Arg { label: None, value: event }] }, span: self.span_from(head.span) }
        } else {
            head_expr
        };
        self.decl = Some(format!("input `on {}`", head.text));
        let d = self.decl_name();
        // `on e(m) then ...`: the withdrawn form; `(` starts an arm (`() ->`, `(s, v) ->`) when
        // `->` follows its `)` (no line break decides, core forms Q8).
        if (self.at_sym("(") && !self.paren_then_arrow()) || self.at_kw("then") {
            return self.old_input(start, at, head, head_expr);
        }
        if self.at_kw("when") {
            return Err(self.fail(format!(
                "an input takes no `when` (decided 2026-12-12): an input cannot be refused, so a guard on it \
                 would read as refusal. Decide inside its arms (`on {}` then `p -> match ...`), and write `()` \
                 for an arm that ignores it",
                head.text
            )));
        }
        if self.at_kw("with") {
            return Err(self.fail("`with` is withdrawn (decided 2026-12-12): `on` names the event itself".to_string()));
        }
        let call = |args: Vec<Expr>, span: Span| Expr {
            kind: ExprKind::Apply { function: Box::new(head_expr.clone()), args: args.into_iter().map(|value| Arg { label: None, value }).collect() },
            span,
        };
        // `on crash stops`, `on recover starts`, `on recover starts within(clock, n)`: an input a
        // contract declares, and what it does to its taker's readiness (2026-12-18, downtime;
        // spelling provisional).
        let word = |p: &Self, w: &str| matches!(p.tok(), Tok::Ident(s) if s == w);
        if word(self, "stops") || word(self, "starts") {
            let starts = word(self, "starts");
            self.advance();
            let readiness = if starts {
                let within = if word(self, "within") { Some(self.expr(&format!("the bound after `starts` in {d}, `within(clock, n)`"))?) } else { None };
                Readiness::Starts { within }
            } else {
                Readiness::Stops
            };
            let span = self.span_from(start);
            return Ok(Action { name: head, params: Vec::new(), on: Some(call(Vec::new(), span)), with: None, guard: Vec::new(), effects: None, readiness: Some(readiness), span });
        }
        // `on send : T`, `on write : (s : Slot, v : Value(s))`: an input a contract declares, by
        // its type (its satisfier handles it).
        if self.eat_sym(":") {
            let params = if self.at_sym("(") {
                self.params()?
            } else {
                let ty = self.type_expr(&format!("the type of the event's payload after `:` in {d}"))?;
                vec![Param { name: Name { text: "_".into(), span: ty.span }, ty: Some(ty) }]
            };
            let args = params.iter().map(|p| Expr { kind: ExprKind::Name(p.name.text.clone()), span: p.name.span }).collect();
            let span = self.span_from(start);
            return Ok(Action { name: head, params, on: Some(call(args, span)), with: None, guard: Vec::new(), effects: None, readiness: None, span });
        }
        // `on take`: an input with no payload, declared.
        // `on take` alone: a declaration; arms follow otherwise, up to `end`.
        let arms_follow = !self.at_member_start() && !self.at_container_boundary();
        if !arms_follow {
            if self.at_member_start() || self.at_container_boundary() {
                let span = self.span_from(start);
                return Ok(Action { name: head, params: Vec::new(), on: Some(call(Vec::new(), span)), with: None, guard: Vec::new(), effects: None, readiness: None, span });
            }
            return Err(self.expected(&format!(
                "the arms of {d}, each `pattern -> effects` (`p -> ...`, `_ -> ()`), then `end`; {HANDLERS_DECIDED}"
            )));
        }
        let first = self.pos;
        let arms = self.handler_arms(&d, start)?;
        let last = self.pos;
        let span = self.span_from(start);
        if arms.iter().any(|a| matches!(&a.pattern.kind, ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Name(n) if n == HANDLER_PARTS))) && arms_need_match(&arms) {
            return Err(self.fail_at(start, format!(
                "{d}: arms over several parts of an event (`(a, pay(p)) -> ...`) are not yet read; name the parts in one arm, `(a, x) ->`, and `match` inside"
            )));
        }
        let binder = self.payload_name(at, first, last);
        Ok(handler_from_arms(head, head_expr, arms, binder, span))
    }

    /// Recovery inside a block closed by `end`: skip past `ends` closing `end`s (an arm's and its
    /// action's), counting the blocks opened on the way, or to the next declaration.
    /// Skip past `ends` unmatched `end`s (a `match` or `do` inside opens one more), stopping
    /// early at a declaration. With `ends` 0, stop at the first unmatched `end`, not past it.
    fn skip_to_block_ends(&mut self, ends: usize) {
        let (mut depth, mut seen) = (0usize, 0usize);
        while !matches!(self.tok(), Tok::Eof) {
            if depth == 0 && (self.at_member_start() || self.at_top_start() || (ends == 0 && self.at_kw("end") && !self.end_is_name())) {
                return;
            }
            if self.at_kw("match") || (self.at_kw("do") && !self.end_is_name()) {
                depth += 1;
            } else if self.at_kw("end") && !self.end_is_name() {
                if depth > 0 {
                    depth -= 1;
                } else {
                    seen += 1;
                    self.advance();
                    if seen == ends {
                        return;
                    }
                    continue;
                }
            }
            self.advance();
        }
    }

    /// Is the `(` here closed by a `)` followed by `->`?
    fn paren_then_arrow(&self) -> bool {
        let mut depth = 0usize;
        for i in self.pos..self.toks.len() {
            match &self.toks[i].tok {
                Tok::Sym("(") => depth += 1,
                Tok::Sym(")") => {
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.toks.get(i + 1).map(|t| &t.tok), Some(Tok::Sym("->")));
                    }
                }
                Tok::Eof => return false,
                _ => {}
            }
        }
        false
    }

    /// Record an error at `at`.
    fn fail_at(&mut self, at: Span, message: String) -> Failed {
        self.errors.push(ParseError { line: at.line, column: at.column, declaration: self.decl.clone(), message });
        Failed
    }

    /// The name a handler's payload is matched under: `m`, or the first of `m1`, `m2`, ... that
    /// no token of the enclosing declaration uses (from the last line starting at column 1
    /// before the handler to the next). Never written; it shows only in a step's name.
    fn payload_name(&self, at: usize, _first: usize, _last: usize) -> String {
        let mut lo = at;
        while lo > 0 && self.toks[lo].span.column != 1 {
            lo -= 1;
        }
        let mut hi = at + 1;
        while hi < self.toks.len() && self.toks[hi].span.column != 1 && self.toks[hi].tok != Tok::Eof {
            hi += 1;
        }
        let used: std::collections::HashSet<&str> = self.toks[lo..hi].iter().filter_map(|t| match &t.tok {
            Tok::Ident(s) => Some(s.as_str()),
            _ => None,
        }).collect();
        let mut i = 0;
        loop {
            let n = if i == 0 { "m".to_string() } else { format!("m{i}") };
            if !used.contains(n.as_str()) {
                return n;
            }
            i += 1;
        }
    }

    /// A handler's arms: as a `match`'s (one column, each on a line of its own), with two more
    /// patterns: `()` (an event with no payload) and `(a, b)` (its parts).
    fn handler_arms(&mut self, d: &str, on: Span) -> PResult<Vec<Arm>> {
        let mut arms = Vec::new();
        loop {
            let patterns = if self.at_sym("(") {
                let start = self.advance().span;
                let mut parts = Vec::new();
                if !self.eat_sym(")") {
                    loop {
                        parts.push(self.pattern(&format!("a pattern for a part of the event in {d}"))?);
                        if self.eat_sym(",") {
                            continue;
                        }
                        self.expect_sym(")", &format!("`)` to close the parts of the event in {d}"))?;
                        break;
                    }
                }
                let span = self.span_from(start);
                let f = Expr { kind: ExprKind::Name(HANDLER_PARTS.into()), span: start };
                vec![Expr { kind: ExprKind::Apply { function: Box::new(f), args: parts.into_iter().map(|value| Arg { label: None, value }).collect() }, span }]
            } else {
                self.arm_patterns(&format!("an arm (`p ->`, `answered(p, _) ->`, `_ ->`, `() ->`) of {d}"))?
            };
            let shown = patterns.iter().map(crate::printer::expr).collect::<Vec<_>>().join(" | ");
            self.expect_sym("->", &format!("`->` after the pattern `{shown}` in {d}"))?;
            let first = self.span();
            let mut effects = vec![self.effect(&format!("an effect after `->` in {d}"))?];
            // An arm's effects run to the next arm or the handler's `end` (core forms Q8,
            // 2026-12-16).
            self.more_effects(&mut effects, first, &d)?;
            arms.extend(patterns.into_iter().map(|pattern| Arm { pattern, effects: effects.clone() }));
            if self.at_kw("end") && !self.end_is_name() {
                self.advance();
                return Ok(arms);
            }
            if self.at_member_start() || self.at_container_boundary() {
                return Err(self.fail_at(on, format!(
                    "{d}: expected `end` closing the handler opened at {}:{} (decided 2026-12-16, core forms Q8: every block that opens is closed with `end`)",
                    on.line, on.column
                )));
            }
        }
    }

    /// The handler form withdrawn on 2026-12-16 (`on e(m) then ...`; a contract's `on send(m :
    /// T)`): an error showing the new form, or, for the migration aid, read as it was.
    fn old_input(&mut self, start: Span, at: usize, head: Name, head_expr: Expr) -> PResult<Action> {
        let d = self.decl_name();
        let at_head = self.pos;
        let open = self.at_sym("(").then(|| self.span().start);
        let mut args = Vec::new();
        if self.eat_sym("(") && !self.eat_sym(")") {
            loop {
                let pat = self.expr(&format!("a pattern over the event's content in {d}"))?;
                // `on append(m : T)`: a parameter with its type, as in an action.
                if self.eat_sym(":") {
                    let ty = self.type_expr(&format!("a type after `:` in {d}"))?;
                    let ExprKind::Name(n) = &pat.kind else {
                        return Err(self.fail(format!("only a name takes a type in the event of {d}")));
                    };
                    args.push((pat.clone(), Some(Param { name: Name { text: n.clone(), span: pat.span }, ty: Some(ty) })));
                } else {
                    args.push((pat, None));
                }
                if self.eat_sym(",") {
                    continue;
                }
                self.expect_sym(")", &format!("`)` to close the event of {d}"))?;
                break;
            }
        }
        let typed = !args.is_empty() && args.iter().all(|(_, t)| t.is_some());
        let args_span = open.map(|o| (o, self.prev_end()));
        if old_forms() {
            let call = |args: Vec<Expr>, span: Span| Expr {
                kind: ExprKind::Apply { function: Box::new(head_expr.clone()), args: args.into_iter().map(|value| Arg { label: None, value }).collect() },
                span,
            };
            if typed && !self.at_kw("then") {
                // Read as `on e : T` (one name) or `on e : (s : S, v : V)` reads.
                let (open, close_end) = args_span.unwrap();
                let params: Vec<Param> = args.into_iter().map(|(_, p)| p.unwrap()).collect();
                let (params, single) = match params.as_slice() {
                    [p] => {
                        let ty = p.ty.clone().unwrap();
                        let sp = (ty.span.start, ty.span.end);
                        (vec![Param { name: Name { text: "_".into(), span: ty.span }, ty: Some(ty) }], Some(sp))
                    }
                    _ => (params, None),
                };
                mark(Mark::TypedEvent { open, close_end, single });
                let names = params.iter().map(|p| Expr { kind: ExprKind::Name(p.name.text.clone()), span: p.name.span }).collect();
                let span = self.span_from(start);
                return Ok(Action { name: head, params, on: Some(call(names, span)), with: None, guard: Vec::new(), effects: None, readiness: None, span });
            }
            if self.at_kw("then") && args.iter().all(|(_, t)| t.is_none()) {
                // Read as the one arm `p -> effects` of `on e ... end`.
                let then = self.advance().span;
                let first = self.pos;
                let effects = self.then_effects(&d)?;
                let last = self.pos;
                let pats: Vec<Expr> = args.into_iter().map(|(p, _)| p).collect();
                let pattern_text = match pats.as_slice() {
                    [] => "()".to_string(),
                    [p] => crate::printer::expr(p),
                    many => format!("({})", many.iter().map(crate::printer::expr).collect::<Vec<_>>().join(", ")),
                };
                let pattern = match pats.as_slice() {
                    [p] => p.clone(),
                    _ => {
                        let f = Expr { kind: ExprKind::Name(HANDLER_PARTS.into()), span: then };
                        Expr { kind: ExprKind::Apply { function: Box::new(f), args: pats.into_iter().map(|value| Arg { label: None, value }).collect() }, span: then }
                    }
                };
                mark(Mark::Handler { on_start: start.start, args: args_span, pattern: pattern_text, then_start: then.start, then_end: then.end, last_end: self.prev_end() });
                let span = self.span_from(start);
                let arms = vec![Arm { pattern, effects }];
                if arms_need_match(&arms) && matches!(&arms[0].pattern.kind, ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Name(n) if n == HANDLER_PARTS)) {
                    return Err(self.fail_at(start, format!(
                        "{d}: arms over several parts of an event (`(a, pay(p)) -> ...`) are not yet read; name the parts in one arm, `(a, x) ->`, and `match` inside"
                    )));
                }
                let binder = self.payload_name(at, first, last);
                return Ok(handler_from_arms(head, head_expr, arms, binder, span));
            }
        }
            let message = if typed && !self.at_kw("then") {
                let ty = |p: &Param| p.ty.as_ref().map(crate::printer::type_expr).unwrap_or_default();
                let shown = match args.as_slice() {
                    [(_, Some(p))] => ty(p),
                    _ => format!("({})", args.iter().map(|(_, p)| format!("{} : {}", p.as_ref().unwrap().name.text, ty(p.as_ref().unwrap()))).collect::<Vec<_>>().join(", ")),
                };
                format!(
                    "`on {}(...)` with typed names is withdrawn: a contract states an event's type, not a name ({HANDLERS_DECIDED}). Write `on {} : {shown}`",
                    head.text, head.text
                )
            } else {
                let pattern = match args.as_slice() {
                    [] => "()".to_string(),
                    [(p, _)] => crate::printer::expr(p),
                    many => format!("({})", many.iter().map(|(p, _)| crate::printer::expr(p)).collect::<Vec<_>>().join(", ")),
                };
                let written = if args.is_empty() { format!("on {}", head.text) } else { format!("on {}({})", head.text, args.iter().map(|(p, _)| crate::printer::expr(p)).collect::<Vec<_>>().join(", ")) };
                format!(
                    "`{written} then ...` is withdrawn: {HANDLERS_DECIDED}, so a handler is a list of arms, as in `match`, closed by `end`. Write `on {}`, then its arms, `{pattern} -> ...` (a `match` on the payload becomes the arms themselves: `pay(p) -> ...`), then `end`.",
                    head.text
                )
            };
        let _ = at_head;
        Err(self.fail_at(start, message))
    }

    /// The effects after the first, in one list (decided 2026-12-17, evening): each on a line of
    /// its own at the column of the first, or after `;` on the same line. A comma between effects
    /// is read only in a file of an earlier surface. `left_of`: a column at or left of which a
    /// comma does not continue the list (an old layout-ended match).
    fn more_effects(&mut self, effects: &mut Vec<Effect>, first: Span, d: &str) -> PResult<()> {
        loop {
            if self.at_sym(",") {
                if !reading_commas_now() {
                    return Err(self.fail(format!("{EFFECT_COMMA_WITHDRAWN}{}", self.in_decl())));
                }
                self.advance();
                effects.push(self.effect(&format!("an effect after `,` in {d}"))?);
                continue;
            }
            if self.eat_sym(";") {
                effects.push(self.effect(&format!("an effect after `;` in {d}"))?);
                continue;
            }
            let next = self.span();
            let on_new_line = next.line > self.toks[self.pos.saturating_sub(1)].span.line;
            let starts = match self.tok() {
                Tok::Ident(s) => !is_keyword(s) || s == "match" || s == "not" || (s == "end" && self.end_is_name()),
                Tok::Sym("(") => true,
                Tok::Placeholder(_) => true,
                _ => false,
            };
            if on_new_line && next.column == first.column && starts && !matches!(self.tok_at(1), Tok::Sym("->")) {
                effects.push(self.effect(&format!("an effect in {d}"))?);
                continue;
            }
            return Ok(());
        }
    }

    /// The effects after `then`: a list, `nothing changes`, or `()`.
    fn then_effects(&mut self, d: &str) -> PResult<Vec<Effect>> {
        if matches!(self.tok(), Tok::Ident(s) if s == "nothing")
            && matches!(self.tok_at(1), Tok::Ident(s) if s == "changes")
        {
            self.advance();
            self.advance();
            return Ok(Vec::new());
        }
        let first = self.span();
        let mut effects = vec![self.effect(&format!("an effect after `then` in {d}"))?];
        self.more_effects(&mut effects, first, d)?;
        Ok(effects)
    }

    fn effect(&mut self, what: &str) -> PResult<Effect> {
        // `()`: the effect that changes nothing (2026-12-12).
        if self.at_sym("(") && matches!(self.tok_at(1), Tok::Sym(")")) {
            let start = self.advance().span;
            self.advance();
            return Ok(Effect::Nothing(self.span_from(start)));
        }
        if self.at_kw("match") {
            return Ok(Effect::Match(self.match_effect()?));
        }
        if self.at_kw("do") {
            return self.do_effect(what);
        }
        // `Natural |> all(k -> held(k) := none)`: an effect on every value at once (2026-12-16,
        // core forms Q2; `all` over a type, as in a claim; spelling provisional).
        if !old_forms() {
            if let Some(e) = self.every_effect(what)? {
                return Ok(e);
            }
            if self.at_kw("every") {
                return Err(self.fail(format!(
                    "`every k. ...` is withdrawn (decided 2026-12-16, core forms Q2): write the effect on every value as `K |> all(k -> ...)`, `K` the type `k` ranges over{}",
                    self.in_decl()
                )));
            }
        }
        // `every k. not held(k)`: an effect on every value at once.
        if self.at_kw("every") {
            let at = self.span();
            self.advance();
            let mut binders = Vec::new();
            while matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
                let name = self.name("a name")?;
                let ty = if self.eat_sym(":") { Some(self.type_expr(&format!("a type for `{}`{}", name.text, self.in_decl()))?) } else { None };
                binders.push(Param { name, ty });
                self.eat_sym(",");
            }
            if binders.is_empty() {
                let _ = at;
                return Err(self.expected(&format!("a name to bind after `every`{}", self.in_decl())));
            }
            self.expect_sym(".", &format!("`.` after the names bound by `every`{}", self.in_decl()))?;
            let dot_end = self.prev_end();
            let effect = self.effect(what)?;
            mark(Mark::Quantifier {
                quantifier: Quantifier::Every,
                start: at.start,
                dot_end,
                body_end: self.prev_end(),
                binders: binders.iter().map(|b| (b.name.clone(), b.ty.as_ref().map(crate::printer::type_expr))).collect(),
                effect: true,
            });
            return Ok(Effect::Every { binders, effect: Box::new(effect) });
        }
        if let Some(e) = self.iter_effect(what)? {
            return Ok(e);
        }
        let target = self.expr(what)?;
        if self.eat_kw("becomes") {
            let value = self.expr(&format!("an expression after `becomes` in {}", self.decl_name()))?;
            Ok(Effect::Becomes { target, value })
        } else if self.eat_sym(":=") {
            let value = self.expr(&format!("an expression after `:=` in {}", self.decl_name()))?;
            Ok(Effect::Assign { target, value })
        } else {
            Ok(Effect::Bare(target))
        }
    }

    /// `K |> all(k -> effect)` at the cursor: the effect on every value of `K`. None (and the
    /// cursor where it was) when the effect does not start so.
    fn every_effect(&mut self, what: &str) -> PResult<Option<Effect>> {
        if !matches!(self.tok(), Tok::Ident(s) if s.starts_with(|c: char| c.is_ascii_uppercase())) {
            return Ok(None);
        }
        let (at, errs) = (self.pos, self.errors.len());
        let ty = self.type_expr("a type");
        // `iter` (decided 2026-12-18, cold review Q9: "do this to each item"; `all` is only a
        // claim) or, as written before, `all`: one atomic step either way, as a handler is.
        let word = match self.tok_at(1) {
            Tok::Ident(s) if s == "all" || s == "iter" => s.clone(),
            _ => String::new(),
        };
        let ahead = matches!(self.tok(), Tok::Sym("|>")) && !word.is_empty() && matches!(self.tok_at(2), Tok::Sym("("));
        let Ok(ty) = ty.ok().filter(|_| ahead).ok_or(()) else {
            self.pos = at;
            self.errors.truncate(errs);
            return Ok(None);
        };
        self.advance();
        self.advance();
        self.advance(); // `|>`, `all`, `(`
        let params = self.expr_level(BinaryOp::Pipe.level() + 1)?;
        let Some(names) = function_params(&params) else {
            return Err(self.expected(&format!("the names `{} |> {word}(` binds, then `->`{}", crate::printer::type_expr(&ty), self.in_decl())));
        };
        self.expect_sym("->", &format!("`->` after the names bound by `{word}`{}", self.in_decl()))?;
        let effect = self.effect(what)?;
        self.expect_sym(")", &format!("`)` closing `{} |> {word}(`{}", crate::printer::type_expr(&ty), self.in_decl()))?;
        let binders = names.into_iter().map(|(name, _)| Param { name, ty: Some(ty.clone()) }).collect();
        Ok(Some(Effect::Every { binders, effect: Box::new(effect) }))
    }

    /// `xs |> iter(x -> effect)` at the cursor, over a collection (decided 2026-12-18, cold review
    /// Q9; a handler is one atomic step, `iter` included): the effect for each item, in one step.
    /// Read as `every x.` with `match $in(xs, x)` (`true ->` the effect, `false -> ()`); a
    /// composition writes it out item by item where `xs` is a list it knows. None (and the cursor
    /// where it was) when the effect does not start so.
    fn iter_effect(&mut self, what: &str) -> PResult<Option<Effect>> {
        if !matches!(self.tok(), Tok::Ident(s) if !is_keyword(s) && !s.starts_with(|c: char| c.is_ascii_uppercase())) {
            return Ok(None);
        }
        let (at, errs) = (self.pos, self.errors.len());
        let xs = self.expr_level(BinaryOp::Pipe.level() + 1);
        let ahead = matches!(self.tok(), Tok::Sym("|>")) && matches!(self.tok_at(1), Tok::Ident(s) if s == "iter") && matches!(self.tok_at(2), Tok::Sym("("));
        let Ok(xs) = xs.ok().filter(|_| ahead).ok_or(()) else {
            self.pos = at;
            self.errors.truncate(errs);
            return Ok(None);
        };
        let start = xs.span;
        self.advance();
        self.advance();
        self.advance(); // `|>`, `iter`, `(`
        let params = self.expr_level(BinaryOp::Pipe.level() + 1)?;
        let Some(names) = function_params(&params) else {
            return Err(self.expected(&format!("the name `{} |> iter(` binds, then `->`{}", crate::printer::expr(&xs), self.in_decl())));
        };
        let [(name, _)] = names.as_slice() else {
            return Err(self.fail(format!("`{} |> iter(...)` binds one name, each item in turn{}", crate::printer::expr(&xs), self.in_decl())));
        };
        let name = name.clone();
        self.expect_sym("->", &format!("`->` after the name bound by `iter`{}", self.in_decl()))?;
        let effect = self.effect(what)?;
        self.expect_sym(")", &format!("`)` closing `{} |> iter(`{}", crate::printer::expr(&xs), self.in_decl()))?;
        let span = self.span_from(start);
        let n = |t: &str| Expr { kind: ExprKind::Name(t.into()), span };
        let scrutinee = Expr {
            kind: ExprKind::Apply { function: Box::new(n("$in")), args: vec![Arg { label: None, value: xs }, Arg { label: None, value: n(&name.text) }] },
            span,
        };
        let arms = vec![Arm { pattern: n("true"), effects: vec![effect] }, Arm { pattern: n("false"), effects: vec![Effect::Nothing(span)] }];
        Ok(Some(Effect::Every { binders: vec![Param { name, ty: None }], effect: Box::new(Effect::Match(Match { scrutinee, arms, span })) }))
    }

    /// `name <- step` at the cursor?
    fn at_draw(&self) -> bool {
        matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) && matches!(self.tok_at(1), Tok::Sym("<-"))
    }

    /// The `name <- step` lines of a `do` block.
    fn draws(&mut self, d: &str) -> PResult<Vec<(Name, Expr)>> {
        let mut out = Vec::new();
        while self.at_draw() {
            let name = self.name("a name")?;
            self.advance(); // `<-`
            let step = self.expr(&format!("a step after `{} <-` in {d}", name.text))?;
            out.push((name, step));
        }
        Ok(out)
    }

    /// `do ... end` as a value: each `x <- d` draws from `d`, and the last line is the value.
    fn do_expr(&mut self) -> PResult<Expr> {
        let start = self.advance().span; // `do`
        let d = self.decl_name();
        let draws = self.draws(&d)?;
        let value = self.expr(&format!("the value of the `do` block in {d}, after its `name <- step` lines"))?;
        if !self.eat_kw("end") {
            return Err(self.expected(&format!("`end` closing the `do` block opened at {}:{} in {d}", start.line, start.column)));
        }
        let span = self.span_from(start);
        let call = |f: &str, args: Vec<Expr>| Expr {
            kind: ExprKind::Apply { function: Box::new(Expr { kind: ExprKind::Name(f.into()), span }), args: args.into_iter().map(|value| Arg { label: None, value }).collect() },
            span,
        };
        let mut out = call("$pure", vec![value]);
        for (name, step) in draws.into_iter().rev() {
            let arm = Expr { kind: ExprKind::ArmFn { pattern: Box::new(Expr { kind: ExprKind::Name(name.text), span: name.span }), body: Box::new(out) }, span };
            out = call("$bind", vec![step, arm]);
        }
        Ok(out)
    }

    /// `do ... end` after `then`: each `x <- d` draws from `d` (a probabilistic choice of the
    /// step), then the effects. Read as `match $draw(d)` with one arm `x -> effects`.
    fn do_effect(&mut self, what: &str) -> PResult<Effect> {
        let start = self.advance().span; // `do`
        let d = self.decl_name();
        let draws = self.draws(&d)?;
        let first = self.span();
        let mut effects = vec![self.effect(what)?];
        self.more_effects(&mut effects, first, &d)?;
        if !self.eat_kw("end") {
            return Err(self.expected(&format!("`end` closing the `do` block opened at {}:{} in {d}", start.line, start.column)));
        }
        let span = self.span_from(start);
        for (name, step) in draws.into_iter().rev() {
            let scrutinee = Expr {
                kind: ExprKind::Apply { function: Box::new(Expr { kind: ExprKind::Name("$draw".into()), span: step.span }), args: vec![Arg { label: None, value: step }] },
                span,
            };
            let pattern = Expr { kind: ExprKind::Name(name.text), span: name.span };
            effects = vec![Effect::Match(Match { scrutinee, arms: vec![Arm { pattern, effects }], span })];
        }
        Ok(effects.pop().unwrap())
    }

    /// Is the token after this one on a later line, starting left of `column`?
    fn next_line_left_of(&self, column: u32) -> bool {
        let here = &self.toks[self.pos];
        let next = &self.toks[(self.pos + 1).min(self.toks.len() - 1)];
        next.span.line > here.span.line && next.span.column < column
    }

    /// In the old forms, a match already closed with `end` (a file partly in the decided forms):
    /// an `end` on a later line at the column of its `match` is the match's own, read here, so
    /// the migration adds no second one. Old-form blocks that close with `end` start at column 1.
    fn eat_own_match_end(&mut self, start: Span) -> bool {
        let here = self.span();
        if start.column > 1 && self.at_kw("end") && !self.end_is_name() && here.line > start.line && here.column == start.column {
            self.advance();
            return true;
        }
        false
    }

    /// `match e` and its arms. The arms start at one column, each on a line of its own; the
    /// match ends at the first token that is not on a new line at that column.
    fn match_effect(&mut self) -> PResult<Match> {
        if !old_forms() {
            return self.match_effect_closed();
        }
        let start = self.advance().span; // `match`
        let d = self.decl_name();
        let scrutinee = self.expr(&format!("a value to match after `match` in {d}"))?;
        let first = self.span();
        if first.line == scrutinee.span.line {
            return Err(self.expected(&format!(
                "the arms of the match on a new line after `match {}` in {d}",
                crate::printer::expr(&scrutinee)
            )));
        }
        let column = first.column;
        let mut arms = Vec::new();
        loop {
            let patterns = self.arm_patterns(&format!("a pattern (`some(t) ->`, `none ->`) in the match in {d}"))?;
            let shown = patterns.iter().map(crate::printer::expr).collect::<Vec<_>>().join(" | ");
            self.expect_sym("->", &format!("`->` after the pattern `{shown}` in {d}"))?;
            let mut effects = vec![self.effect(&format!("an effect after `->` in {d}"))?];
            // After a `,`, an effect on a new line left of the arms' column belongs to the list
            // the match is in, not to this arm (layout, as for the arms themselves).
            while self.at_sym(",") && !self.next_line_left_of(column) {
                self.advance();
                effects.push(self.effect(&format!("an effect after `,` in {d}"))?);
            }
            arms.extend(patterns.into_iter().map(|pattern| Arm { pattern, effects: effects.clone() }));
            let next = self.span();
            let on_new_line = next.line > self.toks[self.pos.saturating_sub(1)].span.line;
            let is_arm = on_new_line
                && next.column == column
                && matches!(self.tok(), Tok::Ident(s) if !is_keyword(s) || s == "some");
            if !is_arm {
                if on_new_line && next.column > column && !self.at_member_start() && !self.at_container_boundary() {
                    return Err(self.expected(&format!(
                        "a new arm at column {column} (where the arms of this match start) or the end of the match in {d}"
                    )));
                }
                break;
            }
        }
        if !self.eat_own_match_end(start) {
            mark(Mark::MatchEnd { match_start: start.start, last_end: self.prev_end() });
        }
        Ok(Match { scrutinee, arms, span: self.span_from(start) })
    }

    /// `match e`, its arms, `end` (decided 2026-12-16, core forms Q8: every block that opens is
    /// closed with `end`; whitespace carries no structure). An arm's effects, separated by commas,
    /// run to the next arm or the `end`.
    fn match_effect_closed(&mut self) -> PResult<Match> {
        let start = self.advance().span; // `match`
        let d = self.decl_name();
        let scrutinee = self.expr(&format!("a value to match after `match` in {d}"))?;
        let mut arms = Vec::new();
        loop {
            let patterns = self.arm_patterns(&format!("a pattern (`some(t) ->`, `none ->`) in the match in {d}, or `end` closing the match opened at {}:{}", start.line, start.column))?;
            let shown = patterns.iter().map(crate::printer::expr).collect::<Vec<_>>().join(" | ");
            self.expect_sym("->", &format!("`->` after the pattern `{shown}` in {d}"))?;
            let first = self.span();
            let mut effects = vec![self.effect(&format!("an effect after `->` in {d}"))?];
            self.more_effects(&mut effects, first, &d)?;
            arms.extend(patterns.into_iter().map(|pattern| Arm { pattern, effects: effects.clone() }));
            if self.at_kw("end") && !self.end_is_name() {
                self.advance();
                break;
            }
            if self.at_member_start() || self.at_container_boundary() {
                return Err(self.fail_at(start, format!(
                    "{d}: expected `end` closing the match opened at {}:{} (decided 2026-12-16, core forms Q8: every block that opens is closed with `end`)",
                    start.line, start.column
                )));
            }
        }
        Ok(Match { scrutinee, arms, span: self.span_from(start) })
    }

    /// The patterns of one arm: `reading | posting(_) ->` (2026-12-13, provisional) is read as one
    /// arm per pattern, each with the same body, so every later stage sees ordinary arms. The
    /// parser cannot tell a binder from a constructor, so a body using a name only one of the
    /// patterns binds is reported where the names are resolved, in the copy that lacks it.
    fn arm_patterns(&mut self, what: &str) -> PResult<Vec<Expr>> {
        let mut patterns = vec![self.pattern(what)?];
        while self.eat_sym("|") {
            patterns.push(self.pattern(&format!("a pattern after `|` ({what})"))?);
        }
        Ok(patterns)
    }

    /// A pattern: a constructor alone (`none`, `true`) or applied to names (`some(t)`).
    fn pattern(&mut self, what: &str) -> PResult<Expr> {
        if !self.can_start_expr() {
            return Err(self.expected(what));
        }
        let start = self.span();
        let head = self.constructor_name(what)?;
        let e = Expr { kind: ExprKind::Name(head), span: start };
        self.postfix(e, false)
    }

    /// A name, or `some` used as a constructor.
    fn constructor_name(&mut self, what: &str) -> PResult<String> {
        match self.tok().clone() {
            Tok::Ident(s) if !is_keyword(&s) || s == "some" => {
                self.advance();
                Ok(s)
            }
            _ => Err(self.expected(what)),
        }
    }

    fn claim(&mut self, kind: ClaimKind, name: Name, start: Span) -> PResult<Claim> {
        let d = self.decl_name();
        // A provider keeps a contract's guarantee as the contract states it: `guarantee in-order`.
        let body = if self.eat_sym(":") {
            let b = self.expr(&format!("the body of {d} after `:`"))?;
            // `never(k.lose(r)) when k.acknowledged(r)` (decided 2026-12-13): the action never
            // happens where the condition holds. Read internally as `never(a, $when := c)`.
            if kind == ClaimKind::Asserts && self.eat_kw("when") {
                let c = self.expr(&format!("a condition after `when` in {d}"))?;
                let span = b.span;
                Some(match b.kind {
                    ExprKind::Apply { function, mut args } if matches!(&function.kind, ExprKind::Name(n) if n == "never") => {
                        args.push(Arg { label: Some(NEVER_WHEN.into()), value: c });
                        Expr { kind: ExprKind::Apply { function, args }, span }
                    }
                    _ => return Err(self.fail(format!("`when` after an `asserts` narrows `never(a)`: `never(k.lose(r)) when k.acknowledged(r)`; found `{}`", crate::printer::expr(&b)))),
                })
            } else {
                Some(b)
            }
        } else if kind == ClaimKind::Guarantee && (self.at_member_start() || self.at_container_boundary()) {
            None
        } else {
            return Err(self.expected(&format!("`:` after the name of {d}")));
        };
        let mut by = Vec::new();
        loop {
            if self.eat_kw("by") {
                loop {
                    by.push(self.qualified_name(&format!("a guarantee name after `by` in {d}"))?);
                    if !self.eat_sym(",") {
                        break;
                    }
                }
            } else if let Some(why) = matches!(self.tok(), Tok::Ident(_)).then(|| match self.tok() {
                Tok::Ident(s) => withdrawn(s),
                _ => None,
            }).flatten() {
                return Err(self.fail(why.to_string()));
            } else {
                break;
            }
        }
        Ok(Claim { kind, name, body, by, span: self.span_from(start) })
    }

    /// A name, or a name qualified by the instance it belongs to: `intake.lockstep`.
    fn qualified_name(&mut self, what: &str) -> PResult<Name> {
        let mut n = self.name(what)?;
        while self.at_sym(".") && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s)) && self.field_dot() {
            self.advance();
            let part = self.name(&format!("a name after `{}.`", n.text))?;
            n = Name { text: format!("{}.{}", n.text, part.text), span: self.span_from(n.span) };
        }
        Ok(n)
    }

    // ── expressions ────────────────────────────────────────────────────────────────────────

    /// A whole expression. `what` describes it for the message when it cannot even start.
    fn expr(&mut self, what: &str) -> PResult<Expr> {
        if !self.can_start_expr() {
            return Err(self.expected(what));
        }
        self.expr_level(0)
    }

    fn can_start_expr(&self) -> bool {
        match self.tok() {
            Tok::Ident(s) => !is_keyword(s) || matches!(s.as_str(), "not" | "every" | "some" | "no" | "match" | "do") || self.end_is_name() || (s == "with" && matches!(self.tok_at(1), Tok::Sym("("))),
            Tok::Number(_) | Tok::Placeholder(_) => true,
            Tok::Sym(s) => *s == "(" || *s == "{" || *s == "[",
            Tok::Eof => false,
        }
    }

    fn binary_op(&self) -> Option<BinaryOp> {
        Some(match self.tok() {
            Tok::Ident(s) => match s.as_str() {
                "implies" => BinaryOp::Implies,
                "or" => BinaryOp::Or,
                "and" => BinaryOp::And,
                "within" => BinaryOp::Within,
                "over" => BinaryOp::Over,
                _ => return None,
            },
            Tok::Sym(s) => match *s {
                "==" if !old_forms() => BinaryOp::Eq,
                "!=" if !old_forms() => BinaryOp::NotEq,
                "=" if old_forms() => BinaryOp::Eq,
                "<>" if old_forms() => BinaryOp::NotEq,
                "|>" => BinaryOp::Pipe,
                "<" => BinaryOp::Lt,
                "<=" => BinaryOp::Le,
                ">" => BinaryOp::Gt,
                ">=" => BinaryOp::Ge,
                ".." => BinaryOp::Range,
                "+" => BinaryOp::Add,
                "-" => BinaryOp::Sub,
                "*" => BinaryOp::Mul,
                "/" => BinaryOp::Div,
                "++" => BinaryOp::Concat,
                _ => return None,
            },
            _ => return None,
        })
    }

    /// Precedence climbing: parse operators binding at least as tightly as `min`.
    fn expr_level(&mut self, min: u8) -> PResult<Expr> {
        let mut lhs = self.prefix()?;
        let mut last_non_assoc: Option<BinaryOp> = None;
        loop {
            // `answer before frame passes bound`: a bound in a frame (PRIN-8).
            if self.at_kw("before") && !self.end_is_name() && BEFORE_LEVEL >= min {
                self.advance();
                if !self.can_start_expr() {
                    return Err(self.expected(&format!("a frame after `before`{}", self.in_decl())));
                }
                let frame = self.expr_level(BEFORE_LEVEL + 1)?;
                if !self.eat_kw("passes") {
                    return Err(self.expected(&format!(
                        "`passes` after the frame of `before`{} (`... before source.committed(me) passes offset(r)`)",
                        self.in_decl()
                    )));
                }
                if !self.can_start_expr() {
                    return Err(self.expected(&format!("a bound after `passes`{}", self.in_decl())));
                }
                let bound = self.expr_level(BEFORE_LEVEL + 1)?;
                let span = Span { end: self.prev_end(), ..lhs.span };
                lhs = Expr {
                    kind: ExprKind::Before { answer: Box::new(lhs), frame: Box::new(frame), bound: Box::new(bound) },
                    span,
                };
                continue;
            }
            if self.at_kw("in") {
                return Err(self.fail(format!("{REJECTED_IN}{}", self.in_decl())));
            }
            // `=` only defines and `<>` is withdrawn (decided 2026-12-16, core forms Q7, Q10).
            if !old_forms() && (self.at_sym("=") || self.at_sym("<>")) && BinaryOp::Eq.level() >= min {
                let shown = crate::printer::expr(&lhs);
                return Err(self.fail(if self.at_sym("=") {
                    format!("`=` only defines (decided 2026-12-16, core forms Q7); to compare, write `==`: `{shown} == ...`{}", self.in_decl())
                } else {
                    format!("`<>` is withdrawn (decided 2026-12-16, core forms Q10); not equal is written `!=`: `{shown} != ...`{}", self.in_decl())
                }));
            }
            let Some(op) = self.binary_op() else { break };
            let level = op.level();
            if level < min {
                break;
            }
            if old_forms() && matches!(op, BinaryOp::Eq | BinaryOp::NotEq) {
                let t = self.span();
                mark(Mark::Replace { start: t.start, end: t.end, with: if op == BinaryOp::Eq { "==".into() } else { "!=".into() }, what: "comparison" });
            }
            if let Some(prev) = last_non_assoc {
                if prev.level() == level {
                    return Err(self.fail(format!(
                        "`{}` cannot follow `{}` without parentheses{}; add parentheses to show which comes first",
                        op.symbol(),
                        prev.symbol(),
                        self.in_decl()
                    )));
                }
            }
            self.advance();
            if !self.can_start_expr() {
                return Err(self.expected(&format!(
                    "an expression after `{}`{}",
                    op.symbol(),
                    self.in_decl()
                )));
            }
            let rhs = match op.assoc() {
                Assoc::Right => self.expr_level(level)?,
                Assoc::Left | Assoc::None => self.expr_level(level + 1)?,
            };
            last_non_assoc = if op.assoc() == Assoc::None { Some(op) } else { None };
            let span = Span { end: self.prev_end(), ..lhs.span };
            if op == BinaryOp::Pipe && !old_forms() {
                if let Some(q) = quantified_over_type(&lhs, &rhs, span) {
                    lhs = q;
                    continue;
                }
            }
            lhs = Expr {
                kind: ExprKind::Binary { op, left: Box::new(lhs), right: Box::new(rhs) },
                span,
            };
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> PResult<Expr> {
        let start = self.span();
        if self.eat_kw("not") {
            if !self.can_start_expr() {
                return Err(self.expected(&format!("an expression after `not`{}", self.in_decl())));
            }
            let operand = self.expr_level(NOT_LEVEL + 1)?;
            return Ok(Expr { kind: ExprKind::Not(Box::new(operand)), span: self.span_from(start) });
        }
        let quantifier = if self.at_kw("every") {
            Some(Quantifier::Every)
        } else if self.at_kw("some") && !self.at_some_constructor() {
            Some(Quantifier::Some)
        } else if self.at_kw("no") {
            Some(Quantifier::No)
        } else {
            None
        };
        if let Some(q) = quantifier {
            if !old_forms() {
                // `every p. ...` withdrawn (decided 2026-12-16, core forms Q2): quantifiers are
                // functions; `all` and `any` range over any collection, types included.
                let shown = match q {
                    Quantifier::Every => "`Payment |> all(p -> ...)`",
                    Quantifier::Some => "`Payment |> any(p -> ...)`",
                    Quantifier::No => "`not (Payment |> any(p -> ...))`",
                };
                return Err(self.fail(format!(
                    "`{} x. ...` is withdrawn (decided 2026-12-16, core forms Q2): quantifiers are functions taking a function, and `all` and `any` range over any collection, a type included: write {shown}{}",
                    q.keyword(),
                    self.in_decl()
                )));
            }
            self.advance();
            return self.quantified(q, start);
        }
        let primary = self.primary()?;
        self.postfix(primary, true)
    }

    /// `some(x)`, the maybe's constructor, rather than the quantifier `some (n : Node). ...`.
    fn at_some_constructor(&self) -> bool {
        self.at_kw("some")
            && matches!(self.tok_at(1), Tok::Sym("("))
            && !(matches!(self.tok_at(2), Tok::Ident(_)) && matches!(self.tok_at(3), Tok::Sym(":")))
    }

    /// `every t u. body`, `every (n : Node) r. body`. The body runs as far right as it can.
    fn quantified(&mut self, quantifier: Quantifier, start: Span) -> PResult<Expr> {
        let kw = quantifier.keyword();
        if matches!(self.tok(), Tok::Ident(s) if !is_keyword(s) || s == "some")
            && (matches!(self.tok_at(1), Tok::Sym("(")) || matches!(self.tok_at(1), Tok::Ident(s) if s == "in"))
        {
            return Err(self.fail(format!("{REJECTED_IN}{}", self.in_decl())));
        }
        let mut binders: Vec<Param> = Vec::new();
        // Whether the names just read are untyped (a type written next applies to them too).
        let mut group_open = false;
        loop {
            if self.eat_sym("(") {
                group_open = false;
                let name = self.name(&format!("a name to bind after `{kw} (`{}", self.in_decl()))?;
                self.expect_sym(":", &format!("`:` and a type after `{kw} ({}`", name.text))?;
                let ty = self.type_expr(&format!("a type for `{}`{}", name.text, self.in_decl()))?;
                self.expect_sym(")", &format!("`)` after the type of `{}`", name.text))?;
                binders.push(Param { name, ty: Some(ty) });
            } else if matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
                let name = self.name("a name")?;
                // `every c : T.` (2026-12-13: quantify over a type). `every r1, r2 : Run(Self).`
                // (2026-12-14): the type is also that of the untyped names just before it
                // (provisional reading, as Lean's `∀ r1 r2 : T`).
                let ty = if self.eat_sym(":") { Some(self.type_expr(&format!("a type for `{}`{}", name.text, self.in_decl()))?) } else { None };
                if let Some(t) = &ty {
                    for b in binders.iter_mut().rev() {
                        if b.ty.is_some() || !group_open {
                            break;
                        }
                        b.ty = Some(t.clone());
                    }
                }
                group_open = ty.is_none();
                binders.push(Param { name, ty });
            } else if !binders.is_empty() && self.at_sym(",") && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s)) {
                // `every t, u. body`: binders may be separated by commas.
                self.advance();
                continue;
            } else {
                break;
            }
        }
        if binders.is_empty() {
            return Err(self.expected(&format!("a name to bind after `{kw}`{}", self.in_decl())));
        }
        self.expect_sym(".", &format!("`.` after the names bound by `{kw}`{}", self.in_decl()))?;
        let dot_end = self.prev_end();
        if !self.can_start_expr() {
            return Err(self.expected(&format!("the body of `{kw}` after `.`{}", self.in_decl())));
        }
        let mut body = self.expr_level(0)?;
        // `every c r. a, b, c implies d`: premises separated by commas read as `and`. Only when
        // the list ends in `implies`; otherwise the comma belongs to the enclosing list.
        if self.at_sym(",") && !matches!(body.kind, ExprKind::Binary { op: BinaryOp::Implies, .. }) {
            let (save_pos, save_errs) = (self.pos, self.errors.len());
            let mut premises = vec![body.clone()];
            let mut ok = false;
            let marks_before = MARKS.with(|m| m.borrow().as_ref().map(|v| v.len()));
            while self.at_sym(",") {
                let t = self.advance();
                mark(Mark::Replace { start: t.span.start, end: t.span.end, with: " and".into(), what: "premise" });
                if !self.can_start_expr() {
                    break;
                }
                let Ok(e) = self.expr_level(BinaryOp::Implies.level() + 1) else { break };
                premises.push(e);
                if self.at_kw("implies") {
                    ok = true;
                    break;
                }
            }
            if ok {
                self.advance();
                let conclusion = self.expr(&format!("an expression after `implies`{}", self.in_decl()))?;
                let mut premise = premises.remove(0);
                for p in premises {
                    let span = Span { end: p.span.end, ..premise.span };
                    premise = Expr {
                        kind: ExprKind::Binary { op: BinaryOp::And, left: Box::new(premise), right: Box::new(p) },
                        span,
                    };
                }
                let span = Span { end: self.prev_end(), ..premise.span };
                body = Expr {
                    kind: ExprKind::Binary { op: BinaryOp::Implies, left: Box::new(premise), right: Box::new(conclusion) },
                    span,
                };
            } else {
                self.pos = save_pos;
                self.errors.truncate(save_errs);
                if let Some(n) = marks_before {
                    MARKS.with(|m| m.borrow_mut().as_mut().map(|v| v.truncate(n)));
                }
            }
        }
        mark(Mark::Quantifier {
            quantifier,
            start: start.start,
            dot_end,
            body_end: self.prev_end(),
            binders: binders.iter().map(|b| (b.name.clone(), b.ty.as_ref().map(crate::printer::type_expr))).collect(),
            effect: false,
        });
        Ok(Expr {
            kind: ExprKind::Quantified { quantifier, binders, body: Box::new(body) },
            span: self.span_from(start),
        })
    }

    fn primary(&mut self) -> PResult<Expr> {
        let start = self.span();
        match self.tok().clone() {
            Tok::Ident(s) if s == "sum" && matches!(self.tok_at(1), Tok::Sym("(")) && self.sum_ahead() => {
                Err(self.fail(format!("{REJECTED_IN}{}", self.in_decl())))
            }
            Tok::Ident(s) if s == "match" => self.match_expr(),
            // `do` with `name <- step` lines, then the value (2026-12-12 working forms; a
            // generator is a distribution, 2026-12-13): `$bind(step, name -> ...)`, the value
            // `$pure(value)`. Internal names; the printer shows the block.
            Tok::Ident(s) if s == "do" => self.do_expr(),
            // `[a, b, c]`: a list (2026-12-13, provisional), `$list(a, b, c)`.
            Tok::Sym("[") => {
                self.advance();
                let mut args = Vec::new();
                if !self.eat_sym("]") {
                    loop {
                        let value = self.expr(&format!("an element of the list opened at {}:{}{}", start.line, start.column, self.in_decl()))?;
                        args.push(Arg { label: None, value });
                        if self.eat_sym(",") {
                            continue;
                        }
                        if !self.eat_sym("]") {
                            return Err(self.expected(&format!("`,` or `]` to close the list opened at {}:{}", start.line, start.column)));
                        }
                        break;
                    }
                }
                let f = Expr { kind: ExprKind::Name("$list".into()), span: start };
                Ok(Expr { kind: ExprKind::Apply { function: Box::new(f), args }, span: self.span_from(start) })
            }
            Tok::Ident(s) if s == "emitted" && matches!(self.tok_at(1), Tok::Sym("(")) && !reading_withdrawn_deploy_now() => {
                Err(self.fail(format!("{EMITTED_WITHDRAWN}{}", self.in_decl())))
            }
            // `w |> with(loss := ...)`: record copy with fields changed (decided 2026-12-18 and
            // 2026-12-19, A3: `with` changes settings, never identity). The word stays reserved
            // elsewhere.
            Tok::Ident(s) if !is_keyword(&s) || self.end_is_name() || (s == "with" && matches!(self.tok_at(1), Tok::Sym("("))) => {
                self.advance();
                Ok(Expr { kind: ExprKind::Name(s), span: start })
            }
            Tok::Ident(s) if s == "some" && self.at_some_constructor() => {
                self.advance();
                Ok(Expr { kind: ExprKind::Name(s), span: start })
            }
            Tok::Number(value) => {
                self.advance();
                // A number followed by a name on the same line is a quantity with a unit:
                // `2 steps`, `80ms`. A name on the next line starts something else (a match arm).
                // A unit is never applied, an arm's pattern, an alternative or a name being
                // defined: `match n == 0 true -> 1 false -> n end` on one line (core forms Q8).
                if let Tok::Ident(unit) = self.tok().clone() {
                    let starts_other = matches!(self.tok_at(1), Tok::Sym("->") | Tok::Sym("(") | Tok::Sym("|") | Tok::Sym("=") | Tok::Sym(":="));
                    if !is_keyword(&unit) && self.span().line == start.line && !starts_other {
                        self.advance();
                        return Ok(Expr {
                            kind: ExprKind::Quantity { value, unit },
                            span: self.span_from(start),
                        });
                    }
                }
                Ok(Expr { kind: ExprKind::Number(value), span: start })
            }
            Tok::Placeholder(text) => {
                self.advance();
                Ok(Expr { kind: ExprKind::Placeholder(text), span: start })
            }
            // `{ Transfer: 1, Account: 2 }`: a map.
            Tok::Sym("{") => {
                self.advance();
                let mut entries = Vec::new();
                if !self.eat_sym("}") {
                    loop {
                        if !self.can_start_expr() {
                            return Err(self.expected(&format!("a key or `}}` in a map{}", self.in_decl())));
                        }
                        let key = self.expr_level(BinaryOp::Pipe.level() + 1)?;
                        self.expect_sym(":", &format!("`:` after the key `{}` in a map{}", crate::printer::expr(&key), self.in_decl()))?;
                        let value = self.expr(&format!("a value after `{}:` in a map{}", crate::printer::expr(&key), self.in_decl()))?;
                        entries.push((key, value));
                        if self.eat_sym(",") {
                            continue;
                        }
                        if !self.eat_sym("}") {
                            return Err(self.expected(&format!("`,` or `}}` to close the map opened at {}:{}", start.line, start.column)));
                        }
                        break;
                    }
                }
                Ok(Expr { kind: ExprKind::Map(entries), span: self.span_from(start) })
            }
            Tok::Sym("(") => {
                self.advance();
                let mut inner = self.expr(&format!("an expression after `(`{}", self.in_decl()))?;
                // `(a : Window, e : Event(Request)) -> ...`: a parameter with its type
                // (2026-12-15, provisional), among the parameters of a function.
                let typed = |this: &mut Self, x: Expr| -> PResult<Expr> {
                    if matches!(x.kind, ExprKind::Name(_)) && this.at_sym(":") {
                        this.advance();
                        let ty = this.type_expr(&format!("the type of the parameter `{}`{}", crate::printer::expr(&x), this.in_decl()))?;
                        let span = Span { end: this.prev_end(), ..x.span };
                        return Ok(Expr { kind: ExprKind::Typed { expr: Box::new(x), ty: Box::new(ty) }, span });
                    }
                    Ok(x)
                };
                inner = typed(self, inner)?;
                // `(n, _) -> n + 1`: the parameters of a function of several arguments
                // (2026-12-12). A tuple is read only there: it must be followed by `->`.
                if self.at_sym(",") {
                    let mut parts = vec![inner];
                    while self.eat_sym(",") {
                        let part = self.expr(&format!("a parameter after `,`{}", self.in_decl()))?;
                        parts.push(typed(self, part)?);
                    }
                    if !self.eat_sym(")") {
                        return Err(self.expected(&format!("`)` to match the `(` at {}:{}", start.line, start.column)));
                    }
                    if !self.at_sym("->") {
                        return Err(self.expected(&format!(
                            "`->` after `({})`: parameters in parentheses start a function (`(n, _) -> n + 1`){}",
                            parts.iter().map(crate::printer::expr).collect::<Vec<_>>().join(", "),
                            self.in_decl()
                        )));
                    }
                    return Ok(Expr { kind: ExprKind::Tuple(parts), span: self.span_from(start) });
                }
                // `(p1 | p2)`: alternatives, as in a pattern (`not(entry(t, _, _, _) | answered(t, _))`).
                if self.at_sym("|") {
                    let mut alts = vec![inner];
                    while self.eat_sym("|") {
                        alts.push(self.expr(&format!("an alternative after `|`{}", self.in_decl()))?);
                    }
                    let span = Span { end: self.prev_end(), ..alts[0].span };
                    inner = Expr { kind: ExprKind::Choice(alts), span };
                }
                // `not(pay(x) -> x = p)`: a predicate in parentheses, as in an argument
                // (2026-12-16: a comparison is written as a comparison).
                if self.eat_sym("->") {
                    let body = self.expr(&format!("a value after `->`{}", self.in_decl()))?;
                    let span = Span { end: self.prev_end(), ..inner.span };
                    inner = Expr { kind: ExprKind::ArmFn { pattern: Box::new(inner), body: Box::new(body) }, span };
                }
                if !self.eat_sym(")") {
                    return Err(self.expected(&format!(
                        "`)` to match the `(` at {}:{}",
                        start.line, start.column
                    )));
                }
                Ok(inner)
            }
            _ => Err(self.expected(&format!("an expression{}", self.in_decl()))),
        }
    }

    /// A `.` written against the name after it (`source.hand`) is field access; a `.` followed by
    /// a space ends the binders of a quantifier (`every answered(t, a) in replies. a = b`).
    fn field_dot(&self) -> bool {
        let dot = self.toks[self.pos].span;
        let next = self.toks[(self.pos + 1).min(self.toks.len() - 1)].span;
        next.start == dot.end
    }

    /// `sum(` followed, at the same depth, by the contextual word `for`.
    fn sum_ahead(&self) -> bool {
        let mut depth = 0usize;
        let mut i = self.pos + 1;
        while i < self.toks.len() {
            match &self.toks[i].tok {
                Tok::Sym("(") => depth += 1,
                Tok::Sym(")") => {
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                Tok::Ident(w) if w == "for" && depth == 1 => return true,
                Tok::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    /// `match e` as an expression: arms `pattern -> value` on lines of their own, at one column
    /// (as a `match` among an action's effects). The match ends at the first token that is not
    /// on a new line at that column.
    fn match_expr(&mut self) -> PResult<Expr> {
        if !old_forms() {
            return self.match_expr_closed();
        }
        let start = self.advance().span; // `match`
        let d = self.in_decl();
        let scrutinee = self.expr(&format!("a value to match after `match`{d}"))?;
        let first = self.span();
        if first.line == self.toks[self.pos.saturating_sub(1)].span.line {
            return Err(self.expected(&format!(
                "the arms of the match on a new line after `match {}`{d}",
                crate::printer::expr(&scrutinee)
            )));
        }
        let column = first.column;
        let mut arms = Vec::new();
        loop {
            let patterns = self.arm_patterns(&format!("a pattern (`true ->`, `some(t) ->`, `_ ->`) in the match{d}"))?;
            let shown = patterns.iter().map(crate::printer::expr).collect::<Vec<_>>().join(" | ");
            self.expect_sym("->", &format!("`->` after the pattern `{shown}`{d}"))?;
            let body = self.expr(&format!("a value after `->`{d}"))?;
            arms.extend(patterns.into_iter().map(|pattern| ExprArm { pattern, body: body.clone() }));
            let next = self.span();
            let on_new_line = next.line > self.toks[self.pos.saturating_sub(1)].span.line;
            let is_arm = on_new_line
                && next.column == column
                && matches!(self.tok(), Tok::Ident(s) if !is_keyword(s) || s == "some");
            if !is_arm {
                break;
            }
        }
        if !self.eat_own_match_end(start) {
            mark(Mark::MatchEnd { match_start: start.start, last_end: self.prev_end() });
        }
        Ok(Expr { kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, span: self.span_from(start) })
    }

    /// `match e`, its arms `pattern -> value`, `end` (core forms Q8).
    fn match_expr_closed(&mut self) -> PResult<Expr> {
        let start = self.advance().span; // `match`
        let d = self.in_decl();
        let scrutinee = self.expr(&format!("a value to match after `match`{d}"))?;
        let mut arms = Vec::new();
        loop {
            let patterns = self.arm_patterns(&format!("a pattern (`true ->`, `some(t) ->`, `_ ->`) in the match{d}, or `end` closing the match opened at {}:{}", start.line, start.column))?;
            let shown = patterns.iter().map(crate::printer::expr).collect::<Vec<_>>().join(" | ");
            self.expect_sym("->", &format!("`->` after the pattern `{shown}`{d}"))?;
            let body = self.expr(&format!("a value after `->`{d}"))?;
            arms.extend(patterns.into_iter().map(|pattern| ExprArm { pattern, body: body.clone() }));
            if self.at_kw("end") && !self.end_is_name() {
                self.advance();
                break;
            }
            if self.at_member_start() || self.at_container_boundary() || matches!(self.tok(), Tok::Sym(")") | Tok::Sym(",") | Tok::Sym("]")) {
                return Err(self.fail_at(start, format!(
                    "expected `end` closing the match opened at {}:{}{d} (decided 2026-12-16, core forms Q8: every block that opens is closed with `end`)",
                    start.line, start.column
                )));
            }
        }
        Ok(Expr { kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, span: self.span_from(start) })
    }

    /// The label of a named argument, `label := value` (decided 2026-12-16, core forms Q4); the
    /// withdrawn `label: value` and `label = value` are errors showing it.
    fn call_label(&mut self, callee: &str) -> PResult<Option<String>> {
        let Tok::Ident(l) = self.tok().clone() else { return Ok(None) };
        if is_keyword(&l) {
            return Ok(None);
        }
        match self.tok_at(1) {
            Tok::Sym(":=") if !old_forms() => {
                self.advance();
                self.advance();
                Ok(Some(l))
            }
            Tok::Sym(":") if old_forms() => {
                let prev = self.toks[self.pos].span.end;
                self.advance();
                let t = self.advance();
                mark_label(&t, prev);
                Ok(Some(l))
            }
            Tok::Sym(":") | Tok::Sym("=") if !old_forms() => {
                let at = self.span();
                self.advance();
                self.advance();
                let shown = if self.can_start_expr() { self.expr_level(BinaryOp::Range.level()).map(|v| crate::printer::expr(&v)).unwrap_or_else(|_| "...".into()) } else { "...".into() };
                let d = self.in_decl();
                Err(self.fail_at(at, format!(
                    "a named argument is written `{l} := {shown}` (decided 2026-12-16, core forms Q4: `:` only gives a type, `=` only defines) in the arguments of {callee}{d}"
                )))
            }
            _ => Ok(None),
        }
    }

    /// Application `f(args)`, field access `.name` and the context `@ ctx`.
    fn postfix(&mut self, mut e: Expr, allow_at: bool) -> PResult<Expr> {
        loop {
            if self.at_sym("(") {
                let open = self.advance().span;
                let callee = match &e.kind {
                    ExprKind::Name(n) => format!("`{n}`"),
                    _ => "this application".to_string(),
                };
                let mut args = Vec::new();
                if !self.eat_sym(")") {
                    loop {
                        let label = self.call_label(&callee)?;
                        let mut value =
                            self.expr(&format!("an argument of {callee}{}", self.in_decl()))?;
                        // `ack-point: on-take | on-applied`: alternatives, in a deployment's call.
                        if self.at_sym("|") {
                            let mut alts = vec![value];
                            while self.eat_sym("|") {
                                alts.push(self.expr(&format!("an alternative after `|` in an argument of {callee}{}", self.in_decl()))?);
                            }
                            let span = Span { end: self.prev_end(), ..alts[0].span };
                            value = Expr { kind: ExprKind::Choice(alts), span };
                        }
                        // `filter(granted(_))`: a pattern as a test, withdrawn (decided 2026-12-16,
                        // core forms Q6); a file of a surface of 2026-12-13 or earlier still reads it.
                        if !self.at_sym("->") && !old_forms() && !reading_withdrawn_deploy_now() && PATTERN_TESTS.contains(&callee.trim_matches('`')) && (has_wildcard(&value) || matches!(&value.kind, ExprKind::Not(x) if has_wildcard(x))) {
                            return Err(self.fail_at(value.span, pattern_as_test(&callee, &value)));
                        }
                        // `answered(_, a) -> a`: a match arm used as a function (2026-12-11).
                        if self.eat_sym("->") {
                            let body = self.expr(&format!("a value after `->` in an argument of {callee}{}", self.in_decl()))?;
                            let span = Span { end: self.prev_end(), ..value.span };
                            value = Expr { kind: ExprKind::ArmFn { pattern: Box::new(value), body: Box::new(body) }, span };
                        }
                        args.push(Arg { label, value });
                        if self.eat_sym(",") {
                            continue;
                        }
                        if !self.eat_sym(")") {
                            return Err(self.expected(&format!(
                                "`,` or `)` to close the arguments of {callee} opened at {}:{}",
                                open.line, open.column
                            )));
                        }
                        break;
                    }
                }
                // `merge([a, b, c])`: one `merge`, taking a list (decided 2026-12-18, minimalist
                // D5), kept as `merge(a, b, c)`; the printer shows the list.
                if matches!(&e.kind, ExprKind::Name(n) if n == MERGE) {
                    args = merge_list(args, e.span).map_err(|at| self.fail_at(at, MERGE_TAKES_A_LIST.to_string()))?;
                }
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::Apply { function: Box::new(e), args },
                };
            } else if self.at_sym(".") && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s)) && self.field_dot() {
                self.advance();
                let field = self.name("a field name")?;
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::Field { target: Box::new(e), field: field.text },
                };
            } else if allow_at && self.at_sym("@") && !matches!(self.tok_at(1), Tok::Sym("[")) {
                self.advance();
                let ctx = self.primary_for_context()?;
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::At { expr: Box::new(e), context: Box::new(ctx) },
                };
            } else {
                return Ok(e);
            }
        }
    }

    fn primary_for_context(&mut self) -> PResult<Expr> {
        if !matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
            return Err(self.expected(&format!(
                "a context after `@` (such as `previous`, `initial` or `after process-restarts`){}",
                self.in_decl()
            )));
        }
        // `@ after X`: the value just after the action X.
        if matches!(self.tok(), Tok::Ident(s) if s == "after")
            && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s))
        {
            let start = self.span();
            self.advance();
            let action = self.primary()?;
            let f = Expr { kind: ExprKind::Name("after".into()), span: start };
            return Ok(Expr {
                span: self.span_from(start),
                kind: ExprKind::Apply { function: Box::new(f), args: vec![Arg { label: None, value: action }] },
            });
        }
        let p = self.primary()?;
        self.postfix(p, false)
    }
}

/// The combinators a pattern was once written to as a test (`filter(granted(_))`, `not(pay(_))`).
const PATTERN_TESTS: &[&str] = &["filter", "contains", "all", "any", "take-while", "count", "not"];

/// Does `e` hold `_`? Only a pattern does: a value never has a part left out.
fn has_wildcard(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == "_") || matches!(&e.kind, ExprKind::Apply { args, .. } if args.iter().any(|a| has_wildcard(&a.value)))
}

/// The message for a pattern written as a test (core forms Q6), showing the test written out.
fn pattern_as_test(callee: &str, pattern: &Expr) -> String {
    let f = callee.trim_matches('`');
    if let ExprKind::Not(x) = &pattern.kind {
        let p = crate::printer::expr(x);
        return format!(
            "`{f}(not({p}))`: a pattern is not a test (decided 2026-12-16, core forms Q6: functions are total, and `_` keeps one meaning). \
             Write the test out with `match ... end`, covering every case: `{f}(x -> match x {p} -> false _ -> true end)`"
        );
    }
    let p = crate::printer::expr(pattern);
    format!(
        "`{f}({p})`: a pattern is not a test (decided 2026-12-16, core forms Q6: functions are total, and `_` keeps one meaning). \
         Write the test out with `match ... end`, covering every case: `{f}(x -> match x {p} -> true _ -> false end)`"
    )
}

/// The message for `action name ... with w` (withdrawn 2026-12-12): `source.hand(r)` is the
/// event `source.hand`, its arm `r -> ...`.
fn with_withdrawn(action: &str, w: &Expr) -> String {
    let (event, arm) = match &w.kind {
        ExprKind::Apply { function, args } => (
            crate::printer::expr(function),
            match args.as_slice() {
                [a] => crate::printer::expr(&a.value),
                many => format!("({})", many.iter().map(|a| crate::printer::expr(&a.value)).collect::<Vec<_>>().join(", ")),
            },
        ),
        _ => (crate::printer::expr(w), "()".to_string()),
    };
    format!(
        "`with` is withdrawn (decided 2026-12-12): an input is handled with `on`; write `on {event}` with the arm `{arm} -> ...` \
         in place of `action {action} ... with {}`. A component's own step stays an action, `action name`, `k -> when ... then ... end`, `end`, \
         and its outputs are effects in `then`",
        crate::printer::expr(w)
    )
}

/// The name a placeholder written where a type goes is known by: its text, as written.
/// The internal name of a maybe written as a type argument: `T?` is `$Maybe(T)`.
pub const MAYBE_TYPE: &str = "$Maybe";

/// The internal name of a pattern guard, `$bind-guard(pattern, value)` for `pattern <- value`.
pub const BIND_GUARD: &str = "$bind-guard";

/// The name a top-level item declares, for the attribute written on it.
fn declared_name(i: &Item) -> Option<Name> {
    match i {
        Item::Component(c) => Some(c.name.clone()),
        Item::Member(Member::Type(t)) => Some(t.name.clone()),
        Item::Member(Member::Dimension(d)) => Some(d.name.clone()),
        Item::Member(Member::Entity(e)) => Some(e.name.clone()),
        Item::Member(Member::Definition(d)) => Some(d.name.clone()),
        Item::Member(Member::Given(g)) => Some(g.name.clone()),
        _ => None,
    }
}

pub fn placeholder_type_name(text: &str) -> String {
    format!("<placeholder: {text}>")
}

/// Is this type name a placeholder written where a type goes?
pub fn is_placeholder_type(name: &str) -> bool {
    name.starts_with("<placeholder: ")
}

/// Every placeholder written where a type goes, or as a type's definition, in `spec`: the
/// type named and the placeholder's text, once each, in source order.
pub fn placeholder_types(spec: &Spec) -> Vec<String> {
    fn ty(t: &TypeExpr, out: &mut Vec<String>) {
        if is_placeholder_type(&t.name.text) && !out.contains(&t.name.text) {
            out.push(t.name.text.clone());
        }
        if let Some(to) = &t.to {
            ty(to, out);
        }
    }
    fn params(ps: &[Param], out: &mut Vec<String>) {
        for p in ps {
            if let Some(t) = &p.ty {
                ty(t, out);
            }
        }
    }
    fn member(m: &Member, out: &mut Vec<String>) {
        match m {
            Member::Type(t) => {
                params(&t.params, out);
                match &t.definition {
                    Some(TypeDef::Placeholder(p)) => {
                        let x = format!("type `{}` = <placeholder: {}>", t.name.text, p.text);
                        if !out.contains(&x) {
                            out.push(x);
                        }
                    }
                    Some(TypeDef::Sum(alts)) => alts.iter().for_each(|a| params(&a.payload, out)),
                    Some(TypeDef::Alias(a)) => ty(a, out),
                    None => {}
                }
            }
            Member::Given(g) => {
                params(g.params.as_deref().unwrap_or(&[]), out);
                ty(&g.result, out);
            }
            Member::State(x) => {
                params(x.params.as_deref().unwrap_or(&[]), out);
                if let Some(t) = &x.result {
                    ty(t, out);
                }
            }
            Member::Action(a) => params(&a.params, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for item in &spec.items {
        match item {
            Item::Member(m) => member(m, &mut out),
            Item::Component(c) => {
                params(c.header(), &mut out);
                c.satisfies.iter().for_each(|t| ty(t, &mut out));
                c.members.iter().for_each(|m| member(m, &mut out));
            }
            _ => {}
        }
    }
    out
}

fn describe(tok: &Tok) -> String {
    match tok {
        Tok::Ident(s) => format!("`{s}`"),
        Tok::Number(n) => format!("`{n}`"),
        Tok::Placeholder(_) => "a placeholder".to_string(),
        Tok::Sym(s) => format!("`{s}`"),
        Tok::Eof => "the end of the file".to_string(),
    }
}
