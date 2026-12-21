//! Sequences: a log's contents, the combinators claims are written with, patterns, `match` as a
//! value, and pure definitions.
//!
//! A log's contents are its history of appends, which an observer can see (PRIN-9). The
//! composition ([`crate::compose::call`]) keeps each log's contents, and each process's messages
//! not yet sent, as sequence-valued state, written with internal names no spec can write:
//!
//! * the type `$List(E)`, a sequence of `E` (the prelude's `List`);
//! * `$nil`, `$snoc(l, x)` (`l` with `x` added at the end), `$tail(l)`, `$first(l)` (a maybe);
//! * `$view(l, K)`: the messages of `l` carried by the generated alternative `K`, unwrapped (one
//!   kind of message of a log carrying several); `$merge(l, K1, K2, ...)`: the messages of `l`
//!   carried by any of them, as they stand in `l` (two views of one log, in its one order).
//!
//! Claims about what has happened are ordinary combinators over sequences joined with `|>`
//! (`x |> f(a)` is `f(a, x)`), decided 2026-12-11; the names are the authority's, provisional:
//!
//! | surface | kernel |
//! |---|---|
//! | `filter(p)` | `List.filter` of the pattern as a computed predicate |
//! | `map(pattern -> v)` | `List.filter-map` of the arm (messages it does not match are left out) |
//! | `all-equal` | `List.all-equal` |
//! | `contains(p)` | `List.any` of the predicate |
//! | `all(p)` | `List.all` of the predicate: every message matches, its condition holding (2026-12-13) |
//! | `take-while(p)` | `List.take-while`: the prefix strictly before the first message `p` does not match (Haskell's `takeWhile`) |
//! | `not(p)` in a pattern | the opposite predicate (`not(entry(t, _, _, _) \| answered(t, _))`) |
//! | `distinct-by(pattern -> k)` | `List.distinct-by`: the first message for each key |
//! | `reduce(init, step)` | `List.reduce` (first message first); `step` is a definition given all but its last two arguments |
//! | `merge(l1, l2)` | rewritten by the composition to `$merge`, where both logs share one order |
//!
//! A pattern is `_` (anything), a name not yet bound (binds the value), a constructor applied to
//! patterns, alternatives `p1 | p2`, or any other expression (the value must equal it). A message
//! of a log carrying several kinds matches a pattern of one of its kinds. Every match compiles to
//! the sums' recursors, so the explorer runs it as it runs every other definition.

use crate::core::{self, Ex, E};
use crate::elab::{Elab, NoteKind, TypeKind};
use crate::error::ElabError;
use crate::expr::Cx;
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;
use allium_surface::ast::*;
use allium_surface::printer;
use std::collections::HashMap;

type R<T> = Result<T, ElabError>;

/// What a match builds where it matches, in the scope its pattern binds.
type Leaf<'e, 's> = dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex> + 'e;

/// What a case of a recursor builds, given the constructor and its fields.
type Branch<'e, 's> = dyn FnMut(&mut Elab<'s>, &mut Cx, &str, &[u32]) -> R<Ex> + 'e;

/// The combinators over sequences (2026-12-11; names provisional).
pub(crate) const COMBINATORS: &[&str] = &["filter", "map", "all-equal", "contains", "all", "take-while", "distinct-by", "reduce", "scan", "merge", "responds", "count", "take-before"];

/// `s |> take-before(x)` or `take-before(x, s)`: the sequence `s` (none if not written).
fn take_before_of<'e>(e: &'e Expr, x: &str) -> Option<Option<&'e Expr>> {
    let is_tb = |f: &Expr, args: &[Arg]| matches!(&f.kind, ExprKind::Name(n) if n == "take-before") && matches!(args.first().map(|a| &a.value.kind), Some(ExprKind::Name(n)) if n == x);
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } => match &right.kind {
            ExprKind::Apply { function, args } if is_tb(function, args) && args.len() == 1 => Some(Some(&**left)),
            _ => None,
        },
        ExprKind::Apply { function, args } if is_tb(function, args) => Some(args.get(1).map(|a| &a.value)),
        _ => None,
    }
}

fn is_wildcard(p: &Expr) -> bool {
    matches!(&p.kind, ExprKind::Name(n) if n == "_")
}

impl<'s> Elab<'s> {
    fn le(&self, cx: &Cx, span: Span, msg: impl Into<String>) -> ElabError {
        ElabError::at(span, Some(&cx.decl), msg)
    }

    /// `$List(E)`: the sequence type, for a log's contents.
    pub(crate) fn sequence_type(&mut self, cx: &mut Cx, t: &TypeExpr) -> Result<Ex, ()> {
        // The entry type: a name, or a type applied to types (`Answer(Custody)`, 2026-12-19).
        let entry = match t.args.as_slice() {
            [Expr { kind: ExprKind::Name(entry), span }] => TypeExpr::named(allium_surface::ast::Name { text: entry.clone(), span: *span }),
            [e] => match crate::elab::type_of_expr(e) {
                Some(ty) => ty,
                None => {
                    let decl = cx.decl.clone();
                    self.err(t.span, &decl, "internal error: a sequence type names one entry type");
                    return Err(());
                }
            },
            _ => {
                let decl = cx.decl.clone();
                self.err(t.span, &decl, "internal error: a sequence type names one entry type");
                return Err(());
            }
        };
        let et = self.type_expr(cx, &entry)?;
        Ok(core::app(core::cnst("List"), et))
    }

    /// The entry type of a sequence type, if it is one.
    fn entry_of(&mut self, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        (core::const_name(&head) == Some("List") && args.len() == 1).then(|| args[0].clone())
    }

    /// A sequence and the type of its messages.
    fn seq(&mut self, cx: &mut Cx, e: &Expr) -> R<(Ex, Ex)> {
        let (t, ty) = self.expr(cx, e)?;
        match self.entry_of(&ty) {
            Some(a) => Ok((t, a)),
            None => {
                let shown = self.render(&ty);
                Err(self.le(cx, e.span, format!("`{}` is {}, not a sequence (a log, or what a combinator makes of one)", printer::expr(e), crate::expr::shown_type(&shown))))
            }
        }
    }

    /// `T |> count` where `T` names a type (decided 2026-12-16: `count` is available only on a
    /// `Finite` type, after Lean's `Fintype`). An entity type is finite at every moment (its
    /// existing entities), and so is a sum whose alternatives carry nothing; a number type is not.
    /// Read as `finite-sum(T, _ -> 1)`. None where `e` names no type.
    fn count_of_type(&mut self, cx: &mut Cx, e: &Expr) -> Option<R<(Ex, Ex)>> {
        let ExprKind::Name(n) = &e.kind else { return None };
        if !self.is_unbound(cx, n) {
            return None;
        }
        let kind = self.types.get(n).cloned()?;
        let entity = self.members().iter().any(|m| matches!(m, Member::Entity(en) if &en.name.text == n));
        let enumeration = self.members().iter().any(|m| matches!(m, Member::Type(t) if &t.name.text == n && matches!(&t.definition, Some(TypeDef::Sum(alts)) if alts.iter().all(|a| a.payload.is_empty()))));
        // `Boolean` is a sum of two bare alternatives, `true | false`: finite as any enumeration.
        let kind = match kind {
            TypeKind::Truth => TypeKind::Const(core::prop()),
            k => k,
        };
        let enumeration = enumeration || n == "Boolean";
        match kind {
            TypeKind::Const(ty) if entity || enumeration => {
                let x = self.core.fresh_local("_", ty.clone());
                let one = self.core.lam(x, core::nat(1));
                Some(Ok((core::apps(core::cnst("finite-sum"), [ty, one]), core::cnst("Nat"))))
            }
            _ => Some(Err(self.le(cx, e.span, format!(
                "`{n} |> count`: `count` needs a finite collection, and `{n}` is not known to be finite (decided 2026-12-16: `Finite` is a library contract; an entity type is finite, its entities existing at each moment, and so is a sum whose alternatives carry nothing; `Natural` is not). Count a finite collection instead: an entity type, a log, or one of them filtered"
            )))),
        }
    }

    /// `a ++ b` (2026-12-12, provisional): `a` followed by every message of `b`, two sequences of
    /// one kind of message.
    pub(crate) fn concat(&mut self, cx: &mut Cx, e: &Expr, l: &Expr, r: &Expr) -> R<(Ex, Ex)> {
        let (lt, a) = self.seq(cx, l)?;
        let (rt, b) = self.seq(cx, r)?;
        if !self.core.unify(&a, &b) {
            let (sa, sb) = (self.render(&a), self.render(&b));
            return Err(self.le(cx, e.span, format!(
                "`{}` joins a sequence of {} to one of {}: both sides of `++` carry one kind of message",
                printer::expr(e),
                crate::expr::shown_type(&sa),
                crate::expr::shown_type(&sb)
            )));
        }
        let a = self.core.zonk(&a);
        Ok((core::apps(core::cnst("List.concat"), [a.clone(), lt, rt]), core::app(core::cnst("List"), a)))
    }

    /// The internal operations on sequences: `$nil`, `$snoc(l, x)`, `$tail(l)`, `$first(l)`,
    /// `$view(l, K)`, `$merge(l, K1, ...)`.
    pub(crate) fn sequence_op(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> R<(Ex, Ex)> {
        match (x, args) {
            ("$nil", []) => {
                let a = self.core.new_meta(core::type0(), "what an empty sequence holds");
                Ok((core::app(core::cnst("List.nil"), a.clone()), core::app(core::cnst("List"), a)))
            }
            ("$snoc", [l, v]) => {
                let (lt, a) = self.seq(cx, l)?;
                // The entry is elaborated against the sequence's entry type, so an alternative two
                // sums share (`acknowledged` of `Answer(Custody)` and of `Answer(Escalation)`) is
                // read as the one the queue carries.
                let vt = self.expr_at(cx, v, &a)?;
                Ok((core::apps(core::cnst("List.snoc"), [a.clone(), lt, vt]), core::app(core::cnst("List"), a)))
            }
            // `$typed(v, T)`: a value given for a parameter of type `T` (the composition's, never
            // written). A constructor is resolved by that type (S-7; scoping stock-take SC-4): a
            // value `none` where a sum declaring its own `none` is expected is that sum's.
            ("$typed", [v, t]) => {
                let ExprKind::Name(tn) = &t.kind else { return self.expr(cx, v) };
                let n = self.errors.len();
                let Ok(ty) = self.type_expr(cx, &TypeExpr::named(allium_surface::ast::Name { text: tn.clone(), span: t.span })) else {
                    return Err(self.take_error(n, cx, t.span));
                };
                let w = self.core.whnf(&ty);
                if let (ExprKind::Name(c), Some(ind)) = (&v.kind, core::const_name(&w).map(str::to_string)) {
                    if let Some((_, kname)) = self.shared_ctor(c, &ind) {
                        return Ok((core::cnst(&kname), ty));
                    }
                }
                let (vt, vty) = self.expr(cx, v)?;
                let vt = self.coerce(cx, vt, &vty, &ty, v.span, v)?;
                Ok((vt, ty))
            }
            ("$tail", [l]) => {
                let (lt, a) = self.seq(cx, l)?;
                Ok((core::apps(core::cnst("List.tail"), [a.clone(), lt]), core::app(core::cnst("List"), a)))
            }
            // `$waiting(trigger, outcomes, within(frame, n), s)`: an obligation of a response read
            // along `s` is waiting (2026-12-13; what the search for a loop reads).
            ("$waiting", [t, o, w, v]) => {
                let (lt, a) = self.seq(cx, v)?;
                let (t, o, f, n) = self.response_parts(cx, t, o, w, v, &a)?;
                Ok((core::apps(core::cnst("List.waiting"), [a, t, o, f, n, lt]), core::prop()))
            }
            // `$within(waiting, elapsed, n)`: while the obligation waits, its frame has advanced
            // fewer than `n` times; `$advance(elapsed, before, after, m0, m1, n)`: how far after a
            // step; `$measure(frame)`: a log's length, or a count as it is (2026-12-13).
            ("$within", [w, e1, n]) => {
                let w = self.test(cx, w)?;
                let e1 = self.natural(cx, e1)?;
                let n = self.natural(cx, n)?;
                Ok((core::apps(core::cnst("Response.within"), [w, e1, n]), core::prop()))
            }
            // A frame that is the view itself, whose every outcome is one of its events (B1): while
            // the obligation waits, fewer than `n` advances, as the answer must be one of them.
            ("$within-view", [w, e1, n]) => {
                let w = self.test(cx, w)?;
                let e1 = self.natural(cx, e1)?;
                let n = self.natural(cx, n)?;
                Ok((core::apps(core::cnst("Response.within-view"), [w, e1, n]), core::prop()))
            }
            ("$advance", [e1, b, a, m0, m1, n]) => {
                let e1 = self.natural(cx, e1)?;
                let (b, a) = (self.test(cx, b)?, self.test(cx, a)?);
                let (m0, m1) = (self.natural(cx, m0)?, self.natural(cx, m1)?);
                let n = self.natural(cx, n)?;
                Ok((core::apps(core::cnst("Response.advance"), [e1, b, a, m0, m1, n]), core::cnst("Nat")))
            }
            ("$measure", [m]) => {
                let (t, ty) = self.expr(cx, m)?;
                if let Some(a) = self.entry_of(&ty) {
                    return Ok((core::apps(core::cnst("List.length"), [a, t]), core::cnst("Nat")));
                }
                let t = self.coerce(cx, t, &ty, &core::cnst("Nat"), m.span, m)?;
                Ok((t, core::cnst("Nat")))
            }
            ("$length", [l]) => {
                let (lt, a) = self.seq(cx, l)?;
                Ok((core::apps(core::cnst("List.length"), [a, lt]), core::cnst("Nat")))
            }
            // `$has(l, x)`, `$remove-first(l, x)`, `$cons(x, l)` (2026-12-14): a queue's messages by
            // content, for the tool's model of loss and redelivery.
            ("$has", [l, v]) | ("$remove-first", [l, v]) => {
                let (lt, a) = self.seq(cx, l)?;
                let (vt, vty) = self.expr(cx, v)?;
                let vt = self.coerce(cx, vt, &vty, &a, v.span, v)?;
                let a = self.core.zonk(&a);
                let d = self.decider(cx, &a, e.span)?;
                if x == "$has" {
                    let has = core::apps(core::cnst("List.has"), [a, d, vt, lt]);
                    return Ok((core::apps(core::cnst("Eq"), [core::cnst("Bool"), has, core::cnst("Bool.true")]), core::prop()));
                }
                Ok((core::apps(core::cnst("List.remove-first"), [a.clone(), d, vt, lt]), core::app(core::cnst("List"), a)))
            }
            ("$cons", [v, l]) => {
                let (lt, a) = self.seq(cx, l)?;
                let (vt, vty) = self.expr(cx, v)?;
                let vt = self.coerce(cx, vt, &vty, &a, v.span, v)?;
                Ok((core::apps(core::cnst("List.cons"), [a.clone(), vt, lt]), core::app(core::cnst("List"), a)))
            }
            ("$first", [l]) => {
                let (lt, a) = self.seq(cx, l)?;
                Ok((core::apps(core::cnst("List.first"), [a.clone(), lt]), core::app(core::cnst("Maybe"), a)))
            }
            ("$view", [l, k]) => {
                let (lt, a) = self.seq(cx, l)?;
                let span = k.span;
                let m = Expr { kind: ExprKind::Name("$m".into()), span };
                let pattern = Expr { kind: ExprKind::Apply { function: Box::new((*k).clone()), args: vec![Arg { label: None, value: m.clone() }] }, span };
                let (f, b) = self.arm_fn(cx, &pattern, &m, &a)?;
                Ok((core::apps(core::cnst("List.filter-map"), [a, b.clone(), f, lt]), core::app(core::cnst("List"), b)))
            }
            ("$merge", [l, kinds @ ..]) if !kinds.is_empty() => {
                let (lt, a) = self.seq(cx, l)?;
                let alts = kinds
                    .iter()
                    .map(|k| Expr {
                        kind: ExprKind::Apply { function: Box::new((*k).clone()), args: vec![Arg { label: None, value: Expr { kind: ExprKind::Name("_".into()), span: k.span } }] },
                        span: k.span,
                    })
                    .collect();
                let p = self.predicate(cx, &Expr { kind: ExprKind::Choice(alts), span: e.span }, &a)?;
                Ok((core::apps(core::cnst("List.filter"), [a.clone(), p, lt]), core::app(core::cnst("List"), a)))
            }
            _ => Err(self.le(cx, e.span, format!("internal error: unknown sequence operation `{x}`"))),
        }
    }

    /// A number: a count, a measure of a frame.
    fn natural(&mut self, cx: &mut Cx, e: &Expr) -> R<Ex> {
        let (t, ty) = self.expr(cx, e)?;
        self.coerce(cx, t, &ty, &core::cnst("Nat"), e.span, e)
    }

    /// Written as a pattern of messages: `_`, a name, a constructor applied to patterns, or
    /// alternatives of these; not a condition (a comparison, a connective, a combinator).
    pub(crate) fn pattern_like(&self, p: &Expr) -> bool {
        match &p.kind {
            ExprKind::Name(_) | ExprKind::Number(_) | ExprKind::Placeholder(_) => true,
            ExprKind::Choice(xs) => xs.iter().all(|x| self.pattern_like(x)),
            ExprKind::Binary { op: BinaryOp::Or, left, right } => self.pattern_like(left) && self.pattern_like(right),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(n) => self.pattern_ctor(n).is_some() && args.iter().all(|a| self.pattern_like(&a.value)),
                _ => false,
            },
            ExprKind::ArmFn { pattern, .. } => self.pattern_like(pattern),
            _ => false,
        }
    }

    /// The parts of a response read along one view (sequence `view` of `a`): the trigger, the
    /// outcomes and the frame as computed predicates on its messages, and the bound. The frame
    /// is `_` or the view itself (every message advances it) or a pattern of its messages (each
    /// one that matches does): a frame counted outside the view has no order with it here.
    fn response_parts(&mut self, cx: &mut Cx, trigger: &Expr, outcomes: &Expr, bound: &Expr, view: &Expr, a: &Ex) -> R<(Ex, Ex, Ex, Ex)> {
        let (frame, n) = self.within(cx, bound)?;
        // `within(view |> filter(p), n)`: the messages of the view matching `p`.
        let frame = match &frame.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } if printer::expr(left) == printer::expr(view) && head_of(right) == Some("filter") => match &right.kind {
                ExprKind::Apply { args, .. } if args.len() == 1 => &args[0].value,
                _ => frame,
            },
            _ => frame,
        };
        let t = self.predicate(cx, trigger, a)?;
        let o = self.predicate(cx, outcomes, a)?;
        let every = is_wildcard(frame) || printer::expr(frame) == printer::expr(view) || (matches!(&frame.kind, ExprKind::Apply { function, args } if head_of(frame) == Some("emitted") && args.len() == 1 && matches!(&function.kind, ExprKind::Name(_)) && printer::expr(&args[0].value) == printer::expr(view)));
        let f = if every {
            let x = self.core.fresh_local("m", a.clone());
            self.core.lam(x, core::cnst("Bool.true"))
        } else if self.pattern_like(frame) && head_of(predicate_pattern(frame)).is_some_and(|h| self.pattern_ctor(h).is_some()) {
            self.predicate(cx, frame, a)?
        } else {
            return Err(self.le(cx, frame.span, format!(
                "the frame `{}` is not the view `{}`, `_`, or a pattern of its messages: a frame counted outside the view has no order with its messages here (PRIN-8). Count it in the view (a pattern of its messages, or a log merged with it in one order), or state the trigger as a condition, `responds(emitted(requests) |> contains(r), outcomes, within(frame, n))`, so the composition keeps how far the frame has advanced",
                printer::expr(frame),
                printer::expr(view)
            )));
        };
        Ok((t, o, f, n))
    }

    /// `within(frame, n)`: the frame and the bound, a count of the frame's own advances.
    pub(crate) fn within<'e>(&mut self, cx: &mut Cx, bound: &'e Expr) -> R<(&'e Expr, Ex)> {
        let usage = "the bound of a response is `within(frame, n)`: `n` advances of a named frame (a log's postings, a pattern of the view's messages, a count, a clock's readings; PRIN-8)";
        let ExprKind::Apply { function, args } = &bound.kind else {
            return Err(self.le(cx, bound.span, format!("`{}`: {usage}", printer::expr(bound))));
        };
        if head_of(bound) != Some("within") || args.len() != 2 || !matches!(&function.kind, ExprKind::Name(_)) {
            return Err(self.le(cx, bound.span, format!("`{}`: {usage}", printer::expr(bound))));
        }
        let n = &args[1].value;
        if let ExprKind::Quantity { value, unit } = &n.kind {
            return Err(self.le(cx, n.span, format!(
                "`{value} {unit}`: a bound counts the frame's own advances, a number with no unit (a clock's readings are counted in its own ticks, PRIN-8)"
            )));
        }
        let n = self.natural(cx, n)?;
        Ok((&args[0].value, n))
    }

    /// Is `x` a combinator here (not a name the spec declares or binds)?
    pub(crate) fn is_combinator(&self, cx: &Cx, x: &str) -> bool {
        COMBINATORS.contains(&x) && self.is_unbound(cx, x) && self.definition(x).is_none()
    }

    /// A combinator applied to its arguments; the sequence comes last (`s |> filter(p)` is
    /// `filter(p, s)`).
    pub(crate) fn combinator(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> R<(Ex, Ex)> {
        let usage = match x {
            "filter" => "`s |> filter(pattern)`",
            "map" => "`s |> map(pattern -> value)`",
            "all-equal" => "`s |> all-equal`",
            "contains" => "`s |> contains(pattern)`",
            "all" => "`s |> all(pattern)`",
            "take-while" => "`s |> take-while(pattern)`",
            "distinct-by" => "`s |> distinct-by(pattern -> key)`",
            "reduce" => "`s |> reduce(start, step)`",
            "scan" => "`s |> scan(start, step)`",
            "responds" => "`s |> responds(trigger, outcomes, within(frame, n))`",
            "count" => "`s |> count`",
            "take-before" => "`s |> take-before(e)`, inside `all(e -> ...)` over `s` or `s` filtered",
            _ => "`merge(log1, log2)`",
        };
        let want = match x {
            "all-equal" | "count" => 1,
            "reduce" | "scan" => 3,
            "responds" => 4,
            _ => 2,
        };
        if args.len() != want {
            return Err(self.le(cx, e.span, format!("`{x}` is written {usage}")));
        }
        if x == "merge" {
            return Err(self.le(cx, e.span, "`merge` combines sequences that share one order (PRIN-8): the views of one component's own events, read where a component satisfies the contract that merges them"));
        }
        // `take-before(e)` (2026-12-13) reads the part of a sequence strictly before one of its
        // events; it is read inside `all(e -> ...)`, which hands out the events (below).
        if x == "take-before" {
            return Err(self.le(cx, e.span, format!("`{}`: `take-before(e)` is read inside `s |> all(e -> ...)`, where `e` is an event of `s` (or of `s` filtered) and the sequence before it is `s`'s own", printer::expr(e))));
        }
        // `Payment |> count` (decided 2026-12-16, `Finite`): the values of a finite type.
        if x == "count" {
            if let Some(r) = self.count_of_type(cx, args[0]) {
                return r;
            }
        }
        let (l, a) = self.seq(cx, args[want - 1])?;
        let list = |t: &Ex| core::app(core::cnst("List"), t.clone());
        match x {
            "filter" | "take-while" => {
                let p = self.predicate(cx, args[0], &a)?;
                let k = if x == "filter" { "List.filter" } else { "List.take-while" };
                Ok((core::apps(core::cnst(k), [a.clone(), p, l]), list(&a)))
            }
            // `count` (2026-12-14: a library terminal): how many messages.
            "count" => Ok((core::apps(core::cnst("List.length"), [a, l]), core::cnst("Nat"))),
            // `all(e -> ... take-before(e) ...)`: each event with the part of its sequence before it.
            "all" if self.uses_take_before(args[0]) => self.all_with_before(cx, e, args[0], args[1]),
            // `contains(p)`: some message matches; `all(p)` (2026-12-13, provisional): every message
            // matches, and a condition given with the pattern holds of it (`all(b -> b >= 0)`).
            "contains" | "all" => {
                let p = self.predicate(cx, args[0], &a)?;
                let y = self.core.fresh_local("m", a.clone());
                let holds = core::apps(core::cnst("Eq"), [core::cnst("Bool"), core::app(p, core::local(y)), core::cnst("Bool.true")]);
                let q = self.core.lam(y, holds);
                let k = if x == "contains" { "List.any" } else { "List.all" };
                Ok((core::apps(core::cnst(k), [a, q, l]), core::prop()))
            }
            "all-equal" => Ok((core::apps(core::cnst("List.all-equal"), [a, l]), core::prop())),
            // `distinct-by(id)` (2026-12-12, `id` provisional): one entry per event identity
            // (PRIN-10). Every entry of a log's contents is one append event, and every
            // combinator keeps one entry per event, so where no relay re-appends an identity it
            // already holds, no two entries share one: the sequence is kept as it is.
            "distinct-by" if matches!(&args[0].kind, ExprKind::Name(n) if n == "id" && self.is_unbound(cx, n)) => {
                // Over a relayed log's contents, a relay may append one identity twice; over
                // its distinct contents (kept by the composition) redeliveries are already left
                // out, exactly.
                let read = crate::compose::names_of(args[1]);
                let relayed: Vec<String> = self
                    .info
                    .map(|c| c.logs.iter().filter(|g| g.views.iter().any(|(_, _, o)| o.is_some()) && read.contains(&g.contents)).map(|g| g.name.clone()).collect())
                    .unwrap_or_default();
                if !relayed.is_empty() {
                    return Err(self.le(cx, args[0].span, format!(
                        "`distinct-by(id)` over a log a relay appends to ({}) is supported only directly over a view of the log, through `filter`, `map` or `take-while`: the relay may append one identity twice, and the tool keeps the log's distinct contents for that case",
                        relayed.join(", ")
                    )));
                }
                self.note(NoteKind::Assumed, args[0].span, format!(
                    "{}: `distinct-by(id)` keeps every entry: each entry of a log's contents is one append event with its own identity (PRIN-10), no relay re-appends one here, and every combinator keeps one entry per event",
                    cx.decl
                ));
                Ok((l, list(&a)))
            }
            "map" | "distinct-by" => {
                let ExprKind::ArmFn { pattern, body } = &args[0].kind else {
                    return Err(self.le(cx, args[0].span, format!("`{x}` takes a match arm used as a function: {usage}")));
                };
                if !self.irrefutable(pattern, &a) && !filtered_by_shape(args[1], pattern) {
                    // Functions are total (decided 2026-12-16, core forms Q6): a partial arm would
                    // silently drop the messages it does not match. A pattern function is allowed
                    // while it covers every case of its type (decided 2026-12-18, cold review
                    // Q11): adding a constructor makes it an error naming the case left out.
                    let p = printer::expr(pattern);
                    let missing = self.uncovered(pattern, &a);
                    let naming = if missing.is_empty() { String::new() } else { format!(" (not covered: {})", missing.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")) };
                    return Err(self.le(cx, args[0].span, format!(
                        "`{x}({})`: the arm `{p} -> ...` does not match every message it may be given{naming}, and `{x}` would drop the rest unseen (decided 2026-12-16, core forms Q6: functions are total; 2026-12-18, Q11: a pattern function only while exhaustive). \
                         Filter first, then {x}: `s |> filter(m -> match m {} -> true _ -> false end) |> {x}({})`, or cover every case: `{x}(m -> match m {p} -> ... _ -> ... end)`",
                        printer::expr(args[0]),
                        printer::expr(&wildcards(pattern)),
                        printer::expr(args[0])
                    )));
                }
                self.note_partial_arm(cx, pattern, &a, args[0]);
                let (f, b) = self.arm_fn(cx, pattern, body, &a)?;
                if x == "map" {
                    return Ok((core::apps(core::cnst("List.filter-map"), [a, b.clone(), f, l]), list(&b)));
                }
                let b = self.core.zonk(&b);
                let dec = self.decider(cx, &b, args[0].span)?;
                Ok((core::apps(core::cnst("List.distinct-by"), [a.clone(), b, dec, f, l]), list(&a)))
            }
            "reduce" => self.reduce(cx, args[0], args[1], l, a),
            // `s |> responds(trigger, outcomes, within(frame, n))` (2026-12-13, provisional): a
            // bounded response read along one view. A condition in place of the trigger is
            // rewritten by the composition, which keeps how far the frame has advanced.
            "responds" => {
                if !self.pattern_like(args[0]) {
                    return Err(self.le(cx, args[0].span, format!(
                        "`{}` is a condition, not a pattern of the messages of `{}`: a response whose obligation starts when a condition becomes true is read by the composition of a deployed design (a component's or a contract's guarantee); here, write the trigger as a pattern of the view's messages",
                        printer::expr(args[0]),
                        printer::expr(args[3])
                    )));
                }
                let (t, o, f, n) = self.response_parts(cx, args[0], args[1], args[2], args[3], &a)?;
                Ok((core::apps(core::cnst("List.responds"), [a, t, o, f, n, l]), core::prop()))
            }
            // `scan(start, step)` (2026-12-12, provisional): the running value after each message,
            // in order, not the start value itself (for the authority: Haskell's and F#'s `scan`
            // begin with it).
            "scan" => {
                let (t, b) = self.reduce(cx, args[0], args[1], l, a)?;
                let (_, xs) = core::spine(&t);
                Ok((core::apps(core::cnst("List.scan"), xs), list(&b)))
            }
            _ => unreachable!(),
        }
    }

    /// Does `e -> body` read `take-before(e)`?
    fn uses_take_before(&self, f: &Expr) -> bool {
        let ExprKind::ArmFn { pattern, body } = &f.kind else { return false };
        let ExprKind::Name(x) = &pattern.kind else { return false };
        fn walk(e: &Expr, x: &str) -> bool {
            take_before_of(e, x).is_some() || e.children().into_iter().any(|c| walk(c, x))
        }
        walk(body, x)
    }

    /// `s |> filter(p1) ... |> all(e -> body)` where `body` reads `s |> take-before(e)` (2026-12-13,
    /// "before this event", by identity): every event of `s` the filters keep, with the part of `s`
    /// strictly before it. An event's identity is its position in `s`, which filters keep, so the
    /// part before it is `s`'s own prefix (`List.all-prefix`). A `take-before(e)` of any other
    /// sequence is refused: across sequences it needs `merge`, so a shared order (PRIN-8).
    fn all_with_before(&mut self, cx: &mut Cx, e: &Expr, f: &Expr, source: &Expr) -> R<(Ex, Ex)> {
        let ExprKind::ArmFn { pattern, body } = &f.kind else { unreachable!() };
        let ExprKind::Name(x) = &pattern.kind else { unreachable!() };
        // The filters between the root sequence and `all`.
        let mut pats: Vec<&Expr> = Vec::new();
        let mut root = source;
        loop {
            match &root.kind {
                ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "filter" && self.is_combinator(cx, n)) && args.len() == 2 => {
                    pats.push(&args[0].value);
                    root = &args[1].value;
                }
                ExprKind::Binary { op: BinaryOp::Pipe, left, right } => match &right.kind {
                    ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "filter" && self.is_combinator(cx, n)) && args.len() == 1 => {
                        pats.push(&args[0].value);
                        root = left;
                    }
                    _ => break,
                },
                _ => break,
            }
        }
        let shown_root = printer::expr(root);
        // Every `take-before(x, s)` in the body: `s` must be the root.
        let before_name = format!("$before-{x}");
        let mut wrong: Option<String> = None;
        fn rewrite(e: &Expr, x: &str, root: &str, name: &str, wrong: &mut Option<String>) -> Expr {
            if let Some(of) = take_before_of(e, x) {
                let of = of.map(printer::expr).unwrap_or_default();
                if of != root {
                    wrong.get_or_insert(of);
                }
                return Expr { kind: ExprKind::Name(name.to_string()), span: e.span };
            }
            e.map_children(&mut |c| rewrite(c, x, root, name, wrong))
        }
        let body = rewrite(body, x, &shown_root, &before_name, &mut wrong);
        if let Some(of) = wrong {
            return Err(self.le(cx, e.span, format!(
                "`take-before({x})` of `{of}`: `{x}` is an event of `{shown_root}`, so the part before it is read in `{shown_root}`'s own order; in another sequence it needs `merge`, so a shared order (PRIN-8)"
            )));
        }
        let (l, a) = self.seq(cx, root)?;
        let list = core::app(core::cnst("List"), a.clone());
        let before = self.core.fresh_local("before", list);
        let mark = cx.locals.len();
        cx.locals.push((before_name, before));
        let arm = Expr { kind: ExprKind::ArmFn { pattern: pattern.clone(), body: Box::new(body) }, span: f.span };
        let p = self.predicate(cx, &arm, &a);
        cx.locals.truncate(mark);
        let p = p?;
        let mut keep = Vec::new();
        for q in pats {
            keep.push(self.predicate(cx, q, &a)?);
        }
        let y = self.core.fresh_local("m", a.clone());
        let mut kept = core::cnst("Bool.true");
        for k in keep {
            kept = core::apps(core::cnst("Bool.and"), [kept, core::app(k, core::local(y))]);
        }
        let holds = core::apps(core::cnst("Bool.or"), [core::app(core::cnst("Bool.not"), kept), core::app(p, core::local(y))]);
        let prop = core::apps(core::cnst("Eq"), [core::cnst("Bool"), holds, core::cnst("Bool.true")]);
        let q = self.core.lams(&[before, y], prop);
        Ok((core::apps(core::cnst("List.all-prefix"), [a, q, l]), core::prop()))
    }

    /// A decision of equality for a type: its `T.decide` (a world assumption, reported).
    fn decider(&mut self, cx: &Cx, ty: &Ex, span: Span) -> R<Ex> {
        let decl = cx.decl.clone();
        self.decide_axiom(ty, span, &decl).ok_or_else(|| self.le(cx, span, "cannot decide equality of these values"))
    }

    /// `reduce(start, step)` over `l`: `step` is a definition given all but its last two
    /// arguments, the running value and the message.
    fn reduce(&mut self, cx: &mut Cx, init: &Expr, step: &Expr, l: Ex, a: Ex) -> R<(Ex, Ex)> {
        // `(n, _) -> n + 1` (2026-12-12, provisional): a function of the running value and the
        // message, written in place.
        if let ExprKind::ArmFn { pattern, body } = &step.kind {
            return self.reduce_with(cx, init, step, pattern, body, l, a);
        }
        let (dname, given): (&str, Vec<&Expr>) = match &step.kind {
            ExprKind::Name(n) => (n.as_str(), Vec::new()),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(n) => (n.as_str(), args.iter().map(|a| &a.value).collect()),
                _ => ("", Vec::new()),
            },
            _ => ("", Vec::new()),
        };
        let shape = "the step of `reduce` is a definition given all but its last two arguments, the running value and the message (`reduce(start, step(x))` where `def step(x, acc, m) : T = ...`, or `def step(x) = (acc, m) -> ...`)";
        let Some(d) = self.definition(dname) else {
            return Err(self.le(cx, step.span, shape));
        };
        // `def step(w) = (a : Window, e : Event(Request)) -> ...` (2026-12-15): a definition whose
        // value is a function of the running value and the message reads as one with those two
        // parameters last.
        let curried = (d.params.len() == given.len()).then(|| function_valued(d)).flatten();
        let d: &Definition = curried.as_ref().unwrap_or(d);
        if d.params.len() != given.len() + 2 {
            return Err(self.le(cx, step.span, format!("`{dname}` takes {} argument(s): {shape}", d.params.len())));
        }
        let mut terms = Vec::new();
        for g in &given {
            let (t, ty) = self.expr(cx, g)?;
            terms.push((t, ty, (*g).clone()));
        }
        let b = self.core.new_meta(core::type0(), "the running value of `reduce`");
        let acc = self.core.fresh_local("acc", b.clone());
        let m = self.core.fresh_local("m", a.clone());
        let p = &d.params;
        terms.push((core::local(acc), b.clone(), Expr { kind: ExprKind::Name(p[p.len() - 2].name.text.clone()), span: step.span }));
        terms.push((core::local(m), a.clone(), Expr { kind: ExprKind::Name(p[p.len() - 1].name.text.clone()), span: step.span }));
        let (body, rty) = self.apply_definition(cx, step, d, terms)?;
        if !self.core.unify(&b, &rty) {
            let shown = self.render(&rty);
            return Err(self.le(cx, step.span, format!("the running value of `reduce` is the step's result, {}, so its parameter for it must be too", crate::expr::shown_type(&shown))));
        }
        let bz = self.core.zonk(&b);
        self.core.set_local_type(acc, bz.clone());
        let f = self.core.lams(&[acc, m], self.core.zonk(&body));
        let (it, ity) = self.expr(cx, init)?;
        let it = self.coerce(cx, it, &ity, &bz, init.span, init)?;
        Ok((core::apps(core::cnst("List.reduce"), [a, bz.clone(), it, f, l]), bz))
    }

    /// `reduce(start, (acc, pattern) -> body)`: the running value is named by the first
    /// parameter; the message is matched against the second. A message the pattern does not
    /// match leaves the running value as it was (said in a note).
    #[allow(clippy::too_many_arguments)]
    fn reduce_with(&mut self, cx: &mut Cx, init: &Expr, step: &Expr, pattern: &Expr, body: &Expr, l: Ex, a: Ex) -> R<(Ex, Ex)> {
        let shape = "the step of `reduce` written in place takes the running value and the message: `(n, _) -> n + 1`";
        let ExprKind::Tuple(ps) = &pattern.kind else {
            return Err(self.le(cx, step.span, shape));
        };
        let [accp, msgp] = ps.as_slice() else {
            return Err(self.le(cx, step.span, shape));
        };
        let acc_name = match &accp.kind {
            ExprKind::Name(n) if n == "_" || self.is_unbound(cx, n) => n.clone(),
            _ => return Err(self.le(cx, accp.span, format!("{shape}; the running value is named by a name not otherwise bound, found `{}`", printer::expr(accp)))),
        };
        // The running value has the start value's type.
        let (it, ity) = self.expr(cx, init)?;
        let b = self.core.zonk(&ity);
        let acc = self.core.fresh_local(if acc_name == "_" { "acc" } else { &acc_name }, b.clone());
        let m = self.core.fresh_local("m", a.clone());
        self.note_partial_arm(cx, msgp, &a, step);
        let mark = cx.locals.len();
        if acc_name != "_" {
            cx.locals.push((acc_name.clone(), acc));
        }
        let bb = b.clone();
        let unchanged = core::local(acc);
        let r = self.select_match(cx, core::local(m), a.clone(), msgp, &b, Some(&unchanged), &mut |this, cx| {
            let (t, ty) = this.expr(cx, body)?;
            this.coerce(cx, t, &ty, &bb, body.span, body)
        });
        cx.locals.truncate(mark);
        let r = r?;
        let bz = self.core.zonk(&b);
        let f = self.core.lams(&[acc, m], self.core.zonk(&r));
        Ok((core::apps(core::cnst("List.reduce"), [a, bz.clone(), it, f, l]), bz))
    }

    // ---- Definitions ----------------------------------------------------------------------

    /// The pure definition `x` of the component, if there is one.
    pub(crate) fn definition(&self, x: &str) -> Option<&'s Definition> {
        self.members().iter().find_map(|m| match m {
            Member::Definition(d) if d.name.text == x => Some(d),
            _ => None,
        })
    }

    /// A definition applied to all of its arguments: its body, elaborated with only its
    /// parameters in scope (no state: it is pure), the arguments put in place of them.
    pub(crate) fn apply_definition(&mut self, cx: &Cx, at: &Expr, d: &Definition, args: Vec<(Ex, Ex, Expr)>) -> R<(Ex, Ex)> {
        let name = d.name.text.clone();
        if args.len() != d.params.len() {
            return Err(self.le(cx, at.span, format!(
                "`{name}` takes {} argument(s), found {}; given fewer it is a function, which only `reduce` takes, as its step",
                d.params.len(),
                args.len()
            )));
        }
        if self.def_stack.contains(&name) {
            return Err(self.le(cx, at.span, format!("`{name}` refers to itself; a definition is not yet recursive")));
        }
        let mut dcx = Cx::new(&format!("definition `{name}`"));
        let mut map = HashMap::new();
        for (p, (t, ty, src)) in d.params.iter().zip(args) {
            let pty = match &p.ty {
                Some(te) => {
                    let n = self.errors.len();
                    match self.type_expr(&mut dcx, te) {
                        Ok(t) => t,
                        Err(()) => return Err(self.take_error(n, cx, at.span)),
                    }
                }
                None => ty.clone(),
            };
            let t = self.coerce(cx, t, &ty, &pty, src.span, &src)?;
            // A truth-value parameter: its argument computed where it is written, for a `match`
            // on the parameter in the body. Where it does not compute, the match says so.
            if p.ty.as_ref().is_some_and(|te| te.name.text == "Boolean" && !te.maybe) {
                let n = self.errors.len();
                if let Ok(b) = self.test(&mut cx.clone(), &src) {
                    dcx.truths.push((p.name.text.clone(), b));
                }
                self.errors.truncate(n);
            }
            let x = self.core.fresh_local(&p.name.text, pty);
            dcx.locals.push((p.name.text.clone(), x));
            map.insert(x, t);
        }
        self.def_stack.push(name.clone());
        let r = (|| -> R<(Ex, Ex)> {
            let (bt, bty) = self.expr(&mut dcx, &d.body)?;
            match &d.result {
                ResultType::Type(te) => {
                    let n = self.errors.len();
                    let rty = match self.type_expr(&mut dcx, te) {
                        Ok(t) => t,
                        Err(()) => return Err(self.take_error(n, &dcx, d.span)),
                    };
                    let bt = self.coerce(&dcx, bt, &bty, &rty, d.body.span, &d.body)?;
                    Ok((bt, rty))
                }
                ResultType::Placeholder(t) => Err(self.le(&dcx, d.span, format!("the result type of `{name}` is a placeholder (<placeholder: {t}>)"))),
                ResultType::Omitted => Ok((bt, bty)),
            }
        })();
        self.def_stack.pop();
        let (bt, rty) = r?;
        let bt = self.core.zonk(&bt);
        let rty = self.core.zonk(&rty);
        Ok((self.core.replace_locals(&bt, &map), self.core.replace_locals(&rty, &map)))
    }

    /// The first error reported since there were `n`, taken back to be returned.
    fn take_error(&mut self, n: usize, cx: &Cx, span: Span) -> ElabError {
        let first = self.errors.drain(n..).next();
        first.unwrap_or_else(|| self.le(cx, span, "internal error: a type that could not be elaborated, with no reason given"))
    }

    // ---- Patterns -------------------------------------------------------------------------

    /// A pattern as a computed predicate on `a`: `λ m. true where it matches, else false`.
    fn predicate(&mut self, cx: &mut Cx, pat: &Expr, a: &Ex) -> R<Ex> {
        let x = self.core.fresh_local("m", a.clone());
        let mark = cx.locals.len();
        // `filter(acked(t) -> account(t) = a)` (2026-12-12): a match arm giving a truth value
        // keeps the messages its pattern matches and its condition holds for.
        // `not(pay(x) -> x == p)`: the opposite of the predicate.
        if let ExprKind::Not(inner) = &pat.kind {
            if let ExprKind::ArmFn { pattern, body } = &inner.kind {
                let body = (**body).clone();
                let r = self.select_match(cx, core::local(x), a.clone(), pattern, &core::cnst("Bool"), Some(&core::cnst("Bool.false")), &mut |this, cx| this.test(cx, &body));
                cx.locals.truncate(mark);
                return Ok(self.core.lam(x, core::app(core::cnst("Bool.not"), r?)));
            }
        }
        if let ExprKind::ArmFn { pattern, body } = &pat.kind {
            let body = (**body).clone();
            // `d -> d.p == p`, `d` a message of a sum of one alternative: taken apart, as the
            // pattern `debited(x, _, _) -> x == p` takes it, so both are one term.
            if let Some(r) = self.whole_then_fields(cx, x, a, pattern, &body) {
                cx.locals.truncate(mark);
                return Ok(self.core.lam(x, r?));
            }
            let r = self.select_match(cx, core::local(x), a.clone(), pattern, &core::cnst("Bool"), Some(&core::cnst("Bool.false")), &mut |this, cx| this.test(cx, &body));
            cx.locals.truncate(mark);
            return Ok(self.core.lam(x, r?));
        }
        // `filter(is-left)`, `is-left` a definition: as a pattern, a bare name binds the message and
        // matches every one, which would keep everything silently. Names are never shadowed.
        // The same for any name already in scope that is not an alternative (a given, a state,
        // a parameter: `filter(limit)`, Rattle's `Some LIMIT`, 2026-12-19).
        if let ExprKind::Name(n) = &pat.kind {
            let alternative = self.ctors.contains_key(n.as_str()) || self.shared.contains_key(n.as_str()) || matches!(n.as_str(), "some" | "none" | "true" | "false");
            let what = if self.definition(n).is_some() { Some("a definition") } else if !alternative && !self.is_unbound(cx, n) { Some("something already in scope") } else { None };
            if let (true, Some(what)) = (n != "_", what) {
                return Err(self.le(cx, pat.span, format!(
                    "`{n}` names {what}, and a bare name here is a pattern that would match every message (names are never shadowed): write the test out, `filter(x -> match x ... end)`, or compare, `filter(x -> x == {n})`"
                )));
            }
        }
        let r = self.select_match(cx, core::local(x), a.clone(), pat, &core::cnst("Bool"), Some(&core::cnst("Bool.false")), &mut |_, _| Ok(core::cnst("Bool.true")));
        cx.locals.truncate(mark);
        Ok(self.core.lam(x, r?))
    }

    /// `d -> body` with `d` of a spec's sum of one alternative: `d` bound to the message, the
    /// message taken apart by its one constructor, and `d.f` in `body` read as the field bound
    /// there. None where `d` is not such a name (`_`, a constructor, or another type).
    fn whole_then_fields(&mut self, cx: &mut Cx, x: u32, a: &Ex, pattern: &Expr, body: &Expr) -> Option<R<Ex>> {
        let ExprKind::Name(d) = &pattern.kind else { return None };
        if d == "_" || !self.is_unbound(cx, d) {
            return None;
        }
        let (ind, params, ctors) = self.inductive_of(a)?;
        let [c] = ctors.as_slice() else { return None };
        let info = self.ctors.values().find(|i| i.kname == c.as_str())?.clone();
        let d = d.clone();
        let span = pattern.span;
        let bool_ty = core::cnst("Bool");
        Some(self.bind(cx, &d, &core::local(x), a, &mut |this, cx| {
            this.case_on(cx, core::local(x), a, &ind, &params, std::slice::from_ref(c), &bool_ty, span, &mut |this, cx, _, fields| {
                cx.fields_of.push((x, info.fields.iter().cloned().zip(fields.iter().copied()).collect()));
                let r = this.test(cx, body);
                cx.fields_of.pop();
                r
            })
        }))
    }

    /// A match arm used as a function on `a`: `λ m. some(body)` where the pattern matches, else
    /// `none`; with the type of the body.
    fn arm_fn(&mut self, cx: &mut Cx, pattern: &Expr, body: &Expr, a: &Ex) -> R<(Ex, Ex)> {
        let b = self.core.new_meta(core::type0(), "what the arm gives");
        let x = self.core.fresh_local("m", a.clone());
        let out = core::app(core::cnst("Maybe"), b.clone());
        let none = core::app(core::cnst("Maybe.none"), b.clone());
        let mark = cx.locals.len();
        let bb = b.clone();
        let r = self.select_match(cx, core::local(x), a.clone(), pattern, &out, Some(&none), &mut |this, cx| {
            let (t, ty) = this.expr(cx, body)?;
            let t = this.coerce(cx, t, &ty, &bb, body.span, body)?;
            Ok(core::apps(core::cnst("Maybe.some"), [bb.clone(), t]))
        });
        cx.locals.truncate(mark);
        let r = r?;
        Ok((self.core.lam(x, self.core.zonk(&r)), self.core.zonk(&b)))
    }

    /// Where an arm used as a function does not match every message, say what happens to the
    /// rest (never silent).
    fn note_partial_arm(&mut self, cx: &Cx, pattern: &Expr, a: &Ex, arm: &Expr) {
        if !self.irrefutable(pattern, a) {
            self.note(NoteKind::Assumed, arm.span, format!(
                "{}: the arm `{}` does not match every message it may be given; the messages it does not match are left out (after a `filter` with the same shape, there are none)",
                cx.decl,
                printer::expr(arm)
            ));
        }
    }

    /// The constructors of `ty` a constructor pattern does not cover, by name.
    fn uncovered(&mut self, pat: &Expr, ty: &Ex) -> Vec<String> {
        let ExprKind::Apply { function, .. } = &pat.kind else { return Vec::new() };
        let ExprKind::Name(c) = &function.kind else { return Vec::new() };
        let Some(info) = self.ctors.get(c.as_str()).cloned() else { return Vec::new() };
        let ind = self.k(&info.sum);
        let w = self.core.whnf(ty);
        let (head, _) = core::spine(&w);
        if core::const_name(&head) != Some(ind.as_str()) {
            return Vec::new();
        }
        let Some(ConstantKind::Inductive(iv)) = self.core.env.get(&Name::new(&ind)).map(|c| c.kind.clone()) else { return Vec::new() };
        iv.ctors
            .iter()
            .map(|k| k.to_string().rsplit('.').next().unwrap_or_default().to_string())
            .filter(|k| k != c)
            .collect()
    }

    /// Does `pat` match every value of `ty`?
    fn irrefutable(&mut self, pat: &Expr, ty: &Ex) -> bool {
        match &pat.kind {
            ExprKind::Name(n) if n == "_" => true,
            ExprKind::Name(n) if !self.ctors.contains_key(n.as_str()) && !matches!(n.as_str(), "some" | "none" | "true" | "false") => {
                // An unbound name binds; anything else is an equation.
                !self.states.iter().any(|s| &s.name == n) && !self.givens.contains_key(n.as_str())
            }
            ExprKind::Apply { function, args } => {
                let ExprKind::Name(c) = &function.kind else { return false };
                let Some(info) = self.ctors.get(c.as_str()).cloned() else { return false };
                let ind = self.k(&info.sum);
                let w = self.core.whnf(ty);
                let (head, _) = core::spine(&w);
                if core::const_name(&head) != Some(ind.as_str()) {
                    return false;
                }
                let Some(ConstantKind::Inductive(iv)) = self.core.env.get(&Name::new(&ind)).map(|c| c.kind.clone()) else { return false };
                iv.ctors.len() == 1 && args.iter().all(|a| matches!(&a.value.kind, ExprKind::Name(n) if n == "_" || !self.ctors.contains_key(n.as_str())))
            }
            _ => false,
        }
    }

    /// The constructor a pattern head names: its inductive type and kernel name.
    fn pattern_ctor(&self, head: &str) -> Option<(String, String)> {
        match head {
            "some" => Some(("Maybe".into(), "Maybe.some".into())),
            "none" => Some(("Maybe".into(), "Maybe.none".into())),
            // An alternative several sums declare: one of them, for the shape (which one is
            // decided by the value matched, `shared_ctor`).
            _ if self.shared.contains_key(head) => self.shared[head].first().and_then(|s| self.shared_ctor(head, &self.k(s))),
            _ => self.ctors.get(head).map(|c| (self.k(&c.sum), c.kname.clone())),
        }
    }

    /// The inductive type of `ty`, with its parameters, if it is one.
    fn inductive_of(&mut self, ty: &Ex) -> Option<(String, Vec<Ex>, Vec<Name>)> {
        let w = self.core.whnf(ty);
        let (head, params) = core::spine(&w);
        let n = core::const_name(&head)?.to_string();
        match self.core.env.get(&Name::new(&n)).map(|c| c.kind.clone()) {
            Some(ConstantKind::Inductive(iv)) if iv.nparams == params.len() => Some((n, params, iv.ctors.clone())),
            _ => None,
        }
    }

    /// `ind.rec params (λ_. out) minors v`, each minor `branch` of its constructor's fields.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn case_on(
        &mut self,
        cx: &mut Cx,
        v: Ex,
        vty: &Ex,
        ind: &str,
        params: &[Ex],
        ctors: &[Name],
        out: &Ex,
        span: Span,
        branch: &mut Branch<'_, 's>,
    ) -> R<Ex> {
        let any = self.core.fresh_local("_", vty.clone());
        let motive = self.core.lam(any, out.clone());
        let mut rec = core::apps(core::cnst_l(&format!("{ind}.rec"), 1), params.iter().cloned());
        rec = core::app(rec, motive);
        for c in ctors {
            let mut cty = self.core.infer(&core::apps(core::cnst(c.as_str()), params.iter().cloned())).map_err(|m| self.le(cx, span, m))?;
            let mut fields = Vec::new();
            while let E::Pi(y, dom, cod) = &*cty.clone() {
                let (f, rest) = self.core.open(y, dom, cod);
                cty = rest;
                fields.push(f);
            }
            let body = branch(self, cx, c.as_str(), &fields)?;
            rec = core::app(rec, self.core.lams(&fields, body));
        }
        Ok(core::app(rec, v))
    }

    /// Bind `name` to `v` while `k` builds a term.
    fn bind(&mut self, cx: &mut Cx, name: &str, v: &Ex, vty: &Ex, k: &mut Leaf<'_, 's>) -> R<Ex> {
        let mark = cx.locals.len();
        let r = if let E::Local(id) = &**v {
            cx.locals.push((name.to_string(), *id));
            k(self, cx)
        } else {
            let x = self.core.fresh_local(name, vty.clone());
            cx.locals.push((name.to_string(), x));
            k(self, cx).map(|t| self.core.subst(&t, x, v))
        };
        cx.locals.truncate(mark);
        r
    }

    /// Match `v : vty` against `pat`, building a term of type `out`: `leaf` (with the pattern's
    /// names bound) where it matches, `default` elsewhere. With no default, the pattern must
    /// match every value.
    #[allow(clippy::too_many_arguments)]
    fn select_match(&mut self, cx: &mut Cx, v: Ex, vty: Ex, pat: &Expr, out: &Ex, default: Option<&Ex>, leaf: &mut Leaf<'_, 's>) -> R<Ex> {
        let missing = |this: &Self, cx: &Cx| this.le(cx, pat.span, format!("the pattern `{}` does not match every case here", printer::expr(pat)));
        match &pat.kind {
            ExprKind::Name(n) if n == "_" => return leaf(self, cx),
            ExprKind::Choice(alts) => {
                let Some(d) = default else { return Err(missing(self, cx)) };
                let mut acc = d.clone();
                for alt in alts.iter().rev() {
                    acc = self.select_match(cx, v.clone(), vty.clone(), alt, out, Some(&acc), leaf)?;
                }
                return Ok(acc);
            }
            ExprKind::Name(n) if self.is_unbound(cx, n) => return self.bind(cx, n, &v, &vty, leaf),
            // `not(p)`: the opposite of `p` (2026-12-11). Names bound inside are not in scope.
            ExprKind::Not(inner) => {
                let Some(d) = default.cloned() else { return Err(missing(self, cx)) };
                let yes = leaf(self, cx)?;
                let mark = cx.locals.len();
                let r = self.select_match(cx, v, vty, inner, out, Some(&yes), &mut |_, _| Ok(d.clone()));
                cx.locals.truncate(mark);
                return r;
            }
            _ => {}
        }
        let (head, args): (Option<&str>, Vec<&Expr>) = match &pat.kind {
            ExprKind::Name(n) => (Some(n.as_str()), Vec::new()),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(n) => (Some(n.as_str()), args.iter().map(|a| &a.value).collect()),
                _ => (None, Vec::new()),
            },
            _ => (None, Vec::new()),
        };
        let shared = match (head, self.inductive_of(&vty)) {
            (Some(h), Some((vind, _, _))) if h == "none" || self.shared.contains_key(h) => self.shared_ctor(h, &vind),
            _ => None,
        };
        if let Some((ind, ctor)) = shared.or_else(|| head.and_then(|h| self.pattern_ctor(h))) {
            let Some((vind, params, ctors)) = self.inductive_of(&vty) else {
                let shown = self.render(&vty);
                return Err(self.le(cx, pat.span, format!("the pattern `{}` cannot match a value of type {shown}", printer::expr(pat))));
            };
            if vind == ind {
                let others = ctors.len() > 1;
                if others && default.is_none() {
                    return Err(missing(self, cx));
                }
                let d = default.cloned();
                let head = head.unwrap().to_string();
                return self.case_on(cx, v, &vty, &ind, &params, &ctors, out, pat.span, &mut |this, cx, c, fields| {
                    if c != ctor {
                        return Ok(d.clone().unwrap());
                    }
                    if fields.len() != args.len() {
                        return Err(this.le(cx, pat.span, format!("`{head}` carries {} value(s), found {}", fields.len(), args.len())));
                    }
                    this.fields_select(cx, fields, &args, out, d.as_ref(), leaf)
                });
            }
            // A message of a log carrying several kinds: see through the alternative that
            // carries the pattern's kind.
            if let Some(carrier) = self.carrier_of(&params, &ctors, &ind) {
                let Some(d) = default.cloned() else { return Err(missing(self, cx)) };
                return self.case_on(cx, v, &vty, &vind, &params, &ctors, out, pat.span, &mut |this, cx, c, fields| {
                    if c != carrier {
                        return Ok(d.clone());
                    }
                    let fty = this.core.local_info(fields[0]).ty.clone();
                    this.select_match(cx, core::local(fields[0]), fty, pat, out, Some(&d), leaf)
                });
            }
            let shown = self.render(&vty);
            return Err(self.le(cx, pat.span, format!("the pattern `{}` cannot match a value of type {shown}", printer::expr(pat))));
        }
        // Any other expression: the value must equal it.
        let Some(d) = default.cloned() else { return Err(missing(self, cx)) };
        let (p, pty) = self.expr(cx, pat)?;
        let p = self.coerce(cx, p, &pty, &vty, pat.span, pat)?;
        let eq = core::apps(core::cnst("Eq"), [vty.clone(), v.clone(), p.clone()]);
        let dec = self.decider(cx, &vty, pat.span)?;
        let dv = self.core.fresh_local("_", core::app(core::cnst("Decision"), eq.clone()));
        let motive = self.core.lam(dv, out.clone());
        let h = self.core.fresh_local("same", eq.clone());
        let yes = leaf(self, cx)?;
        let yes = self.core.lam(h, yes);
        let n = self.core.fresh_local("other", core::app(core::cnst("Not"), eq.clone()));
        let no = self.core.lam(n, d);
        Ok(core::apps(core::cnst_l("Decision.rec", 1), [eq, motive, yes, no, core::apps(dec, [v, p])]))
    }

    /// The constructor of a generated log sum (each alternative carries one message) whose
    /// field is of the inductive type `ind`.
    fn carrier_of(&mut self, params: &[Ex], ctors: &[Name], ind: &str) -> Option<String> {
        if !params.is_empty() {
            return None;
        }
        for c in ctors {
            let cty = self.core.infer(&core::cnst(c.as_str())).ok()?;
            let E::Pi(_, dom, cod) = &*cty else { continue };
            if matches!(&**cod, E::Pi(..)) {
                continue;
            }
            let w = self.core.whnf(dom);
            let (h, _) = core::spine(&w);
            if core::const_name(&h) == Some(ind) {
                return Some(c.as_str().to_string());
            }
        }
        None
    }

    /// Match each field against its pattern in turn, then `leaf`.
    #[allow(clippy::too_many_arguments)]
    fn fields_select(&mut self, cx: &mut Cx, fields: &[u32], pats: &[&Expr], out: &Ex, default: Option<&Ex>, leaf: &mut Leaf<'_, 's>) -> R<Ex> {
        let (Some((f, rest_f)), Some((p, rest_p))) = (fields.split_first(), pats.split_first()) else {
            return leaf(self, cx);
        };
        let fty = self.core.local_info(*f).ty.clone();
        self.select_match(cx, core::local(*f), fty, p, out, default, &mut |this, cx| this.fields_select(cx, rest_f, rest_p, out, default, leaf))
    }

    // ---- `match` as a value -----------------------------------------------------------------

    /// `match e` with arms `pattern -> value`: on a truth value, decided from its comparisons;
    /// on a sum, by its constructors. Every case must be covered.
    pub(crate) fn match_value(&mut self, cx: &mut Cx, e: &Expr, scrutinee: &Expr, arms: &[ExprArm]) -> R<(Ex, Ex)> {
        let (st, sty) = self.expr(cx, scrutinee)?;
        let w = self.core.whnf(&sty);
        if matches!(&*w, E::Sort(l) if l.is_zero().unwrap_or(false)) {
            let b = self.test(cx, scrutinee)?;
            let arm_for = |want: &str| {
                arms.iter().find(|a| matches!(&a.pattern.kind, ExprKind::Name(n) if n == want || n == "_"))
            };
            for a in arms {
                if !matches!(&a.pattern.kind, ExprKind::Name(n) if n == "true" || n == "false" || n == "_") {
                    return Err(self.le(cx, a.pattern.span, format!("a match on a truth value has the arms `true` and `false`; found `{}`", printer::expr(&a.pattern))));
                }
            }
            let (Some(t), Some(f)) = (arm_for("true"), arm_for("false")) else {
                return Err(self.le(cx, e.span, "a match on a truth value must cover `true` and `false`"));
            };
            let (tt, tty) = self.expr(cx, &t.body)?;
            let (ft, fty) = self.expr(cx, &f.body)?;
            let ft = self.coerce(cx, ft, &fty, &tty, f.body.span, &f.body)?;
            let bv = self.core.fresh_local("_", core::cnst("Bool"));
            let motive = self.core.lam(bv, tty.clone());
            return Ok((core::apps(core::cnst_l("Bool.rec", 1), [motive, ft, tt, b]), tty));
        }
        let out = self.core.new_meta(core::type0(), "the value of the match");
        let arms: Vec<(&Expr, &Expr)> = arms.iter().map(|a| (&a.pattern, &a.body)).collect();
        let t = self.match_arms(cx, e, st, sty, &arms, &out)?;
        Ok((self.core.zonk(&t), self.core.zonk(&out)))
    }

    fn arm_body(&mut self, cx: &mut Cx, body: &Expr, out: &Ex) -> R<Ex> {
        // An arm of a `match` read as a test: its body is decided as a truth value, as the
        // body of `pattern -> condition` is.
        if std::mem::replace(&mut self.arm_tests, false) {
            let r = self.test(cx, body);
            self.arm_tests = true;
            return r;
        }
        let (t, ty) = self.expr(cx, body)?;
        self.coerce(cx, t, &ty, out, body.span, body)
    }

    fn match_arms(&mut self, cx: &mut Cx, e: &Expr, v: Ex, vty: Ex, arms: &[(&Expr, &Expr)], out: &Ex) -> R<Ex> {
        let Some(((p, body), rest)) = arms.split_first() else {
            return Err(self.le(cx, e.span, "the match does not cover every case"));
        };
        if let ExprKind::Name(n) = &p.kind {
            if n == "_" {
                return self.arm_body(cx, body, out);
            }
            if self.is_unbound(cx, n) {
                return self.bind(cx, n, &v, &vty, &mut |this, cx| this.arm_body(cx, body, out));
            }
        }
        let Some((ind, params, ctors)) = self.inductive_of(&vty) else {
            let d = self.match_arms(cx, e, v.clone(), vty.clone(), rest, out)?;
            return self.select_match(cx, v, vty, p, out, Some(&d), &mut |this, cx| this.arm_body(cx, body, out));
        };
        let vv = v.clone();
        self.case_on(cx, v, &vty, &ind, &params, &ctors, out, e.span, &mut |this, cx, c, fields| this.ctor_branch(cx, e, &vv, &ind, c, fields, arms, out))
    }

    /// The arms that apply where the scrutinee is built by `c` from `fields`, in order.
    #[allow(clippy::too_many_arguments)]
    fn ctor_branch(&mut self, cx: &mut Cx, e: &Expr, v: &Ex, ind: &str, c: &str, fields: &[u32], arms: &[(&Expr, &Expr)], out: &Ex) -> R<Ex> {
        let Some(((p, body), rest)) = arms.split_first() else {
            return Err(self.le(cx, e.span, format!("the match does not cover the case `{}`", c.rsplit('.').next().unwrap_or(c))));
        };
        let (head, args): (&str, Vec<&Expr>) = match &p.kind {
            ExprKind::Name(n) => (n.as_str(), Vec::new()),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(n) => (n.as_str(), args.iter().map(|a| &a.value).collect()),
                _ => return Err(self.le(cx, p.span, format!("`{}` is not a pattern", printer::expr(p)))),
            },
            _ => return Err(self.le(cx, p.span, format!("`{}` is not a pattern", printer::expr(p)))),
        };
        if head == "_" {
            return self.arm_body(cx, body, out);
        }
        if args.is_empty() && self.is_unbound(cx, head) {
            let vty = self.core.infer(v).map_err(|m| self.le(cx, p.span, m))?;
            return self.bind(cx, head, v, &vty, &mut |this, cx| this.arm_body(cx, body, out));
        }
        match self.shared_ctor(head, ind).or_else(|| self.pattern_ctor(head)) {
            Some((pind, pc)) if pind == ind => {
                if pc != c {
                    return self.ctor_branch(cx, e, v, ind, c, fields, rest, out);
                }
                if fields.len() != args.len() {
                    return Err(self.le(cx, p.span, format!("`{head}` carries {} value(s), found {}", fields.len(), args.len())));
                }
                let all_bind = args.iter().all(|a| matches!(&a.kind, ExprKind::Name(n) if n == "_" || self.is_unbound(cx, n)));
                let d = if all_bind || rest.is_empty() { Ok(None) } else { self.ctor_branch(cx, e, v, ind, c, fields, rest, out).map(Some) };
                let d = match d {
                    Ok(Some(d)) => Some(d),
                    Ok(None) if all_bind => None,
                    // The arms that follow do not cover this alternative on their own: they may
                    // with this one, field by field (`some(paid) -> ...`, `some(declined) -> ...`,
                    // `none -> ...`; 2026-12-15). Compiled as one match on the fields.
                    failed => {
                        let n = self.errors.len();
                        if let Some(r) = self.ctor_matrix(cx, e, v, ind, c, fields, arms, out) {
                            return r;
                        }
                        self.errors.truncate(n);
                        return match failed {
                            Err(err) => Err(err),
                            _ => Err(self.le(cx, e.span, format!("the match does not cover every case of `{head}`"))),
                        };
                    }
                };
                self.fields_select(cx, fields, &args, out, d.as_ref(), &mut |this, cx| this.arm_body(cx, body, out))
            }
            Some((pind, _)) if fields.len() == 1 => {
                // See through an alternative carrying one kind of message: match the message
                // with the arms of its kind and the catch-alls.
                let fty = self.core.local_info(fields[0]).ty.clone();
                match self.inductive_of(&fty) {
                    Some((find, ..)) if find == pind => {
                        let sub: Vec<(&Expr, &Expr)> = arms
                            .iter()
                            .filter(|(q, _)| is_wildcard(q) || head_of(q).and_then(|h| self.pattern_ctor(h)).is_some_and(|(i, _)| i == pind))
                            .copied()
                            .collect();
                        self.match_arms(cx, e, core::local(fields[0]), fty, &sub, out)
                    }
                    _ => self.ctor_branch(cx, e, v, ind, c, fields, rest, out),
                }
            }
            Some(_) => self.ctor_branch(cx, e, v, ind, c, fields, rest, out),
            None => {
                // An equation: the value must equal the pattern.
                let vty = self.core.infer(v).map_err(|m| self.le(cx, p.span, m))?;
                let d = self.ctor_branch(cx, e, v, ind, c, fields, rest, out)?;
                self.select_match(cx, v.clone(), vty, p, out, Some(&d), &mut |this, cx| this.arm_body(cx, body, out))
            }
        }
    }

    /// The arms that apply where the scrutinee `v` is built by `c` from `fields`, compiled as one
    /// match on the fields (the classic compilation of a pattern matrix, column by column): each
    /// arm of `c` contributes its field patterns, each catch-all (`_`, or a name, which binds `v`)
    /// contributes `_` for every field. `None` where an arm is not of these shapes (the caller
    /// keeps its own reading); otherwise the match, or the case it does not cover.
    #[allow(clippy::too_many_arguments)]
    fn ctor_matrix(&mut self, cx: &mut Cx, e: &Expr, v: &Ex, ind: &str, c: &str, fields: &[u32], arms: &[(&Expr, &Expr)], out: &Ex) -> Option<R<Ex>> {
        let wild = |span: Span| Expr { kind: ExprKind::Name("_".into()), span };
        let E::Local(vid) = &**v else { return None };
        let mut rows: Vec<MatrixRow> = Vec::new();
        for (p, body) in arms {
            let (head, args): (&str, Vec<&Expr>) = match &p.kind {
                ExprKind::Name(n) => (n.as_str(), Vec::new()),
                ExprKind::Apply { function, args } => match &function.kind {
                    ExprKind::Name(n) => (n.as_str(), args.iter().map(|a| &a.value).collect()),
                    _ => return None,
                },
                _ => return None,
            };
            if head == "_" && args.is_empty() {
                rows.push(MatrixRow { pats: fields.iter().map(|_| wild(p.span)).collect(), binds: Vec::new(), body: (*body).clone() });
                continue;
            }
            if args.is_empty() && self.is_unbound(cx, head) {
                rows.push(MatrixRow { pats: fields.iter().map(|_| wild(p.span)).collect(), binds: vec![(head.to_string(), *vid)], body: (*body).clone() });
                continue;
            }
            match self.shared_ctor(head, ind).or_else(|| self.pattern_ctor(head)) {
                Some((pind, pc)) if pind == ind => {
                    if pc != c {
                        continue;
                    }
                    if args.len() != fields.len() {
                        return None;
                    }
                    rows.push(MatrixRow { pats: args.into_iter().cloned().collect(), binds: Vec::new(), body: (*body).clone() });
                }
                _ => return None,
            }
        }
        if !rows.iter().all(|r| r.pats.iter().all(|p| self.simple_pattern(cx, p))) {
            return None;
        }
        Some(self.compile_matrix(cx, e, fields.to_vec(), rows, out))
    }

    /// A pattern the matrix compilation reads: `_`, a name not bound (it binds), or an
    /// alternative applied to such patterns.
    fn simple_pattern(&self, cx: &Cx, p: &Expr) -> bool {
        match &p.kind {
            ExprKind::Name(n) => n == "_" || self.is_unbound(cx, n) || self.pattern_ctor(n).is_some(),
            ExprKind::Apply { function, args } => {
                matches!(&function.kind, ExprKind::Name(n) if self.pattern_ctor(n).is_some()) && args.iter().all(|a| self.simple_pattern(cx, &a.value))
            }
            _ => false,
        }
    }

    /// Compile the rows over the columns `cols` (locals), first row first.
    fn compile_matrix(&mut self, cx: &mut Cx, e: &Expr, cols: Vec<u32>, rows: Vec<MatrixRow>, out: &Ex) -> R<Ex> {
        let Some(first) = rows.first() else {
            return Err(self.le(cx, e.span, "the match does not cover every case"));
        };
        let is_catch_all = |this: &Self, cx: &Cx, p: &Expr| matches!(&p.kind, ExprKind::Name(n) if n == "_" || this.is_unbound(cx, n));
        let Some(i) = first.pats.iter().position(|p| !is_catch_all(self, cx, p)) else {
            // Every pattern of the first row matches: bind its names, then its body.
            let mark = cx.locals.len();
            for (n, id) in &first.binds {
                cx.locals.push((n.clone(), *id));
            }
            for (p, col) in first.pats.iter().zip(&cols) {
                if let ExprKind::Name(n) = &p.kind {
                    if n != "_" {
                        cx.locals.push((n.clone(), *col));
                    }
                }
            }
            let body = first.body.clone();
            let r = self.arm_body(cx, &body, out);
            cx.locals.truncate(mark);
            return r;
        };
        let col = cols[i];
        let cty = self.core.local_info(col).ty.clone();
        let Some((cind, params, ctors)) = self.inductive_of(&cty) else {
            return Err(self.le(cx, first.pats[i].span, format!("the pattern `{}` cannot match here", printer::expr(&first.pats[i]))));
        };
        let span = first.pats[i].span;
        self.case_on(cx, core::local(col), &cty, &cind, &params, &ctors, out, span, &mut |this, cx, c, sub| {
            let mut next = Vec::new();
            for r in &rows {
                let p = &r.pats[i];
                let (head, args): (&str, Vec<&Expr>) = match &p.kind {
                    ExprKind::Name(n) => (n.as_str(), Vec::new()),
                    ExprKind::Apply { function, args } => match &function.kind {
                        ExprKind::Name(n) => (n.as_str(), args.iter().map(|a| &a.value).collect()),
                        _ => unreachable!("a simple pattern"),
                    },
                    _ => unreachable!("a simple pattern"),
                };
                let mut pats: Vec<Expr> = r.pats[..i].to_vec();
                let mut binds = r.binds.clone();
                if head == "_" || (args.is_empty() && this.is_unbound(cx, head)) {
                    if head != "_" {
                        binds.push((head.to_string(), col));
                    }
                    pats.extend(sub.iter().map(|_| Expr { kind: ExprKind::Name("_".into()), span: p.span }));
                } else {
                    match this.shared_ctor(head, &cind).or_else(|| this.pattern_ctor(head)) {
                        Some((pind, pc)) if pind == cind => {
                            if pc != c {
                                continue;
                            }
                            if args.len() != sub.len() {
                                return Err(this.le(cx, p.span, format!("`{head}` carries {} value(s), found {}", sub.len(), args.len())));
                            }
                            pats.extend(args.into_iter().cloned());
                        }
                        _ => return Err(this.le(cx, p.span, format!("the pattern `{}` cannot match a value here", printer::expr(p)))),
                    }
                }
                pats.extend(r.pats[i + 1..].iter().cloned());
                next.push(MatrixRow { pats, binds, body: r.body.clone() });
            }
            let mut ncols: Vec<u32> = cols[..i].to_vec();
            ncols.extend(sub.iter().copied());
            ncols.extend(cols[i + 1..].iter().copied());
            if next.is_empty() {
                return Err(this.le(cx, e.span, format!("the match does not cover the case `{}`", c.rsplit('.').next().unwrap_or(c))));
            }
            this.compile_matrix(cx, e, ncols, next, out)
        })
    }

    // ---- Truth values that compute ------------------------------------------------------------

    /// A condition as a computed `Bool`: comparisons of numbers, equality of values the tool can
    /// decide, `and`, `or`, `not`, `true`, `false`.
    pub(crate) fn test(&mut self, cx: &mut Cx, e: &Expr) -> R<Ex> {
        let b = |n: &str| core::cnst(n);
        match &e.kind {
            ExprKind::Name(n) if (n == "true" || n == "false") && !cx.locals.iter().any(|(x, _)| x == n) => Ok(b(if n == "true" { "Bool.true" } else { "Bool.false" })),
            ExprKind::Name(n) if cx.truths.iter().any(|(t, _)| t == n) => Ok(cx.truths.iter().rev().find(|(t, _)| t == n).unwrap().1.clone()),
            ExprKind::Not(x) => Ok(core::app(b("Bool.not"), self.test(cx, x)?)),
            // `s |> contains(p)` and `s |> all(p)`, computed (2026-12-13: the condition that
            // starts an obligation is read in a step).
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } if right.piped(left).is_some() => {
                let call = right.piped(left).unwrap();
                self.test(cx, &call)
            }
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if (n == "contains" || n == "all") && self.is_combinator(cx, n)) && args.len() == 2 => {
                let (l, a) = self.seq(cx, &args[1].value)?;
                let p = self.predicate(cx, &args[0].value, &a)?;
                let k = if head_of(e) == Some("contains") { "List.any-b" } else { "List.all-b" };
                Ok(core::apps(b(k), [a, p, l]))
            }
            ExprKind::Binary { op: BinaryOp::Implies, left, right } => {
                let (l, r) = (self.test(cx, left)?, self.test(cx, right)?);
                Ok(core::apps(b("Bool.or"), [core::app(b("Bool.not"), l), r]))
            }
            ExprKind::Binary { op: op @ (BinaryOp::And | BinaryOp::Or), left, right } => {
                let (l, r) = (self.test(cx, left)?, self.test(cx, right)?);
                Ok(core::apps(b(if *op == BinaryOp::And { "Bool.and" } else { "Bool.or" }), [l, r]))
            }
            ExprKind::Binary { op: op @ (BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge), left, right } => {
                let (int, x, y) = self.comparable(cx, e, left, right)?;
                let ble = |p: Ex, q: Ex| core::apps(b(if int { "Int.ble" } else { "Nat.ble" }), [p, q]);
                Ok(match op {
                    BinaryOp::Le => ble(x, y),
                    BinaryOp::Ge => ble(y, x),
                    BinaryOp::Lt => core::app(b("Bool.not"), ble(y, x)),
                    _ => core::app(b("Bool.not"), ble(x, y)),
                })
            }
            ExprKind::Binary { op: op @ (BinaryOp::Eq | BinaryOp::NotEq), left, right } => {
                let (x, xty) = self.expr(cx, left)?;
                let y = self.expr_at(cx, right, &xty)?;
                let xty = self.core.zonk(&xty);
                let eq = if self.numeric_kind(&xty).is_some() {
                    let (int, x, y) = self.comparable(cx, e, left, right)?;
                    let ble = |p: Ex, q: Ex| core::apps(b(if int { "Int.ble" } else { "Nat.ble" }), [p, q]);
                    core::apps(b("Bool.and"), [ble(x.clone(), y.clone()), ble(y, x)])
                } else {
                    let p = core::apps(b("Eq"), [xty.clone(), x.clone(), y.clone()]);
                    let dec = self.decider(cx, &xty, e.span)?;
                    let dv = self.core.fresh_local("_", core::app(b("Decision"), p.clone()));
                    let motive = self.core.lam(dv, b("Bool"));
                    let h = self.core.fresh_local("same", p.clone());
                    let yes = self.core.lam(h, b("Bool.true"));
                    let n = self.core.fresh_local("other", core::app(b("Not"), p.clone()));
                    let no = self.core.lam(n, b("Bool.false"));
                    core::apps(core::cnst_l("Decision.rec", 1), [p, motive, yes, no, core::apps(dec, [x, y])])
                };
                Ok(if *op == BinaryOp::NotEq { core::app(b("Bool.not"), eq) } else { eq })
            }
            // `match m P -> b _ -> false end` (a test written out, decided 2026-12-17): each arm's
            // body a test, the match deciding which applies.
            ExprKind::Match { scrutinee, arms } => {
                let (st, sty) = self.expr(cx, scrutinee)?;
                let w = self.core.whnf(&sty);
                if matches!(&*w, E::Sort(l) if l.is_zero().unwrap_or(false)) {
                    let c = self.test(cx, scrutinee)?;
                    let arm_for = |want: &str| arms.iter().find(|a| matches!(&a.pattern.kind, ExprKind::Name(n) if n == want || n == "_"));
                    let (Some(t), Some(f)) = (arm_for("true"), arm_for("false")) else {
                        return Err(self.le(cx, e.span, "a match on a truth value must cover `true` and `false`"));
                    };
                    let (tt, ft) = (self.test(cx, &t.body)?, self.test(cx, &f.body)?);
                    let bv = self.core.fresh_local("_", b("Bool"));
                    let motive = self.core.lam(bv, b("Bool"));
                    return Ok(core::apps(core::cnst_l("Bool.rec", 1), [motive, ft, tt, c]));
                }
                let arms: Vec<(&Expr, &Expr)> = arms.iter().map(|a| (&a.pattern, &a.body)).collect();
                let prev = std::mem::replace(&mut self.arm_tests, true);
                let r = self.match_arms(cx, e, st, sty, &arms, &b("Bool"));
                self.arm_tests = prev;
                r
            }
            _ => Err(self.le(cx, e.span, format!(
                "a `match` on a truth value decides it from comparisons and equalities joined by `and`, `or` and `not`; `{}` is not one of these",
                printer::expr(e)
            ))),
        }
    }
}

/// `def f(x) = (a : A, m : M) -> body` read as `def f(x, a : A, m : M) = body`, if `d`'s value
/// is such a function of two parameters (2026-12-15, provisional).
fn function_valued(d: &Definition) -> Option<Definition> {
    let ExprKind::ArmFn { pattern, body } = &d.body.kind else { return None };
    let ExprKind::Tuple(ps) = &pattern.kind else { return None };
    if ps.len() != 2 || !matches!(d.result, ResultType::Omitted) {
        return None;
    }
    let mut params = d.params.clone();
    for p in ps {
        let (name, ty) = match &p.kind {
            ExprKind::Name(n) => (n.clone(), None),
            ExprKind::Typed { expr, ty } => match &expr.kind {
                ExprKind::Name(n) => (n.clone(), Some((**ty).clone())),
                _ => return None,
            },
            _ => return None,
        };
        params.push(Param { name: allium_surface::ast::Name { text: name, span: p.span }, ty });
    }
    Some(Definition { params, body: (**body).clone(), ..d.clone() })
}

/// One arm of a match compiled column by column: a pattern for each column, the names the arm
/// binds to whole columns already taken apart, and its body.
struct MatrixRow {
    pats: Vec<Expr>,
    binds: Vec<(String, u32)>,
    body: Expr,
}

fn head_of(p: &Expr) -> Option<&str> {
    match &p.kind {
        ExprKind::Name(n) => Some(n),
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Name(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// Is `s` filtered with a pattern of the shape of `pattern` (`s |> filter(answered(x, _) -> ...)`
/// before `map(answered(_, a) -> a)`)? Then the arm matches every message left (core forms Q6:
/// a partial map is a `filter` then a `map`).
fn filtered_by_shape(s: &Expr, pattern: &Expr) -> bool {
    let head = |p: &Expr| match &p.kind {
        ExprKind::Apply { function, args } => match &function.kind {
            ExprKind::Name(c) => Some((c.clone(), args.len())),
            _ => None,
        },
        ExprKind::Name(c) => Some((c.clone(), 0)),
        _ => None,
    };
    let Some(want) = head(pattern) else { return false };
    // The predicate of a step `x |> filter(p)` or `filter(p, x)`, and what it filters.
    let step = |e: &Expr| -> Option<(Expr, Expr)> {
        match &e.kind {
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } => match &right.kind {
                ExprKind::Apply { function, args } if args.len() == 1 => match &function.kind {
                    ExprKind::Name(f) => Some((Expr { kind: ExprKind::Name(f.clone()), span: e.span }, Expr { kind: ExprKind::Tuple(vec![args[0].value.clone(), (**left).clone()]), span: e.span })),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    };
    let mut cur = s.clone();
    // Through the steps that keep each message as it is, to the nearest `filter`.
    while let Some((f, parts)) = step(&cur) {
        let ExprKind::Name(f) = &f.kind else { return false };
        let ExprKind::Tuple(xs) = &parts.kind else { return false };
        let (pred, inner) = (&xs[0], &xs[1]);
        match f.as_str() {
            "filter" => {
                let pat = match &pred.kind {
                    ExprKind::ArmFn { pattern, body } => test_pattern(pattern, body).unwrap_or(pattern),
                    _ => pred,
                };
                let alts: Vec<&Expr> = match &pat.kind {
                    ExprKind::Choice(xs) => xs.iter().collect(),
                    _ => vec![pat],
                };
                if alts.iter().all(|a| head(a).as_ref() == Some(&want)) {
                    return true;
                }
                cur = inner.clone();
            }
            "take-while" | "distinct-by" => cur = inner.clone(),
            _ => return false,
        }
    }
    false
}

/// The pattern a test written out keeps (`m -> match m P -> b _ -> false end` keeps only what
/// `P` matches): `P`.
pub(crate) fn test_pattern<'e>(x: &Expr, body: &'e Expr) -> Option<&'e Expr> {
    let ExprKind::Name(x) = &x.kind else { return None };
    let ExprKind::Match { scrutinee, arms } = &body.kind else { return None };
    if !matches!(&scrutinee.kind, ExprKind::Name(y) if y == x) {
        return None;
    }
    let [a, rest] = arms.as_slice() else { return None };
    let falls = matches!(&rest.pattern.kind, ExprKind::Name(n) if n == "_") && matches!(&rest.body.kind, ExprKind::Name(n) if n == "false");
    falls.then_some(&a.pattern)
}

/// The pattern of a predicate (`P -> condition`, or a test written out), or `p` itself.
fn predicate_pattern(p: &Expr) -> &Expr {
    match &p.kind {
        ExprKind::ArmFn { pattern, body } => test_pattern(pattern, body).unwrap_or(pattern),
        _ => p,
    }
}

/// `answered(x, paid)` as the shape `answered(_, _)`.
fn wildcards(p: &Expr) -> Expr {
    match &p.kind {
        ExprKind::Apply { function, args } => Expr {
            kind: ExprKind::Apply {
                function: function.clone(),
                args: args.iter().map(|a| Arg { label: None, value: Expr { kind: ExprKind::Name("_".into()), span: a.value.span } }).collect(),
            },
            span: p.span,
        },
        _ => p.clone(),
    }
}
