//! Result types narrowed by filtering (decided 2026-12-11): `given to(t : Transfer) : Account
//! |> filter(same-currency-as(from(t))) |> filter(a -> a <> from(t))`.
//!
//! A type is a collection of values, so `filter` means on a type what it means on a log. Each
//! step's condition is stated of the given's value (`to(t)`), and the conditions together become
//! one fact about it, `to.filter` (`ccy(to(t)) = ccy(from(t)) and to(t) <> from(t)`): what a
//! proof may use, and what the explorer checks of each value it builds, discarding the rest.
//!
//! A condition is written inline (`a -> a <> from(t)`) or named by a `def`, which is just a named
//! function: a definition whose value is a function (`def same-currency-as(b : Account) = a ->
//! ccy(a) = ccy(b)`), or one given every argument but the value (`def positive(a : Account) =
//! ...`, used as `filter(positive)`). Definitions are put in place, so the fact reads in the
//! spec's own terms. `map` on a type is not yet read.

use allium_surface::ast::*;
use allium_surface::printer;
use std::collections::HashMap;

type R<T> = Result<T, (Span, String)>;

/// The conditions a given's filtered result type imposes on its value, as one expression.
pub(crate) fn conditions(g: &Given, members: &[Member]) -> R<Expr> {
    let span = g.name.span;
    let value = match &g.params {
        Some(ps) if !ps.is_empty() => Expr {
            kind: ExprKind::Apply {
                function: Box::new(name(&g.name.text, span)),
                args: ps.iter().map(|p| Arg { label: None, value: name(&p.name.text, span) }).collect(),
            },
            span,
        },
        _ => name(&g.name.text, span),
    };
    let defs: HashMap<&str, &Definition> = members
        .iter()
        .filter_map(|m| match m {
            Member::Definition(d) => Some((d.name.text.as_str(), d)),
            _ => None,
        })
        .collect();
    let mut out: Option<Expr> = None;
    for step in &g.narrowed {
        let c = step_condition(step, &value, &defs)?;
        out = Some(match out {
            None => c,
            Some(prev) => Expr { span: prev.span, kind: ExprKind::Binary { op: BinaryOp::And, left: Box::new(prev), right: Box::new(c) } },
        });
    }
    out.ok_or((span, "internal error: no step narrows the type".into()))
}

fn name(n: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span }
}

/// One step, `filter(p)`, as a condition on `value`.
fn step_condition(step: &Expr, value: &Expr, defs: &HashMap<&str, &Definition>) -> R<Expr> {
    let (f, args) = match &step.kind {
        ExprKind::Apply { function, args } => match &function.kind {
            ExprKind::Name(f) => (f.as_str(), args.as_slice()),
            _ => return Err(not_a_step(step)),
        },
        ExprKind::Name(f) => (f.as_str(), &[][..]),
        _ => return Err(not_a_step(step)),
    };
    match (f, args) {
        ("filter", [p]) if p.label.is_none() => predicate(&p.value, value, defs, 0),
        ("filter", _) => Err((step.span, format!("`filter` on a type takes one condition (`filter(a -> ...)`); found `{}`", printer::expr(step)))),
        ("map", _) => Err((
            step.span,
            format!("`{}`: `map` on a type (the values a function takes over it) is not yet read by the tool; narrow the type with `filter`", printer::expr(step)),
        )),
        _ => Err(not_a_step(step)),
    }
}

fn not_a_step(step: &Expr) -> (Span, String) {
    (step.span, format!("`{}` is not a step that narrows a type: a type is narrowed with `filter(p)` (2026-12-11)", printer::expr(step)))
}

/// The condition `p` states of `value`.
fn predicate(p: &Expr, value: &Expr, defs: &HashMap<&str, &Definition>, depth: usize) -> R<Expr> {
    if depth > 16 {
        return Err((p.span, format!("`{}`: the definitions it names refer to each other without end", printer::expr(p))));
    }
    match &p.kind {
        // `a -> body`: the body, of the value.
        ExprKind::ArmFn { pattern, body } => match &pattern.kind {
            ExprKind::Name(x) if x != "_" => Ok(substitute(body, &[(x.as_str(), value)])),
            _ => Err((
                p.span,
                format!("`{}`: a condition on a type names the value it is given (`a -> ...`); a pattern there is not yet read", printer::expr(p)),
            )),
        },
        // A definition, given some or all of its arguments but the value.
        _ if def_head(p).is_some_and(|f| defs.contains_key(f)) => {
            let f = def_head(p).unwrap_or_default();
            let d = defs[f];
            let args: Vec<&Expr> = match &p.kind {
                ExprKind::Apply { args, .. } => args.iter().map(|a| &a.value).collect(),
                _ => Vec::new(),
            };
            let params: Vec<&str> = d.params.iter().map(|q| q.name.text.as_str()).collect();
            if args.len() == params.len() {
                // A definition whose value is a function: put it in place, then apply it.
                let body = substitute(&d.body, &params.iter().copied().zip(args.iter().copied()).collect::<Vec<_>>());
                if !matches!(body.kind, ExprKind::ArmFn { .. }) {
                    return Err((p.span, format!(
                        "`{}` is not a condition: `{f}` given {} argument(s) is a value, not a function of the value (`def {f}(...) = a -> ...`, or a definition given every argument but the value)",
                        printer::expr(p),
                        args.len()
                    )));
                }
                predicate(&body, value, defs, depth + 1)
            } else if args.len() + 1 == params.len() {
                // Every argument but the value, which comes last.
                let mut all = args;
                all.push(value);
                Ok(substitute(&d.body, &params.iter().copied().zip(all).collect::<Vec<_>>()))
            } else {
                Err((p.span, format!("`{f}` takes {} argument(s); as a condition on a type it is given all of them but the value, or all of them and gives a function", params.len())))
            }
        }
        _ => Err((
            p.span,
            format!("`{}` is not a condition the tool reads on a type: write `a -> ...`, or name a `def` that gives one", printer::expr(p)),
        )),
    }
}

/// The name a condition applies: `same-currency-as` in `same-currency-as(from(t))`.
fn def_head(p: &Expr) -> Option<&str> {
    match &p.kind {
        ExprKind::Name(f) => Some(f),
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Name(f) => Some(f),
            _ => None,
        },
        _ => None,
    }
}

/// `e` with each free occurrence of a name replaced (a quantifier's binders, and a name an arm
/// binds as its whole pattern, shadow).
pub(crate) fn substitute(e: &Expr, by: &[(&str, &Expr)]) -> Expr {
    let shadowed: Vec<String> = match &e.kind {
        ExprKind::Quantified { binders, .. } => binders.iter().map(|b| b.name.text.clone()).collect(),
        ExprKind::ArmFn { pattern, .. } => match &pattern.kind {
            ExprKind::Name(x) => vec![x.clone()],
            _ => Vec::new(),
        },
        _ => Vec::new(),
    };
    let by: Vec<(&str, &Expr)> = by.iter().filter(|(n, _)| !shadowed.iter().any(|s| s == n)).copied().collect();
    if let ExprKind::Name(n) = &e.kind {
        if let Some((_, r)) = by.iter().find(|(m, _)| m == n) {
            return (*r).clone();
        }
    }
    if let ExprKind::ArmFn { pattern, body } = &e.kind {
        return Expr { kind: ExprKind::ArmFn { pattern: pattern.clone(), body: Box::new(substitute(body, &by)) }, span: e.span };
    }
    e.map_children(&mut |c| substitute(c, &by))
}
