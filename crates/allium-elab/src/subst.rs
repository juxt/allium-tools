//! Putting expressions in place of free names, without capture.
//!
//! One operation serves every rewrite of names the elaborator makes before reading a spec: the
//! arguments of a definition put in place in a filtered result type (`filters`), a contract's
//! parameters put in place in its claims, and the renamings of composition (an instance's names
//! qualified, a hook's parameters renamed to the action's).
//!
//! A quantifier's binders, the names an arm binds in its pattern and the binders of an `every`
//! effect shadow the names replaced. Where a replacement mentions a name the binder binds, the
//! binder is renamed first (`a` to `a'`), so the replacement keeps meaning what it meant where it
//! was written: `b := a` in `a -> ccy(a) = ccy(b)` gives `a' -> ccy(a') = ccy(a)`, never
//! `a -> ccy(a) = ccy(a)` (engine-binders-audit B1, B4).
//!
//! A name in a pattern is either a binder or a constant the pattern compares with (`none`, or
//! an alternative of a sum, `paid`); the surface cannot tell them apart, so the caller says which
//! names are constants, and those are never renamed.

use allium_surface::ast::*;
use std::collections::HashSet;

/// Built-in constants a pattern may name: never binders.
fn builtin_constant(n: &str) -> bool {
    matches!(n, "_" | "some" | "none" | "true" | "false")
}

fn no_constant(_: &str) -> bool {
    false
}

/// A substitution: what each free name is replaced by (`None` keeps it), and which names a
/// pattern compares with rather than binds.
pub(crate) struct Substitution<'a> {
    replace: &'a dyn Fn(&str) -> Option<Expr>,
    constant: &'a dyn Fn(&str) -> bool,
}

impl<'a> Substitution<'a> {
    pub(crate) fn new(replace: &'a dyn Fn(&str) -> Option<Expr>) -> Substitution<'a> {
        Substitution { replace, constant: &no_constant }
    }

    /// The names (besides `none`, `some`, `true` and `false`) a pattern compares with: the
    /// alternatives of the sums in scope.
    pub(crate) fn with_constants(self, constant: &'a dyn Fn(&str) -> bool) -> Substitution<'a> {
        Substitution { constant, ..self }
    }

    fn is_constant(&self, n: &str) -> bool {
        builtin_constant(n) || (self.constant)(n)
    }

    /// `e` with each free name replaced; names in `bound` are taken as bound around `e`.
    pub(crate) fn expr(&self, e: &Expr, bound: &mut Vec<String>) -> Expr {
        let span = e.span;
        let kind = match &e.kind {
            ExprKind::Name(n) => {
                if !bound.contains(n) {
                    if let Some(r) = (self.replace)(n) {
                        return r;
                    }
                }
                ExprKind::Name(n.clone())
            }
            ExprKind::Apply { function, args } => ExprKind::Apply {
                function: Box::new(self.expr(function, bound)),
                args: args.iter().map(|a| Arg { label: a.label.clone(), value: self.expr(&a.value, bound) }).collect(),
            },
            ExprKind::Field { target, field } => ExprKind::Field { target: Box::new(self.expr(target, bound)), field: field.clone() },
            // A context names a step or a frame (`initial`, `after process-restarts`), not a value.
            ExprKind::At { expr, context } => ExprKind::At { expr: Box::new(self.expr(expr, bound)), context: context.clone() },
            ExprKind::Not(x) => ExprKind::Not(Box::new(self.expr(x, bound))),
            ExprKind::Binary { op, left, right } => {
                ExprKind::Binary { op: *op, left: Box::new(self.expr(left, bound)), right: Box::new(self.expr(right, bound)) }
            }
            ExprKind::Quantified { quantifier, binders, body } => {
                // The binders' types are read outside the binders.
                let tys: Vec<Option<TypeExpr>> = binders.iter().map(|b| b.ty.as_ref().map(|t| self.binder_type(t, bound))).collect();
                let names: Vec<String> = binders.iter().map(|b| b.name.text.clone()).collect();
                let (names, body) = self.open(&names, body, bound);
                let body = self.under(&names, bound, |s, b| s.expr(&body, b));
                let binders = binders.iter().zip(names).zip(tys).map(|((b, n), ty)| Param { name: Name { text: n, span: b.name.span }, ty }).collect();
                ExprKind::Quantified { quantifier: *quantifier, binders, body: Box::new(body) }
            }
            ExprKind::Before { answer, frame, bound: b } => ExprKind::Before {
                answer: Box::new(self.expr(answer, bound)),
                frame: Box::new(self.expr(frame, bound)),
                bound: Box::new(self.expr(b, bound)),
            },
            // A pattern is left as written, but for a binder renamed to avoid capture.
            ExprKind::Match { scrutinee, arms } => ExprKind::Match {
                scrutinee: Box::new(self.expr(scrutinee, bound)),
                arms: arms
                    .iter()
                    .map(|a| {
                        let (pattern, body) = self.arm(&a.pattern, &a.body, bound);
                        ExprArm { pattern, body }
                    })
                    .collect(),
            },
            ExprKind::ArmFn { pattern, body } => {
                let (pattern, body) = self.arm(pattern, body, bound);
                ExprKind::ArmFn { pattern: Box::new(pattern), body: Box::new(body) }
            }
            ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(|x| self.expr(x, bound)).collect()),
            ExprKind::Map(entries) => ExprKind::Map(entries.iter().map(|(k, v)| (self.expr(k, bound), self.expr(v, bound))).collect()),
            ExprKind::Choice(xs) => ExprKind::Choice(xs.iter().map(|x| self.expr(x, bound)).collect()),
            other => other.clone(),
        };
        Expr { kind, span }
    }

    /// A type with the names inside its arguments replaced (its own name is kept).
    pub(crate) fn type_expr(&self, t: &TypeExpr, bound: &mut Vec<String>) -> TypeExpr {
        TypeExpr {
            name: t.name.clone(),
            args: t.args.iter().map(|a| self.expr(a, bound)).collect(),
            labelled: t.labelled.iter().map(|(l, a)| (l.clone(), self.expr(a, bound))).collect(),
            maybe: t.maybe,
            to: t.to.clone(),
            span: t.span,
        }
    }

    /// The type a binder ranges over, written in the claim (`Record |> all(r -> ...)`): its name
    /// is replaced too where the substitution renames it to another name (a library's `Record`
    /// qualified by the composition, `source.Record`), so a written binder type means inside a
    /// composition what it meant where it was written (2026-12-16).
    fn binder_type(&self, t: &TypeExpr, bound: &mut Vec<String>) -> TypeExpr {
        let mut out = self.type_expr(t, bound);
        if !bound.contains(&t.name.text) {
            if let Some(Expr { kind: ExprKind::Name(n), .. }) = (self.replace)(&t.name.text) {
                out.name = Name { text: n, span: t.name.span };
            }
        }
        out
    }

    /// An effect with each free name replaced.
    pub(crate) fn effect(&self, e: &Effect, bound: &mut Vec<String>) -> Effect {
        match e {
            Effect::Becomes { target, value } => Effect::Becomes { target: self.expr(target, bound), value: self.expr(value, bound) },
            Effect::Assign { target, value } => Effect::Assign { target: self.expr(target, bound), value: self.expr(value, bound) },
            Effect::Match(m) => Effect::Match(Match {
                scrutinee: self.expr(&m.scrutinee, bound),
                arms: m
                    .arms
                    .iter()
                    .map(|a| {
                        let leaves = self.pattern_binders(&a.pattern);
                        let (renamed, effects) = self.open_effects(&leaves, &a.effects, bound);
                        let pattern = rename_leaves(&a.pattern, &leaves, &renamed);
                        let effects = self.under(&renamed, bound, |s, b| effects.iter().map(|x| s.effect(x, b)).collect());
                        Arm { pattern, effects }
                    })
                    .collect(),
                span: m.span,
            }),
            Effect::Bare(x) => Effect::Bare(self.expr(x, bound)),
            Effect::Nothing(s) => Effect::Nothing(*s),
            Effect::Every { binders, effect } => {
                let names: Vec<String> = binders.iter().map(|b| b.name.text.clone()).collect();
                let (renamed, inner) = self.open_effects(&names, std::slice::from_ref(&**effect), bound);
                let inner = self.under(&renamed, bound, |s, b| s.effect(&inner[0], b));
                let binders = binders.iter().zip(renamed).map(|(b, n)| Param { name: Name { text: n, span: b.name.span }, ty: b.ty.as_ref().map(|t| self.binder_type(t, bound)) }).collect();
                Effect::Every { binders, effect: Box::new(inner) }
            }
        }
    }

    /// `pattern -> body`, the pattern's binders renamed where a replacement would be captured.
    fn arm(&self, pattern: &Expr, body: &Expr, bound: &mut Vec<String>) -> (Expr, Expr) {
        let leaves = self.pattern_binders(pattern);
        let (renamed, body) = self.open(&leaves, body, bound);
        let pattern = rename_leaves(pattern, &leaves, &renamed);
        // Every plain name of the pattern shadows (constants included, as they always have).
        let mut shadow: Vec<String> = pattern_leaves(&pattern);
        for n in &renamed {
            if !shadow.contains(n) {
                shadow.push(n.clone());
            }
        }
        let body = self.under(&shadow, bound, |s, b| s.expr(&body, b));
        (pattern, body)
    }

    /// The names a pattern binds: its plain names, but for the constants.
    fn pattern_binders(&self, pattern: &Expr) -> Vec<String> {
        let mut out = Vec::new();
        for n in pattern_leaves(pattern) {
            if !self.is_constant(&n) && !out.contains(&n) {
                out.push(n);
            }
        }
        out
    }

    /// Run `f` with `names` bound.
    fn under<T>(&self, names: &[String], bound: &mut Vec<String>, f: impl FnOnce(&Self, &mut Vec<String>) -> T) -> T {
        let mark = bound.len();
        bound.extend(names.iter().cloned());
        let out = f(self, bound);
        bound.truncate(mark);
        out
    }

    /// The names a replacement brings into `free` (the free names of a body under `binders`).
    fn introduced(&self, free: &HashSet<String>, binders: &[String], bound: &[String]) -> HashSet<String> {
        let mut out = HashSet::new();
        for n in free {
            if binders.contains(n) || bound.contains(n) {
                continue;
            }
            if let Some(r) = (self.replace)(n) {
                out.extend(free_names(&r));
            }
        }
        out
    }

    /// The binders of `body`, each renamed to a fresh name where a replacement for a free name
    /// of `body` mentions it, with `body` renamed to match.
    fn open(&self, binders: &[String], body: &Expr, bound: &[String]) -> (Vec<String>, Expr) {
        let free = free_names(body);
        let introduced = self.introduced(&free, binders, bound);
        let mut taken = all_names(body);
        taken.extend(introduced.iter().cloned());
        taken.extend(binders.iter().cloned());
        let mut names = binders.to_vec();
        let mut body = body.clone();
        for n in names.iter_mut() {
            if introduced.contains(n.as_str()) {
                let fresh = fresh_name(n, &taken);
                taken.insert(fresh.clone());
                body = rename_free(&body, n, &fresh);
                *n = fresh;
            }
        }
        (names, body)
    }

    /// As `open`, for effects.
    fn open_effects(&self, binders: &[String], effects: &[Effect], bound: &[String]) -> (Vec<String>, Vec<Effect>) {
        let mut free = HashSet::new();
        let mut taken = HashSet::new();
        for e in effects {
            effect_names(e, &mut free, &mut taken);
        }
        let introduced = self.introduced(&free, binders, bound);
        taken.extend(introduced.iter().cloned());
        taken.extend(binders.iter().cloned());
        let mut names = binders.to_vec();
        let mut effects = effects.to_vec();
        for n in names.iter_mut() {
            if introduced.contains(n.as_str()) {
                let fresh = fresh_name(n, &taken);
                taken.insert(fresh.clone());
                let to = name_expr(&fresh);
                let f = |m: &str| (m == n.as_str()).then(|| to.clone());
                let s = Substitution::new(&f);
                effects = effects.iter().map(|e| s.effect(e, &mut Vec::new())).collect();
                *n = fresh;
            }
        }
        (names, effects)
    }
}

/// `e` with each free occurrence of a name replaced, pairwise and at once; `constant` names the
/// constants a pattern may compare with.
pub(crate) fn substitute(e: &Expr, by: &[(&str, &Expr)], constant: &dyn Fn(&str) -> bool) -> Expr {
    let f = |n: &str| by.iter().find(|(m, _)| *m == n).map(|(_, r)| (*r).clone());
    Substitution::new(&f).with_constants(constant).expr(e, &mut Vec::new())
}

/// The alternatives of the sums among `members`: the names a pattern compares with.
pub(crate) fn alternatives<'m>(members: impl IntoIterator<Item = &'m Member>) -> HashSet<String> {
    let mut out = HashSet::new();
    for m in members {
        if let Member::Type(TypeDecl { definition: Some(TypeDef::Sum(alts)), .. }) = m {
            out.extend(alts.iter().map(|a| a.name.text.clone()));
        }
    }
    out
}

fn name_expr(n: &str) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span: Span::default() }
}

/// `n'`, `n''`, ...: the first not among `taken`.
fn fresh_name(n: &str, taken: &HashSet<String>) -> String {
    let mut m = format!("{n}'");
    while taken.contains(&m) {
        m.push('\'');
    }
    m
}

/// `e` with the free occurrences of `from` renamed to `to` (a name `e` does not mention).
fn rename_free(e: &Expr, from: &str, to: &str) -> Expr {
    let r = name_expr(to);
    let f = |n: &str| (n == from).then(|| r.clone());
    Substitution::new(&f).expr(e, &mut Vec::new())
}

/// A pattern with each leaf in `from` renamed to the name at the same place in `to`.
fn rename_leaves(p: &Expr, from: &[String], to: &[String]) -> Expr {
    if from == to {
        return p.clone();
    }
    let kind = match &p.kind {
        ExprKind::Name(n) => match from.iter().position(|m| m == n) {
            Some(i) => ExprKind::Name(to[i].clone()),
            None => ExprKind::Name(n.clone()),
        },
        ExprKind::Apply { function, args } => ExprKind::Apply {
            function: function.clone(),
            args: args.iter().map(|a| Arg { label: a.label.clone(), value: rename_leaves(&a.value, from, to) }).collect(),
        },
        ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(|x| rename_leaves(x, from, to)).collect()),
        ExprKind::Typed { expr, ty } => ExprKind::Typed { expr: Box::new(rename_leaves(expr, from, to)), ty: ty.clone() },
        ExprKind::Binary { op, left, right } => {
            ExprKind::Binary { op: *op, left: Box::new(rename_leaves(left, from, to)), right: Box::new(rename_leaves(right, from, to)) }
        }
        other => other.clone(),
    };
    Expr { kind, span: p.span }
}

/// The plain names in a pattern, outside the heads of its applications: the names it may bind.
pub(crate) fn pattern_leaves(p: &Expr) -> Vec<String> {
    match &p.kind {
        ExprKind::Name(n) => vec![n.clone()],
        ExprKind::Apply { args, .. } => args.iter().flat_map(|a| pattern_leaves(&a.value)).collect(),
        ExprKind::Tuple(xs) => xs.iter().flat_map(pattern_leaves).collect(),
        ExprKind::Typed { expr, .. } => pattern_leaves(expr),
        ExprKind::Binary { left, right, .. } => pattern_leaves(left).into_iter().chain(pattern_leaves(right)).collect(),
        _ => Vec::new(),
    }
}

/// The names free in `e`, read as `Substitution::expr` reads binders.
pub(crate) fn free_names(e: &Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    free_in(e, &mut Vec::new(), &mut out);
    out
}

fn free_in(e: &Expr, bound: &mut Vec<String>, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Name(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        ExprKind::At { expr, .. } => free_in(expr, bound, out),
        ExprKind::Quantified { binders, body, .. } => {
            for b in binders {
                if let Some(t) = &b.ty {
                    free_in_type(t, bound, out);
                }
            }
            let mark = bound.len();
            bound.extend(binders.iter().map(|b| b.name.text.clone()));
            free_in(body, bound, out);
            bound.truncate(mark);
        }
        ExprKind::ArmFn { pattern, body } => {
            let mark = bound.len();
            bound.extend(pattern_leaves(pattern));
            free_in(body, bound, out);
            bound.truncate(mark);
        }
        ExprKind::Match { scrutinee, arms } => {
            free_in(scrutinee, bound, out);
            for a in arms {
                let mark = bound.len();
                bound.extend(pattern_leaves(&a.pattern));
                free_in(&a.body, bound, out);
                bound.truncate(mark);
            }
        }
        ExprKind::Typed { .. } | ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_) => {}
        _ => {
            for c in e.children() {
                free_in(c, bound, out);
            }
        }
    }
}

fn free_in_type(t: &TypeExpr, bound: &mut Vec<String>, out: &mut HashSet<String>) {
    for a in t.args.iter().chain(t.labelled.iter().map(|(_, a)| a)) {
        free_in(a, bound, out);
    }
}

/// Every name `e` mentions, bound or free (what a fresh name must avoid).
fn all_names(e: &Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    all_in(e, &mut out);
    out
}

fn all_in(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Name(n) => {
            out.insert(n.clone());
        }
        ExprKind::Quantified { binders, body, .. } => {
            for b in binders {
                out.insert(b.name.text.clone());
                if let Some(t) = &b.ty {
                    for a in t.args.iter().chain(t.labelled.iter().map(|(_, a)| a)) {
                        all_in(a, out);
                    }
                }
            }
            all_in(body, out);
        }
        _ => {
            for c in e.children() {
                all_in(c, out);
            }
        }
    }
}

/// The free names (`free`) and every name (`all`) of an effect.
fn effect_names(e: &Effect, free: &mut HashSet<String>, all: &mut HashSet<String>) {
    let x = |ex: &Expr, free: &mut HashSet<String>, all: &mut HashSet<String>| {
        free.extend(free_names(ex));
        all_in(ex, all);
    };
    match e {
        Effect::Becomes { target, value } | Effect::Assign { target, value } => {
            x(target, free, all);
            x(value, free, all);
        }
        Effect::Bare(v) => x(v, free, all),
        Effect::Nothing(_) => {}
        Effect::Match(m) => {
            x(&m.scrutinee, free, all);
            for a in &m.arms {
                let leaves = pattern_leaves(&a.pattern);
                all.extend(leaves.iter().cloned());
                let mut inner = HashSet::new();
                for e in &a.effects {
                    effect_names(e, &mut inner, all);
                }
                free.extend(inner.into_iter().filter(|n| !leaves.contains(n)));
            }
        }
        Effect::Every { binders, effect } => {
            let names: Vec<String> = binders.iter().map(|b| b.name.text.clone()).collect();
            all.extend(names.iter().cloned());
            let mut inner = HashSet::new();
            effect_names(effect, &mut inner, all);
            free.extend(inner.into_iter().filter(|n| !names.contains(n)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use allium_surface::printer;

    fn n(x: &str) -> Expr {
        name_expr(x)
    }

    fn eq(l: Expr, r: Expr) -> Expr {
        Expr { kind: ExprKind::Binary { op: BinaryOp::Eq, left: Box::new(l), right: Box::new(r) }, span: Span::default() }
    }

    /// `match x` with arms `paid -> s = paid` and `y -> s = y`.
    fn status_match() -> Expr {
        let arm = |p: &str, body: Expr| ExprArm { pattern: n(p), body };
        Expr {
            kind: ExprKind::Match { scrutinee: Box::new(n("x")), arms: vec![arm("paid", eq(n("s"), n("paid"))), arm("y", eq(n("s"), n("y")))] },
            span: Span::default(),
        }
    }

    fn arms(e: &Expr) -> Vec<String> {
        let ExprKind::Match { arms, .. } = &e.kind else { panic!() };
        arms.iter().map(|a| format!("{} -> {}", printer::expr(&a.pattern), printer::expr(&a.body))).collect()
    }

    /// Why: an alternative named in a pattern is compared with, not bound, so renaming it would
    /// turn the arm into one that matches every value.
    #[test]
    fn a_constant_in_a_pattern_is_never_renamed() {
        let paid = n("paid");
        let is_paid = |c: &str| c == "paid";
        let e = substitute(&status_match(), &[("s", &paid)], &is_paid);
        assert_eq!(arms(&e), ["paid -> paid == paid", "y -> paid == y"]);
    }

    /// Why: a name a pattern binds is renamed where the replacement mentions it, so the
    /// replacement's `y` stays the outer one.
    #[test]
    fn a_pattern_binder_the_replacement_mentions_is_renamed() {
        let y = n("y");
        let e = substitute(&status_match(), &[("s", &y)], &|c| c == "paid");
        assert_eq!(arms(&e), ["paid -> y == paid", "y' -> y == y'"]);
    }
}
