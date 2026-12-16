//! The core forms decided on 2026-12-16 read into the record every later stage already reads,
//! and the lints that go with them (a tool's warnings, not errors).
//!
//! * An entity's identity read as a field, `p.key` (decided 2026-12-16), is the identity applied,
//!   `key(p)`, as the elaborator has always read it. Only identities the file declares
//!   (`entity Payment(key : IdempotencyKey)`) are read so.
//! * A guard `recorded-at(k) |> any(t -> c1 and c2)` over a maybe (core forms Q9: a maybe is a
//!   collection of at most one) is the pattern guard it replaces, `some(t) <- recorded-at(k)`,
//!   then `c1`, `c2`. Only a state or given the file declares with a maybe result is read so.

use crate::ast::*;
use crate::parser::BIND_GUARD;
use std::collections::BTreeSet;

/// Read the decided forms into the record later stages read (see the module's comment).
pub fn read_as_before(spec: &mut Spec) {
    let ids = identities(spec);
    let world_maybes = maybes(spec.items.iter().filter_map(|i| match i {
        Item::Member(m) => Some(m),
        _ => None,
    }));
    for item in spec.items.iter_mut() {
        match item {
            Item::Member(m) => member(m, &ids, &world_maybes),
            Item::Component(c) => {
                let mut ms = world_maybes.clone();
                ms.extend(maybes(c.members.iter()));
                for m in c.members.iter_mut() {
                    member(m, &ids, &ms);
                }
            }
            Item::Reopen(r) => {
                for m in r.members.iter_mut() {
                    member(m, &ids, &world_maybes);
                }
            }
            Item::Deploy(d) => {
                for m in d.members.iter_mut() {
                    match m {
                        DeployMember::Binding(b) => b.alternatives = b.alternatives.iter().map(|e| field(e, &ids)).collect(),
                        DeployMember::Claim(c) => c.body = c.body.as_ref().map(|e| field(e, &ids)),
                        DeployMember::Placeholder(_) => {}
                    }
                }
            }
            _ => {}
        }
    }
}

/// The identities the file declares (`key` in `entity Payment(key : K)`).
fn identities(spec: &Spec) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for i in &spec.items {
        let ms: Vec<&Member> = match i {
            Item::Member(m) => vec![m],
            Item::Component(c) => c.members.iter().collect(),
            _ => continue,
        };
        for m in ms {
            if let Member::Entity(e) = m {
                out.extend(e.identity.iter().map(|p| p.name.text.clone()));
            }
        }
    }
    out
}

/// The states and givens among `ms` whose result is a maybe.
fn maybes<'a>(ms: impl Iterator<Item = &'a Member>) -> BTreeSet<String> {
    ms.filter_map(|m| match m {
        Member::State(s) if s.result.as_ref().is_some_and(|t| t.maybe) => Some(s.name.text.clone()),
        Member::Given(g) if g.result.maybe => Some(g.name.text.clone()),
        _ => None,
    })
    .collect()
}

/// `e` names a maybe the file declares: `recorded-at(k)`, `pending`.
fn is_maybe(e: &Expr, maybes: &BTreeSet<String>) -> bool {
    match &e.kind {
        ExprKind::Name(n) => maybes.contains(n),
        ExprKind::Apply { function, .. } => matches!(&function.kind, ExprKind::Name(n) if maybes.contains(n)),
        _ => false,
    }
}

fn field(e: &Expr, ids: &BTreeSet<String>) -> Expr {
    let e = e.map_children(&mut |c| field(c, ids));
    match &e.kind {
        ExprKind::Field { target, field } if ids.contains(field) => Expr {
            span: e.span,
            kind: ExprKind::Apply {
                function: Box::new(Expr { kind: ExprKind::Name(field.clone()), span: e.span }),
                args: vec![Arg { label: None, value: (**target).clone() }],
            },
        },
        _ => e,
    }
}

fn member(m: &mut Member, ids: &BTreeSet<String>, maybes: &BTreeSet<String>) {
    let f = |e: &Expr| field(e, ids);
    match m {
        Member::Action(a) => {
            let mut guard = Vec::new();
            for g in &a.guard {
                let g = f(g);
                match any_over_maybe(&g, maybes) {
                    Some((x, m, body)) => {
                        let some = Expr { span: x.span, kind: ExprKind::Apply { function: Box::new(Expr { span: x.span, kind: ExprKind::Name("some".into()) }), args: vec![Arg { label: None, value: x }] } };
                        let bind = Expr { span: g.span, kind: ExprKind::Apply { function: Box::new(Expr { span: g.span, kind: ExprKind::Name(BIND_GUARD.into()) }), args: vec![Arg { label: None, value: some }, Arg { label: None, value: m }] } };
                        guard.push(bind);
                        guard.extend(split_and(body));
                    }
                    None => guard.push(g),
                }
            }
            a.guard = guard;
            a.on = a.on.as_ref().map(f);
            if let Some(es) = &mut a.effects {
                for e in es.iter_mut() {
                    *e = effect(e, &f);
                }
            }
        }
        Member::Claim(c) => c.body = c.body.as_ref().map(f),
        Member::Definition(d) => d.body = f(&d.body),
        Member::State(s) => s.start = s.start.as_ref().map(f),
        Member::Given(g) => {
            g.narrowed = g.narrowed.iter().map(f).collect();
            g.fact = g.fact.as_ref().map(f);
        }
        Member::Instance(i) => i.call = f(&i.call),
        Member::Supply(s) => s.body = f(&s.body),
        _ => {}
    }
}

/// `m |> any(x -> body)` with `m` a maybe the file declares: `x`, `m`, `body`.
fn any_over_maybe(g: &Expr, maybes: &BTreeSet<String>) -> Option<(Expr, Expr, Expr)> {
    let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &g.kind else { return None };
    let ExprKind::Apply { function, args } = &right.kind else { return None };
    if !matches!(&function.kind, ExprKind::Name(n) if n == "any") || args.len() != 1 || !is_maybe(left, maybes) {
        return None;
    }
    let ExprKind::ArmFn { pattern, body } = &args[0].value.kind else { return None };
    if !matches!(&pattern.kind, ExprKind::Name(n) if n != "_") {
        return None;
    }
    Some(((**pattern).clone(), (**left).clone(), (**body).clone()))
}

fn split_and(e: Expr) -> Vec<Expr> {
    match e.kind {
        ExprKind::Binary { op: BinaryOp::And, left, right } => {
            let mut out = split_and(*left);
            out.push(*right);
            out
        }
        kind => vec![Expr { kind, span: e.span }],
    }
}

fn effect(e: &Effect, f: &dyn Fn(&Expr) -> Expr) -> Effect {
    match e {
        Effect::Becomes { target, value } => Effect::Becomes { target: f(target), value: f(value) },
        Effect::Assign { target, value } => Effect::Assign { target: f(target), value: f(value) },
        Effect::Bare(x) => Effect::Bare(f(x)),
        Effect::Match(m) => Effect::Match(Match {
            scrutinee: f(&m.scrutinee),
            arms: m.arms.iter().map(|a| Arm { pattern: a.pattern.clone(), effects: a.effects.iter().map(|e| effect(e, f)).collect() }).collect(),
            span: m.span,
        }),
        Effect::Every { binders, effect: inner } => Effect::Every { binders: binders.clone(), effect: Box::new(effect(inner, f)) },
        Effect::Nothing(s) => Effect::Nothing(*s),
    }
}

/// A tool's warning: where, and what.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    pub line: u32,
    pub column: u32,
    pub message: String,
}

impl std::fmt::Display for Warning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}: warning: {}", self.line, self.column, self.message)
    }
}

/// The lints of the decided forms (warnings, never errors): `all` over a maybe in a guard, which
/// holds when the maybe is empty (core forms Q9: `all` on an empty collection is true).
pub fn warnings(spec: &Spec) -> Vec<Warning> {
    let world = maybes(spec.items.iter().filter_map(|i| match i {
        Item::Member(m) => Some(m),
        _ => None,
    }));
    let mut out = Vec::new();
    for i in &spec.items {
        let Item::Component(c) = i else { continue };
        let mut ms = world.clone();
        ms.extend(maybes(c.members.iter()));
        for m in &c.members {
            let Member::Action(a) = m else { continue };
            for g in &a.guard {
                let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &g.kind else { continue };
                let ExprKind::Apply { function, .. } = &right.kind else { continue };
                if matches!(&function.kind, ExprKind::Name(n) if n == "all") && is_maybe(left, &ms) {
                    out.push(Warning {
                        line: g.span.line,
                        column: g.span.column,
                        message: format!(
                            "in the guard of action `{}`: `{}` is a maybe, and `all` over it holds when it is empty (`none`), so the step is enabled there too; write `|> any(...)` if the value must be present (core forms Q9, 2026-12-16)",
                            a.name.text,
                            crate::printer::expr(left)
                        ),
                    });
                }
            }
        }
    }
    out
}
