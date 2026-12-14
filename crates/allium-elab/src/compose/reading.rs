//! The forms decided on 2026-12-14 (the close read and reference rewrite of race-gallery specimen
//! 04), read into the forms the composition already flattens. Each reading is provisional and is
//! said in the notes every design carries.
//!
//! * **A deployment is an ordinary value** (stop 8): `def production = PaymentSystem(requests:
//!   Queue(...), ...)`, the composition applied to real providers. Every top-level definition with
//!   no parameters whose body calls a component (`def desk-machine = CrashingHost(desk-site)`)
//!   is a binding of the deployment, so the deployment can pass it by name; the deployment is
//!   the one that calls a composition (a component holding instances), or, where several do, the
//!   one with a `@[check ...]` attribute.
//! * **Pattern guards** (stop 6): `when some(t) <- recorded-at(k), taken >= t + window then ...`
//!   is the action whose guard is `match recorded-at(k)` with the arm `some(t) -> taken >= t +
//!   window` (every other case false), and whose effects are taken under the same arm: the names
//!   the pattern binds are bound for the rest of the guard and for the effects, never chosen.

use super::{ex, head_name, nm};
use crate::elab::NoteKind;
use crate::error::ElabError;
use allium_surface::ast::*;
use allium_surface::parser::BIND_GUARD;
use allium_surface::printer;
use std::collections::HashSet;

/// A spec read in the forms of 2026-12-14, with the errors and notes of the reading.
pub(crate) struct Read {
    pub spec: Spec,
    pub errors: Vec<ElabError>,
    pub notes: Vec<(NoteKind, Span, String)>,
}

/// Read `spec`; `providers` are the component names the libraries declare.
pub(crate) fn read(spec: &Spec, providers: &HashSet<String>) -> Read {
    let mut out = Read { spec: spec.clone(), errors: Vec::new(), notes: Vec::new() };
    pattern_guards(&mut out);
    deployment(&mut out, providers);
    out
}

/// Is `e` a pattern guard, `pattern <- value`?
fn bind_guard(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::Apply { function, args } if head_name(function) == Some(BIND_GUARD) && args.len() == 2 => Some((&args[0].value, &args[1].value)),
        _ => None,
    }
}

/// The arms covering what `pattern` does not: `none` for `some(t)`, the other constructors of a
/// sum the spec declares, or `_`.
fn complement(pattern: &Expr, sums: &[(String, Vec<Alternative>)]) -> Vec<Expr> {
    let span = pattern.span;
    let wild = || ex(ExprKind::Name("_".into()), span);
    match head_name(pattern) {
        Some("some") => vec![ex(ExprKind::Name("none".into()), span)],
        Some("none") => vec![ex(ExprKind::Apply { function: Box::new(ex(ExprKind::Name("some".into()), span)), args: vec![Arg { label: None, value: wild() }] }, span)],
        Some(c) => match sums.iter().find(|(_, alts)| alts.iter().any(|a| a.name.text == c)) {
            Some((_, alts)) => alts
                .iter()
                .filter(|a| a.name.text != c)
                .map(|a| {
                    let f = ex(ExprKind::Name(a.name.text.clone()), span);
                    if a.payload.is_empty() {
                        f
                    } else {
                        ex(ExprKind::Apply { function: Box::new(f), args: a.payload.iter().map(|_| Arg { label: None, value: wild() }).collect() }, span)
                    }
                })
                .collect(),
            None => vec![wild()],
        },
        None => vec![wild()],
    }
}

fn pattern_guards(out: &mut Read) {
    let sums: Vec<(String, Vec<Alternative>)> = out
        .spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Member(Member::Type(TypeDecl { name, definition: Some(TypeDef::Sum(alts)), .. })) => Some((name.text.clone(), alts.clone())),
            _ => None,
        })
        .collect();
    let mut notes = Vec::new();
    for item in out.spec.items.iter_mut() {
        let Item::Component(c) = item else { continue };
        let cname = c.name.text.clone();
        for m in c.members.iter_mut() {
            let Member::Action(a) = m else { continue };
            let Some(at) = a.guard.iter().position(|g| bind_guard(g).is_some()) else { continue };
            let span = a.guard[at].span;
            let shown = printer::expr(&a.guard[at]);
            let bound: Vec<(Expr, Expr)> = a.guard.iter().filter_map(|g| bind_guard(g).map(|(p, v)| (p.clone(), v.clone()))).collect();
            a.guard = guard_from(&a.guard, at, &sums);
            if let Some(effects) = a.effects.take() {
                a.effects = Some(effects_from(&bound, effects, &sums));
            }
            notes.push((NoteKind::Assumed, span, format!(
                "action `{}` of `{cname}`: the pattern guard `{shown}` is read as a `match` on its value whose arm binds the pattern's names for the rest of the guard and for the effects; every other case is false (provisional, 2026-12-14)",
                a.name.text
            )));
        }
    }
    out.notes.extend(notes);
}

/// The guard `g1, p <- v, g2, ...` from position `at`: the conditions before it, then `match v`
/// with the arm `p -> g2 and ...` and every other case false.
fn guard_from(guard: &[Expr], at: usize, sums: &[(String, Vec<Alternative>)]) -> Vec<Expr> {
    let mut out: Vec<Expr> = guard[..at].to_vec();
    let (pattern, value) = bind_guard(&guard[at]).expect("a pattern guard");
    let span = guard[at].span;
    let rest = guard_from_rest(&guard[at + 1..], sums);
    let mut arms = vec![ExprArm { pattern: pattern.clone(), body: rest }];
    arms.extend(complement(pattern, sums).into_iter().map(|p| ExprArm { pattern: p, body: ex(ExprKind::Name("false".into()), span) }));
    // The arm keeps the pattern for the effects (see `effects_from`).
    out.push(ex(ExprKind::Match { scrutinee: Box::new(value.clone()), arms }, span));
    out
}

/// The conditions after a pattern guard, as one condition (a later pattern guard nests).
fn guard_from_rest(rest: &[Expr], sums: &[(String, Vec<Alternative>)]) -> Expr {
    if let Some(at) = rest.iter().position(|g| bind_guard(g).is_some()) {
        let mut parts = guard_from(rest, at, sums);
        let last = parts.pop().unwrap();
        return parts.into_iter().rev().fold(last, |acc, g| {
            let span = acc.span;
            ex(ExprKind::Binary { op: BinaryOp::And, left: Box::new(g), right: Box::new(acc) }, span)
        });
    }
    match rest.split_first() {
        None => ex(ExprKind::Name("true".into()), Span::default()),
        Some((first, more)) => more.iter().fold(first.clone(), |acc, g| {
            let span = acc.span;
            ex(ExprKind::Binary { op: BinaryOp::And, left: Box::new(acc), right: Box::new(g.clone()) }, span)
        }),
    }
}

/// The effects under the arms of the pattern guards: `match v` with `p -> effects` and `_ -> ()`.
/// The guard has already decided the arm, so the second is never taken.
fn effects_from(guards: &[(Expr, Expr)], effects: Vec<Effect>, sums: &[(String, Vec<Alternative>)]) -> Vec<Effect> {
    let mut effects = effects;
    for (pattern, value) in guards.iter().rev() {
        let span = value.span;
        let mut arms = vec![Arm { pattern: pattern.clone(), effects }];
        arms.extend(complement(pattern, sums).into_iter().map(|p| Arm { pattern: p, effects: vec![Effect::Nothing(span)] }));
        effects = vec![Effect::Match(Match { scrutinee: value.clone(), arms, span })];
    }
    effects
}

/// The deployment, from the definitions that call components.
fn deployment(out: &mut Read, providers: &HashSet<String>) {
    if out.spec.items.iter().any(|i| matches!(i, Item::Deploy(_))) {
        return;
    }
    let compositions: HashSet<String> = out
        .spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component && c.members.iter().any(|m| matches!(m, Member::Instance(_))) => Some(c.name.text.clone()),
            _ => None,
        })
        .collect();
    let components: HashSet<String> = out
        .spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component => Some(c.name.text.clone()),
            _ => None,
        })
        .chain(providers.iter().cloned())
        .collect();
    let checked: HashSet<String> = out
        .spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Attribute(a) if a.name.text == "check" => Some(a.target.text.clone()),
            _ => None,
        })
        .collect();
    // Definitions with no parameters whose body calls a component.
    let calls = |d: &Definition| d.params.is_empty() && head_name(&d.body).is_some_and(|h| components.contains(h));
    let defs: Vec<Definition> = out
        .spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Member(Member::Definition(d)) if calls(d) => Some(d.clone()),
            _ => None,
        })
        .collect();
    let deployments: Vec<&Definition> = defs.iter().filter(|d| head_name(&d.body).is_some_and(|h| compositions.contains(h))).collect();
    let chosen: Vec<&Definition> = if deployments.len() > 1 { deployments.iter().copied().filter(|d| checked.contains(&d.name.text)).collect() } else { deployments.clone() };
    let deployment = match (chosen.as_slice(), deployments.len()) {
        ([], 0) => return,
        ([d], _) => (*d).clone(),
        (_, _) => {
            let many = &deployments;
            out.errors.push(ElabError::at(
                many[1].span,
                Some(&format!("definition `{}`", many[1].name.text)),
                format!(
                    "{} each apply a composition to providers; one deployment is checked at a time: mark it with `@[check ...]`",
                    many.iter().map(|d| format!("`{}`", d.name.text)).collect::<Vec<_>>().join(", ")
                ),
            ));
            return;
        }
    };
    let names: HashSet<String> = defs.iter().map(|d| d.name.text.clone()).collect();
    out.spec.items.retain(|i| !matches!(i, Item::Member(Member::Definition(d)) if names.contains(&d.name.text)));
    let mut members: Vec<DeployMember> = defs
        .iter()
        .filter(|d| d.name.text != deployment.name.text)
        .map(|d| DeployMember::Binding(Binding { names: vec![d.name.clone()], alternatives: vec![d.body.clone()], span: d.span }))
        .collect();
    members.push(DeployMember::Binding(Binding { names: vec![deployment.name.clone()], alternatives: vec![deployment.body.clone()], span: deployment.span }));
    out.notes.push((NoteKind::Assumed, deployment.span, format!(
        "`{}` is the deployment: the composition `{}` applied to providers (decided 2026-12-14: no `deploy`){}",
        deployment.name.text,
        head_name(&deployment.body).unwrap_or_default(),
        if members.len() > 1 {
            format!(
                "; {} {} passed to it by name",
                defs.iter().filter(|d| d.name.text != deployment.name.text).map(|d| format!("`{}`", d.name.text)).collect::<Vec<_>>().join(", "),
                if defs.len() > 2 { "are" } else { "is" }
            )
        } else {
            String::new()
        }
    )));
    out.spec.items.push(Item::Deploy(Deploy { name: Some(nm(&deployment.name.text, deployment.name.span)), members, span: deployment.span }));
}
