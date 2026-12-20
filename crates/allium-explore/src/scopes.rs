//! Scopes as values (decided 2026-12-11).
//!
//! A scope is a value made by a library call and named with `def`, in the spec itself:
//!
//! ```text
//! def quick         = scope(sizes: { Transfer: 1, Account: 2 }, depth: 12)
//! def two-transfers = scope(sizes: { Transfer: 2, Account: 2 }, depth: 9)
//! def deep          = quick |> deeper(20) |> with-size(IdempotencyKey, 2)
//! ```
//!
//! Sizes are a map keyed by types, the depth separate; scopes compose with `|>`. `deeper(n)` runs
//! the search up to `n` steps (more than the scope's depth); `with-size(T, n)` sets one type's size.
//! Both names are provisional (allium-rnd `frontier/increments/provisional-names.md`).
//!
//! **Types are checked.** A key that is not an open type of the spec, a closed type (a sum, whose
//! values the spec fixes), a count below one, or a count the spec's own conditions forbid (no
//! instance the conditions admit has that many) is an error. The last is checked against the
//! instances the explorer builds, so a filter on a given's type or a `where` across values decides
//! it: `{ Transfer: 2, IdempotencyKey: 1 }` is refused because no two transfers share a key.
//!
//! **Types a scope leaves out are derived**: each takes the least size at which every count the
//! scope names is admitted, starting from one, and the ledger says what was derived and why. With
//! no scope and no explicit sizes or steps, every type is derived that way and the depth is the
//! tool's default; the ledger says so.

use crate::exec::Machine;
use crate::instance::{instances, instances_skipping, Scope};
use crate::model::Model;
use allium_surface::ast::*;
use allium_surface::printer;
use std::collections::BTreeMap;

/// A scope as the spec writes it: the sizes it names, and its depth.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeValue {
    pub sizes: BTreeMap<String, u32>,
    pub depth: u32,
}

/// How the run's scope came about, for the ledger.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Origin {
    /// Given as engine options (`--size`, `--steps`), or by a caller of the library.
    #[default]
    Options,
    /// The spec's named scope (`--scope quick`).
    Named(String),
    /// No scope given: derived from the spec.
    Derived,
}

/// The names `--scope` may give: the spec's scope definitions.
pub fn names(spec: &Spec) -> Vec<String> {
    let mut out: Vec<String> = defs(spec).iter().filter(|d| allium_elab::compose::call::is_scope_value(&d.body, spec)).map(|d| d.name.text.clone()).collect();
    for n in attribute_runs(spec) {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

/// The runs `@[check ...]` attributes name (decided 2026-12-12; read 2026-12-14): `fast`,
/// `thorough`, in the order first written.
pub fn attribute_runs(spec: &Spec) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for a in attributes(spec) {
        for x in &a.args {
            if let Some(l) = &x.label {
                if !out.contains(l) {
                    out.push(l.clone());
                }
            }
        }
    }
    out
}

fn attributes(spec: &Spec) -> Vec<&allium_surface::ast::Attribute> {
    spec.items.iter().filter_map(|i| match i {
        Item::Attribute(a) if a.name.text == "check" => Some(a),
        _ => None,
    }).collect()
}

/// A run read from the attributes: its scope, its numbers, and how each attribute was read.
pub type AttributeScope = (ScopeValue, Option<u64>, Vec<String>);

/// A run named by the `@[check ...]` attributes, read as a scope (provisional reading,
/// 2026-12-14): the number on a type or an entity is how many values it has; on a dimension, the
/// largest number chosen for it (the scope's numbers); on the deployment (a definition), the depth
/// in steps. With the numbers, and the lines saying how each was read.
pub fn attribute_scope(spec: &Spec, name: &str) -> Option<Result<AttributeScope, String>> {
    if !attribute_runs(spec).iter().any(|n| n == name) || defs(spec).iter().any(|d| d.name.text == name) {
        return None;
    }
    let mut sizes = BTreeMap::new();
    let mut depth = None;
    let mut numbers: Option<u64> = None;
    let mut read = Vec::new();
    for a in attributes(spec) {
        let Some(x) = a.args.iter().find(|x| x.label.as_deref() == Some(name)) else { continue };
        let n = match count(&x.value, &format!("`@[check {name} := ...]` on `{}`", a.target.text)) {
            Ok(n) => n,
            Err(m) => return Some(Err(m)),
        };
        let target = &a.target.text;
        let kind = spec.items.iter().find_map(|i| match i {
            Item::Member(allium_surface::ast::Member::Dimension(d)) if &d.name.text == target => Some("dimension"),
            Item::Member(allium_surface::ast::Member::Definition(d)) if &d.name.text == target => Some("definition"),
            Item::Member(allium_surface::ast::Member::Type(t)) if &t.name.text == target => Some("type"),
            Item::Member(allium_surface::ast::Member::Entity(e)) if &e.name.text == target => Some("entity"),
            _ => None,
        });
        match kind {
            Some("dimension") => {
                numbers = Some(numbers.map_or(n as u64, |m| m.max(n as u64)));
                read.push(format!("`{target}`: numbers up to {n}"));
            }
            Some("definition") => {
                if depth.is_some() {
                    return Some(Err(format!("`@[check {name} := ...]` gives a depth twice; it is written once, on the deployment")));
                }
                depth = Some(n);
                read.push(format!("`{target}`: runs up to {n} steps"));
            }
            Some(_) => {
                sizes.insert(target.clone(), n);
                read.push(format!("`{target}`: {n}"));
            }
            None => return Some(Err(format!("`@[check ...]` on `{target}`: not a type, an entity, a dimension or the deployment"))),
        }
    }
    let Some(depth) = depth else {
        return Some(Err(format!("run `{name}` has no depth: write `@[check {name} := n]` on the deployment")));
    };
    Some(Ok((ScopeValue { sizes, depth }, numbers, read)))
}

/// The budget the `@[budget ...]` attributes give run `name` (provisional spelling, 2026-12-15;
/// [`crate::budget`]): per run, a number (each provider's own action at most that many times per
/// run), a map of qualified actions to numbers, or both, written as two entries
/// (`@[budget thorough: 1, thorough: { requests.lose: 2 }]`) or in two attributes. Every
/// `@[budget ...]` is checked, whichever run is asked for. Whether a name is a provider's action is checked against the
/// designs ([`crate::budget::Asked::check`]).
pub fn attribute_budget(spec: &Spec, name: &str) -> Result<crate::budget::Asked, String> {
    let runs = names(spec);
    let mut by_run: BTreeMap<String, crate::budget::Asked> = BTreeMap::new();
    for a in spec.items.iter().filter_map(|i| match i {
        Item::Attribute(a) if a.name.text == "budget" => Some(a),
        _ => None,
    }) {
        let target = &a.target.text;
        // Withdrawn with the world record (decided 2026-12-19, A6): faults are dialled in the world
        // (`crashes := at-most(1, whole-run)` on a machine, `loss := ...` on a link); a file of an
        // earlier surface still reads it.
        if spec.surface == 0 || spec.surface > 20261219 {
            return Err(format!("`@[budget ...]` on `{target}` is withdrawn (decided 2026-12-19): faults are dialled in the world, on each machine (`crashes := at-most(1, whole-run)`) and link (`loss := at-most(2, whole-run)`); how far to search is the check's depth"));
        }
        if !defs(spec).iter().any(|d| &d.name.text == target) {
            return Err(format!("`@[budget ...]` on `{target}`: a budget is written on the deployment (a `def`), beside its `@[check ...]`"));
        }
        for x in &a.args {
            let Some(run) = &x.label else {
                return Err(format!("`@[budget ...]` names the run each budget is for (`@[budget thorough := 1]`); found `{}`", printer::expr(&x.value)));
            };
            if !runs.contains(run) {
                let named = if runs.is_empty() { "the spec names no run".to_string() } else { format!("the spec's runs are {}", runs.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")) };
                return Err(format!("`@[budget {run} := ...]`: no run `{run}`; {named}"));
            }
            let what = format!("`@[budget {run} := ...]`");
            let out = by_run.entry(run.clone()).or_default();
            match &x.value.kind {
                ExprKind::Number(_) => {
                    let n = count(&x.value, &format!("{what}'s budget"))?;
                    if out.each.replace(n).is_some() {
                        return Err(format!("{what} gives two numbers; a run has one number for every provider's own action, and a map for those it names"));
                    }
                }
                ExprKind::Map(entries) => {
                    for (k, v) in entries {
                        let action = action_key(k).ok_or_else(|| format!("{what}: `{}` is not a provider's action; name one qualified, as `requests.lose`", printer::expr(k)))?;
                        let n = count(v, &format!("the budget of `{action}`"))?;
                        if out.named.insert(action.clone(), n).is_some() {
                            return Err(format!("{what} gives `{action}` two budgets"));
                        }
                    }
                }
                _ => {
                    return Err(format!(
                        "{what} is a number (each provider's own action at most that many times per run) or a map from actions to numbers (`{{ requests.lose: 2 }}`); found `{}`",
                        printer::expr(&x.value)
                    ))
                }
            }
        }
    }
    Ok(by_run.remove(name).unwrap_or_default())
}

/// A qualified action as a key: `requests.lose`, `desk-machine.crashes`.
fn action_key(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Field { target, field } => match &target.kind {
            ExprKind::Name(n) => Some(format!("{n}.{field}")),
            _ => None,
        },
        _ => None,
    }
}

fn defs(spec: &Spec) -> Vec<&Definition> {
    spec.items
        .iter()
        .filter_map(|i| match i {
            Item::Member(Member::Definition(d)) => Some(d),
            _ => None,
        })
        .collect()
}

/// The named scope's value.
pub fn evaluate(spec: &Spec, name: &str) -> Result<ScopeValue, String> {
    let all = names(spec);
    let Some(d) = defs(spec).into_iter().find(|d| d.name.text == name && all.contains(&d.name.text)) else {
        return Err(if all.is_empty() {
            format!("the spec defines no scope, so `--scope {name}` names nothing (a scope is `def NAME = scope(sizes: {{ T: n }}, depth: d)`)")
        } else {
            format!("the spec defines no scope `{name}`; it defines {}", all.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", "))
        });
    };
    value(spec, &d.body, 0).map_err(|m| format!("{}:{}: in scope `{name}`: {m}", d.span.line, d.span.column))
}

fn value(spec: &Spec, e: &Expr, depth: usize) -> Result<ScopeValue, String> {
    if depth > 16 {
        return Err("the scopes it is built from refer to each other without end".into());
    }
    if let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &e.kind {
        let base = value(spec, left, depth + 1)?;
        return step(base, right);
    }
    match &e.kind {
        ExprKind::Name(n) => match defs(spec).into_iter().find(|d| &d.name.text == n && d.params.is_empty()) {
            Some(d) => value(spec, &d.body, depth + 1),
            None => Err(format!("`{n}` is not a scope the spec defines")),
        },
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(f) if f == "scope") => {
            let mut sizes = None;
            let mut depth_v = None;
            for a in args {
                match a.label.as_deref() {
                    Some("sizes") => sizes = Some(size_map(&a.value)?),
                    Some("depth") => depth_v = Some(count(&a.value, "the depth")?),
                    Some(l) => return Err(format!("`scope` takes `sizes:` and `depth:`; `{l}:` is not one of them")),
                    None => return Err(format!("`scope`'s arguments are named (`sizes: {{ ... }}`, `depth: n`); found `{}`", printer::expr(&a.value))),
                }
            }
            let (Some(sizes), Some(depth)) = (sizes, depth_v) else {
                return Err("`scope` needs both `sizes: { T: n, ... }` and `depth: n`".into());
            };
            if depth == 0 {
                return Err("a depth of 0 explores no run; give at least 1".into());
            }
            Ok(ScopeValue { sizes, depth })
        }
        _ => Err(format!("`{}` is not a scope: write `scope(sizes: {{ T: n }}, depth: d)`, a scope's name, or either piped through `deeper(n)` or `with-size(T, n)`", printer::expr(e))),
    }
}

/// One step of a pipe on a scope.
fn step(mut s: ScopeValue, right: &Expr) -> Result<ScopeValue, String> {
    let (f, args): (&str, Vec<&Expr>) = match &right.kind {
        ExprKind::Apply { function, args } => match &function.kind {
            ExprKind::Name(f) => (f.as_str(), args.iter().map(|a| &a.value).collect()),
            _ => return Err(format!("`{}` is not a step on a scope", printer::expr(right))),
        },
        ExprKind::Name(f) => (f.as_str(), Vec::new()),
        _ => return Err(format!("`{}` is not a step on a scope", printer::expr(right))),
    };
    match (f, args.as_slice()) {
        ("deeper", [n]) => {
            let n = count(n, "`deeper`'s depth")?;
            if n <= s.depth {
                return Err(format!("`deeper({n})` asks for runs up to {n} steps, which is not deeper than the scope's {}", s.depth));
            }
            s.depth = n;
            Ok(s)
        }
        ("with-size", [t, n]) => {
            let t = type_key(t)?;
            let n = count(n, &format!("the size of `{t}`"))?;
            s.sizes.insert(t, n);
            Ok(s)
        }
        ("deeper", _) => Err("`deeper` takes one argument, the depth: `deeper(20)`".into()),
        ("with-size", _) => Err("`with-size` takes a type and a count: `with-size(Transfer, 2)`".into()),
        _ => Err(format!("`{f}` is not a step on a scope (`deeper(n)`, `with-size(T, n)`)")),
    }
}

fn size_map(e: &Expr) -> Result<BTreeMap<String, u32>, String> {
    let ExprKind::Map(entries) = &e.kind else {
        return Err(format!("`sizes:` is a map from types to counts (`{{ Transfer: 1, Account: 2 }}`); found `{}`", printer::expr(e)));
    };
    let mut out = BTreeMap::new();
    for (k, v) in entries {
        let t = type_key(k)?;
        let n = count(v, &format!("the size of `{t}`"))?;
        if out.insert(t.clone(), n).is_some() {
            return Err(format!("`{t}` is given two sizes"));
        }
    }
    Ok(out)
}

/// A type as a key: `Transfer`, or a type of what a parameter is bound to, `source.Record`.
fn type_key(e: &Expr) -> Result<String, String> {
    match &e.kind {
        ExprKind::Name(n) => Ok(n.clone()),
        ExprKind::Field { target, field } => Ok(format!("{}.{field}", type_key(target)?)),
        _ => Err(format!("`{}` is not a type", printer::expr(e))),
    }
}

fn count(e: &Expr, what: &str) -> Result<u32, String> {
    match &e.kind {
        ExprKind::Number(n) => n.parse().map_err(|_| format!("{what} is a whole number; found `{n}`")),
        _ => Err(format!("{what} is a whole number; found `{}`", printer::expr(e))),
    }
}

// ---- Checking a scope against the spec, and deriving the sizes it leaves out --------------------

/// The scope a run uses, with what was derived, in words.
#[derive(Clone, Debug)]
pub struct Resolved {
    pub scope: Scope,
    pub derived: Vec<String>,
}

/// The types the spec names but whose values it fixes (sums, truth values): no scope sizes them.
fn closed_types(spec: &Spec) -> BTreeMap<String, usize> {
    let mut out: BTreeMap<String, usize> = [("Boolean".to_string(), 2)].into_iter().collect();
    for i in &spec.items {
        if let Item::Member(Member::Type(TypeDecl { name, definition: Some(TypeDef::Sum(alts)), .. })) = i {
            out.insert(name.text.clone(), alts.len());
        }
    }
    out
}

/// Check the sizes a scope names against the spec's open types (`known`: every open type of the
/// designs and of the extensions' checks), statically.
pub fn check_types(spec: &Spec, sizes: &BTreeMap<String, u32>, known: &[String], what: &str) -> Result<(), Vec<String>> {
    let closed = closed_types(spec);
    let mut errors = Vec::new();
    for (t, n) in sizes {
        if let Some(k) = closed.get(t) {
            errors.push(format!("{what}: `{t}` is not an open type: its {k} values are fixed by the spec, so a scope cannot size it"));
        } else if !known.contains(t) {
            errors.push(format!("{what}: `{t}` is not an open type of the spec (its open types are {})", known.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", ")));
        } else if *n == 0 {
            errors.push(format!("{what}: `{t}: 0` is a count the spec forbids: every instance holds at least one of each open type"));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Within `scope`: the largest size of each type some instance the spec's conditions admit has,
/// and how many candidates each condition discarded.
fn reached(m: &Model, scope: &Scope) -> (Vec<u32>, BTreeMap<String, usize>) {
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, census) = instances(m, &mut mach, scope);
    let mut most = vec![0u32; m.carriers.len()];
    for i in &insts {
        for (k, n) in i.sizes.iter().enumerate() {
            most[k] = most[k].max(*n);
        }
    }
    (most, census.refused)
}

/// Does every type reach the size the scope gives it, in some instance the conditions admit?
/// The types that fall short, with the size wanted; `None` if no instance is admitted at all.
/// The types that fall short, or none where no instance is admitted; and the refusals.
type Shortfall = (Option<Vec<(String, u32)>>, BTreeMap<String, usize>);

fn short_of(m: &Model, scope: &Scope) -> Shortfall {
    let (most, refused) = reached(m, scope);
    if most.iter().all(|n| *n == 0) && !m.carriers.is_empty() {
        return (None, refused);
    }
    let short = m
        .carriers
        .iter()
        .enumerate()
        .filter_map(|(k, c)| {
            let want = scope.size_of(&c.name);
            (most[k] < want).then(|| (c.name.clone(), want))
        })
        .collect();
    (Some(short), refused)
}

/// The conditions that forbid what `scope` asks for, with the verb that agrees with them
/// (`the filter on the type of `to` discards`): each one that, left unchecked, would admit it;
/// where none does alone, every condition that discarded a candidate, between them.
fn culprits(m: &Model, scope: &Scope) -> String {
    let (_, refused) = short_of(m, scope);
    let refusing: Vec<&String> = by_refusals(&refused);
    let alone: Vec<&String> = refusing
        .iter()
        .copied()
        .filter(|r| {
            let mut mach = Machine::new(&m.prog, scope.numbers);
            let (insts, _) = instances_skipping(m, &mut mach, scope, std::slice::from_ref(*r));
            m.carriers.iter().enumerate().all(|(k, c)| insts.iter().any(|i| i.sizes[k] >= scope.size_of(&c.name)))
        })
        .collect();
    let shown = |rs: &[&String]| -> String {
        let ws: Vec<String> = rs.iter().map(|r| refinement_words(r)).collect();
        match ws.as_slice() {
            [] => "the spec's conditions discard".into(),
            [one] => format!("{one} discards"),
            _ => format!("{}, between them, discard", allium_elab::system::and_list(&ws)),
        }
    };
    if alone.is_empty() {
        shown(&refusing)
    } else {
        shown(&alone)
    }
}

fn admitted(m: &Model, scope: &Scope) -> bool {
    matches!(short_of(m, scope).0, Some(s) if s.is_empty())
}

/// The conditions that discarded candidates, most first.
fn by_refusals(refused: &BTreeMap<String, usize>) -> Vec<&String> {
    let mut v: Vec<(&String, &usize)> = refused.iter().filter(|(_, n)| **n > 0).collect();
    v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    v.into_iter().map(|(r, _)| r).collect()
}

/// The scope for a run: `named` sizes (the scope's own, already checked by [`check_types`]) with
/// every other open type of the model derived: the least size, from one, at which each named count
/// is admitted by the spec's conditions. `base` gives everything else (numbers, caps,
/// reductions); `depth` the steps. `what` names the scope in messages.
pub fn resolve(m: &Model, base: &Scope, named: &BTreeMap<String, u32>, depth: u32, what: &str) -> Result<Resolved, Vec<String>> {
    let mut scope = base.clone();
    scope.sizes = named.iter().filter(|(t, _)| m.carriers.iter().any(|c| &c.name == *t)).map(|(t, n)| (t.clone(), *n)).collect();
    scope.default_size = 1;
    scope.steps = depth;
    // A derived type goes no higher than the largest named size, or 2.
    let cap = named.values().copied().max().unwrap_or(1).max(2);
    let free: Vec<String> = m.carriers.iter().map(|c| c.name.clone()).filter(|n| !named.contains_key(n)).collect();
    // Raise derived types, one at a time, until the conditions admit every named count.
    loop {
        let (short, refused) = short_of(m, &scope);
        if matches!(&short, Some(s) if s.is_empty()) {
            break;
        }
        let open: Vec<&String> = free.iter().filter(|t| scope.size_of(t) < cap).collect();
        // A type a refusing condition mentions, the condition refusing most first.
        let mentioned = by_refusals(&refused).into_iter().find_map(|r| {
            let rf = m.refinements.iter().find(|x| &x.name == r)?;
            open.iter().find(|t| m.carriers.iter().any(|c| &c.name == **t && rf.deps.contains(&c.cid))).copied()
        });
        let Some(raise) = mentioned.or_else(|| open.first().copied()).cloned() else {
            let why = culprits(m, &scope);
            let sizes = m.carriers.iter().map(|c| format!("{} {}", scope.size_of(&c.name), c.name)).collect::<Vec<_>>().join(", ");
            return Err(vec![match short {
                // Every check first shows a world exists (decided 2026-12-18, cold review Q6).
                None => format!("the assumptions cannot all hold together: {what} admits no instance at all ({sizes}): {why} every candidate"),
                Some(s) => format!(
                    "{what}: {} is a count the spec forbids within this scope: no instance the spec's conditions admit has it, since {why} every candidate that would ({sizes})",
                    s.iter().map(|(t, n)| format!("`{t}: {n}`")).collect::<Vec<_>>().join(", ")
                ),
            }]);
        };
        let n = scope.size_of(&raise) + 1;
        scope.sizes.insert(raise, n);
    }
    // Then take back every raise not needed, so each derived size is the least that works.
    for t in &free {
        while scope.size_of(t) > 1 {
            let mut lower = scope.clone();
            lower.sizes.insert(t.clone(), scope.size_of(t) - 1);
            if !admitted(m, &lower) {
                break;
            }
            scope = lower;
        }
        if scope.size_of(t) == 1 {
            scope.sizes.remove(t);
        }
    }
    // Why each derived size is what it is.
    let mut derived = Vec::new();
    for t in &free {
        let n = scope.size_of(t);
        if n <= 1 {
            continue;
        }
        let mut lower = scope.clone();
        lower.sizes.insert(t.clone(), n - 1);
        let (short, _) = short_of(m, &lower);
        let why = culprits(m, &lower);
        derived.push(match short {
            Some(s) if !s.is_empty() => format!(
                "{t}: {n}, since with {} {t} {why} every instance with {}",
                n - 1,
                s.iter().map(|(x, k)| format!("{k} {x}")).collect::<Vec<_>>().join(", ")
            ),
            _ => format!("{t}: {n}, since with {} {t} {why} every candidate", n - 1),
        });
    }
    Ok(Resolved { scope, derived })
}

/// A refinement's fact name in the spec's words.
pub fn refinement_words(fact: &str) -> String {
    if let Some(g) = fact.strip_suffix(".filter") {
        format!("the filter on the type of `{g}`")
    } else if let Some(g) = fact.strip_suffix(".where") {
        format!("the `where` of `{g}`")
    } else if let Some(g) = fact.strip_suffix(".assumption") {
        format!("the assumption `{g}` (asserted, not proved)")
    } else if let Some(g) = fact.strip_suffix(".identity") {
        format!("`{g}` as a business identity (by construction)")
    } else {
        format!("`{fact}`")
    }
}

/// The scope as the spec would write it: `scope(sizes: { Transfer: 1, Account: 2 }, depth: 12)`.
pub fn written(s: &ScopeValue) -> String {
    let sizes: Vec<String> = s.sizes.iter().map(|(t, n)| format!("{t}: {n}")).collect();
    format!("scope(sizes: {{ {} }}, depth: {})", sizes.join(", "), s.depth)
}
