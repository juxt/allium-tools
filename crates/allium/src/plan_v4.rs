//! Test obligations for a v4 spec (`allium plan` over v4). The v3 test-plan runs the v3 parser and
//! cannot see v4 constructs; this walks the v4 module and emits obligations per checkable claim.
//!
//! Unlike v3 (one generic obligation per item), this decomposes each invariant and action by the
//! STRUCTURE of its predicate, so one invariant implies several delineated, actionable obligations:
//! an inequality yields boundary cases (on, inside, outside); a `follows`-relational implication
//! yields adjacency, first-row, chain and ordering cases; an equality yields exact-match,
//! off-by-ε and input value-class coverage; an aggregate yields closing-total, last-row cardinality
//! and a differential-vs-per-row witness; an action yields per-guard precondition tests, per-ensures
//! postcondition tests, a frame test and (where it applies) a resolve-once test.
//!
//! The other load-bearing obligations are the OBJECTIVE anti-vacuity floor (a do-nothing
//! implementation satisfies every safety invariant; the objective is the test it fails) and, for
//! each quantified invariant, a non-vacuity obligation (an empty population passes trivially).

use allium_v4::expr::{self, BinOp, Expr, Quant, UnOp};
use serde::Serialize;
use std::collections::{BTreeSet, HashMap};

#[derive(Serialize)]
pub struct V4Plan {
    pub language_version: u32,
    pub obligations: Vec<Obligation>,
}

#[derive(Serialize, Default)]
pub struct Obligation {
    /// safety | vacuity | boundary | mutation | value-class | relational | ordering | aggregate |
    /// cardinality | differential | action | precondition | postcondition | frame | resolve-once |
    /// objective | budget | monitor | contract
    pub category: &'static str,
    pub subject: String,
    /// The one-line intent: what a test must establish.
    pub obligation: String,
    /// The facet of the spec this came from (the sub-expression, guard conjunct, etc.).
    #[serde(skip_serializing_if = "String::is_empty")]
    pub from: String,
    /// How to build the state/inputs for the test.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub construct: String,
    /// The input value classes to sample (property-based coverage).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub vary: Vec<String>,
    /// The exact predicate the test asserts.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub oracle: String,
    /// Whether the constructed state should satisfy the oracle (`holds`) or breach it (`violated`).
    #[serde(skip_serializing_if = "String::is_empty")]
    pub expect: String,
    /// What an implementation that fails this obligation looks like — the bug the test catches.
    pub falsified_by: String,
}

impl Obligation {
    fn new(category: &'static str, subject: String, obligation: String) -> Self {
        Self { category, subject, obligation, ..Default::default() }
    }
    fn from(mut self, s: impl Into<String>) -> Self { self.from = s.into(); self }
    fn construct(mut self, s: impl Into<String>) -> Self { self.construct = s.into(); self }
    fn vary(mut self, v: Vec<String>) -> Self { self.vary = v; self }
    fn oracle(mut self, s: impl Into<String>) -> Self { self.oracle = s.into(); self }
    fn expect(mut self, s: &str) -> Self { self.expect = s.to_string(); self }
    fn falsified(mut self, s: impl Into<String>) -> Self { self.falsified_by = s.into(); self }
}

pub fn generate(module: &allium_v4::ast::Module, src: &str) -> V4Plan {
    use allium_v4::ast::{DeclKind, ItemKind};
    let mut obligations = Vec::new();
    for d in &module.decls {
        if d.kind != DeclKind::Component {
            continue; // contracts and other decls carry no directly-testable behaviour here
        }
        let comp = &d.name;

        // observable name -> declared type (the `State` body span holds the type text, e.g. "Money")
        let mut obs: HashMap<String, String> = HashMap::new();
        for it in &d.items {
            if it.kind == ItemKind::State {
                if let Some(n) = &it.name {
                    let ty = it.body.map(|b| b.slice(src).trim().to_string()).unwrap_or_default();
                    obs.insert(n.clone(), ty);
                }
            }
        }

        for it in &d.items {
            let name = it.name.clone().unwrap_or_default();
            match it.kind {
                ItemKind::Invariant => {
                    let subj = format!("{comp}.{name}");
                    match it.effective_body_src(src) {
                        Some(txt) => {
                            let body = allium_v4::parse_predicate(&txt).0;
                            obligations.extend(decompose_invariant(comp, &name, &body, &obs));
                        }
                        None => obligations.push(
                            Obligation::new("safety", subj, format!("invariant `{name}` holds in every reachable state"))
                                .falsified("an action sequence that reaches a state violating it"),
                        ),
                    }
                }
                ItemKind::Action => obligations.extend(decompose_action(comp, &name, it, src, &obs)),
                ItemKind::Prevent => obligations.extend(prevent_obligations(comp, it, src)),
                ItemKind::Fault if it.modifiers.iter().any(|m| m == "monitored") => {
                    obligations.push(
                        Obligation::new("monitor", format!("{comp}.{name}"), format!("monitored fault `{name}` never holds over a run"))
                            .construct("replay an execution trace through the monitor")
                            .oracle(format!("`{name}` is false on every row"))
                            .expect("holds")
                            .falsified(format!("a trace row on which `{name}` holds")),
                    );
                }
                ItemKind::Objective => {
                    let p = allium_v4::analyse::parse_objective_body(it.body.map(|b| b.slice(src)).unwrap_or(""));
                    let g = if p.goal.is_empty() { "the goal".to_string() } else { format!("`{}`", p.goal) };
                    let bound = p.bound.as_deref().map(|b| format!(" within `{b}`")).unwrap_or_default();
                    let via = p.measure.as_deref().map(|m| format!(" (progress: `{m}` decreases to its floor)")).unwrap_or_default();
                    obligations.push(
                        Obligation::new("objective", format!("{comp}.{name}"), format!("the objective {g} is REACHED{bound}{via}"))
                            .falsified(format!("an implementation that never achieves {g} — e.g. a do-nothing implementation that satisfies every safety invariant but makes no progress (the anti-vacuity test)")),
                    );
                }
                ItemKind::Budget => {
                    let metric = it.body.map(|b| b.slice(src).split_whitespace().next().unwrap_or("metric")).unwrap_or("metric");
                    obligations.push(
                        Obligation::new("budget", format!("{comp}.budget"), format!("`{metric}` stays within budget over its window (monitored)"))
                            .falsified("a run whose measured percentile/rate breaches the threshold"),
                    );
                }
                _ => {}
            }
        }
        for sat in &d.satisfies {
            obligations.push(
                Obligation::new("contract", format!("{comp} satisfies {}", sat.ty), format!("`{comp}` honours every promise of contract `{}`", sat.ty))
                    .falsified("a reachable state where the component's invariants do not entail a promise"),
            );
        }
    }
    V4Plan { language_version: 4, obligations }
}

// --------------------------------------------------------------------------- invariants

fn decompose_invariant(comp: &str, name: &str, body: &Expr, obs: &HashMap<String, String>) -> Vec<Obligation> {
    let subj = format!("{comp}.{name}");
    let mut out = Vec::new();

    let mut qvars = Vec::new();
    let mut qty = None;
    let core = peel_every(body, &mut qvars, &mut qty);

    if !qvars.is_empty() {
        let dom = qty.clone().map(|t| format!("`{t}`")).unwrap_or_else(|| "element".into());
        out.push(
            Obligation::new("vacuity", subj.clone(), format!("`{name}` is checked against a non-empty population, not vacuously true"))
                .from(format!("every {} :: ...", qvars.join(", ")))
                .construct(format!("a trace/state with at least one {dom} (non-empty population)"))
                .oracle("the quantified body is evaluated at least once (population >= 1)")
                .expect("holds")
                .falsified("an empty population passes trivially, so a do-nothing implementation stays green"),
        );
    }

    decompose_core(&subj, name, core, obs, &mut out);

    if out.is_empty() {
        out.push(
            Obligation::new("safety", subj, format!("invariant `{name}` holds in every reachable state"))
                .falsified("an action sequence that reaches a state violating it"),
        );
    }
    out
}

fn decompose_core(subj: &str, name: &str, core: &Expr, obs: &HashMap<String, String>, out: &mut Vec<Obligation>) {
    match core {
        Expr::Binary { op: BinOp::And, .. } => {
            let mut parts = Vec::new();
            flatten_and(core, &mut parts);
            for p in parts {
                decompose_core(subj, name, p, obs, out);
            }
        }
        Expr::Binary { op: BinOp::Implies, lhs, rhs } => {
            if mentions(lhs, "follows") {
                relational_obligations(subj, name, lhs, rhs, obs, out);
            } else if mentions(lhs, "is_last") || contains_sum(rhs) {
                aggregate_obligations(subj, name, lhs, rhs, out);
            } else {
                generic_implication(subj, name, lhs, rhs, out);
            }
        }
        Expr::Binary { op: op @ (BinOp::Ge | BinOp::Le | BinOp::Gt | BinOp::Lt), lhs, rhs } => {
            inequality_obligations(subj, name, op, lhs, rhs, out);
        }
        Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
            equality_obligations(subj, name, lhs, rhs, obs, out);
        }
        _ => out.push(
            Obligation::new("safety", subj.to_string(), format!("invariant `{name}` holds: {}", expr::render(core)))
                .oracle(expr::render(core))
                .expect("holds")
                .falsified("a reachable state violating it"),
        ),
    }
}

fn inequality_obligations(subj: &str, name: &str, op: &BinOp, lhs: &Expr, rhs: &Expr, out: &mut Vec<Obligation>) {
    let (l, r, s) = (expr::render(lhs), expr::render(rhs), op_sym(op));
    let pred = format!("{l} {s} {r}");
    let from = format!("{name}: {pred}  [inequality]");
    let (inside, outside) = match op {
        BinOp::Ge | BinOp::Gt => ("one minor unit above", "one minor unit below"),
        _ => ("one minor unit below", "one minor unit above"),
    };
    out.push(
        Obligation::new("boundary", subj.to_string(), format!("`{name}` holds with {l} exactly on the limit {r}"))
            .from(from.clone()).construct(format!("a state where {l} == {r}")).oracle(pred.clone()).expect("holds")
            .falsified(format!("the boundary value ({l} == {r}) is rejected")),
    );
    out.push(
        Obligation::new("boundary", subj.to_string(), format!("`{name}` holds with {l} {inside} {r}"))
            .from(from.clone()).construct(format!("a state where {l} is {inside} {r}")).oracle(pred.clone()).expect("holds")
            .falsified(format!("an in-range {l} is rejected")),
    );
    out.push(
        Obligation::new("boundary", subj.to_string(), format!("`{name}` is violated with {l} {outside} {r}"))
            .from(from).construct(format!("a state where {l} is {outside} {r}, reached by a legal action")).oracle(pred).expect("violated")
            .falsified(format!("an out-of-range {l} ({outside} {r}) is accepted")),
    );
}

fn equality_obligations(subj: &str, name: &str, lhs: &Expr, rhs: &Expr, obs: &HashMap<String, String>, out: &mut Vec<Obligation>) {
    let (l, r) = (expr::render(lhs), expr::render(rhs));
    let pred = format!("{l} = {r}");
    let from = format!("{name}: {pred}  [equality]");
    out.push(
        Obligation::new("safety", subj.to_string(), format!("`{name}` holds: {pred}"))
            .from(from.clone()).construct(format!("a state satisfying {pred}")).oracle(pred.clone()).expect("holds")
            .falsified("the two sides disagree in a reachable state"),
    );
    out.push(
        Obligation::new("mutation", subj.to_string(), format!("`{name}` is violated by an off-by-ε {r}"))
            .from(from.clone()).construct(format!("perturb {r} by one minor unit")).oracle(pred.clone()).expect("violated")
            .falsified(format!("an implementation that lets {r} drift from {l} still passes")),
    );
    let mut flowing = BTreeSet::new();
    collect_obs(lhs, obs, &mut flowing);
    collect_obs(rhs, obs, &mut flowing);
    let classes = value_classes(&flowing, obs);
    if !classes.is_empty() {
        out.push(
            Obligation::new("value-class", subj.to_string(), format!("`{name}` holds across the input value classes of {}", join_set(&flowing)))
                .from(from).construct("sample each value class below").vary(classes).oracle(pred).expect("holds")
                .falsified("a value class the implementation mishandles (e.g. amounts with no exact binary representation)"),
        );
    }
}

fn relational_obligations(subj: &str, name: &str, ante: &Expr, cons: &Expr, obs: &HashMap<String, String>, out: &mut Vec<Obligation>) {
    let (a, c) = (expr::render(ante), expr::render(cons));
    let from = format!("{name}: {a} implies {c}  [ordered/relational]");
    let mut flowing = BTreeSet::new();
    collect_obs(cons, obs, &mut flowing);
    let classes = value_classes(&flowing, obs);
    out.push(
        Obligation::new("relational", subj.to_string(), format!("`{name}` holds on every consecutive pair"))
            .from(from.clone()).construct(format!("two adjacent elements with {a}; assert {c}")).vary(classes).oracle(c.clone()).expect("holds")
            .falsified(format!("a consecutive pair where {c} fails")),
    );
    out.push(
        Obligation::new("boundary", subj.to_string(), format!("`{name}` does not constrain the first element (no predecessor)"))
            .from(from.clone()).construct("a single-element trace, and the first element of a longer one")
            .oracle(format!("{a} is absent, so the implication is vacuous; a companion invariant must pin the first element"))
            .expect("holds").falsified("the suite omits the first-row / one-row case and misses an unpinned opening value"),
    );
    out.push(
        Obligation::new("relational", subj.to_string(), format!("`{name}` holds across a chain of three or more"))
            .from(from.clone()).construct("a run of >= 3 ordered elements").oracle(c.clone()).expect("holds")
            .falsified("an error that cancels between adjacent pairs but accumulates over a longer run"),
    );
    out.push(
        Obligation::new("ordering", subj.to_string(), format!("`{name}`'s order relation is a strict linear order"))
            .from(from).construct("a trace with a gap, duplicate or cycle in the order")
            .oracle("the order has exactly one first and one last element and no cycles")
            .expect("violated").falsified("a malformed ordering is accepted and adjacent pairs are mis-compared"),
    );
    if let Expr::Binary { op: BinOp::Eq, .. } = cons {
        out.push(
            Obligation::new("mutation", subj.to_string(), format!("`{name}` is violated by an off-by-ε successor"))
                .from(format!("{name}: {c}")).construct(format!("perturb the successor side of {c} by one minor unit"))
                .oracle(c).expect("violated").falsified("a drift between adjacent elements passes"),
        );
    }
}

fn aggregate_obligations(subj: &str, name: &str, ante: &Expr, cons: &Expr, out: &mut Vec<Obligation>) {
    let (a, c) = (expr::render(ante), expr::render(cons));
    let from = format!("{name}: {a} implies {c}  [aggregate/closing]");
    out.push(
        Obligation::new("aggregate", subj.to_string(), format!("`{name}`: the closing aggregate is correct"))
            .from(from.clone()).construct("a full trace; assert the closing row's aggregate").oracle(c.clone()).expect("holds")
            .falsified("the closing total diverges from the sum of its parts"),
    );
    out.push(
        Obligation::new("cardinality", subj.to_string(), format!("`{name}`: exactly one closing row"))
            .from(from.clone()).construct("traces with zero, and with two, rows flagged as last")
            .oracle("exactly one element satisfies the last-row guard")
            .expect("violated").falsified("zero flags make it vacuous; two make it contradictory"),
    );
    out.push(
        Obligation::new("differential", subj.to_string(), format!("`{name}` is strictly weaker than the per-row check"))
            .from(from).construct("a trace where two rows are perturbed so they net out: the closing total still reconciles, but an intermediate per-row check fails")
            .oracle(format!("{c} holds while the per-row invariant is violated"))
            .expect("holds").falsified("if no such trace exists the two invariants are redundant; here it is the lost-update witness"),
    );
}

fn generic_implication(subj: &str, name: &str, ante: &Expr, cons: &Expr, out: &mut Vec<Obligation>) {
    let (a, c) = (expr::render(ante), expr::render(cons));
    let from = format!("{name}: {a} implies {c}  [implication]");
    out.push(
        Obligation::new("safety", subj.to_string(), format!("`{name}` holds when its antecedent is true"))
            .from(from.clone()).construct(format!("a state with {a} true")).oracle(c.clone()).expect("holds")
            .falsified(format!("a state with {a} true but {c} false")),
    );
    out.push(
        Obligation::new("boundary", subj.to_string(), format!("`{name}` is vacuously satisfied when its antecedent is false"))
            .from(from).construct(format!("a state with {a} false")).oracle(format!("{c} is not required")).expect("holds")
            .falsified("the suite never exercises the antecedent-false case"),
    );
}

// --------------------------------------------------------------------------- actions

fn decompose_action(comp: &str, name: &str, it: &allium_v4::ast::Item, src: &str, obs: &HashMap<String, String>) -> Vec<Obligation> {
    let subj = format!("{comp}.{name}");
    let mut out = Vec::new();
    let guard = it.requires.map(|sp| allium_v4::parse_predicate(sp.slice(src)).0);
    let ens = it.ensures_expr(src);
    let gtxt = guard.as_ref().map(expr::render).unwrap_or_else(|| "true".into());
    let etxt = ens.as_ref().map(expr::render).unwrap_or_else(|| "<no ensures>".into());

    out.push(
        Obligation::new("action", subj.clone(), format!("under its guard, `{name}` establishes its full postcondition"))
            .from(format!("requires {gtxt}; ensures {etxt}"))
            .construct(format!("a pre-state where {gtxt} holds; invoke `{name}`"))
            .oracle(etxt.clone()).expect("holds")
            .falsified("an invocation under the guard that does not produce the ensured state"),
    );

    if let Some(g) = &guard {
        let mut gs = Vec::new();
        flatten_and(g, &mut gs);
        for gi in &gs {
            let gr = expr::render(gi);
            out.push(
                Obligation::new("precondition", subj.clone(), format!("`{name}` is refused when `{gr}` is false"))
                    .from(format!("guard conjunct: {gr}"))
                    .construct(format!("a pre-state violating only `{gr}` (every other guard conjunct holds)"))
                    .oracle(format!("`{name}` does not fire / is rejected")).expect("violated")
                    .falsified(format!("`{name}` proceeds with `{gr}` false")),
            );
        }
        if let Some(e) = &ens {
            if let Some(h) = resolve_once_head(g, e) {
                out.push(
                    Obligation::new("resolve-once", subj.clone(), format!("`{name}` cannot fire twice on the same subject"))
                        .from(format!("guard `not {h}(...)` with ensures `{h}(...) = true`"))
                        .construct(format!("invoke `{name}`, then invoke a resolving action again on the same subject"))
                        .oracle("the second invocation is refused").expect("violated")
                        .falsified("a double-resolve is accepted"),
                );
            }
        }
    }

    if let Some(e) = &ens {
        let mut es = Vec::new();
        flatten_and(e, &mut es);
        if es.len() > 1 {
            for ei in &es {
                let er = expr::render(ei);
                out.push(
                    Obligation::new("postcondition", subj.clone(), format!("`{name}` establishes `{er}`"))
                        .from(format!("ensures conjunct: {er}")).construct(format!("invoke `{name}` under its guard"))
                        .oracle(er.clone()).expect("holds").falsified(format!("after `{name}`, `{er}` does not hold")),
                );
            }
        }
        let written = written_targets(e, obs);
        if !written.is_empty() {
            out.push(
                Obligation::new("frame", subj.clone(), format!("`{name}` changes only {}", join_set(&written)))
                    .from(format!("ensures writes: {}", join_set(&written)))
                    .construct(format!("invoke `{name}`; compare all other observables before and after"))
                    .oracle("every observable not listed is unchanged").expect("holds")
                    .falsified(format!("`{name}` mutates state outside its postcondition")),
            );
        }
    }
    out
}

fn prevent_obligations(comp: &str, it: &allium_v4::ast::Item, src: &str) -> Vec<Obligation> {
    let fault = it
        .name
        .clone()
        .filter(|s| !s.is_empty())
        .or_else(|| it.body.map(|b| b.slice(src).trim().to_string()))
        .unwrap_or_else(|| "<fault>".into());
    let subj = format!("{comp}.prevent {fault}");
    vec![
        Obligation::new("safety", subj.clone(), format!("fault `{fault}` is unreachable in every reachable state"))
            .construct("explore every action from a well-formed starting state")
            .oracle(format!("no action sequence makes `{fault}` true")).expect("holds")
            .falsified(format!("an action sequence that reaches `{fault}`")),
        Obligation::new("mutation", subj, format!("the guard that prevents `{fault}` is load-bearing"))
            .construct(format!("delete the guard clause that blocks `{fault}`, then re-check"))
            .oracle(format!("`{fault}` becomes reachable, with a concrete witness state")).expect("violated")
            .falsified(format!("`{fault}` stays unreachable after removing a guard, so the guard was dead code")),
    ]
}

// --------------------------------------------------------------------------- expression helpers

fn peel_every<'a>(e: &'a Expr, vars: &mut Vec<String>, ty: &mut Option<String>) -> &'a Expr {
    match e {
        Expr::Quant { q: Quant::Every, vars: vs, ty: t, body } => {
            vars.extend(vs.clone());
            if ty.is_none() {
                *ty = t.clone();
            }
            peel_every(body, vars, ty)
        }
        _ => e,
    }
}

fn flatten_and<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            flatten_and(lhs, out);
            flatten_and(rhs, out);
        }
        _ => out.push(e),
    }
}

fn mentions(e: &Expr, head: &str) -> bool {
    match e {
        Expr::App { head: h, args } => {
            matches!(&**h, Expr::Name(n) if n == head) || mentions(h, head) || args.iter().any(|a| mentions(a, head))
        }
        Expr::Field { base, .. } => mentions(base, head),
        Expr::Unary { e, .. } => mentions(e, head),
        Expr::Binary { lhs, rhs, .. } => mentions(lhs, head) || mentions(rhs, head),
        Expr::Cond { cond, then_, els } => mentions(cond, head) || mentions(then_, head) || mentions(els, head),
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => mentions(body, head),
        _ => false,
    }
}

fn contains_sum(e: &Expr) -> bool {
    match e {
        Expr::Sum { .. } => true,
        Expr::Binary { lhs, rhs, .. } => contains_sum(lhs) || contains_sum(rhs),
        Expr::Unary { e, .. } => contains_sum(e),
        Expr::App { head, args } => contains_sum(head) || args.iter().any(contains_sum),
        Expr::Field { base, .. } => contains_sum(base),
        Expr::Cond { cond, then_, els } => contains_sum(cond) || contains_sum(then_) || contains_sum(els),
        Expr::Quant { body, .. } => contains_sum(body),
        _ => false,
    }
}

fn collect_obs(e: &Expr, obs: &HashMap<String, String>, out: &mut BTreeSet<String>) {
    match e {
        Expr::App { head, args } => {
            if let Expr::Name(n) = &**head {
                if obs.contains_key(n) {
                    out.insert(n.clone());
                }
            }
            collect_obs(head, obs, out);
            args.iter().for_each(|a| collect_obs(a, obs, out));
        }
        Expr::Name(n) => {
            if obs.contains_key(n) {
                out.insert(n.clone());
            }
        }
        Expr::Field { base, .. } => collect_obs(base, obs, out),
        Expr::Unary { e, .. } => collect_obs(e, obs, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_obs(lhs, obs, out);
            collect_obs(rhs, obs, out);
        }
        Expr::Cond { cond, then_, els } => {
            collect_obs(cond, obs, out);
            collect_obs(then_, obs, out);
            collect_obs(els, obs, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_obs(body, obs, out),
        _ => {}
    }
}

/// Targets written by an action's postcondition: the left-hand side of each `=` conjunct.
fn written_targets(e: &Expr, obs: &HashMap<String, String>) -> BTreeSet<String> {
    let mut es = Vec::new();
    flatten_and(e, &mut es);
    let mut out = BTreeSet::new();
    for c in es {
        if let Expr::Binary { op: BinOp::Eq, lhs, .. } = c {
            match &**lhs {
                Expr::App { head, .. } => {
                    if let Expr::Name(n) = &**head {
                        let _ = obs;
                        out.insert(format!("{n}(...)"));
                    }
                }
                Expr::Field { .. } => {
                    out.insert(expr::render(lhs));
                }
                Expr::Name(n) => {
                    out.insert(n.clone());
                }
                _ => {}
            }
        }
    }
    out
}

fn resolve_once_head(g: &Expr, e: &Expr) -> Option<String> {
    let mut negs = BTreeSet::new();
    collect_negated_heads(g, &mut negs);
    let mut es = Vec::new();
    flatten_and(e, &mut es);
    for c in es {
        if let Expr::Binary { op: BinOp::Eq, lhs, rhs } = c {
            if let Expr::App { head, .. } = &**lhs {
                if let Expr::Name(h) = &**head {
                    if negs.contains(h) && is_true_lit(rhs) {
                        return Some(h.clone());
                    }
                }
            }
        }
    }
    None
}

fn collect_negated_heads(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Unary { op: UnOp::Not, e: inner } => {
            if let Expr::App { head, .. } = &**inner {
                if let Expr::Name(n) = &**head {
                    out.insert(n.clone());
                }
            }
            collect_negated_heads(inner, out);
        }
        Expr::Unary { e: inner, .. } => collect_negated_heads(inner, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_negated_heads(lhs, out);
            collect_negated_heads(rhs, out);
        }
        Expr::App { head, args } => {
            collect_negated_heads(head, out);
            args.iter().for_each(|a| collect_negated_heads(a, out));
        }
        Expr::Field { base, .. } => collect_negated_heads(base, out),
        Expr::Cond { cond, then_, els } => {
            collect_negated_heads(cond, out);
            collect_negated_heads(then_, out);
            collect_negated_heads(els, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_negated_heads(body, out),
        _ => {}
    }
}

fn is_true_lit(e: &Expr) -> bool {
    matches!(e, Expr::Name(n) if n == "true") || matches!(e, Expr::Int(1))
}

fn value_classes(names: &BTreeSet<String>, obs: &HashMap<String, String>) -> Vec<String> {
    let mut v = Vec::new();
    for n in names {
        match obs.get(n).map(|s| s.as_str()).unwrap_or("") {
            "Money" | "Decimal" => {
                v.push(format!("{n}: positive"));
                v.push(format!("{n}: negative"));
                v.push(format!("{n}: zero"));
                v.push(format!("{n}: 2-dp values with no exact binary form (rounding-sensitive)"));
            }
            "Number" | "Int" | "Integer" => {
                v.push(format!("{n}: positive"));
                v.push(format!("{n}: negative"));
                v.push(format!("{n}: zero"));
            }
            "Nat" => {
                v.push(format!("{n}: zero"));
                v.push(format!("{n}: positive"));
            }
            _ => {}
        }
    }
    v
}

fn op_sym(op: &BinOp) -> &'static str {
    match op {
        BinOp::Eq => "=",
        BinOp::Ne => "<>",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::Le => "<=",
        BinOp::Ge => ">=",
        BinOp::Implies => "implies",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::In => "in",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Pow => "^",
    }
}

fn join_set(s: &BTreeSet<String>) -> String {
    s.iter().cloned().collect::<Vec<_>>().join(", ")
}
