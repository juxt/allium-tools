//! v4 analyse — first slice: bounded case-split analysis.
//!
//! For a declaration whose actions carry `requires` guards, this checks whether the
//! guards form an EXHAUSTIVE and DISJOINT case-split over the boolean condition
//! space, by enumerating every assignment to the atomic conditions (bounded, so the
//! strength is `bounded`, not `proved`). A gap means a subject in some state matches
//! no action and silently falls through — e.g. a trade that mints no UTI. This is a
//! property reading cannot reliably settle across a dozen guards; enumeration is sound.
//!
//! Atoms are the leaf boolean terms of the guards (an application like `cleared(t)`,
//! a field, or a comparison), identified by a canonical string. `and`/`or`/`not`/
//! `implies` are interpreted; everything else is an opaque boolean atom. This is
//! exact for boolean-state guards (the waterfall) and an over-approximation where
//! guards use enum equalities (noted in the diagnostic).

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;

use crate::ast::{ItemKind, Module};
use crate::diagnostic::Diagnostic;
use crate::expr::{parse_predicate, BinOp, Expr, Quant, UnOp};
use crate::parser::ParseResult;

const MAX_ATOMS: usize = 16;

/// Parse + well-formedness + name resolution + case-split + rule-set consistency.
/// Desugar `state x : T where <pred>` refinement clauses into synthetic invariants, so every pass checks
/// them: the value is constrained by the predicate, an invariant to establish and maintain. Run once after
/// parsing, before analysis. (A refinement type is an invariant pinned to the declaration.)
fn desugar_where(module: &mut Module) {
    for d in &mut module.decls {
        let mut synth = Vec::new();
        for it in &d.items {
            if let (Some(name), Some(wp)) = (&it.name, it.where_pred) {
                let mut inv = crate::ast::Item::new(ItemKind::Invariant, it.span);
                inv.name = Some(format!("refine[{name}]"));
                inv.body = Some(wp);
                synth.push(inv);
            }
        }
        d.items.extend(synth);
    }
}

pub fn analyse(source: &str) -> ParseResult {
    analyse_with_imports(source, &crate::arith::Imports::default())
}

/// A parsed `transitions` block. An edge is `(source, target, optional guard)`.
struct TransBlock {
    obs: Option<String>,
    initial: Option<String>,
    edges: Vec<(String, String, Option<String>)>,
    terminals: Vec<String>,
}

/// Parse a `transitions` block body. The v4 surface: the observable name, then `initial <state>`,
/// `A -> B` / `A -> B when <cond>` edge lines, and `terminal <tag>` lines (a `terminal: a, b` list is also
/// accepted).
fn parse_transitions_body(body: &str) -> TransBlock {
    let mut b = TransBlock { obs: None, initial: None, edges: Vec::new(), terminals: Vec::new() };
    for raw in body.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with("--") {
            continue;
        }
        let first = line.split_whitespace().next().unwrap_or("");
        if first == "initial" {
            let s = line["initial".len()..].trim();
            if !s.is_empty() {
                b.initial = Some(s.split('(').next().unwrap_or(s).trim().to_string());
            }
        } else if let Some((src, rest)) = line.split_once("->") {
            let src = src.trim();
            // `B` or `B when <cond>`.
            let (tgt, guard) = match rest.split_once(" when ") {
                Some((t, g)) => (t.trim(), Some(g.trim().to_string())),
                None => (rest.trim(), None),
            };
            if !src.is_empty() && !tgt.is_empty() {
                b.edges.push((src.to_string(), tgt.to_string(), guard));
            }
        } else if first == "terminal" {
            for t in line["terminal".len()..].trim_start_matches(':').split(',') {
                let t = t.trim();
                if !t.is_empty() {
                    b.terminals.push(t.to_string());
                }
            }
        } else if b.obs.is_none() {
            let name = line.split('(').next().unwrap_or(line).trim();
            if !name.is_empty() {
                b.obs = Some(name.to_string());
            }
        }
    }
    b
}

/// Desugar every `transitions <obs> …` block into checkable v4 primitives, in place on the module:
///   - one enum-guarded action per edge `A -> B` (`requires obs(e)=A ensures obs(e)=B`);
///   - a legality two-state invariant — any change to `obs` is one of the declared edges (else unchanged);
///   - a finality invariant per `terminal T` (`old(obs(e))=T implies obs(e)=T`).
/// Synthesised item bodies are appended to a returned extended source (appending never moves the original
/// offsets, so existing spans stay valid); each synth item's diagnostic span is the `transitions` block, so
/// a break points at what the author wrote, not at generated text.
/// Read inline lifecycle markers from an enum type literal. `{ initial fresh | checked | terminal done }`
/// returns the clean enum text `{ fresh | checked | done }`, the initial tag, and the terminal tags.
/// Returns `None` when the type is not an enum literal or carries no `initial`/`terminal` marker, so an
/// ordinary enum is left untouched.
fn parse_lifecycle_enum(ty: &str) -> Option<(String, Option<String>, Vec<String>)> {
    let inner = ty.trim().strip_prefix('{')?.strip_suffix('}')?;
    let mut clean: Vec<String> = Vec::new();
    let mut initial: Option<String> = None;
    let mut terminals: Vec<String> = Vec::new();
    let mut saw_marker = false;
    for part in inner.split('|') {
        let p = part.trim();
        let tag = if let Some(r) = p.strip_prefix("initial ") {
            initial = Some(r.trim().to_string());
            saw_marker = true;
            r.trim()
        } else if let Some(r) = p.strip_prefix("terminal ") {
            terminals.push(r.trim().to_string());
            saw_marker = true;
            r.trim()
        } else {
            p
        };
        // Only a bare single-word tag is a lifecycle enum value; anything else (a record variant, a type)
        // means this is not the simple enum lifecycle this sugar targets, so leave it alone.
        if tag.is_empty() || tag.split_whitespace().count() != 1 {
            return None;
        }
        clean.push(tag.to_string());
    }
    if !saw_marker {
        return None;
    }
    Some((format!("{{ {} }}", clean.join(" | ")), initial, terminals))
}

pub(crate) fn desugar_transitions(module: &mut Module, src: &str) -> String {
    use crate::ast::{Item, ItemKind};
    let mut ext = String::from(src);
    let mut push = |ext: &mut String, text: &str| -> crate::span::Span {
        ext.push('\n');
        let start = ext.len();
        ext.push_str(text);
        crate::span::Span::new(start, ext.len())
    };
    // Inline lifecycle markers on an enum state: `: { initial fresh | checked | terminal done }` marks the
    // start and terminal value(s) in the state declaration itself, instead of separate `init means …` and
    // `terminal …` items. Desugar each to exactly those items and rewrite the state's type to the clean
    // enum, so everything downstream sees an ordinary `{ fresh | checked | done }`. (Same effect as the
    // `initial`/`terminal` clauses inside a `transitions` block, but without generating edge-actions.)
    for d in module.decls.iter_mut() {
        let mut synth: Vec<Item> = Vec::new();
        for it in d.items.iter_mut() {
            if it.kind != ItemKind::State {
                continue;
            }
            let (Some(obs), Some(body)) = (it.name.clone(), it.body) else { continue };
            if let Some((clean, initial, terminals)) = parse_lifecycle_enum(body.slice(src)) {
                it.body = Some(push(&mut ext, &clean));
                if let Some(t) = initial {
                    let mut init = Item::new(ItemKind::Init, it.span);
                    init.body = Some(push(&mut ext, &format!("{obs}(e) = {t}")));
                    synth.push(init);
                }
                for t in &terminals {
                    let mut term = Item::new(ItemKind::Terminal, it.span);
                    term.body = Some(push(&mut ext, &format!("{obs}(e) = {t}")));
                    synth.push(term);
                }
            }
        }
        d.items.extend(synth);
    }
    for d in module.decls.iter_mut() {
        if !d.items.iter().any(|it| it.kind == ItemKind::Transitions) {
            continue;
        }
        // The enum value set per observable, to enumerate the transitions the block forbids.
        let evals = enum_values_of(d, src, false);
        let mut keep: Vec<Item> = Vec::new();
        let mut synth: Vec<Item> = Vec::new();
        for it in std::mem::take(&mut d.items) {
            if it.kind != ItemKind::Transitions {
                keep.push(it);
                continue;
            }
            let block = it.span;
            let body = it.body.map(|sp| sp.slice(src).to_string()).unwrap_or_default();
            let tb = parse_transitions_body(&body);
            let Some(obs) = tb.obs else {
                keep.push(it);
                continue;
            };
            // `initial <state>` desugars to `init means obs(e) = <state>` — the start is explicit, never
            // implied, and the start state is no longer flagged unreachable.
            if let Some(start) = &tb.initial {
                let mut init = Item::new(ItemKind::Init, block);
                init.body = Some(push(&mut ext, &format!("{obs}(e) = {start}")));
                synth.push(init);
            }
            // One enum-guarded action per edge; `A -> B when <cond>` adds `<cond>` to the guard.
            for (a, b, guard) in &tb.edges {
                let req = match guard {
                    Some(g) => format!("{obs}(e) = {a} and {g}"),
                    None => format!("{obs}(e) = {a}"),
                };
                let mut act = Item::new(ItemKind::Action, block);
                act.name = Some(format!("{a}_to_{b}"));
                act.requires = Some(push(&mut ext, &req));
                act.ensures = vec![push(&mut ext, &format!("{obs}(e) = {b}"))];
                synth.push(act);
            }
            // Legality: classify each ordered pair of distinct states — an unguarded edge is allowed; an
            // all-guarded edge is allowed only if a guard held before (`… implies old(guard)`); a non-edge is
            // forbidden (`not (old = A and cur = B)`). No enum-to-old-enum frame term.
            let states = evals.get(&obs).cloned().unwrap_or_default();
            let mut unconditional: HashSet<(String, String)> = HashSet::new();
            let mut guarded: HashMap<(String, String), Vec<String>> = HashMap::new();
            for (a, b, g) in &tb.edges {
                let key = (a.clone(), b.clone());
                match g {
                    None => {
                        unconditional.insert(key.clone());
                        guarded.remove(&key);
                    }
                    Some(g) => {
                        if !unconditional.contains(&key) {
                            guarded.entry(key).or_default().push(g.clone());
                        }
                    }
                }
            }
            // Forbidden non-edges go into ONE pure-enum legality invariant. Each guarded edge becomes its
            // OWN invariant (`(old=A and cur=B) implies old(guard)`), so an arithmetic guard cannot drop the
            // enum legality with it, and a boolean guard is checked on its own.
            let mut forbidden: Vec<String> = Vec::new();
            for a in &states {
                for b in &states {
                    if a == b {
                        continue;
                    }
                    let key = (a.clone(), b.clone());
                    if unconditional.contains(&key) {
                        continue;
                    }
                    if let Some(gs) = guarded.get(&key) {
                        let ors = gs.iter().map(|g| format!("old({g})")).collect::<Vec<_>>().join(" or ");
                        let mut inv = Item::new(ItemKind::Invariant, block);
                        inv.name = Some(format!("{obs}_{a}_{b}_legal"));
                        inv.body =
                            Some(push(&mut ext, &format!("every e :: (old({obs}(e)) = {a} and {obs}(e) = {b}) implies ({ors})")));
                        synth.push(inv);
                    } else {
                        forbidden.push(format!("not (old({obs}(e)) = {a} and {obs}(e) = {b})"));
                    }
                }
            }
            if !forbidden.is_empty() {
                let mut inv = Item::new(ItemKind::Invariant, block);
                inv.name = Some(format!("{obs}_transitions_legal"));
                inv.body = Some(push(&mut ext, &format!("every e :: {}", forbidden.join(" and "))));
                synth.push(inv);
            }
            for t in &tb.terminals {
                let mut inv = Item::new(ItemKind::Invariant, block);
                inv.name = Some(format!("{obs}_{t}_final"));
                inv.body = Some(push(&mut ext, &format!("every e :: old({obs}(e)) = {t} implies {obs}(e) = {t}")));
                synth.push(inv);
            }
        }
        keep.extend(synth);
        d.items = keep;
    }
    ext
}

/// #76 (Decision 3): a `fault` and an `invariant` are two signifying ROLES; the same property
/// should be stated once. A fault whose region is exactly the COMPLEMENT of an invariant's region
/// (`F ≡ ¬I`) says nothing new — it restates the invariant from the other polarity. Report it so
/// the author states the property once, as a fault or an invariant, not both.
///
/// Boolean fragment only, and a WARNING never an error: it can only ever be advisory, so it cannot
/// change a verdict or cause a false certification. Equivalence is decided by two unsat checks:
/// `F ∧ I` unsatisfiable (they never both hold) and `¬F ∧ ¬I` unsatisfiable (they never both fail),
/// which together say `F` and `I` partition the states — i.e. `F` is precisely `¬I`.
pub(crate) fn fault_restatement(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let bool_names = bool_names_of(d, src);
        let obs: HashSet<String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| it.name.clone())
            .collect();
        // Relational fragment: accept predicate atoms with entity arguments (`locked(r)`), which
        // sat keys by head name — the same fragment `refinement`/`rely_discharge` reason over. A
        // quantified or arithmetic body falls out of the fragment and is skipped (conservative).
        let parse_body = |it: &crate::ast::Item| -> Option<Expr> {
            let e = parse_predicate(it.body?.slice(src)).0;
            if boolean_fragment_rel(&e, &bool_names, &obs) {
                Some(e)
            } else {
                None
            }
        };
        let invs: Vec<(&crate::ast::Item, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| Some((it, parse_body(it)?)))
            .collect();
        if invs.is_empty() {
            continue;
        }
        for fit in d.items.iter().filter(|it| it.kind == ItemKind::Fault) {
            let Some(fe) = parse_body(fit) else { continue };
            let not_f = Expr::Unary { op: UnOp::Not, e: Box::new(fe.clone()) };
            for (iit, ie) in &invs {
                let not_i = Expr::Unary { op: UnOp::Not, e: Box::new(ie.clone()) };
                if crate::sat::satisfiable(&[&fe, ie], &bool_names).is_none()
                    && crate::sat::satisfiable(&[&not_f, &not_i], &bool_names).is_none()
                {
                    let fname = fit.name.clone().unwrap_or_else(|| "<fault>".into());
                    let iname = iit.name.clone().unwrap_or_else(|| "<invariant>".into());
                    out.push(Diagnostic::warning(
                        fit.span,
                        format!(
                            "fault `{fname}` restates invariant `{iname}`: its region is exactly the complement of the invariant, so it says nothing new. State the property once, as a fault or an invariant, not both."
                        ),
                    ).with_code("fault-restates-invariant"));
                    break;
                }
            }
        }
    }
    out
}

/// Ceiling-without-floor (the anti-vacuity check). A component that DOES something (has actions) and
/// states what must NOT happen (invariants or faults) but never states what it must ACHIEVE (an
/// objective, a budget, or a producibility requirement) is satisfiable by an implementation that does
/// nothing: safety is a ceiling, and "nothing happens" honours every safety property. Warn, so the
/// author states the floor. Generalises corpus E28 (naming the missing progress measure). Warning-only,
/// never a gate.
pub(crate) fn ceiling_without_floor(module: &Module) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        if d.kind != crate::ast::DeclKind::Component {
            continue; // a contract states promises, not an implementable behaviour
        }
        let has = |k: ItemKind| d.items.iter().any(|it| it.kind == k);
        let acts = has(ItemKind::Action);
        let ceiling = has(ItemKind::Invariant) || has(ItemKind::Fault);
        let floor = has(ItemKind::Objective)
            || has(ItemKind::Budget)
            || has(ItemKind::Requirement);
        if acts && ceiling && !floor {
            out.push(
                Diagnostic::info(
                    d.span,
                    format!(
                        "`{}` sets invariants but no objective. It says what must not happen, but not what the component must do. Code that does nothing meets it.",
                        d.name
                    ),
                )
                .with_code("vacuous-component")
                .with_fix("Add an objective that names what the component must achieve, and by when."),
            );
        }
    }
    out
}

/// The clauses of an `objective <goal> within <bound> [measure <obs> decreasing] [under <env>]`.
pub struct ObjectiveParts {
    pub goal: String,
    pub bound: Option<String>,
    pub measure: Option<String>,
    pub _under: Option<String>,
}

/// Split an objective's raw body into its clauses. Report-only, so loose parsing just yields a
/// slightly-off note, never a wrong verdict.
pub fn parse_objective_body(body: &str) -> ObjectiveParts {
    let b = body.split_whitespace().collect::<Vec<_>>().join(" ");
    let (goal, rest) = match b.split_once(" within ") {
        Some((g, r)) => (g.trim().to_string(), Some(r.to_string())),
        None => (b.trim().to_string(), None),
    };
    let mut bound = None;
    let mut measure = None;
    let mut under = None;
    if let Some(rest) = rest {
        // after the bound come optional `measure … decreasing` and `under …`, in that order.
        let (before_measure, after_measure) = match rest.split_once(" measure ") {
            Some((a, b)) => (a.to_string(), Some(b.to_string())),
            None => (rest.clone(), None),
        };
        match after_measure {
            Some(m) => {
                bound = Some(before_measure.trim().to_string());
                let (meas, u) = match m.split_once(" under ") {
                    Some((meas, u)) => (meas.to_string(), Some(u.trim().to_string())),
                    None => (m, None),
                };
                measure = Some(meas.trim().trim_end_matches("decreasing").trim().to_string());
                under = u;
            }
            None => match before_measure.split_once(" under ") {
                Some((bnd, u)) => {
                    bound = Some(bnd.trim().to_string());
                    under = Some(u.trim().to_string());
                }
                None => bound = Some(before_measure.trim().to_string()),
            },
        }
    }
    ObjectiveParts { goal, bound, measure, _under: under }
}

/// Report each objective's DISPOSITION honestly, and flag a malformed one — the don't-over-claim rule
/// applied to objectives. The checker parses objectives but does not yet PROVE them, so this pass makes
/// that explicit rather than letting an objective pass silently unexamined:
/// - no `within` bound → the objective is unbounded, which is neither provable nor monitorable (N6);
/// - a `measure` naming a non-numeric / undeclared observable → malformed;
/// - otherwise: state whether it is measure-dischargeable (design-time) or monitored, and that neither
///   is verified yet. `budget` is always monitored-statistical.
pub(crate) fn objective_report(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let numeric_obs: HashSet<String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter(|it| {
                it.body
                    .map(|sp| crate::arith::numeric(sp.slice(src).trim()))
                    .unwrap_or(false)
            })
            .filter_map(|it| it.name.clone())
            .collect();
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Objective) {
            let Some(body) = it.body.map(|sp| sp.slice(src).to_string()) else { continue };
            let p = parse_objective_body(&body);
            let g = if p.goal.is_empty() { "<goal>".to_string() } else { p.goal.clone() };
            if p.bound.is_none() {
                out.push(Diagnostic::warning(it.span, format!(
                    "objective `{g}` has no `within <bound>`, an unbounded objective is neither provable nor monitorable (N6); give it a bound, or state it design-time-only and count it."
                )).with_code("objective-unbounded"));
                continue;
            }
            if let Some(m) = &p.measure {
                let head = m.split(['(', ' ']).next().unwrap_or(m);
                if !numeric_obs.contains(head) {
                    out.push(
                        Diagnostic::warning(it.span, format!(
                            "Objective `{g}` uses the measure `{m}`, which is not a declared numeric observable. The checker cannot use it to show progress."
                        ))
                        .with_code("objective-measure-invalid")
                        .with_fix(format!("Declare `{m}` as a numeric observable state, or use a measure that is one.")),
                    );
                    continue;
                }
                out.push(
                    Diagnostic::info(it.span, format!(
                        "Objective `{g}` can be discharged at design time from the measure `{m}` decreasing. The checker has not verified it yet."
                    ))
                    .with_code("objective-design-time"),
                );
            } else {
                out.push(
                    Diagnostic::info(it.span, format!(
                        "Objective `{g}` gives no measure. The checker watches it on a trace and does not prove it."
                    ))
                    .with_code("objective-monitored"),
                );
            }
        }
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Budget) {
            out.push(
                Diagnostic::info(
                    it.span,
                    "A budget is a statistical limit over a cohort window. The checker watches it on a trace and does not prove it.".to_string(),
                )
                .with_code("budget-monitored"),
            );
        }
    }
    out
}

/// As [`analyse`], but with definitions resolved from other modules via `use` (given bodies today).
/// The CLI resolves the import graph and passes them; single-file callers use [`analyse`].
pub fn analyse_with_imports(source: &str, imports: &crate::arith::Imports) -> ParseResult {
    let mut r = crate::check::check(source);
    desugar_where(&mut r.module);
    // Expand `transitions` blocks into edge-actions + legality + finality invariants; the passes then run
    // over the extended source (original + appended synth bodies). Original spans are unchanged.
    let ext = desugar_transitions(&mut r.module, source);
    let source: &str = &ext;
    // Increment 2: make cross-module BOOLEAN obligations visible to the preservation passes. A consumer that
    // `satisfies` an imported contract need not re-declare that contract's observables locally: inject them
    // (as `State` items over an extended source) into a copy of the module the boolean passes read. For a
    // spec with no imported `satisfies` this is a no-op (the module is returned unchanged, same source), so
    // single-file behaviour is untouched.
    let (bmod, bsrc) = augment_module_with_imported_observables(&r.module, source, imports);
    let bsource: &str = &bsrc;
    r.diagnostics.append(&mut coverage(&r.module, source));
    r.diagnostics.append(&mut consistency(&bmod, bsource));
    r.diagnostics.append(&mut feasibility(&r.module, source));
    r.diagnostics.append(&mut preservation(&bmod, bsource));
    r.diagnostics.append(&mut relational_preservation(&bmod, bsource));
    // 2-entity numeric ordering preservation (#49). Where it actually checks an invariant, drop the weaker
    // "NOT preservation-checked" note that relational_preservation emitted for it.
    let (mut rel_arith, rel_checked) = crate::arith::relational_arith_preservation(&r.module, source);
    r.diagnostics.retain(|d| {
        !(d.message.contains("is NOT preservation-checked")
            && rel_checked.iter().any(|n| d.message.contains(&format!("relational invariant `{n}`"))))
    });
    r.diagnostics.append(&mut rel_arith);
    r.diagnostics.append(&mut bmc(&bmod, bsource));
    r.diagnostics.append(&mut bmc_enum(&r.module, source));
    r.diagnostics.append(&mut reserved_tag_check(&r.module, source));
    r.diagnostics.append(&mut crate::arith::arithmetic(&r.module, source, imports));
    r.diagnostics.append(&mut crate::arith::reachability(&r.module, source));
    r.diagnostics.append(&mut crate::arith::arith_preservation(&r.module, source, imports));
    r.diagnostics.append(&mut crate::arith::enum_guarded_preservation(&r.module, source, imports));
    r.diagnostics.append(&mut crate::arith::transition_arith_legality(&r.module, source, imports));
    r.diagnostics.append(&mut crate::arith::aggregate_preservation(&r.module, source, imports));
    r.diagnostics.append(&mut variant_access(&r.module, source));
    r.diagnostics.append(&mut stuck_states(&r.module, source));
    r.diagnostics.append(&mut dead_states(&r.module, source));
    r.diagnostics.append(&mut tier_report(&r.module, source));
    r.diagnostics.append(&mut refinement(&r.module, source, imports));
    r.diagnostics.append(&mut rely_discharge(&r.module, source, imports));
    r.diagnostics.append(&mut circular_reliance(&r.module, source, imports));
    r.diagnostics.append(&mut fault_restatement(&r.module, source));
    r.diagnostics.append(&mut ceiling_without_floor(&r.module));
    r.diagnostics.append(&mut objective_report(&r.module, source));
    r.diagnostics.append(&mut crate::arith::objective_progress(&r.module, source, imports));
    r.diagnostics.append(&mut crate::arith::objective_discharge(&r.module, source, imports));
    r.diagnostics.append(&mut free_input_notes(&r.module, source));
    // The boolean consistency check treats arithmetic as opaque, so it can report a component
    // "jointly satisfiable" while the (stronger) arithmetic tier reports it CONTRADICTORY or
    // VACUOUSLY. That dual message is misleading and the elicit gate reads it. The arithmetic
    // verdict wins: drop the boolean reassurance for any component it overrules.
    let overruled: std::collections::HashSet<String> = r
        .diagnostics
        .iter()
        .filter(|d| d.message.contains("CONTRADICTORY") || d.message.contains("VACUOUSLY"))
        .filter_map(|d| first_backtick(&d.message))
        .collect();
    r.diagnostics.retain(|d| {
        !(d.message.contains("is jointly satisfiable")
            && first_backtick(&d.message).map_or(false, |n| overruled.contains(&n)))
    });

    // A k-induction safety PROOF supersedes the preservation pass's weaker 1-step "can break invariant Y"
    // note for the same invariant: the invariant is provably safe (just not 1-inductive), so the break was
    // a false alarm. Drop it. (Arithmetic breaks read "can break arithmetic invariant" and are untouched.)
    let proved_safe: std::collections::HashSet<String> = r
        .diagnostics
        .iter()
        .filter(|d| d.message.contains("is SAFE (proved by") && d.message.contains("-induction)"))
        .filter_map(|d| first_backtick(&d.message))
        .collect();
    if !proved_safe.is_empty() {
        r.diagnostics.retain(|d| {
            !proved_safe.iter().any(|y| d.message.contains(&format!("can break invariant `{y}`")))
        });
    }
    // A behavioural contract refusal ("action `A` does not preserve expectation `X`") already reports, at
    // the contract level and with fix guidance, exactly what the raw preservation pass reports as
    // "action `A` … can break invariant `X`". A consumer that `satisfies` a contract declares each
    // obligation as an invariant to earn entailment, so both passes see the SAME break for the same action
    // and name. Keep the richer contract message; drop the raw duplicate (matched on action AND name, so an
    // unrelated invariant of the same name is untouched).
    let contract_broken: std::collections::HashSet<(String, String)> = r
        .diagnostics
        .iter()
        .filter(|d| d.code == Some("contract-not-satisfied"))
        .filter_map(|d| {
            Some((quoted_after(&d.message, "action `")?, quoted_after_tick(&d.message, "does not preserve ")?))
        })
        .collect();
    if !contract_broken.is_empty() {
        r.diagnostics.retain(|d| {
            let broken = quoted_after(&d.message, "action `")
                .zip(quoted_after(&d.message, "can break invariant `"))
                .map_or(false, |pair| contract_broken.contains(&pair));
            !broken
        });
    }

    // Belt and braces: no two diagnostics should be byte-identical (same code, span, severity, message).
    // A pass that runs over both the raw and the observable-augmented module, or a name checked under two
    // tiers, can otherwise surface the very same finding twice. Keep the first, drop exact repeats.
    let mut seen = std::collections::HashSet::new();
    r.diagnostics
        .retain(|d| seen.insert((d.span.start, d.span.end, d.severity as u8, d.code, d.message.clone())));

    // Z3-backed `prevent <fault>` verdicts, only in the featured build. The default build is unchanged.
    #[cfg(feature = "z3-solver")]
    z3_prevent_diagnostics(&mut r, source);
    r
}

/// Public entry for the `--baseline` comparison: parse both sources and run [`guarantee_weakening`],
/// returning only the extra diagnostics (the primary spec's own analysis is run separately by the caller).
/// Parsing mirrors `analyse_with_imports` (check + `desugar_where`) so guarantees written via sugar are seen.
pub fn guarantee_weakening_check(new_src: &str, baseline_src: &str) -> Vec<Diagnostic> {
    let mut nr = crate::check::check(new_src);
    desugar_where(&mut nr.module);
    let mut br = crate::check::check(baseline_src);
    desugar_where(&mut br.module);
    let mut out = guarantee_weakening(&nr.module, new_src, &br.module, baseline_src);
    out.extend(prevent_weakening(&nr.module, new_src, &br.module, baseline_src));
    out.extend(objective_weakening(&nr.module, new_src, &br.module, baseline_src));
    out
}

/// For each `prevent <fault>`, run the multi-action preservation check and emit a unified diagnostic:
/// `info` when proved unreachable across every fault-writing action, `error` (with the reaching action
/// and the counterexample witness) when refuted. Featured build only.
#[cfg(feature = "z3-solver")]
fn z3_prevent_diagnostics(r: &mut ParseResult, src: &str) {
    use crate::z3check::{prevent_fault_report, Verdict};
    let mut diags = Vec::new();
    // invariants the EPR discharge proves inductive — their "NOT preservation-checked" note is retracted below
    let mut proved_cited: Vec<String> = Vec::new();
    for d in &r.module.decls {
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Prevent) {
            let Some(fault) = it.witnesses.first() else { continue };

            // A discharge citation (`prevent <fault> by inv1, inv2`) names the invariants the author says
            // rule the fault out. When present, try the n-ary relational (EPR) inductive discharge first: it
            // asserts the cited invariants AND the component's axioms as hypotheses and proves the fault
            // stays unreachable across every action (the machinery consensus agreement needs). A decisive
            // verdict there settles the obligation; otherwise we fall back to the per-action report below.
            if !it.cited.is_empty() {
                match crate::z3epr::prevent_inductive(&r.module, src, fault, &it.cited) {
                    Verdict::Proved => {
                        // If the component has an `init`, the discharge verified the base case too, so this is
                        // a full safety proof; otherwise only the inductive step, and we say the base is assumed.
                        let has_init = d.items.iter().any(|x| x.kind == ItemKind::Init);
                        let scope = if has_init {
                            "the initial state establishes them and every action preserves them, so the fault is unreachable in every reachable state (base case + inductive step)."
                        } else {
                            "every action keeps the cited invariants and stays out of the fault's region (inductive step; base case assumed — add an `init` to have it verified)."
                        };
                        diags.push(
                            Diagnostic::info(
                                it.span,
                                format!(
                                    "prevent {fault}: discharged inductively — with {} and this component's axioms as hypotheses, {scope}",
                                    it.cited.join(", ")
                                ),
                            )
                            .with_code("prevent-proved"),
                        );
                        proved_cited.extend(it.cited.iter().cloned());
                        continue;
                    }
                    Verdict::Refuted(w) => {
                        diags.push(
                            Diagnostic::error(
                                it.span,
                                format!("prevent `{fault}` FAILS: {w}. The cited invariants ({}) plus the component's axioms are not enough to rule the fault out — strengthen an invariant or guard the offending action.", it.cited.join(", ")),
                            )
                            .with_code("prevent-refuted"),
                        );
                        continue;
                    }
                    Verdict::Unsupported(u) if u.starts_with("not-in-epr:") => {
                        let cycle = u.trim_start_matches("not-in-epr:").trim();
                        diags.push(
                            Diagnostic::warning(
                                it.span,
                                format!("prevent {fault}: outside the decidable fragment. The verification condition has a quantifier-alternation cycle ({cycle}), so a solver result would not be reliable — this is NOT a clean discharge. Break the cycle to bring it into EPR: relationalise the offending function, or drop an invariant of the shape that closes the loop (e.g. a `∀ x :: some y :: …` that reverses an existing arc)."),
                            )
                            .with_code("not-in-epr"),
                        );
                        continue;
                    }
                    Verdict::Unknown | Verdict::Unsupported(_) => {}
                }
            }

            let report = prevent_fault_report(&r.module, src, fault);
            let cite = if it.cited.is_empty() {
                String::new()
            } else {
                format!(" Author cites {} as the discharge; verified there as invariants, not re-proved here.", it.cited.join(", "))
            };
            let mut proved: Vec<String> = Vec::new();
            let mut refuted: Option<(String, String)> = None;
            let mut undecided: Vec<String> = Vec::new();
            for (act, v) in &report {
                match v {
                    Verdict::Proved => proved.push(act.clone()),
                    Verdict::Refuted(w) => {
                        refuted = Some((act.clone(), w.clone()));
                        break;
                    }
                    Verdict::Unknown => undecided.push(format!("{act} (unknown)")),
                    Verdict::Unsupported(u) => undecided.push(format!("{act} ({u})")),
                }
            }
            let diag = if let Some((act, witness)) = refuted {
                Diagnostic::error(it.span, format!("prevent `{fault}` FAILS: the fault is reachable. Action `{act}` drives the system into the fault's region (e.g. {witness}), so the `prevent` obligation does not hold. Guard `{act}` so it cannot enter that region, or strengthen an invariant that rules the region out.{cite}"))
                    .with_code("prevent-refuted")
            } else if proved.is_empty() && undecided.is_empty() {
                Diagnostic::info(
                    it.span,
                    format!("prevent {fault}: no fault-writing action found (vacuously preserved){cite}"),
                )
                .with_code("prevent-proved")
            } else if undecided.is_empty() {
                Diagnostic::info(
                    it.span,
                    format!("prevent {fault}: proved unreachable across {}{cite}", proved.join(", ")),
                )
                .with_code("prevent-proved")
            } else {
                Diagnostic::info(
                    it.span,
                    format!(
                        "prevent {fault}: proved across [{}]; not decided for [{}]{cite}",
                        proved.join(", "),
                        undecided.join(", ")
                    ),
                )
                .with_code("prevent-partial")
            };
            diags.push(diag);
        }
    }
    // Retract the weaker "NOT preservation-checked" note for any invariant the EPR discharge just proved
    // inductive (mirrors the arithmetic-tier reconciliation above): proven beats reported-as-a-gap.
    if !proved_cited.is_empty() {
        r.diagnostics.retain(|d| {
            !(d.message.contains("is NOT preservation-checked")
                && proved_cited.iter().any(|n| d.message.contains(&format!("relational invariant `{n}`"))))
        });
    }
    r.diagnostics.append(&mut diags);
}

/// The declaration span of an action by name (so a coordination diagnostic points at the action).
fn action_span(module: &Module, act: &str) -> crate::span::Span {
    for d in &module.decls {
        for it in &d.items {
            if it.kind == ItemKind::Action && it.name.as_deref() == Some(act) {
                return it.span;
            }
        }
    }
    crate::span::Span::new(0, 0)
}

/// Design-time COORDINATION analyses, as advisory (info) diagnostics for `analyse` to fold in. With the Z3
/// build these are the semantic verdicts — invariant-confluence (which invariants a concurrent merge can break)
/// and schedule-independence (whether action order matters). Without Z3 they fall back to the structural
/// anomaly surface. All are advisory: needing coordination is a fact about the design, not a defect, so they
/// never fail the gate. This keeps the CLI to three verbs — the checks live inside `analyse`, not beside it.
#[cfg(feature = "z3-solver")]
pub fn coordination_diagnostics(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for f in crate::z3epr::i_confluence(module, src) {
        if let crate::z3epr::ConfVerdict::NeedsCoordination(w) = &f.verdict {
            out.push(
                Diagnostic::info(
                    action_span(module, &f.action_a),
                    format!(
                        "coordination required: concurrent `{}` \u{2225} `{}` can break invariant `{}` (each preserves it alone). {}",
                        f.action_a, f.action_b, f.invariant, w
                    ),
                )
                .with_code("coordination-required"),
            );
        }
    }
    // schedule-independence: flag order-dependent pairs; confirm convergence for components with ≥2 actions
    use std::collections::BTreeMap;
    let mut per_comp: BTreeMap<String, (bool, std::collections::BTreeSet<String>, crate::span::Span)> = BTreeMap::new();
    for f in crate::z3epr::schedule_independence(module, src) {
        let e = per_comp.entry(f.component.clone()).or_insert_with(|| (true, Default::default(), action_span(module, &f.action_a)));
        e.1.insert(f.action_a.clone());
        e.1.insert(f.action_b.clone());
        if !f.commutes {
            e.0 = false;
            out.push(
                Diagnostic::info(
                    action_span(module, &f.action_a),
                    format!(
                        "order-dependent: `{}` then `{}` and `{}` then `{}` can reach different states ({}) — not schedule-independent",
                        f.action_a, f.action_b, f.action_b, f.action_a, f.witness
                    ),
                )
                .with_code("order-dependent"),
            );
        }
    }
    for (comp, (all_commute, actions, span)) in per_comp {
        if all_commute && actions.len() >= 2 {
            out.push(
                Diagnostic::info(
                    span,
                    format!("schedule-independent: every action pair in `{comp}` commutes, so any interleaving of the same operations converges to one state"),
                )
                .with_code("schedule-independent"),
            );
        }
    }
    out
}

#[cfg(not(feature = "z3-solver"))]
pub fn coordination_diagnostics(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for c in &anomaly_surface(module, src).conflicts {
        if c.affects.is_empty() {
            continue; // benign: no invariant reads the touched state
        }
        let touched = if !c.anti_dependency.is_empty() { c.anti_dependency.join(", ") } else { c.lost_update.join(", ") };
        out.push(
            Diagnostic::info(
                action_span(module, &c.a),
                format!(
                    "possible anomaly: concurrent `{}` \u{2225} `{}` conflicts on {} and may put invariant(s) {} at risk (structural; build with Z3 for the semantic verdict)",
                    c.a, c.b, touched, c.affects.join(", ")
                ),
            )
            .with_code("anomaly-possible"),
        );
    }
    out
}

/// The token inside the first pair of backticks in a message (a component name in our diagnostics).
fn first_backtick(msg: &str) -> Option<String> {
    let a = msg.find('`')? + 1;
    let b = msg[a..].find('`')? + a;
    Some(msg[a..b].to_string())
}

/// The backtick-quoted token immediately following `marker`. `quoted_after(m, "action `")` on
/// "action `foo` in `bar`" yields `foo`. Returns `None` if the marker or a closing backtick is absent.
fn quoted_after(msg: &str, marker: &str) -> Option<String> {
    let rest = msg.split_once(marker)?.1;
    rest.split('`').next().map(|s| s.to_string())
}

/// The backtick-quoted token after the FIRST backtick that follows `marker`, for markers that do not end
/// on the backtick. `quoted_after_tick(m, "does not preserve ")` on "does not preserve expectation `x`, …"
/// yields `x` (skipping the word `expectation`).
fn quoted_after_tick(msg: &str, marker: &str) -> Option<String> {
    let rest = msg.split_once(marker)?.1;
    let rest = rest.split_once('`')?.1;
    rest.split('`').next().map(|s| s.to_string())
}

/// Split the inside of an enum/variant type on top-level `|`, ignoring `|` nested inside a variant's
/// `{ field : type }` block. Returns the pipe-separated parts trimmed.
fn split_variants(inner: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in inner.chars() {
        match c {
            '{' => { depth += 1; cur.push(c); }
            '}' => { depth -= 1; cur.push(c); }
            '|' if depth == 0 => { parts.push(cur.trim().to_string()); cur.clear(); }
            _ => cur.push(c),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur.trim().to_string());
    }
    parts
}

/// The variants of an inline enum/sum type `{ a | paid { at : Time } | c }`: each part's tag (the name
/// before any `{`) and its payload fields (`name : type` pairs inside the braces, empty for a bare tag).
fn parse_variants(ty: &str) -> Option<Vec<(String, Vec<(String, String)>)>> {
    // Accept both the bare `{ a | b }` and the keyword-led `enum { a | b }` forms. Without this, an
    // `enum {` type silently yields no variants, disabling the lifecycle-skip and the deadlock check.
    let t = ty.trim();
    let t = match t.strip_prefix("enum") {
        Some(rest) if rest.trim_start().starts_with('{') => rest.trim_start(),
        _ => t,
    };
    let inner = t.strip_prefix('{')?.strip_suffix('}')?;
    let mut out = Vec::new();
    for part in split_variants(inner) {
        if part.is_empty() {
            continue;
        }
        let (tag, fields) = match part.split_once('{') {
            Some((t, rest)) => {
                let body = rest.trim_end_matches('}');
                let fs: Vec<(String, String)> = body
                    .split(',')
                    .filter_map(|f| f.split_once(':').map(|(n, t)| (n.trim().to_string(), t.trim().to_string())))
                    .collect();
                (t.trim().to_string(), fs)
            }
            None => (part.trim().to_string(), Vec::new()),
        };
        if !tag.is_empty() {
            out.push((tag, fields));
        }
    }
    (out.len() >= 2).then_some(out)
}

/// Stuck-state (deadlock) detection for enum lifecycles. A reachable enum state from which NO action can
/// fire, and which is not declared `terminal`, is a dead-end where the machine gets stuck. Unblocked by the
/// terminal marker, which tells intended end states from bugs. Reachability is approximated by "some action
/// (or init) puts the state there"; "can fire" is "some action's guard is satisfiable in that state".
pub fn stuck_states(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let evals = enum_values_of(d, src, false);
        // A lifecycle needs an enum state, actions, and a defined start; without `init` there is no
        // reachability to speak of (and it screens out malformed decls).
        if evals.is_empty()
            || !d.items.iter().any(|it| it.kind == ItemKind::Init)
            || !d.items.iter().any(|it| it.kind == ItemKind::Action)
        {
            continue;
        }
        let bnames = bool_names_of(d, src);
        let all_obs: HashSet<String> = d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)).filter_map(|it| it.name.clone()).collect();

        // Declared terminal state facts (canon of the normalised condition).
        let terminals: HashSet<String> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Terminal)
            .filter_map(|it| Some(canon(&normalize(&parse_predicate(it.body?.slice(src)).0))))
            .collect();

        // Reachability facts: state equalities established by init or any action's ensures.
        let mut reachable: HashSet<String> = HashSet::new();
        if let Some(init) = d.items.iter().find(|it| it.kind == ItemKind::Init).and_then(|it| it.body) {
            let t = init.slice(src);
            reachable.extend(discriminant_facts(&normalize(&parse_predicate(t.trim().strip_prefix("means").unwrap_or(t)).0)));
        }
        // Actions, normalised, with their guards; and their ensures contribute reachability targets.
        let actions: Vec<Option<Expr>> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Action)
            .map(|it| {
                if let Some(e) = it.ensures_expr(src) {
                    reachable.extend(discriminant_facts(&normalize(&e)));
                }
                it.requires.map(|sp| normalize(&parse_predicate(sp.slice(src)).0))
            })
            .collect();

        for (obs, vals) in &evals {
            for v in vals {
                // The state `obs(_e) = v`.
                let cond = Expr::Binary {
                    op: BinOp::Eq,
                    lhs: Box::new(Expr::App { head: Box::new(Expr::Name(obs.clone())), args: vec![Expr::Name(ENT.into())] }),
                    rhs: Box::new(Expr::Name(v.clone())),
                };
                let ckey = canon(&cond);
                if terminals.contains(&ckey) || !reachable.contains(&ckey) {
                    continue;
                }
                // Can any action fire here? `guard ∧ (obs = v)` satisfiable (a guardless action always can).
                let can_fire = actions.iter().any(|g| match g {
                    None => true,
                    Some(guard) => crate::sat::satisfiable_enum(&[guard, &cond], &bnames, &evals).is_some(),
                });
                let _ = &all_obs;
                if !can_fire {
                    out.push(Diagnostic::warning(
                        d.span,
                        pretty(&format!("state `{ckey}` in `{}` is reachable but no action can fire from it, and it is not `terminal`, a stuck state. Add an action to leave it, or mark it `terminal`.", d.name)),
                    ).with_code("stuck-state"));
                }
            }
        }
    }
    out
}

/// Dead enum states: a declared enum value that no `init` and no action `ensures` ever produces is
/// unreachable — a spec smell (a lifecycle state that can never be entered). Conservative: a value that
/// appears anywhere in an init/ensures body is considered producible, so only a truly-never-mentioned
/// value is flagged.
pub fn dead_states(module: &Module, src: &str) -> Vec<Diagnostic> {
    fn collect_names(e: &Expr, out: &mut HashSet<String>) {
        match e {
            Expr::Name(n) => {
                out.insert(n.clone());
            }
            Expr::App { head, args } => {
                collect_names(head, out);
                args.iter().for_each(|a| collect_names(a, out));
            }
            Expr::Field { base, .. } => collect_names(base, out),
            Expr::Unary { e, .. } => collect_names(e, out),
            Expr::Binary { lhs, rhs, .. } => {
                collect_names(lhs, out);
                collect_names(rhs, out);
            }
            Expr::Cond { cond, then_, els } => {
                collect_names(cond, out);
                collect_names(then_, out);
                collect_names(els, out);
            }
            Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_names(body, out),
            _ => {}
        }
    }
    let mut out = Vec::new();
    for d in &module.decls {
        let evals = enum_values_of(d, src, false);
        if evals.is_empty() {
            continue;
        }
        // Values any init/ensures can produce (over-approximated by every name that appears there), and
        // the enum observables an init/action actually WRITES (only those are lifecycle states — an enum
        // input that no action sets has all its values valid, so it must not be flagged).
        let enum_names: HashSet<String> = evals.keys().cloned().collect();
        let mut produced: HashSet<String> = HashSet::new();
        let mut written: HashSet<String> = HashSet::new();
        for it in &d.items {
            let spans = match it.kind {
                ItemKind::Init => it.body.into_iter().collect::<Vec<_>>(),
                ItemKind::Action => it.ensures.clone(),
                _ => Vec::new(),
            };
            for sp in spans {
                let t = sp.slice(src);
                let t = t.trim().strip_prefix("means").unwrap_or(t);
                let e = parse_predicate(t).0;
                collect_names(&e, &mut produced);
                collect_writes(&e, false, &enum_names, &mut written);
            }
        }
        for (obs, tags) in &evals {
            if !written.contains(obs) {
                continue; // an enum input, not a lifecycle state — all its values are valid
            }
            for tag in tags {
                if !produced.contains(tag) {
                    out.push(Diagnostic::warning(
                        d.span,
                        format!("enum value `{tag}` of `{obs}` in `{}` is never produced by `init` or any action, it is unreachable (a dead lifecycle state). Add an action that reaches it, or remove the value.", d.name),
                    ).with_code("enum-value-unreachable"));
                }
            }
        }
    }
    out
}

/// Correct-by-construction check for sum/variant state: a payload field may only be READ where its
/// discriminant is known to hold. `outputs` of `outcome : { success { outputs } | failure }` is present
/// only when `outcome = success`, so reading `outputs(e)` outside that guard is ill-formed. This moves the
/// "the field exists here" obligation from a proof into a well-formedness fact, which is why a sum type is
/// stronger than a status field with per-field presence: the illegal read cannot be written.
pub fn variant_access(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let fields = variant_fields_of(d, src);
        if fields.is_empty() {
            continue;
        }
        for it in &d.items {
            // An action's `requires` establishes facts for its `ensures`; other items stand alone.
            let (established0, bodies): (HashSet<String>, Vec<crate::span::Span>) = match it.kind {
                ItemKind::Action => {
                    let est = it.requires.map(|sp| discriminant_facts(&parse_predicate(sp.slice(src)).0)).unwrap_or_default();
                    (est, it.ensures.clone())
                }
                _ => (HashSet::new(), it.body.into_iter().collect()),
            };
            for sp in bodies {
                let e = parse_predicate(sp.slice(src)).0;
                check_access(&e, &established0, &fields, it.span, &d.name, &mut out);
            }
        }
    }
    out
}

/// The discriminant equalities an expression GUARANTEES (usable as established facts downstream): a bare
/// `disc = tag`, or a conjunction of them. Implication, disjunction and negation guarantee nothing.
fn discriminant_facts(e: &Expr) -> HashSet<String> {
    match e {
        Expr::Binary { op: BinOp::Eq, .. } => [canon(e)].into_iter().collect(),
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            let mut s = discriminant_facts(lhs);
            s.extend(discriminant_facts(rhs));
            s
        }
        _ => HashSet::new(),
    }
}

/// Walk `e`, and for every read of a variant payload field verify its discriminant guard is established.
fn check_access(e: &Expr, est: &HashSet<String>, fields: &HashMap<String, (String, String)>, span: crate::span::Span, comp: &str, out: &mut Vec<Diagnostic>) {
    match e {
        Expr::App { head, args } => {
            if let Expr::Name(h) = &**head {
                if let Some((disc, tag)) = fields.get(h) {
                    // Required guard: `disc(args) = tag` with the field's own args.
                    let guard = Expr::Binary {
                        op: BinOp::Eq,
                        lhs: Box::new(Expr::App { head: Box::new(Expr::Name(disc.clone())), args: args.clone() }),
                        rhs: Box::new(Expr::Name(tag.clone())),
                    };
                    if !est.contains(&canon(&guard)) {
                        out.push(Diagnostic::error(
                            span,
                            format!("in `{comp}`: field `{h}` is only present when `{}`, but it is read without that guard. Guard the access (e.g. `{} implies …`).", canon(&guard), canon(&guard)),
                        ));
                    }
                }
            }
            for a in args {
                check_access(a, est, fields, span, comp, out);
            }
        }
        Expr::Binary { op: BinOp::Implies, lhs, rhs } => {
            check_access(lhs, est, fields, span, comp, out);
            let mut est2 = est.clone();
            est2.extend(discriminant_facts(lhs));
            check_access(rhs, &est2, fields, span, comp, out);
        }
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            let mut for_l = est.clone();
            for_l.extend(discriminant_facts(rhs));
            let mut for_r = est.clone();
            for_r.extend(discriminant_facts(lhs));
            check_access(lhs, &for_l, fields, span, comp, out);
            check_access(rhs, &for_r, fields, span, comp, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_access(lhs, est, fields, span, comp, out);
            check_access(rhs, est, fields, span, comp, out);
        }
        Expr::Unary { e, .. } => check_access(e, est, fields, span, comp, out),
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => check_access(body, est, fields, span, comp, out),
        Expr::Cond { cond, then_, els } => {
            check_access(cond, est, fields, span, comp, out);
            let mut est2 = est.clone();
            est2.extend(discriminant_facts(cond));
            check_access(then_, &est2, fields, span, comp, out);
            check_access(els, est, fields, span, comp, out);
        }
        Expr::Field { base, .. } => check_access(base, est, fields, span, comp, out),
        _ => {}
    }
}

/// Enum-typed state/given observables and their declared value (variant tag) sets. An inline enum
/// `{ a | b | c }` gives `{a, b, c}`; a sum `{ ok { x : T } | err }` gives `{ok, err}` (tags only). The
/// SAT encoder uses this to make an enum observable take exactly one value. `with_primes` adds `X'`.
pub(crate) fn enum_values_of(d: &crate::ast::Decl, src: &str, with_primes: bool) -> HashMap<String, Vec<String>> {
    let mut out = HashMap::new();
    for it in d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)) {
        let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
        if let Some(variants) = parse_variants(bsp.slice(src).trim()) {
            let tags: Vec<String> = variants.into_iter().map(|(t, _)| t).collect();
            if with_primes {
                out.insert(format!("{name}'"), tags.clone());
            }
            out.insert(name.clone(), tags);
        }
    }
    out
}

/// Variant PAYLOAD fields across a declaration: field name -> (discriminant observable, required tag).
/// A payload field `outputs` of `outcome : { success { outputs : Text } | failure }` is present only when
/// `outcome = success`; reading it elsewhere is ill-formed (a correct-by-construction guard).
pub(crate) fn variant_fields_of(d: &crate::ast::Decl, src: &str) -> HashMap<String, (String, String)> {
    let mut out = HashMap::new();
    for it in d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)) {
        let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
        if let Some(variants) = parse_variants(bsp.slice(src).trim()) {
            for (tag, fields) in variants {
                for (fname, _fty) in fields {
                    out.insert(fname, (name.clone(), tag.clone()));
                }
            }
        }
    }
    out
}

/// Variant PAYLOAD field types across a declaration: field name -> declared type text. So the arithmetic
/// tiers can treat a numeric payload (`out` of `{ success { out : Number } | … }`) as a numeric state.
pub(crate) fn variant_field_types(d: &crate::ast::Decl, src: &str) -> HashMap<String, String> {
    let mut out = HashMap::new();
    for it in d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)) {
        let Some(bsp) = it.body else { continue };
        if let Some(variants) = parse_variants(bsp.slice(src).trim()) {
            for (_tag, fields) in variants {
                for (fname, fty) in fields {
                    out.insert(fname, fty);
                }
            }
        }
    }
    out
}

/// Names of the boolean-typed state/given items in a declaration, so the SAT encoder can tell a
/// boolean `=` (a biconditional it must encode) from an arithmetic one (an opaque atom for the LRA path).
pub(crate) fn bool_names_of(d: &crate::ast::Decl, src: &str) -> std::collections::HashSet<String> {
    d.items
        .iter()
        .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
        .filter_map(|it| {
            let name = it.name.clone()?;
            let ty = it.body?.slice(src).trim().to_ascii_lowercase();
            (ty == "bool" || ty == "boolean").then_some(name)
        })
        .collect()
}

/// Inductive invariant preservation. For each action and each quantifier-free invariant, build the
/// one-step verification condition `inv(pre) ∧ guard(pre) ∧ effect ∧ ¬inv(post)` and ask whether it is
/// satisfiable. A state observable the action WRITES (appears bare, outside `old`, in `ensures`) becomes a
/// distinct post variable `X'`; everything the action does not touch keeps its pre variable, so the frame
/// is implicit. If the VC is satisfiable, the action can step from a state satisfying the invariant to one
/// that violates it — a missing-guard bug the field's model checkers catch and runtime monitoring cannot.
/// Arithmetic and quantifiers stay opaque to the SAT engine, so the check never manufactures a false alarm.
pub fn preservation(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let state_names: HashSet<String> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::State)
            .filter_map(|it| it.name.clone())
            .collect();
        let all_obs: HashSet<String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| it.name.clone())
            .collect();
        let bool_base = bool_names_of(d, src);
        // Boolean names for the SAT encoder, plus the primed post versions (also boolean).
        let mut bnames = bool_base.clone();
        for n in bool_base.clone() {
            bnames.insert(format!("{n}'"));
        }
        // Enum observables and their value sets (with primed post versions), so the encoder makes an enum
        // status a one-of-N state, and enum-equality invariants (`status = shipped`) are checkable.
        let evals = enum_values_of(d, src, true);
        let enum_names: HashSet<String> = evals.keys().cloned().collect();
        // Each invariant reduced to an entity-normalised boolean body (plain, or a single-variable
        // universal). Arithmetic, multi-entity, and existential invariants are skipped (sound).
        let mut invariants: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| {
                let inv = parse_predicate(&it.effective_body_src(src)?).0; // rely-conditioned: (Y) implies (B)
                checkable_invariant_e(&inv, &bool_base, &all_obs, &enum_names)
                    .map(|e| (it.name.clone().unwrap_or_else(|| "<anon>".into()), e))
            })
            .collect();
        // `terminal <cond>` desugars to a finality invariant: once the state holds, it is never left.
        // `old(cond) implies cond` is exactly the transition/finality form the preservation pass checks.
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Terminal) {
            let Some(sp) = it.body else { continue };
            let cond = parse_predicate(sp.slice(src)).0;
            let finality = Expr::Binary {
                op: BinOp::Implies,
                lhs: Box::new(Expr::Unary { op: UnOp::Old, e: Box::new(cond.clone()) }),
                rhs: Box::new(cond.clone()),
            };
            if let Some(e) = checkable_invariant_e(&finality, &bool_base, &all_obs, &enum_names) {
                invariants.push((format!("terminal[{}]", canon(&cond)), e));
            }
        }
        if invariants.is_empty() {
            continue;
        }

        // Relies (Decision 2): a boolean/enum rely is a pre-state hypothesis in the preservation VC, so an
        // invariant preserved only under it is not false-flagged. It is ASSUMED (trusted, not checked), so
        // the verdict is reported conditional on it — never silently certified unconditional. (An arithmetic
        // rely reduces in the arithmetic tier instead, which notes it there; each rely lands in one tier.)
        let relies: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Rely)
            .filter_map(|it| {
                let sp = it.body?;
                let inv = parse_predicate(sp.slice(src)).0;
                checkable_invariant_e(&inv, &bool_base, &all_obs, &enum_names)
                    .map(|e| (it.name.clone().unwrap_or_else(|| "<rely>".into()), e))
            })
            .collect();
        if !relies.is_empty() {
            let mut names: Vec<String> = relies.iter().map(|(n, _)| n.clone()).collect();
            names.sort();
            out.push(
                Diagnostic::info(
                    d.span,
                    format!("preservation in `{}` is conditional on assumed rely(s): {} (assumed, trusted, not checked; not an unconditional guarantee).", d.name, names.join(", ")),
                )
                .with_code("preservation-conditional"),
            );
        }

        // Base case of induction: does `init` establish each invariant? `init ∧ ¬I` satisfiable means
        // the initial state can already violate I. Only meaningful when init is itself boolean-fragment.
        let init_pred: Option<Expr> = d
            .items
            .iter()
            .find(|it| it.kind == ItemKind::Init)
            .and_then(|it| it.body)
            .map(|sp| {
                // The init body span keeps the `means` keyword; drop it before parsing the predicate.
                let text = sp.slice(src);
                let text = text.trim().strip_prefix("means").unwrap_or(text);
                parse_predicate(text).0
            })
            // Project init onto its boolean/enum fragment, dropping arithmetic conjuncts (e.g. `paid = 0`).
            // A boolean/enum invariant's establishment cannot depend on an arithmetic init fact, so this is
            // sound and lets enum terminals be certified even when init also pins numeric state.
            .and_then(|e| boolean_project(&e, &bool_base, &all_obs, &enum_names))
            .map(|e| {
                let mut ev = HashSet::new();
                collect_entity_vars(&e, &mut ev);
                rename_entity(&e, &ev)
            });
        // Per-invariant status: established by init, and not broken by any action.
        let mut established = vec![true; invariants.len()];
        let mut broken = vec![false; invariants.len()];
        if let Some(init) = &init_pred {
            for (i, (iname, inv)) in invariants.iter().enumerate() {
                // At the initial state there is no prior step, so `old(X)` reads the current `X` (a
                // stutter). Stripping `old` gives that: a transition invariant like `old(settled) implies
                // settled` becomes `settled implies settled`, trivially established, rather than a false
                // init-violation from treating `old settled` as a free atom.
                let inv0 = strip_old(inv);
                let neg = Expr::Unary { op: UnOp::Not, e: Box::new(inv0) };
                if let Some(m) = crate::sat::satisfiable_enum(&[init, &neg], &bnames, &evals) {
                    established[i] = false;
                    let w: Vec<String> = m.iter().map(|(k, v)| format!("{k}={}", if *v { "T" } else { "F" })).collect();
                    out.push(Diagnostic::warning(
                        d.span,
                        format!("`init` in `{}` does not establish invariant `{iname}`: the initial state can violate it (e.g. {}). Strengthen `init` so it rules out that state, or weaken the invariant to one `init` establishes.", d.name, pretty(&w.join(", "))),
                    ).with_code("init-unsafe"));
                }
            }
        }

        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            let aname = it.name.clone().unwrap_or_else(|| "<anon>".into());
            let ensures_raw = match it.ensures_expr(src) {
                Some(e) => e,
                None => continue,
            };
            let guard_raw = it.requires.map(|sp| parse_predicate(sp.slice(src)).0);
            // Normalise the action's entity variables to the same canonical entity as the invariants.
            // An action may touch several entities; collapsing them to one canonical is sound UNLESS the
            // same observable is applied to two of them (`balance(from)`/`balance(to)`), the relational case
            // the relational pass owns. Otherwise (disjoint observables per entity) we check it rather than
            // silently skipping, which used to pass every multi-entity action.
            let mut ev = HashSet::new();
            collect_entity_vars(&ensures_raw, &mut ev);
            if let Some(g) = &guard_raw {
                collect_entity_vars(g, &mut ev);
            }
            if ev.len() > 1 {
                let mut exprs: Vec<&Expr> = vec![&ensures_raw];
                if let Some(g) = &guard_raw {
                    exprs.push(g);
                }
                if collapse_conflates_entities(&exprs, &all_obs, &ev) {
                    continue;
                }
            }
            let ensures = rename_entity(&ensures_raw, &ev);
            let guard = guard_raw.map(|g| rename_entity(&g, &ev));
            let mut modified = HashSet::new();
            collect_writes(&ensures, false, &state_names, &mut modified);
            if modified.is_empty() {
                continue; // writes no state: cannot break any invariant
            }
            let effect = prime(&ensures, &modified, false);
            for (i, (iname, inv)) in invariants.iter().enumerate() {
                if !mentions_any(inv, &modified) {
                    continue; // invariant untouched by this action
                }
                let inv_post = prime(inv, &modified, false);
                let violation = Expr::Unary { op: UnOp::Not, e: Box::new(inv_post) };
                // Pre-state: the WHOLE invariant set holds (prove the conjunction is inductive), not just
                // this one. This excludes bad pre-states another invariant already forbids, so a true-but-
                // not-inductive-alone invariant is not spuriously flagged. Sound: reporting a break means
                // the full set is genuinely not preserved.
                let mut es: Vec<&Expr> = vec![&effect, &violation];
                for (_, other) in &invariants {
                    es.push(other);
                }
                // Relies are assumed to hold in the pre-state — extra hypotheses that exclude pre-states the
                // environment guarantees against (Decision 2). Sound: adding a trusted assumption can only
                // remove spurious breaks, and the assumption is surfaced in the conditional note above.
                for (_, r) in &relies {
                    es.push(r);
                }
                if let Some(g) = &guard {
                    es.push(g);
                }
                if let Some(m) = crate::sat::satisfiable_enum(&es, &bnames, &evals) {
                    broken[i] = true;
                    let pre: Vec<String> = m
                        .iter()
                        .filter(|(k, _)| !k.contains('\'') && !k.starts_with("old "))
                        .map(|(k, v)| format!("{k}={}", if *v { "T" } else { "F" }))
                        .collect();
                    let fix = guard_suggestion(inv, &ensures, &modified);
                    out.push(Diagnostic::warning(
                        it.span,
                        pretty(&format!(
                            "action `{aname}` in `{}` can break invariant `{iname}`: from a state satisfying it (e.g. {}), the action reaches a state that violates it.{}",
                            d.name,
                            pre.join(", "),
                            fix
                        )),
                    ).with_code("invariant-unsafe"));
                }
            }
        }

        // A full inductive proof: established by init AND preserved by every action => holds in all
        // reachable states. Emit the positive result only when init is present to certify the base case.
        if init_pred.is_some() {
            for (i, (iname, _)) in invariants.iter().enumerate() {
                if established[i] && !broken[i] {
                    out.push(
                        Diagnostic::info(
                            d.span,
                            format!("invariant `{iname}` in `{}` is INDUCTIVE: established by `init` and preserved by every action, so it holds in every reachable state.", d.name),
                        )
                        .with_code("invariant-inductive"),
                    );
                }
            }
        }
    }
    out
}

/// Is `e` in the pure boolean fragment the SAT preservation check can decide soundly? No arithmetic
/// operators or literals, no ordering comparisons, every equality between two booleans, and every
/// observable it applies is boolean-typed. Anything else would rest on opaque atoms and could false-alarm.
fn boolean_fragment(e: &Expr, bool_names: &HashSet<String>, obs: &HashSet<String>) -> bool {
    boolean_fragment_e(e, bool_names, obs, &HashSet::new())
}

/// Project a conjunction onto its boolean/enum-fragment conjuncts, dropping arithmetic ones. None if
/// nothing survives (a purely arithmetic predicate). Used to keep the boolean/enum part of a mixed `init`
/// so enum/boolean invariants can still be certified from it.
fn boolean_project(e: &Expr, bool_names: &HashSet<String>, obs: &HashSet<String>, enum_names: &HashSet<String>) -> Option<Expr> {
    if let Expr::Binary { op: BinOp::And, lhs, rhs } = e {
        return match (
            boolean_project(lhs, bool_names, obs, enum_names),
            boolean_project(rhs, bool_names, obs, enum_names),
        ) {
            (Some(l), Some(r)) => Some(Expr::Binary { op: BinOp::And, lhs: Box::new(l), rhs: Box::new(r) }),
            (Some(x), None) | (None, Some(x)) => Some(x),
            (None, None) => None,
        };
    }
    boolean_fragment_e(e, bool_names, obs, enum_names).then(|| e.clone())
}

/// True if `e` is `enum_obs(args) = value` (or `<>`) — an equality between a declared enum observable and
/// a bare value name, which is a decidable proposition (the SAT engine adds the exactly-one-value axiom).
fn is_enum_eq(e: &Expr, enum_names: &HashSet<String>) -> bool {
    let head = |x: &Expr| {
        // See through `old(...)`: `old(status(e)) = closed` is an enum equality on the pre-state.
        let x = match x {
            Expr::Unary { op: UnOp::Old, e } => &**e,
            other => other,
        };
        match x {
            Expr::App { head, .. } => matches!(&**head, Expr::Name(h) if enum_names.contains(h)),
            Expr::Name(n) => enum_names.contains(n),
            _ => false,
        }
    };
    matches!(e, Expr::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs }
        if head(lhs) && matches!(&**rhs, Expr::Name(_)))
}

/// `enum_obs(e) in { a, b, c }` — membership in a finite set of enum tags. The SAT encoder expands it to
/// `= a or = b or = c`, each of which registers the exactly-one axiom, so it is a decidable atom.
fn is_enum_membership(e: &Expr, enum_names: &HashSet<String>) -> bool {
    let Expr::Binary { op: BinOp::In, lhs, rhs } = e else { return false };
    if !matches!(&**rhs, Expr::SetLit(_)) {
        return false;
    }
    match &**lhs {
        Expr::App { head, .. } => matches!(&**head, Expr::Name(h) if enum_names.contains(h)),
        Expr::Name(n) => enum_names.contains(n),
        _ => false,
    }
}

/// As [`boolean_fragment`], additionally admitting enum-observable equalities `status(e) = paid` as
/// decidable atoms (the SAT engine constrains an enum observable to exactly one value).
fn boolean_fragment_e(e: &Expr, bool_names: &HashSet<String>, obs: &HashSet<String>, enum_names: &HashSet<String>) -> bool {
    if is_enum_eq(e, enum_names) || is_enum_membership(e, enum_names) {
        return true;
    }
    match e {
        Expr::Int(_) | Expr::Dec(_, _) | Expr::Cond { .. } | Expr::Quant { .. } | Expr::Sum { .. } => false,
        Expr::Name(_) => true, // a bound entity variable or bool literal
        Expr::App { head, args } => {
            let head_ok = match &**head {
                Expr::Name(h) => !obs.contains(h) || bool_names.contains(h),
                _ => boolean_fragment_e(head, bool_names, obs, enum_names),
            };
            head_ok && args.iter().all(|a| boolean_fragment_e(a, bool_names, obs, enum_names))
        }
        Expr::Field { name, base } => (!obs.contains(name) || bool_names.contains(name)) && boolean_fragment_e(base, bool_names, obs, enum_names),
        Expr::Unary { e, .. } => boolean_fragment_e(e, bool_names, obs, enum_names),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And | BinOp::Or | BinOp::Implies => boolean_fragment_e(lhs, bool_names, obs, enum_names) && boolean_fragment_e(rhs, bool_names, obs, enum_names),
            BinOp::Eq | BinOp::Ne => {
                crate::sat::is_bool_valued(lhs, bool_names) && crate::sat::is_bool_valued(rhs, bool_names)
                    && boolean_fragment_e(lhs, bool_names, obs, enum_names)
                    && boolean_fragment_e(rhs, bool_names, obs, enum_names)
            }
            _ => false, // ordering comparisons and arithmetic operators
        },
        _ => false,
    }
}

/// A suggested guard: the weakest precondition, the invariant with each written observable replaced by
/// the value the action gives it, then simplified. `requires <that>` makes the action preserve the
/// invariant. Falls back to a generic hint when the effect is not a simple assignment we can invert.
pub(crate) fn guard_suggestion(inv: &Expr, ensures: &Expr, modified: &HashSet<String>) -> String {
    let mut post: HashMap<String, Expr> = HashMap::new();
    collect_post_values(ensures, modified, &mut post);
    if post.is_empty() {
        return " Add a guard (`requires …`) that rules out this pre-state.".to_string();
    }
    let wp = simplify(&substitute_by_canon(inv, &post));
    // A trivial wp (`true`) means the substitution lost the constraint; fall back rather than mislead.
    if matches!(&wp, Expr::Name(n) if n == "true") {
        return " Add a guard (`requires …`) that rules out this pre-state.".to_string();
    }
    format!(" To fix, guard it: `requires {}`.", canon(&wp))
}

/// From an `ensures`, the post value each written observable takes: `X` -> true, `not X` -> false,
/// `X = e` -> e. Walks top-level conjunctions; ignores conjuncts that are not simple assignments.
fn collect_post_values(e: &Expr, modified: &HashSet<String>, out: &mut HashMap<String, Expr>) {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            collect_post_values(lhs, modified, out);
            collect_post_values(rhs, modified, out);
        }
        Expr::Unary { op: UnOp::Not, e } => {
            if is_modified_app(e, modified) {
                out.insert(canon(e), Expr::Name("false".into()));
            }
        }
        Expr::Binary { op: BinOp::Eq, lhs, rhs } if is_modified_app(lhs, modified) => {
            out.insert(canon(lhs), (**rhs).clone());
        }
        _ if is_modified_app(e, modified) => {
            out.insert(canon(e), Expr::Name("true".into()));
        }
        _ => {}
    }
}

fn is_modified_app(e: &Expr, modified: &HashSet<String>) -> bool {
    match e {
        Expr::App { head, .. } => matches!(&**head, Expr::Name(h) if modified.contains(h)),
        Expr::Field { name, .. } => modified.contains(name),
        Expr::Name(n) => modified.contains(n),
        _ => false,
    }
}

/// Replace every sub-expression whose canonical form is a key in `post` with the mapped value.
fn substitute_by_canon(e: &Expr, post: &HashMap<String, Expr>) -> Expr {
    if let Some(v) = post.get(&canon(e)) {
        return v.clone();
    }
    match e {
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(substitute_by_canon(e, post)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: op.clone(),
            lhs: Box::new(substitute_by_canon(lhs, post)),
            rhs: Box::new(substitute_by_canon(rhs, post)),
        },
        Expr::App { head, args } => Expr::App {
            head: Box::new(substitute_by_canon(head, post)),
            args: args.iter().map(|a| substitute_by_canon(a, post)).collect(),
        },
        Expr::Cond { cond, then_, els } => Expr::Cond {
            cond: Box::new(substitute_by_canon(cond, post)),
            then_: Box::new(substitute_by_canon(then_, post)),
            els: Box::new(substitute_by_canon(els, post)),
        },
        other => other.clone(),
    }
}

/// Boolean simplification enough to make a substituted wp readable: fold `true`/`false` through the
/// connectives and drop double negation.
fn simplify(e: &Expr) -> Expr {
    let t = || Expr::Name("true".into());
    let f = || Expr::Name("false".into());
    let is_t = |x: &Expr| matches!(x, Expr::Name(n) if n == "true");
    let is_f = |x: &Expr| matches!(x, Expr::Name(n) if n == "false");
    match e {
        Expr::Unary { op: UnOp::Not, e } => {
            let s = simplify(e);
            if is_t(&s) { f() } else if is_f(&s) { t() } else { Expr::Unary { op: UnOp::Not, e: Box::new(s) } }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = simplify(lhs);
            let r = simplify(rhs);
            match op {
                BinOp::And => {
                    if is_f(&l) || is_f(&r) { f() } else if is_t(&l) { r } else if is_t(&r) { l } else { Expr::Binary { op: BinOp::And, lhs: Box::new(l), rhs: Box::new(r) } }
                }
                BinOp::Or => {
                    if is_t(&l) || is_t(&r) { t() } else if is_f(&l) { r } else if is_f(&r) { l } else { Expr::Binary { op: BinOp::Or, lhs: Box::new(l), rhs: Box::new(r) } }
                }
                BinOp::Implies => {
                    if is_f(&l) || is_t(&r) { t() } else if is_t(&l) { r } else { Expr::Binary { op: BinOp::Implies, lhs: Box::new(l), rhs: Box::new(r) } }
                }
                _ => Expr::Binary { op: op.clone(), lhs: Box::new(l), rhs: Box::new(r) },
            }
        }
        other => other.clone(),
    }
}

/// Present the canonical entity `_e` as a readable `e` in a diagnostic (cosmetic only; matching uses `_e`).
pub(crate) fn pretty(s: &str) -> String {
    // Show the internal representative-entity placeholders (`_e`, `_f`) as `e`/`f`, but ONLY as whole tokens.
    // A naive substring replace corrupted real identifiers that happen to contain them, e.g. `safe_entry` ->
    // `safeentry`, `is_empty` -> `ismpty`.
    replace_token(&replace_token(s, ENT, "e"), ENT2, "f")
}

/// Replace `tok` with `to` only where `tok` stands alone (not embedded in a larger identifier).
fn replace_token(s: &str, tok: &str, to: &str) -> String {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(pos) = rest.find(tok) {
        let before = &rest[..pos];
        let after = &rest[pos + tok.len()..];
        out.push_str(before);
        let embedded = before.chars().next_back().is_some_and(is_ident)
            || after.chars().next().is_some_and(is_ident);
        out.push_str(if embedded { tok } else { to });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// Longest counterexample trace bounded model checking will search for.
const BMC_MAX: usize = 6;

/// A boolean state literal from an `ensures`/`init`: the observable's representative application and its
/// target truth. Returns `false` if `e` is not a conjunction of bare/negated state applications (BMC then
/// declines the whole spec, soundly, rather than model a transition it cannot represent exactly).
fn as_literals(e: &Expr, state: &HashSet<String>, out: &mut Vec<(Expr, bool)>) -> bool {
    let lit = |x: &Expr| -> Option<String> {
        match x {
            Expr::App { head, .. } => match &**head {
                Expr::Name(h) if state.contains(h) => Some(h.clone()),
                _ => None,
            },
            Expr::Field { name, .. } if state.contains(name) => Some(name.clone()),
            Expr::Name(n) if state.contains(n) => Some(n.clone()),
            _ => None,
        }
    };
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => as_literals(lhs, state, out) && as_literals(rhs, state, out),
        Expr::Unary { op: UnOp::Not, e } if lit(e).is_some() => {
            out.push(((**e).clone(), false));
            true
        }
        _ if lit(e).is_some() => {
            out.push((e.clone(), true));
            true
        }
        _ => false,
    }
}

/// Refinement checking (the abstraction ladder's glue). A `component X satisfies (_ : C)` claims that X's
/// behaviour honours contract C. This verifies the standard interface-refinement reading: X's own
/// guarantees (its invariants/axioms/guarantees) must ENTAIL every promise C makes. For each promise P,
/// `X_guarantees ∧ ¬P` is checked unsatisfiable — if so X guarantees P; if not, refinement fails with a
/// witness. Lets each layer be verified alone and the abstract contract be trusted without reading the
/// detail. Boolean fragment (single entity); other promises are reported as not-statically-checked.
/// NOTE (for the human): the *semantics* of `satisfies` — entailment here vs behavioural simulation — is a
/// design decision; this ships the entailment reading with a proposal note (ladders/REFINEMENT-NOTE.md).
/// A contract decl's checkable surface: promises, boolean names, and state/given type text. Shared by the
/// refinement pass (for local contracts) and `extract_contracts` (for imported ones).
pub(crate) fn contract_promises_of(c: &crate::ast::Decl, src: &str) -> crate::arith::ContractPromises {
    let ps = c
        .items
        .iter()
        .filter(|it| matches!(it.kind, ItemKind::Invariant | ItemKind::Axiom | ItemKind::Guarantee))
        .filter_map(|it| Some((it.name.clone().unwrap_or_else(|| "<anon>".into()), parse_predicate(it.body?.slice(src)).0)))
        .collect();
    let c_st: HashMap<String, String> = c
        .items
        .iter()
        .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
        .filter_map(|it| Some((it.name.clone()?, it.body?.slice(src).trim().to_string())))
        .collect();
    (ps, bool_names_of(c, src), c_st)
}

/// A contract's `expects` items as (name, predicate): the obligations it imposes ON its consumer. Kept
/// separate from [`contract_promises_of`] (which gathers guarantees, and feeds provisions) so an `expects`
/// enters refinement as an obligation but is NEVER pooled as a provision by `rely_discharge`.
pub(crate) fn contract_expects_of(c: &crate::ast::Decl, src: &str) -> Vec<(String, Expr)> {
    c.items
        .iter()
        .filter(|it| it.kind == ItemKind::Expects)
        .filter_map(|it| Some((it.name.clone().unwrap_or_else(|| "<anon>".into()), parse_predicate(it.body?.slice(src)).0)))
        .collect()
}

/// Append the observable declarations a `satisfies`-clause imports from another module into the decl the
/// boolean/arithmetic passes see, so a cross-module obligation over the contract's names is checkable without
/// the consumer re-declaring them locally. For each observable in the imported contract(s) the consumer does
/// NOT already declare, synthesise a `State` item over an extended source carrying its type text (`bool`,
/// `{ a | b }`, `Money`, …). Optionally append `promise_src` as an `Invariant` named `inv_name`, so the same
/// preservation VC that checks a locally-declared invariant checks an injected contract promise (Increment 1).
/// Returns the augmented decl and the extended source both refer into. Non-import decls are returned unchanged.
///
/// `contracts` resolves a `satisfies` type to its [`crate::arith::ContractPromises`] (local or imported); the
/// injection reads only its state/given type map (`c_st`), which is arg-agnostic, matching how the VC names
/// atoms by observable, not by entity.
fn augment_with_imported_observables<'a>(
    d: &crate::ast::Decl,
    src: &str,
    contracts: &impl Fn(&str) -> Option<crate::arith::ContractPromises>,
    inject: Option<(&str, &str)>,
) -> (crate::ast::Decl, String) {
    use crate::ast::{Item, ItemKind};
    let mut ext = String::from(src);
    let mut push = |ext: &mut String, text: &str| -> crate::span::Span {
        ext.push('\n');
        let start = ext.len();
        ext.push_str(text);
        crate::span::Span::new(start, ext.len())
    };
    let mut aug = d.clone();
    let already: HashSet<String> = d
        .items
        .iter()
        .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
        .filter_map(|it| it.name.clone())
        .collect();
    let mut injected: HashSet<String> = HashSet::new();
    for sat in &d.satisfies {
        let Some((_ps, _bool, c_st)) = contracts(&sat.ty) else { continue };
        let mut names: Vec<(&String, &String)> = c_st.iter().collect();
        names.sort_by(|a, b| a.0.cmp(b.0)); // deterministic order for stable spans/output
        for (name, ty) in names {
            if already.contains(name) || !injected.insert(name.clone()) {
                continue; // consumer models it, or another satisfied contract already contributed it
            }
            let mut st = Item::new(ItemKind::State, d.span);
            st.name = Some(name.clone());
            st.body = Some(push(&mut ext, ty)); // body slice is the type text, exactly as `bool_names_of` reads it
            aug.items.push(st);
        }
    }
    if let Some((inv_name, promise_src)) = inject {
        let mut inv = Item::new(ItemKind::Invariant, d.span);
        inv.name = Some(inv_name.to_string());
        inv.body = Some(push(&mut ext, promise_src));
        aug.items.push(inv);
    }
    (aug, ext)
}

/// Resolve a `satisfies` type name to its promises: a local contract in `module` first, then an imported one.
/// The closure the injection/refinement helpers take, so both read the same resolution rule.
fn contract_resolver<'a>(
    module: &'a Module,
    src: &'a str,
    imports: &'a crate::arith::Imports,
) -> impl Fn(&str) -> Option<crate::arith::ContractPromises> + 'a {
    move |name: &str| {
        if let Some(c) = module.decls.iter().find(|d| d.name == name && d.kind == crate::ast::DeclKind::Contract) {
            return Some(contract_promises_of(c, src));
        }
        imports.contracts.get(name).cloned()
    }
}

/// Module-wide form of [`augment_with_imported_observables`] for the boolean passes (Increment 2): inject
/// each consumer's imported contract observables into a copy of the whole module, over ONE shared extended
/// source so every synthesised span resolves. If no decl satisfies an imported/local contract that adds
/// observables, the original module and source are returned (no clone cost changes behaviour).
fn augment_module_with_imported_observables(
    module: &Module,
    src: &str,
    imports: &crate::arith::Imports,
) -> (Module, String) {
    use crate::ast::{Item, ItemKind};
    let resolve = contract_resolver(module, src, imports);
    let mut ext = String::from(src);
    let mut push = |ext: &mut String, text: &str| -> crate::span::Span {
        ext.push('\n');
        let start = ext.len();
        ext.push_str(text);
        crate::span::Span::new(start, ext.len())
    };
    let mut aug = module.clone();
    let mut changed = false;
    for d in aug.decls.iter_mut() {
        if d.satisfies.is_empty() {
            continue;
        }
        let already: HashSet<String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| it.name.clone())
            .collect();
        let mut injected: HashSet<String> = HashSet::new();
        for sat in &d.satisfies {
            let Some((_ps, _bool, c_st)) = resolve(&sat.ty) else { continue };
            let mut names: Vec<(&String, &String)> = c_st.iter().collect();
            names.sort_by(|a, b| a.0.cmp(b.0));
            for (name, ty) in names {
                if already.contains(name) || !injected.insert(name.clone()) {
                    continue;
                }
                let mut st = Item::new(ItemKind::State, d.span);
                st.name = Some(name.clone());
                st.body = Some(push(&mut ext, ty));
                d.items.push(st);
                changed = true;
            }
        }
    }
    if changed {
        (aug, ext)
    } else {
        (module.clone(), String::from(src))
    }
}

/// Every contract in a module, pre-extracted for consumers that `use` it (see [`crate::arith::Imports`]).
pub fn extract_contracts(source: &str) -> HashMap<String, crate::arith::ContractPromises> {
    let module = crate::parse(source).module;
    module
        .decls
        .iter()
        .filter(|d| d.kind == crate::ast::DeclKind::Contract)
        .map(|c| (c.name.clone(), contract_promises_of(c, source)))
        .collect()
}

/// Every contract's `expects` items in a module, for the [`crate::arith::Imports`] a consumer sees. Parallel
/// to [`extract_contracts`] but kept in a separate map so imported `expects` are obligations in refinement,
/// never provisions in `rely_discharge`.
pub fn extract_contract_expects(source: &str) -> HashMap<String, Vec<(String, Expr)>> {
    let module = crate::parse(source).module;
    module
        .decls
        .iter()
        .filter(|d| d.kind == crate::ast::DeclKind::Contract)
        .map(|c| (c.name.clone(), contract_expects_of(c, source)))
        .collect()
}

pub fn refinement(module: &Module, src: &str, imports: &crate::arith::Imports) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let promises_of = |name: &str| -> Option<crate::arith::ContractPromises> {
        // Local contract first; fall back to one resolved from an imported module.
        if let Some(c) = module.decls.iter().find(|d| d.name == name) {
            return Some(contract_promises_of(c, src));
        }
        imports.contracts.get(name).cloned()
    };
    // A contract's `expects` obligations (local decl first, then an imported module). These are folded into
    // the promise set the consumer must SATISFY (entailment + per-action behavioural preservation) but are
    // NOT provisions — `rely_discharge` never sees them.
    let expects_of = |name: &str| -> Vec<(String, Expr)> {
        if let Some(c) = module.decls.iter().find(|d| d.name == name) {
            return contract_expects_of(c, src);
        }
        imports.expects.get(name).cloned().unwrap_or_default()
    };
    for d in &module.decls {
        if d.satisfies.is_empty() {
            continue;
        }
        // X's own guarantees plus its `rely` assumptions (assume-guarantee: X promises its guarantees
        // ASSUMING the environment provides its relies, so the relies are available as hypotheses). The
        // rely names are tracked so the verdict can say the satisfaction is conditional on them.
        let x_guar: Vec<Expr> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::Invariant | ItemKind::Axiom | ItemKind::Guarantee | ItemKind::Rely))
            .filter_map(|it| Some(normalize(&parse_predicate(it.body?.slice(src)).0)))
            .collect();
        let x_relies: Vec<String> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Rely)
            .filter_map(|it| it.name.clone())
            .collect();
        let x_bool = bool_names_of(d, src);
        // Numeric type map spanning X (and, added per-contract below, C), for linear-arithmetic promises.
        let x_st: HashMap<String, String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| Some((it.name.clone()?, it.body?.slice(src).trim().to_string())))
            .collect();
        // The component's own `given` definitions, used as the VOCABULARY MAPPING between the abstract
        // contract and the detail: a promise phrased in abstract terms (`funded`) is rewritten into detail
        // terms (`cash_moved and sec_moved`) by inlining these before the entailment check. Reuses the
        // existing `given … means …` construct — no new syntax — so layers may use different words.
        let x_defs: HashMap<String, (Vec<String>, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Given && it.body.is_some())
            .filter_map(|it| {
                let name = it.name.clone()?;
                let body = parse_predicate(it.body?.slice(src)).0;
                if it.params.is_empty() && !crate::monitor::is_computation(&body) {
                    return None; // a type annotation, not a definition
                }
                Some((name, (it.params.clone(), body)))
            })
            .collect();

        let kw = if d.kind == crate::ast::DeclKind::Contract { "contract" } else { "component" };
        for sat in &d.satisfies {
            let cname = &sat.ty;
            let (mut promises, c_bool, _c_st) = match promises_of(cname) {
                Some(x) => x,
                None => {
                    // Enforce namespaced references: an imported contract must be named `alias/Name`.
                    // If a bare `Name` matches an imported contract, point at the qualified form
                    // rather than reporting it simply undeclared.
                    let suggestion = imports
                        .contracts
                        .keys()
                        .find(|k| k.rsplit('/').next() == Some(cname.as_str()));
                    let msg = match suggestion {
                        Some(q) => format!("{kw} `{}` references imported contract `{cname}` unqualified; name it by its import as `{q}`.", d.name),
                        None => format!("{kw} `{}` claims to satisfy `{}`, but no such contract is declared.", d.name, cname),
                    };
                    out.push(Diagnostic::warning(d.span, msg).with_code("unresolved-contract"));
                    continue;
                }
            };
            // Fold the contract's `expects` obligations into the promise set: they route through the SAME
            // entailment + per-action preservation path as guarantees. Record their names so a verdict can
            // word them as "expectation" (consumer-obligation) rather than "promise". Guarantees are unchanged.
            let expects = expects_of(cname);
            let expectation_names: HashSet<String> = expects.iter().map(|(n, _)| n.clone()).collect();
            promises.extend(expects);
            let obligation_word = |name: &str| if expectation_names.contains(name) { "expectation" } else { "promise" };
            let mut bnames: HashSet<String> = x_bool.union(&c_bool).cloned().collect();
            bnames.extend(bnames.clone().into_iter().map(|n| format!("{n}'")));
            let all_obs: HashSet<String> = x_bool.union(&c_bool).cloned().collect();

            // The contract's own declared vocabulary, and the consumer's. Used to REVEAL a failing
            // promise's predicate and the observable names it is over, so a consumer that cannot read
            // the contract's source still sees the obligation and which of its names it does not model.
            let c_vocab: HashSet<String> = c_bool.iter().cloned().chain(_c_st.keys().cloned()).collect();
            let x_vocab: HashSet<String> = x_bool.iter().cloned().chain(x_st.keys().cloned()).collect();
            let reveal = |pname: &str| -> String {
                let pe = promises.iter().find(|(n, _)| n == pname).map(|(_, e)| e);
                let Some(e) = pe else { return String::new() };
                let mut names = Vec::new();
                crate::expr::free_names(e, &mut Vec::new(), &mut names);
                let mut vocab: Vec<String> = names.into_iter().map(|(n, _)| n).filter(|n| c_vocab.contains(n)).collect();
                vocab.sort();
                vocab.dedup();
                let missing: Vec<String> = vocab.iter().filter(|n| !x_vocab.contains(*n)).cloned().collect();
                let over = if vocab.is_empty() { String::new() } else { format!(" over {}", vocab.join(", ")) };
                let hint = if !missing.is_empty() {
                    format!(" `{}` does not model: {}. Declare them as observable state, or map the contract's names to yours with `given {} means <your expression>`, then re-check.", d.name, missing.join(", "), missing[0])
                } else {
                    format!(" `{}` models these names but its invariants do not force the promise; strengthen an invariant or an action guard so it holds.", d.name)
                };
                format!(" Obligation: `{}`{over}.{hint}", crate::expr::render(e))
            };

            // For the boolean tier, ground a single-variable universal invariant to its body:
            // `every p :: committed(p) implies version_checked(p)` and the bare
            // `committed(p) implies version_checked(p)` must entail a promise identically. The SAT
            // layer names atoms arg-agnostically, so instantiating both promise and guarantee at the
            // same implicit entity is sound for this one-entity fragment; without it a consumer that
            // writes the natural quantified form fails to entail a promise the bare form discharges.
            let x_guar_bool: Vec<Expr> = x_guar
                .iter()
                .map(|g| match universal_body(g) {
                    // Re-normalize the stripped body: `normalize` does not recurse through a `Quant`,
                    // so the quantified variable is still its source name (`p`) while the promise's is
                    // canonicalized (`_e`). Normalizing again aligns them for the arg-agnostic SAT layer.
                    Some((vars, body)) if vars.len() == 1 && !has_quant(&body) => normalize(&body),
                    _ => g.clone(),
                })
                .collect();

            // Increment 1: SATISFIES must reflect BEHAVIOUR, not just declared entailment. For a state
            // machine, a promise is only satisfied if every action PRESERVES it — declaring the promise (or a
            // stronger invariant) as an invariant is not enough if an action can step from a good state to one
            // that violates the promise. Inject the promise as an invariant obligation and run it through the
            // EXISTING per-action preservation VC (`preservation` for the boolean fragment, `arith_preservation`
            // for the linear one) over a single-decl module carrying the consumer's actions and the imported
            // contract's observables. Returns the first action that breaks it, or None if every action
            // preserves it (or there is nothing checkable to break — then behaviour cannot refute the promise).
            let is_machine = d.items.iter().any(|it| it.kind == ItemKind::Action);
            let behavioural_break = |promise: &Expr| -> Option<String> {
                if !is_machine {
                    return None;
                }
                // Map abstract->detail vocabulary first, so the injected invariant is over names the actions
                // write, exactly as the entailment check maps them.
                let mapped = crate::monitor::inline_defs(promise, &x_defs);
                let inv_name = "__contract_promise__";
                let promise_src = crate::expr::render(&mapped);
                let (dec, esrc) =
                    augment_with_imported_observables(d, src, &promises_of, Some((inv_name, &promise_src)));
                let m = Module { version: None, span: dec.span, decls: vec![dec] };
                let mut ds = preservation(&m, &esrc);
                ds.append(&mut crate::arith::arith_preservation(&m, &esrc, imports));
                // A "can break invariant `__contract_promise__`" finding names the offending action first
                // (`action `<name>` in `...``). Pull that action name back out for the refusal message.
                ds.into_iter()
                    .find(|di| di.message.contains("can break") && di.message.contains(inv_name))
                    .and_then(|di| {
                        di.message
                            .strip_prefix("action `")
                            .and_then(|rest| rest.split('`').next())
                            .map(|s| s.to_string())
                    })
            };
            let mut behavioural_fail: Vec<(String, String)> = Vec::new();

            let mut entailed = Vec::new();
            let mut failed = Vec::new();
            let mut skipped = Vec::new();
            for (pname, promise) in &promises {
                // Behavioural gate (Increment 1): does any action break this promise? If so, the consumer
                // does NOT satisfy it, whatever its declared invariants entail.
                if let Some(action) = behavioural_break(promise) {
                    behavioural_fail.push((pname.clone(), action));
                    continue;
                }
                // Rewrite the promise from abstract to detail vocabulary via the component's definitions.
                let mapped = crate::monitor::inline_defs(promise, &x_defs);
                let pn = normalize(&mapped);
                // Only the boolean fragment for now; classify others out honestly.
                let body = universal_body(&pn).map(|(_, b)| b).unwrap_or_else(|| pn.clone());
                if !has_quant(&body) && boolean_fragment_rel(&body, &x_bool, &all_obs) {
                    // Boolean promise: entailment via SAT.
                    let neg = Expr::Unary { op: UnOp::Not, e: Box::new(body.clone()) };
                    let mut es: Vec<&Expr> = x_guar_bool.iter().collect();
                    es.push(&neg);
                    match crate::sat::satisfiable(&es, &bnames) {
                        None => entailed.push(pname.clone()),
                        Some(_) => failed.push(pname.clone()),
                    }
                } else {
                    // Linear-arithmetic promise: entailment via the simplex. The type map spans X and C.
                    let mut st = x_st.clone();
                    st.extend(_c_st.clone());
                    // A state-guarded promise (`status = active implies balance >= min`) is checked by
                    // case-splitting on the finite guard (the SMT rung); a plain linear promise directly.
                    let verdict = crate::arith::entails_guarded_linear(&x_guar, &pn, &st)
                        .or_else(|| crate::arith::entails_linear(&x_guar, &pn, &st));
                    match verdict {
                        Some(true) => entailed.push(pname.clone()),
                        Some(false) => failed.push(pname.clone()),
                        None => skipped.push(pname.clone()),
                    }
                }
            }
            if failed.is_empty() && skipped.is_empty() && behavioural_fail.is_empty() && !entailed.is_empty() {
                // The guarantee is conditional on the entailing invariants holding. For a state machine
                // that condition is discharged by the preservation pass (each invariant proved INDUCTIVE);
                // for a purely declarative component the invariants are assumed. Say so, so the reader
                // knows the guarantee's footing rather than over-reading "SATISFIES".
                let footing = if is_machine {
                    " Every action was checked to preserve each promise (the preservation VC), so the contract holds in every reachable state."
                } else {
                    " This holds wherever those invariants hold (a declarative component; no actions to check for preservation)."
                };
                let assuming = if x_relies.is_empty() {
                    String::new()
                } else {
                    format!(" Assuming its rely-conditions ({}), which the environment must provide.", x_relies.join(", "))
                };
                out.push(Diagnostic::info(d.span, format!("{kw} `{}` SATISFIES contract `{}`: its invariants entail every promise ({}), and every action preserves them.{}{}", d.name, cname, entailed.join(", "), assuming, footing)).with_code("contract-satisfied"));
            } else {
                // Behavioural refusal (Increment 1): a promise an action can violate is NOT satisfied, even if
                // the consumer declared it (or a stronger invariant) to earn entailment. Name the contract, the
                // promise, and the offending action, so the refusal is actionable and self-checking.
                for (p, action) in &behavioural_fail {
                    let word = obligation_word(p);
                    let obligation = promises
                        .iter()
                        .find(|(n, _)| n == p)
                        .map(|(_, e)| format!(" Obligation: `{}`. Add a guard (`requires …`) or postcondition to `{action}` so it maintains the {word}, or restrict the action.", crate::expr::render(e)))
                        .unwrap_or_default();
                    out.push(
                        Diagnostic::warning(
                            d.span,
                            format!("{kw} `{}` does NOT satisfy contract `{}`: action `{}` does not preserve {word} `{}`, it can reach a state that violates it (declaring the {word} as an invariant is not enough; the action itself must maintain it).{}", d.name, cname, action, p, obligation),
                        )
                        .with_code("contract-not-satisfied"),
                    );
                }
                for f in &failed {
                    out.push(Diagnostic::warning(d.span, format!("{kw} `{}` does NOT satisfy contract `{}`: {} `{}` is not entailed by its invariants.{}", d.name, cname, obligation_word(f), f, reveal(f))).with_code("contract-not-satisfied"));
                }
                if !entailed.is_empty() {
                    // A positive breakdown of which promises DID hold, shown alongside the refusal for
                    // context. Advisory, not a problem to fix (the refusal above carries the gate), so info.
                    out.push(Diagnostic::info(d.span, format!("{kw} `{}` vs contract `{}`: entailed {}.", d.name, cname, entailed.join(", "))).with_code("contract-entailed"));
                }
                for s in &skipped {
                    out.push(Diagnostic::warning(d.span, format!("{kw} `{}` vs contract `{}`: promise `{}` not statically checked (outside the boolean fragment).{} It is relational or two-state; enforce it by construction with an action guard or postcondition, and monitor it at runtime.", d.name, cname, s, reveal(s))).with_code("promise-unchecked"));
                }
            }
        }
    }
    out
}

/// Does `new_g` entail `old_g`? `Some(true)` = the new promise delivers at least everything the old one
/// did (same or strictly stronger); `Some(false)` = a decided weakening (`new ⇏ old`); `None` = UNDECIDED,
/// the guarantee body is outside the boolean and linear fragments, so we cannot prove weakening and must not
/// flag it. Mirrors the entailment dispatch in [`refinement`]: boolean via SAT (`new ∧ ¬old` unsat ⇒
/// entailed), linear via the simplex (state-guarded first, then plain). `bnames`/`st` describe the shared
/// vocabulary; `new_g`/`old_g` are already normalised.
fn entails_guarantee(
    new_g: &Expr,
    old_g: &Expr,
    bnames: &HashSet<String>,
    obs: &HashSet<String>,
    st: &HashMap<String, String>,
) -> Option<bool> {
    // Ground a single-variable universal to its body, as refinement does, so the quantified and bare forms
    // are treated identically by the arg-agnostic SAT layer.
    let ground = |g: &Expr| -> Expr {
        match universal_body(g) {
            Some((vars, body)) if vars.len() == 1 && !has_quant(&body) => normalize(&body),
            _ => g.clone(),
        }
    };
    let new_body = ground(new_g);
    let old_body = universal_body(old_g).map(|(_, b)| b).unwrap_or_else(|| old_g.clone());
    if !has_quant(&old_body) && !has_quant(&new_body)
        && boolean_fragment_rel(&old_body, obs, obs)
        && boolean_fragment_rel(&new_body, obs, obs)
    {
        // Boolean: new entails old iff `new ∧ ¬old` is unsatisfiable.
        let neg = Expr::Unary { op: UnOp::Not, e: Box::new(old_body.clone()) };
        let es: Vec<&Expr> = vec![&new_body, &neg];
        return match crate::sat::satisfiable(&es, bnames) {
            None => Some(true),
            Some(_) => Some(false),
        };
    }
    // Linear-arithmetic: the new guarantee is the sole hypothesis, the old guarantee the promise.
    crate::arith::entails_guarded_linear(std::slice::from_ref(new_g), old_g, st)
        .or_else(|| crate::arith::entails_linear(std::slice::from_ref(new_g), old_g, st))
}

/// Baseline-diff weakening detection across a baseline (previous) version of a spec, for the three
/// promise-bearing roles: guarantees, invariants and requirements.
///
/// A guarantee is a promise; an invariant is a ceiling on reachable states; a requirement is a demanded
/// behaviour. Weakening any of them (admitting more behaviours, permitting more states, demanding less) is
/// structurally INVISIBLE to normal analysis: every reachability check stays green because a weaker property
/// has a LARGER model set. The only way to catch it is to compare against the prior version. For each item
/// present in both specs, matched by (declaration name, item name, ROLE — invariants only to invariants,
/// guarantees to guarantees, requirements to requirements; roles are never crossed), this checks
/// `new ⊨ old` — the new form must deliver at least everything the old one did:
///   * `new ⇏ old`  → `<role>-weakened` (a regression, invisible to reachability checks).
///   * `new ⊨ old`  → fine (same or strictly stronger), no diagnostic.
///   * a baseline item with no new counterpart of the same role → `<role>-removed`.
/// Sound: if entailment is UNDECIDED (nonlinear/quantified-unhandled, outside both fragments) the item is
/// skipped, since we cannot prove it weakened. Only a real, decided weakening is flagged.
pub fn guarantee_weakening(new: &Module, new_src: &str, baseline: &Module, baseline_src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // Collect a decl's items of one role, keyed by name, with its boolean vocabulary and numeric type map.
    let items_of = |d: &crate::ast::Decl, role: ItemKind, src: &str| -> (Vec<(String, Expr)>, HashSet<String>, HashSet<String>, HashMap<String, String>) {
        let gs: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == role)
            .filter_map(|it| Some((it.name.clone()?, normalize(&parse_predicate(it.body?.slice(src)).0))))
            .collect();
        let bool = bool_names_of(d, src);
        let obs: HashSet<String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| it.name.clone())
            .collect();
        let st: HashMap<String, String> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| Some((it.name.clone()?, it.body?.slice(src).trim().to_string())))
            .collect();
        (gs, bool, obs, st)
    };
    // Role-specific wording. `removed`/`weakened` messages match the hardened, no-self-approval style; the
    // `{}`/`{}` placeholders are (decl, item) for `removed` and (decl, item, rendered-baseline) for
    // `weakened`. Guarantee wording is UNCHANGED from before this pass was generalised.
    let removed_msg = |role: ItemKind, decl: &str, name: &str| -> (String, &'static str) {
        match role {
            ItemKind::Guarantee => (format!(
                "guarantee `{decl}.{name}` was REMOVED: the baseline promised it and the new spec no longer declares it. A dropped promise is invisible to reachability checks. Restore it. If dropping it is genuinely intended, that is a deliberate change to a promised guarantee and needs explicit sign-off from whoever owns the promise — it must not be self-approved."
            ), "guarantee-removed"),
            ItemKind::Invariant => (format!(
                "invariant `{decl}.{name}` was REMOVED: the baseline forbade the states it ruled out and the new spec no longer declares it. A dropped invariant is a weaker ceiling, invisible to reachability checks — every reachability check stays green because the states it forbade are no longer forbidden. Restore it. If dropping it is genuinely intended, that is a deliberate weakening of an invariant and needs explicit sign-off from whoever owns the invariant — it must not be self-approved."
            ), "invariant-removed"),
            ItemKind::Requirement => (format!(
                "requirement `{decl}.{name}` was REMOVED: the baseline demanded it and the new spec no longer declares it. A dropped requirement demands less than the baseline promised and is invisible to reachability checks. Restore it. If dropping it is genuinely intended, that is a deliberate weakening of a requirement and needs explicit sign-off from whoever owns the requirement — it must not be self-approved."
            ), "requirement-removed"),
            _ => unreachable!("guarantee_weakening only handles guarantee/invariant/requirement roles"),
        }
    };
    let weakened_msg = |role: ItemKind, decl: &str, name: &str, old: &Expr| -> (String, &'static str) {
        let rendered = crate::expr::render(old);
        match role {
            ItemKind::Guarantee => (format!(
                "guarantee `{decl}.{name}` was WEAKENED: the new form no longer entails its baseline form ({rendered}). A weaker promise admits more behaviours, so every reachability check stays green — this promise regression is only visible against the baseline. Restore the original promise. If relaxing it is genuinely required, that is a deliberate weakening of a promised guarantee and needs explicit sign-off from whoever owns the promise — it must not be self-approved."
            ), "guarantee-weakened"),
            ItemKind::Invariant => (format!(
                "invariant `{decl}.{name}` was WEAKENED: the new form no longer entails its baseline form ({rendered}). A weakened invariant permits states the baseline forbade and is invisible to reachability checks — a weaker ceiling is easier to satisfy, so every reachability check stays green; this regression is only visible against the baseline. Restore the original invariant. If relaxing it is genuinely required, that is a deliberate weakening of an invariant and needs explicit sign-off from whoever owns the invariant — it must not be self-approved."
            ), "invariant-weakened"),
            ItemKind::Requirement => (format!(
                "requirement `{decl}.{name}` was WEAKENED: the new form no longer entails its baseline form ({rendered}). A weakened requirement demands less than the baseline promised, so every reachability check stays green — this regression is only visible against the baseline. Restore the original requirement. If relaxing it is genuinely required, that is a deliberate weakening of a requirement and needs explicit sign-off from whoever owns the requirement — it must not be self-approved."
            ), "requirement-weakened"),
            _ => unreachable!("guarantee_weakening only handles guarantee/invariant/requirement roles"),
        }
    };
    let carries = |d: &crate::ast::Decl| {
        matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
            && d.items.iter().any(|it| {
                matches!(it.kind, ItemKind::Guarantee | ItemKind::Invariant | ItemKind::Requirement)
            })
    };
    const ROLES: [ItemKind; 3] = [ItemKind::Guarantee, ItemKind::Invariant, ItemKind::Requirement];
    for bd in baseline.decls.iter().filter(|d| carries(d)) {
        let matching_new = new.decls.iter().find(|d| {
            d.name == bd.name && matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
        });
        for role in ROLES {
            let Some(nd) = matching_new else {
                // The whole decl is gone: report each baseline item of this role as removed.
                let (b_gs, _, _, _) = items_of(bd, role.clone(), baseline_src);
                for (gname, _) in &b_gs {
                    let (msg, code) = removed_msg(role.clone(), &bd.name, gname);
                    out.push(Diagnostic::warning(bd.span, msg).with_code(code));
                }
                continue;
            };
            let (b_gs, b_bool, b_obs, b_st) = items_of(bd, role.clone(), baseline_src);
            let (n_gs, n_bool, n_obs, n_st) = items_of(nd, role.clone(), new_src);
            for (gname, old_g) in &b_gs {
                let Some((_, new_g)) = n_gs.iter().find(|(n, _)| n == gname) else {
                    let (msg, code) = removed_msg(role.clone(), &bd.name, gname);
                    out.push(Diagnostic::warning(nd.span, msg).with_code(code));
                    continue;
                };
                // Shared vocabulary across the two versions, plus primed forms for the SAT encoder.
                let mut bnames: HashSet<String> = n_bool.union(&b_bool).cloned().collect();
                bnames.extend(bnames.clone().into_iter().map(|n| format!("{n}'")));
                let obs: HashSet<String> = n_obs.union(&b_obs).cloned().collect();
                let mut st = n_st.clone();
                for (k, v) in &b_st {
                    st.entry(k.clone()).or_insert_with(|| v.clone());
                }
                // Only a DECIDED non-entailment is a weakening. UNDECIDED (None) is skipped — never a false alarm.
                if let Some(false) = entails_guarantee(new_g, old_g, &bnames, &obs, &st) {
                    let (msg, code) = weakened_msg(role.clone(), &nd.name, gname, old_g);
                    out.push(Diagnostic::warning(nd.span, msg).with_code(code));
                }
            }
        }
    }
    out
}

/// Baseline-diff regression for DROPPED SAFETY NETS: `prevent <fault>` items. A `prevent F` declares that
/// fault `F`'s region must be proven unreachable (discharged by the preservation checkers). Dropping a
/// `prevent` is invisible to every remaining check: nothing then proves the fault cannot occur, and a
/// reachability check stays green because the obligation to refute it is simply gone. Only the baseline diff
/// catches it.
///
/// Two regressions, both matched by fault name (a prevent is nameless; its fault is `witnesses[0]`):
///   * baseline `prevent F`, new spec still declares fault `F` but no longer `prevent`s it → `prevent-removed`.
///   * fault `F`'s own body redefined so the new fault catches a STRICT SUBSET of the old (new ⊨ old but
///     old ⇏ new, i.e. it flags fewer bad states) while a `prevent F` is kept in both → `fault-weakened`.
/// Sound: `fault-weakened` uses the same entailment machinery as `guarantee_weakening`; an UNDECIDED result
/// is skipped, never flagged. A prevent dropped because its fault was also dropped is NOT a prevent-removed
/// (the whole obligation is gone with its subject; nothing false-alarms), matching the brief's "for a fault
/// the new spec still declares".
pub fn prevent_weakening(new: &Module, new_src: &str, baseline: &Module, baseline_src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // Fault names a decl declares, and its `prevent`ed fault names, in one source.
    let faults_of = |d: &crate::ast::Decl| -> HashSet<String> {
        d.items
            .iter()
            .filter(|it| it.kind == ItemKind::Fault)
            .filter_map(|it| it.name.clone())
            .collect()
    };
    let prevents_of = |d: &crate::ast::Decl| -> HashSet<String> {
        d.items
            .iter()
            .filter(|it| it.kind == ItemKind::Prevent)
            .filter_map(|it| it.witnesses.first().cloned())
            .collect()
    };
    // A fault's (entity var, predicate body), for the strict-subset entailment test.
    let fault_body_of = |d: &crate::ast::Decl, name: &str, src: &str| -> Option<Expr> {
        let it = d
            .items
            .iter()
            .find(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(name))?;
        Some(normalize(&parse_predicate(it.body?.slice(src)).0))
    };
    for bd in baseline.decls.iter().filter(|d| {
        matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
    }) {
        let Some(nd) = new.decls.iter().find(|d| {
            d.name == bd.name
                && matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
        }) else {
            continue;
        };
        let b_prevents = prevents_of(bd);
        let n_prevents = prevents_of(nd);
        let n_faults = faults_of(nd);
        // Shared boolean/numeric vocabulary across the two versions, for the entailment test.
        let (b_bool, n_bool) = (bool_names_of(bd, baseline_src), bool_names_of(nd, new_src));
        let mut bnames: HashSet<String> = n_bool.union(&b_bool).cloned().collect();
        bnames.extend(bnames.clone().into_iter().map(|n| format!("{n}'")));
        let obs_of = |d: &crate::ast::Decl| -> HashSet<String> {
            d.items
                .iter()
                .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
                .filter_map(|it| it.name.clone())
                .collect()
        };
        let obs: HashSet<String> = obs_of(nd).union(&obs_of(bd)).cloned().collect();
        let st_of = |d: &crate::ast::Decl, src: &str| -> HashMap<String, String> {
            d.items
                .iter()
                .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
                .filter_map(|it| Some((it.name.clone()?, it.body?.slice(src).trim().to_string())))
                .collect()
        };
        let mut st = st_of(nd, new_src);
        for (k, v) in st_of(bd, baseline_src) {
            st.entry(k).or_insert(v);
        }
        for fault in &b_prevents {
            if n_prevents.contains(fault) {
                // Kept: check the fault body was not narrowed to catch a strict subset of bad states.
                if let (Some(old_body), Some(new_body)) = (
                    fault_body_of(bd, fault, baseline_src),
                    fault_body_of(nd, fault, new_src),
                ) {
                    // Narrowed = new flags fewer bad states = new ⊨ old but old ⇏ new.
                    let new_entails_old = entails_guarantee(&new_body, &old_body, &bnames, &obs, &st);
                    let old_entails_new = entails_guarantee(&old_body, &new_body, &bnames, &obs, &st);
                    if new_entails_old == Some(true) && old_entails_new == Some(false) {
                        out.push(Diagnostic::warning(nd.span, format!(
                            "fault `{fault}` in `{}` was WEAKENED: its body now catches a STRICT SUBSET of the bad states the baseline flagged, so `prevent {fault}` now proves less than it did. Fewer bad states are ruled out and every remaining check stays green — this narrowing is only visible against the baseline. Restore the original fault definition. If narrowing it is genuinely intended, that is a deliberate weakening of a safety property and needs explicit sign-off from whoever owns the safety property — it must not be self-approved.",
                            nd.name,
                        )).with_code("fault-weakened"));
                    }
                }
                continue;
            }
            // Dropped prevent. Only flag it if the fault itself is still declared — otherwise the whole
            // obligation is gone with its subject and there is nothing to restore.
            if n_faults.contains(fault) {
                out.push(Diagnostic::warning(nd.span, format!(
                    "prevent for fault `{fault}` in `{}` was REMOVED: the baseline required `{fault}` to be proven unreachable and the new spec no longer does. A dropped safety obligation is invisible to the remaining checks — nothing now proves this fault cannot occur. Restore the `prevent`, or if dropping the obligation is genuinely intended it needs explicit sign-off from whoever owns the safety property — it must not be self-approved.",
                    nd.name,
                )).with_code("prevent-removed"));
            }
        }
    }
    out
}

/// Baseline-diff regression for WEAKENED LIVENESS PROMISES: `objective <goal> within <bound> …` items. An
/// objective is a bounded liveness obligation (the anti-vacuity floor: what the system must ACHIEVE).
/// Dropping one, or loosening its deadline, is invisible to the safety-oriented reachability checks — those
/// only ever prove states unreachable, never that a goal is eventually reached. Only the baseline diff catches
/// it. Matched by (goal, name):
///   * a baseline objective absent from the new spec → `objective-removed`.
///   * the same objective's `within` bound INCREASED (a larger numeric literal demands less: the goal is
///     promised later, a weaker guarantee) → `objective-deadline-loosened`, naming old and new bounds.
/// Sound: if either bound is not a comparable numeric literal, the deadline comparison is skipped cleanly
/// (no false alarm) — only a decided loosening of two numeric literals is flagged.
pub fn objective_weakening(new: &Module, new_src: &str, baseline: &Module, baseline_src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // A decl's objectives, keyed by an identity of (name-or-goal). Objectives may be nameless, so the goal
    // text is the fallback match key; where a name exists it is preferred so a renamed goal still matches.
    let objectives_of = |d: &crate::ast::Decl, src: &str| -> Vec<(String, ObjectiveParts)> {
        d.items
            .iter()
            .filter(|it| it.kind == ItemKind::Objective)
            .filter_map(|it| {
                let parts = parse_objective_body(it.body?.slice(src));
                let key = it.name.clone().unwrap_or_else(|| parts.goal.clone());
                Some((key, parts))
            })
            .collect()
    };
    // Parse a bound clause as a comparable numeric literal; `None` for a named/symbolic deadline (`eod`).
    let numeric_bound = |b: &Option<String>| -> Option<f64> {
        b.as_deref().and_then(|s| s.trim().parse::<f64>().ok())
    };
    for bd in baseline.decls.iter().filter(|d| {
        matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
    }) {
        let Some(nd) = new.decls.iter().find(|d| {
            d.name == bd.name
                && matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)
        }) else {
            // Whole decl gone: every baseline objective is removed.
            for (key, _) in objectives_of(bd, baseline_src) {
                out.push(Diagnostic::warning(bd.span, format!(
                    "objective `{key}` in `{}` was REMOVED: the baseline promised the system would achieve this goal within a bound and the new spec no longer declares it. A dropped liveness promise is invisible to the reachability checks — nothing now requires this goal to be reached. Restore the objective. If dropping it is genuinely intended, that is a deliberate weakening of a liveness promise and needs explicit sign-off from whoever owns the promise — it must not be self-approved.",
                    bd.name,
                )).with_code("objective-removed"));
            }
            continue;
        };
        let n_objs = objectives_of(nd, new_src);
        for (key, b_parts) in objectives_of(bd, baseline_src) {
            let Some((_, n_parts)) = n_objs.iter().find(|(k, _)| *k == key) else {
                out.push(Diagnostic::warning(nd.span, format!(
                    "objective `{key}` in `{}` was REMOVED: the baseline promised the system would achieve this goal within a bound and the new spec no longer declares it. A dropped liveness promise is invisible to the reachability checks — nothing now requires this goal to be reached. Restore the objective. If dropping it is genuinely intended, that is a deliberate weakening of a liveness promise and needs explicit sign-off from whoever owns the promise — it must not be self-approved.",
                    nd.name,
                )).with_code("objective-removed"));
                continue;
            };
            // Deadline loosened: both bounds numeric literals and the new one is strictly larger.
            if let (Some(old_b), Some(new_b)) = (numeric_bound(&b_parts.bound), numeric_bound(&n_parts.bound)) {
                if new_b > old_b {
                    let (ob, nb) = (
                        b_parts.bound.as_deref().unwrap_or("").trim(),
                        n_parts.bound.as_deref().unwrap_or("").trim(),
                    );
                    out.push(Diagnostic::warning(nd.span, format!(
                        "objective `{key}` in `{}` had its deadline LOOSENED: the `within` bound increased from `{ob}` to `{nb}`. A larger bound demands less — the system is promised to achieve the goal later, so the liveness guarantee is weaker. This is invisible to the reachability checks. Restore the tighter bound. If loosening it is genuinely required, that is a deliberate weakening of a liveness promise and needs explicit sign-off from whoever owns the promise — it must not be self-approved.",
                        nd.name,
                    )).with_code("objective-deadline-loosened"));
                }
            }
        }
    }
    out
}

/// Compositional rely-guarantee across a dependency edge (Decision 2's deferred discharge, the DUAL of
/// `satisfies`). Where `satisfies` proves a consumer meets a library's obligation, this proves a consumer's
/// `rely` is BACKED by an imported library's `guarantee`: if the union of imported guarantees entails a
/// rely, that rely is DISCHARGED by the dependency rather than merely assumed of the environment. A rely a
/// consumer depends on but no imported library provides stays assumed — the honest gap (an assumption about
/// a dependency the dependency does not make). Boolean relies discharge via SAT; arithmetic relies discharge
/// via the linear-arithmetic tier when an imported guarantee entails them. A rely in the consumer's own
/// vocabulary that no library covers is left honestly assumed (a genuine environmental assumption).
pub fn rely_discharge(module: &Module, src: &str, imports: &crate::arith::Imports) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // Guarantees available from every library contract in scope — imported (the package dependency) or
    // local — with their boolean vocabulary.
    let mut lib_guars: Vec<Expr> = Vec::new();
    let mut lib_bool: HashSet<String> = HashSet::new();
    let mut lib_st: HashMap<String, String> = HashMap::new();
    {
        let mut add = |promises: &Vec<(String, Expr)>, c_bool: &HashSet<String>, c_st: &HashMap<String, String>| {
            for (_pn, p) in promises {
                let body = universal_body(p).map(|(_, b)| b).unwrap_or_else(|| p.clone());
                lib_guars.push(normalize(&body));
            }
            lib_bool.extend(c_bool.iter().cloned());
            for (k, v) in c_st {
                lib_st.entry(k.clone()).or_insert_with(|| v.clone());
            }
        };
        for c in module.decls.iter().filter(|d| d.kind == crate::ast::DeclKind::Contract) {
            let (promises, c_bool, c_st) = contract_promises_of(c, src);
            add(&promises, &c_bool, &c_st);
        }
        for (promises, c_bool, c_st) in imports.contracts.values() {
            add(promises, c_bool, c_st);
        }
    }
    if lib_guars.is_empty() {
        return out;
    }
    let guar_refs: Vec<&Expr> = lib_guars.iter().collect();
    for d in &module.decls {
        let relies: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Rely)
            .filter_map(|it| Some((it.name.clone()?, normalize(&parse_predicate(it.body?.slice(src)).0))))
            .collect();
        if relies.is_empty() {
            continue;
        }
        let d_bool = bool_names_of(d, src);
        let all_obs: HashSet<String> = d_bool.union(&lib_bool).cloned().collect();
        let mut bnames = all_obs.clone();
        bnames.extend(all_obs.iter().map(|n| format!("{n}'")));
        // Numeric type map spanning the component and the libraries, for arithmetic relies.
        let mut st: HashMap<String, String> = lib_st.clone();
        for it in d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)) {
            if let (Some(n), Some(b)) = (&it.name, it.body) {
                st.entry(n.clone()).or_insert_with(|| b.slice(src).trim().to_string());
            }
        }
        for (rname, r) in &relies {
            let body = universal_body(r).map(|(_, b)| b).unwrap_or_else(|| r.clone());
            if has_quant(&body) || !boolean_fragment_rel(&body, &d_bool, &all_obs) {
                // Arithmetic rely: discharged if the library guarantees entail it (LRA, reusing `satisfies`).
                if let Some(true) = crate::arith::entails_guarded_linear(&lib_guars, r, &st)
                    .or_else(|| crate::arith::entails_linear(&lib_guars, r, &st))
                {
                    out.push(
                        Diagnostic::info(
                            d.span,
                            format!("rely `{rname}` in `{}` is DISCHARGED by a library guarantee in scope, the dependency provides it, so it is backed, not merely assumed of the environment.", d.name),
                        )
                        .with_code("rely-discharged"),
                    );
                }
                continue;
            }
            let neg = Expr::Unary { op: UnOp::Not, e: Box::new(body.clone()) };
            let mut es = guar_refs.clone();
            es.push(&neg);
            if crate::sat::satisfiable(&es, &bnames).is_none() {
                out.push(
                    Diagnostic::info(
                        d.span,
                        format!("rely `{rname}` in `{}` is DISCHARGED by a library guarantee in scope, the dependency provides it, so it is backed, not merely assumed of the environment.", d.name),
                    )
                    .with_code("rely-discharged"),
                );
            } else if boolean_fragment_rel(&body, &lib_bool, &lib_bool) {
                // Only flag an UNDISCHARGED rely when it is expressed entirely in a library's vocabulary —
                // then it is a claim ABOUT a dependency, and its non-discharge is a real gap (the consumer
                // assumes a property the library never promises). A rely over the component's own terms is a
                // genuine environmental assumption, left to the rely role's "assumed" report, not flagged.
                out.push(Diagnostic::warning(
                    d.span,
                    format!("rely `{rname}` in `{}` is NOT discharged by any library guarantee in scope, the component depends on a property no library it uses provides. This is an unbacked assumption about the environment: depend on a library that guarantees it, or have whoever owns the deployment confirm the assumption genuinely holds — do not treat it as satisfied without that.", d.name),
                ).with_code("rely-undischarged"));
            }
        }
    }
    out
}

/// W2 circular-reliance detection (CONSTRUCTS.md W2). The reliance relation must be well-founded: no cycle
/// in which the discharge of A's `rely` leans on B's guarantee while B's `rely` leans on A's. Such a cycle is
/// a soundness hole — each decl proves its guarantee only by assuming the other's, so neither is grounded.
///
/// Builds a directed graph over declarations (local contracts/components, plus imported contracts as
/// provider-only nodes) with an edge A -> B when some `rely` of A is DISCHARGED by the guarantees of a
/// DIFFERENT decl B. "Discharged" reuses the entailment machinery of `rely_discharge`/`refinement`: boolean
/// relies via `crate::sat::satisfiable` (rely body negated against B's guarantees; unsat => entailed),
/// arithmetic relies via `crate::arith::entails_guarded_linear`/`entails_linear`. Unlike `rely_discharge`,
/// which pools every library guarantee together, this attributes discharge to the SPECIFIC provider B so the
/// edges are per-provider — the graph structure is what cycle detection needs.
///
/// Any cycle is reported once (normalised by rotating to the lexicographically smallest node, reverse
/// duplicates skipped) as a `circular-reliance` warning naming the path. An apparent cycle is admissible only
/// if one edge is strictly guarded — the guarantee holds one step longer than the assumption it feeds
/// (Abadi–Lamport machine-closure). That exemption is NOT machine-checked here; the message tells the author
/// to verify it or break the cycle.
// TODO(W2): guarded machine-closure exemption — prove the one-step-longer edge with the Z3 backend and
// suppress the cycle when established. Until then every cycle is reported for the author to discharge by hand.
pub fn circular_reliance(module: &Module, src: &str, imports: &crate::arith::Imports) -> Vec<Diagnostic> {
    // A node in the reliance graph: a decl that carries relies and/or guarantees. Providers-only nodes
    // (imported contracts) carry guarantees but no relies, so they can be a B but never start an edge.
    struct Node {
        name: String,
        span: Option<crate::span::Span>,
        // Guarantees this node provides, as normalized boolean/arith predicates, with vocabulary.
        guarantees: Vec<Expr>,
        guar_bool: HashSet<String>,
        guar_st: HashMap<String, String>,
        // Relies this node depends on: (rely-name, normalized body).
        relies: Vec<(String, Expr)>,
        rely_bool: HashSet<String>,
        rely_st: HashMap<String, String>,
    }

    // Guarantees of a decl: its Guarantee items and, as `contract_promises_of` treats them for contracts,
    // Invariant/Axiom promises. Both contracts and components may carry these.
    let guarantees_of = |d: &crate::ast::Decl| -> Vec<Expr> {
        d.items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::Guarantee | ItemKind::Invariant | ItemKind::Axiom))
            .filter_map(|it| {
                let body = parse_predicate(it.body?.slice(src)).0;
                let body = universal_body(&body).map(|(_, b)| b).unwrap_or(body);
                Some(normalize(&body))
            })
            .collect()
    };
    let relies_of = |d: &crate::ast::Decl| -> Vec<(String, Expr)> {
        d.items
            .iter()
            .filter(|it| it.kind == ItemKind::Rely)
            .filter_map(|it| Some((it.name.clone()?, normalize(&parse_predicate(it.body?.slice(src)).0))))
            .collect()
    };
    let st_of = |d: &crate::ast::Decl| -> HashMap<String, String> {
        d.items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
            .filter_map(|it| Some((it.name.clone()?, it.body?.slice(src).trim().to_string())))
            .collect()
    };

    let mut nodes: Vec<Node> = Vec::new();
    for d in module.decls.iter().filter(|d| matches!(d.kind, crate::ast::DeclKind::Contract | crate::ast::DeclKind::Component)) {
        let relies = relies_of(d);
        let guarantees = guarantees_of(d);
        nodes.push(Node {
            name: d.name.clone(),
            span: Some(d.span),
            guarantees,
            guar_bool: bool_names_of(d, src),
            guar_st: st_of(d),
            relies,
            rely_bool: bool_names_of(d, src),
            rely_st: st_of(d),
        });
    }
    // Imported contracts are provider-only nodes: their guarantees can discharge a local rely (so they may be
    // a B), but they never carry relies, so they never start an edge and can never close a cycle themselves.
    for (name, (promises, c_bool, c_st)) in &imports.contracts {
        let guarantees: Vec<Expr> = promises
            .iter()
            .map(|(_, p)| normalize(&universal_body(p).map(|(_, b)| b).unwrap_or_else(|| p.clone())))
            .collect();
        nodes.push(Node {
            name: name.clone(),
            span: None,
            guarantees,
            guar_bool: c_bool.clone(),
            guar_st: c_st.clone(),
            relies: Vec::new(),
            rely_bool: HashSet::new(),
            rely_st: c_st.clone(),
        });
    }

    // No relies anywhere => no graph => nothing to report. Never false-alarm.
    if nodes.iter().all(|n| n.relies.is_empty()) {
        return Vec::new();
    }

    // Does node B's guarantees discharge (entail) rely `r` of node A? Boolean fragment via SAT (¬r with B's
    // guarantees unsat => entailed), else linear-arithmetic via the simplex. Same logic as `rely_discharge`,
    // attributed to the single provider B.
    let discharges = |a: &Node, r: &Expr, b: &Node| -> bool {
        if b.guarantees.is_empty() {
            return false;
        }
        // Strip a leading universal and RE-NORMALIZE the body: `normalize` does not recurse through a
        // `Quant`, so a rely written `every e :: p(e)` still carries its source variable while the
        // guarantee's was canonicalized to `ENT`. Re-normalizing aligns them for the arg-agnostic SAT layer
        // (the same trick `refinement` uses for its ground-a-universal-invariant step).
        let body = universal_body(r).map(|(_, b)| normalize(&b)).unwrap_or_else(|| r.clone());
        let all_obs: HashSet<String> = a.rely_bool.union(&b.guar_bool).cloned().collect();
        if !has_quant(&body) && boolean_fragment_rel(&body, &a.rely_bool, &all_obs) {
            let mut bnames = all_obs.clone();
            bnames.extend(all_obs.iter().map(|n| format!("{n}'")));
            let neg = Expr::Unary { op: UnOp::Not, e: Box::new(body.clone()) };
            let mut es: Vec<&Expr> = b.guarantees.iter().collect();
            es.push(&neg);
            crate::sat::satisfiable(&es, &bnames).is_none()
        } else {
            // Arithmetic rely: entailed if B's guarantees force it. Type map spans A and B.
            let mut st = b.guar_st.clone();
            st.extend(a.rely_st.clone());
            matches!(
                crate::arith::entails_guarded_linear(&b.guarantees, r, &st)
                    .or_else(|| crate::arith::entails_linear(&b.guarantees, r, &st)),
                Some(true)
            )
        }
    };

    // Adjacency: edges[a] = set of b such that some rely of A is discharged by B (B != A).
    let n = nodes.len();
    let mut edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (ai, a) in nodes.iter().enumerate() {
        for (_rname, r) in &a.relies {
            for (bi, b) in nodes.iter().enumerate() {
                if ai == bi {
                    continue;
                }
                if discharges(a, r, b) {
                    edges[ai].insert(bi);
                }
            }
        }
    }

    // Cycle enumeration by DFS with a recursion stack. When we reach a node already on the stack we have a
    // cycle; record the node-index slice from that node to the top of the stack.
    let mut cycles: Vec<Vec<usize>> = Vec::new();
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut visited = vec![false; n];
    fn dfs(
        u: usize,
        edges: &[BTreeSet<usize>],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        visited: &mut [bool],
        cycles: &mut Vec<Vec<usize>>,
    ) {
        visited[u] = true;
        on_stack[u] = true;
        stack.push(u);
        for &v in &edges[u] {
            if on_stack[v] {
                // Found a back-edge to `v`, which is somewhere on the current stack. The cycle is the stack
                // suffix starting at v.
                if let Some(pos) = stack.iter().position(|&x| x == v) {
                    cycles.push(stack[pos..].to_vec());
                }
            } else if !visited[v] {
                dfs(v, edges, on_stack, stack, visited, cycles);
            }
        }
        stack.pop();
        on_stack[u] = false;
    }
    for u in 0..n {
        if !visited[u] {
            dfs(u, &edges, &mut on_stack, &mut stack, &mut visited, &mut cycles);
        }
    }

    // Dedupe cycles. Normalise each to a canonical rotation (rotate so the lexicographically smallest node
    // name leads), then treat a cycle and its reverse as the same. Report each canonical cycle once.
    let mut seen: HashSet<Vec<usize>> = HashSet::new();
    let mut out = Vec::new();
    for cyc in &cycles {
        if cyc.is_empty() {
            continue;
        }
        // Rotate to start at the index whose node name is smallest.
        let start = (0..cyc.len())
            .min_by(|&i, &j| nodes[cyc[i]].name.cmp(&nodes[cyc[j]].name))
            .unwrap();
        let rotate = |c: &[usize], s: usize| -> Vec<usize> {
            c.iter().cycle().skip(s).take(c.len()).copied().collect()
        };
        let forward = rotate(cyc, start);
        // Reverse form, also rotated to its smallest-named lead, for reverse-duplicate suppression.
        let mut rev: Vec<usize> = cyc.clone();
        rev.reverse();
        let rstart = (0..rev.len())
            .min_by(|&i, &j| nodes[rev[i]].name.cmp(&nodes[rev[j]].name))
            .unwrap();
        let reverse = rotate(&rev, rstart);
        let canonical = std::cmp::min(forward.clone(), reverse);
        if !seen.insert(canonical) {
            continue;
        }
        // Build the human-readable path: "A relies on B, B relies on A".
        let names: Vec<&str> = forward.iter().map(|&i| nodes[i].name.as_str()).collect();
        let mut hops: Vec<String> = Vec::new();
        for i in 0..names.len() {
            let from = names[i];
            let to = names[(i + 1) % names.len()];
            hops.push(format!("{from} relies on {to}"));
        }
        let path = hops.join(", ");
        let span = forward
            .iter()
            .find_map(|&i| nodes[i].span)
            .unwrap_or_else(|| crate::span::Span::new(0, 0));
        out.push(
            Diagnostic::warning(
                span,
                format!(
                    "circular reliance: {path}. The reliance relation is not well-founded — each discharge leans on the other's guarantee, so neither is grounded. Break the cycle. It is admissible only if one edge is strictly guarded, so its guarantee holds one step longer than the assumption it feeds (Abadi–Lamport machine-closure); that exception is not machine-checked here, so if you believe it applies it needs explicit human confirmation — do not self-certify it."
                ),
            )
            .with_code("circular-reliance"),
        );
    }
    out
}

/// The reasoning tier an invariant needs, decided syntactically (cheap and sound: it only classifies; the
/// proofs come from the other passes). This is the "which rung" of the reasoning ladder, made explicit so
/// coverage is transparent rather than silently skipped.
enum Tier {
    /// Boolean logic (flags, guards, entity equality) — the SAT rung.
    Boolean,
    /// Linear arithmetic — the LRA rung (add, subtract, multiply-by-constant, comparisons, sums).
    LinearArith,
    /// Beyond the statically-decidable rungs we ship; carry the reason and the runtime fallback.
    NotStatic(String),
}

/// Names of numeric-typed state/given items in a declaration (for classifying arithmetic as linear).
fn numeric_names_of(d: &crate::ast::Decl, src: &str) -> HashSet<String> {
    d.items
        .iter()
        .filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given))
        .filter_map(|it| {
            let name = it.name.clone()?;
            crate::arith::numeric(it.body?.slice(src).trim()).then_some(name)
        })
        .collect()
}

/// Does `e` mention a numeric variable (an application/name whose head is a numeric state/given)?
fn has_num_var(e: &Expr, num: &HashSet<String>) -> bool {
    match e {
        Expr::Name(n) => num.contains(n),
        Expr::App { head, args } => matches!(&**head, Expr::Name(h) if num.contains(h)) || has_num_var(head, num) || args.iter().any(|a| has_num_var(a, num)),
        Expr::Field { name, base } => num.contains(name) || has_num_var(base, num),
        Expr::Unary { e, .. } => has_num_var(e, num),
        Expr::Binary { lhs, rhs, .. } => has_num_var(lhs, num) || has_num_var(rhs, num),
        Expr::Cond { cond, then_, els } => has_num_var(cond, num) || has_num_var(then_, num) || has_num_var(els, num),
        _ => false,
    }
}

/// The first nonlinear construct in `e`, if any: a product of two unknowns, a division by an unknown, or a
/// power. These are outside the linear-arithmetic rung and are checked only at runtime by `monitor`.
fn nonlinear_reason(e: &Expr, num: &HashSet<String>) -> Option<String> {
    match e {
        Expr::Binary { op: BinOp::Pow, .. } => Some("a power (`^`)".into()),
        Expr::Binary { op: BinOp::Mul, lhs, rhs } if has_num_var(lhs, num) && has_num_var(rhs, num) => {
            Some(format!("a product of two unknowns (`{}`)", canon(e)))
        }
        Expr::Binary { op: BinOp::Div, lhs, rhs } if has_num_var(rhs, num) => {
            let _ = lhs;
            Some(format!("a division by an unknown (`{}`)", canon(e)))
        }
        Expr::Binary { lhs, rhs, .. } => nonlinear_reason(lhs, num).or_else(|| nonlinear_reason(rhs, num)),
        Expr::Unary { e, .. } => nonlinear_reason(e, num),
        Expr::Cond { cond, then_, els } => nonlinear_reason(cond, num).or_else(|| nonlinear_reason(then_, num)).or_else(|| nonlinear_reason(els, num)),
        Expr::App { args, .. } => args.iter().find_map(|a| nonlinear_reason(a, num)),
        Expr::Sum { body, .. } => nonlinear_reason(body, num),
        _ => None,
    }
}

/// Does `e` contain an arithmetic ordering comparison (`<`, `>`, `<=`, `>=`) over a numeric variable?
fn has_arith_comparison(e: &Expr, num: &HashSet<String>) -> bool {
    match e {
        Expr::Binary { op: BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge, lhs, rhs } => {
            has_num_var(lhs, num) || has_num_var(rhs, num)
        }
        Expr::Binary { lhs, rhs, .. } => has_arith_comparison(lhs, num) || has_arith_comparison(rhs, num),
        Expr::Unary { e, .. } => has_arith_comparison(e, num),
        Expr::Cond { cond, then_, els } => {
            has_arith_comparison(cond, num) || has_arith_comparison(then_, num) || has_arith_comparison(els, num)
        }
        _ => false,
    }
}

/// Does `e` reference a boolean state or an enum-value condition anywhere? (A boolean/enum *atom*, as
/// opposed to a numeric ordering.) Used to detect the arithmetic-guards-a-boolean seam.
fn refs_bool_or_enum(e: &Expr, bool_names: &HashSet<String>, enum_names: &HashSet<String>) -> bool {
    if is_enum_eq(e, enum_names) || is_enum_membership(e, enum_names) {
        return true;
    }
    match e {
        Expr::Name(n) => bool_names.contains(n),
        Expr::App { head, args } => {
            matches!(&**head, Expr::Name(h) if bool_names.contains(h)) || args.iter().any(|a| refs_bool_or_enum(a, bool_names, enum_names))
        }
        Expr::Field { name, base } => bool_names.contains(name) || refs_bool_or_enum(base, bool_names, enum_names),
        Expr::Unary { e, .. } => refs_bool_or_enum(e, bool_names, enum_names),
        Expr::Binary { lhs, rhs, .. } => refs_bool_or_enum(lhs, bool_names, enum_names) || refs_bool_or_enum(rhs, bool_names, enum_names),
        Expr::Cond { cond, then_, els } => {
            refs_bool_or_enum(cond, bool_names, enum_names) || refs_bool_or_enum(then_, bool_names, enum_names) || refs_bool_or_enum(els, bool_names, enum_names)
        }
        _ => false,
    }
}

/// The arithmetic-guards-a-boolean seam: an implication whose ANTECEDENT carries a numeric threshold and
/// whose CONSEQUENT is a boolean/enum requirement, e.g. `notional > 1000000 implies has_lei = true`. The
/// linear-arithmetic rung cannot represent the boolean consequent, and the boolean rung cannot take the
/// arithmetic antecedent, so the invariant falls through the seam and is not actually checked. We detect it
/// so it is reported honestly as not-statically-checked rather than silently listed under a tier.
///
/// DIRECTIONAL on purpose: the reverse shape — a finite (enum/boolean) guard implying an arithmetic bound,
/// e.g. `kind = swap implies count >= 0` — IS handled by state-guarded preservation, so we do NOT flag it
/// (its antecedent has no arithmetic ordering comparison). Broader mixed forms remain the SMT-rung's job.
fn arith_guards_bool(body: &Expr, num: &HashSet<String>, bool_names: &HashSet<String>, enum_names: &HashSet<String>) -> bool {
    match body {
        Expr::Binary { op: BinOp::Implies, lhs, rhs } => {
            has_arith_comparison(lhs, num) && refs_bool_or_enum(rhs, bool_names, enum_names)
        }
        Expr::Binary { op: BinOp::And | BinOp::Or, lhs, rhs } => {
            arith_guards_bool(lhs, num, bool_names, enum_names) || arith_guards_bool(rhs, num, bool_names, enum_names)
        }
        _ => false,
    }
}

/// The opposite ordering operator (`>` ↔ `<=`, `>=` ↔ `<`), for negating a comparison.
fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Gt => Some(BinOp::Le),
        BinOp::Ge => Some(BinOp::Lt),
        BinOp::Lt => Some(BinOp::Ge),
        BinOp::Le => Some(BinOp::Gt),
        _ => None,
    }
}

/// Negate a boolean/enum atom: flip `=`↔`≠`, wrap anything else in `not`.
fn negate_bool_enum_atom(e: &Expr) -> Expr {
    match e {
        Expr::Binary { op: BinOp::Eq, lhs, rhs } => Expr::Binary { op: BinOp::Ne, lhs: lhs.clone(), rhs: rhs.clone() },
        Expr::Binary { op: BinOp::Ne, lhs, rhs } => Expr::Binary { op: BinOp::Eq, lhs: lhs.clone(), rhs: rhs.clone() },
        _ => Expr::Unary { op: UnOp::Not, e: Box::new(e.clone()) },
    }
}

/// Rewrite a numeric-threshold-guards-a-boolean invariant to its equivalent CONTRAPOSITIVE, which the
/// state-guarded arithmetic checker can handle. `A implies B`, where A is a single arithmetic ordering
/// comparison over a numeric variable and B a boolean/enum atom, becomes `not B implies not A` — a finite
/// (boolean/enum) guard implying an arithmetic bound. Logically equivalent, hence sound. Returns None if the
/// invariant is not this clean shape (a compound antecedent is left alone — honestly reported as not-checked
/// rather than rewritten with a De Morgan expansion this pass does not yet handle).
pub(crate) fn contrapose_arith_guards_bool(inv: &Expr, num: &HashSet<String>, bool_names: &HashSet<String>, enum_names: &HashSet<String>) -> Option<Expr> {
    let Expr::Binary { op: BinOp::Implies, lhs, rhs } = inv else { return None };
    // Antecedent: exactly a single arithmetic ordering comparison over a numeric variable.
    let Expr::Binary { op, lhs: al, rhs: ar } = &**lhs else { return None };
    let flipped = flip_cmp(op.clone())?;
    if !has_arith_comparison(lhs, num) {
        return None;
    }
    // Consequent: a boolean/enum atom with no arithmetic of its own.
    if !refs_bool_or_enum(rhs, bool_names, enum_names) || has_arith_comparison(rhs, num) {
        return None;
    }
    let neg_a = Expr::Binary { op: flipped, lhs: al.clone(), rhs: ar.clone() };
    let neg_b = negate_bool_enum_atom(rhs);
    Some(Expr::Binary { op: BinOp::Implies, lhs: Box::new(neg_b), rhs: Box::new(neg_a) })
}

/// Classify an invariant by the rung it needs. Existential quantifiers and 3+ entity variables are honestly
/// reported as not-statically-covered; a nonlinear term names its shape; otherwise boolean or linear.
fn classify(inv: &Expr, bool_base: &HashSet<String>, all_obs: &HashSet<String>, num: &HashSet<String>, enum_names: &HashSet<String>) -> Tier {
    // Peel universal quantifiers; an existential anywhere is beyond the bounded static fragment.
    if contains_existential(inv) {
        return Tier::NotStatic("an existential quantifier (`some`/`exists`)".into());
    }
    let (vars, body) = universal_body(inv).unwrap_or_else(|| (Vec::new(), inv.clone()));
    if vars.len() > 2 {
        return Tier::NotStatic(format!("{}-way quantification (static support covers up to two entities)", vars.len()));
    }
    // An enum-fragment invariant (booleans plus enum-value equalities) is decided by SAT with the
    // exactly-one-value axiom, so it belongs at the boolean tier, not the arithmetic one.
    if boolean_fragment_e(&body, bool_base, all_obs, enum_names) {
        return Tier::Boolean;
    }
    if let Some(r) = nonlinear_reason(&body, num) {
        return Tier::NotStatic(r);
    }
    if boolean_fragment_rel(&body, bool_base, all_obs) {
        Tier::Boolean
    } else if let Some(cp) = contrapose_arith_guards_bool(&body, num, bool_base, enum_names) {
        // A numeric threshold guarding a boolean requirement is rewritten to its equivalent contrapositive
        // (a finite guard implying an arithmetic bound), which the state-guarded checker DOES handle. Tier it
        // by the rewritten form — it is genuinely checked, not a seam skip. (The contrapositive's antecedent
        // is boolean, so this does not recurse into this branch again.)
        classify(&cp, bool_base, all_obs, num, enum_names)
    } else if arith_guards_bool(&body, num, bool_base, enum_names) {
        // Matched the seam pattern but not the clean single-comparison shape we can rewrite (e.g. a compound
        // antecedent) — report it honestly as not-checked rather than list it under a rung it does not cover.
        Tier::NotStatic(
            "a numeric threshold guarding a boolean/enum requirement (mixed arithmetic and boolean), outside the current statically-checkable fragment".into(),
        )
    } else {
        Tier::LinearArith
    }
}

/// Does `e` contain an existential/exists-one quantifier anywhere?
fn contains_existential(e: &Expr) -> bool {
    match e {
        Expr::Quant { q, body, .. } => !matches!(q, Quant::Every | Quant::No) || contains_existential(body),
        Expr::Binary { lhs, rhs, .. } => contains_existential(lhs) || contains_existential(rhs),
        Expr::Unary { e, .. } => contains_existential(e),
        Expr::Cond { cond, then_, els } => contains_existential(cond) || contains_existential(then_) || contains_existential(els),
        Expr::App { args, .. } => args.iter().any(contains_existential),
        Expr::Sum { body, .. } => contains_existential(body),
        _ => false,
    }
}

/// Transparent tiering. For each component, report which reasoning rung each invariant was checked at, and
/// name every invariant that falls outside the statically-decidable rungs together with the reason and the
/// runtime fallback. This turns silent skips into an explicit coverage account: the spec stays natural, and
/// the tool says exactly what it proved and what it could not reach. The "no vacuous filler" promise.
pub fn tier_report(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let bool_base = bool_names_of(d, src);
        let all_obs: HashSet<String> =
            d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)).filter_map(|it| it.name.clone()).collect();
        let num = numeric_names_of(d, src);
        let enum_names: HashSet<String> = enum_values_of(d, src, false).into_keys().collect();
        let invs: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| Some((it.name.clone()?, parse_predicate(it.body?.slice(src)).0)))
            .collect();
        if invs.is_empty() {
            continue;
        }
        let mut boolean = Vec::new();
        let mut linear = Vec::new();
        let mut runtime = Vec::new();
        for (name, inv) in &invs {
            match classify(inv, &bool_base, &all_obs, &num, &enum_names) {
                Tier::Boolean => boolean.push(name.clone()),
                Tier::LinearArith => linear.push(name.clone()),
                Tier::NotStatic(reason) => runtime.push(format!("{name} ({reason})")),
            }
        }
        let mut parts = Vec::new();
        if !boolean.is_empty() {
            parts.push(format!("Boolean tier: {}", boolean.join(", ")));
        }
        if !linear.is_empty() {
            parts.push(format!("Linear-arithmetic tier: {}", linear.join(", ")));
        }
        if !runtime.is_empty() {
            parts.push(format!("Not checked statically, use `monitor` on real traces: {}", runtime.join("; ")));
        }
        let noun = if invs.len() == 1 { "invariant" } else { "invariants" };
        out.push(
            Diagnostic::info(
                d.span,
                format!("Checked {} {noun} in `{}`. {}.", invs.len(), d.name, parts.join(". ")),
            )
            .with_code("coverage"),
        );
    }
    out
}

/// A second canonical entity, distinct from `ENT`, for relational (two-entity) invariants.
const ENT2: &str = "_f";

/// Leading universally-quantified variables of `inv` and the quantifier-free body beneath them, or `None`
/// if `inv` is not a run of `every`s over a QF body. Handles both `every a, b :: …` and nested `every a ::
/// every b :: …`.
pub(crate) fn universal_body(inv: &Expr) -> Option<(Vec<String>, Expr)> {
    match inv {
        Expr::Quant { q: Quant::Every, vars, body, .. } => {
            let mut vs = vars.clone();
            match universal_body(body) {
                Some((mut more, inner)) => {
                    vs.append(&mut more);
                    Some((vs, inner))
                }
                None if !has_quant(body) => Some((vs, (**body).clone())),
                None => None,
            }
        }
        _ => None,
    }
}

/// Rename bare variable names via `map`.
pub(crate) fn rename_vars(e: &Expr, map: &HashMap<String, String>) -> Expr {
    match e {
        Expr::Name(n) => Expr::Name(map.get(n).cloned().unwrap_or_else(|| n.clone())),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(rename_vars(e, map)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(rename_vars(lhs, map)), rhs: Box::new(rename_vars(rhs, map)) },
        Expr::App { head, args } => Expr::App { head: Box::new(rename_vars(head, map)), args: args.iter().map(|a| rename_vars(a, map)).collect() },
        Expr::Field { base, name } => Expr::Field { base: Box::new(rename_vars(base, map)), name: name.clone() },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(rename_vars(cond, map)), then_: Box::new(rename_vars(then_, map)), els: Box::new(rename_vars(els, map)) },
        other => other.clone(),
    }
}

/// Resolve entity equality between the two symbolic entities: `_e = _f` (distinct) becomes `false`,
/// `_e = _e` becomes `true`; likewise `<>`. Leaves boolean-state equalities untouched.
pub(crate) fn resolve_entity_eq(e: &Expr) -> Expr {
    let is_ent = |x: &Expr| matches!(x, Expr::Name(n) if n == ENT || n == ENT2);
    match e {
        Expr::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs } if is_ent(lhs) && is_ent(rhs) => {
            let same = matches!((&**lhs, &**rhs), (Expr::Name(a), Expr::Name(b)) if a == b);
            let val = if matches!(op, BinOp::Eq) { same } else { !same };
            Expr::Name(if val { "true" } else { "false" }.into())
        }
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(resolve_entity_eq(e)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(resolve_entity_eq(lhs)), rhs: Box::new(resolve_entity_eq(rhs)) },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(resolve_entity_eq(cond)), then_: Box::new(resolve_entity_eq(then_)), els: Box::new(resolve_entity_eq(els)) },
        other => other.clone(),
    }
}

/// Post-state rewrite for a two-entity check: a modified state observable applied to the MODIFIED entity
/// `_e` (outside `old`) is primed; the same observable applied to the framed other entity `_f`, and every
/// unmodified observable, is left at its pre value. `old(X)` reads pre.
pub(crate) fn to_post(e: &Expr, modified: &HashSet<String>, in_old: bool) -> Expr {
    let is_e = |args: &[Expr]| args.len() == 1 && matches!(&args[0], Expr::Name(n) if n == ENT);
    match e {
        Expr::Unary { op: UnOp::Old, e } => to_post(e, modified, true),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(to_post(e, modified, in_old)) },
        Expr::App { head, args } => {
            let head = match &**head {
                Expr::Name(h) if !in_old && modified.contains(h) && is_e(args) => Box::new(Expr::Name(format!("{h}'"))),
                other => Box::new(to_post(other, modified, in_old)),
            };
            Expr::App { head, args: args.iter().map(|a| to_post(a, modified, in_old)).collect() }
        }
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(to_post(lhs, modified, in_old)), rhs: Box::new(to_post(rhs, modified, in_old)) },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(to_post(cond, modified, in_old)), then_: Box::new(to_post(then_, modified, in_old)), els: Box::new(to_post(els, modified, in_old)) },
        other => other.clone(),
    }
}

/// Relational (two-entity) safety preservation. For a universal invariant over two entities — uniqueness,
/// mutual exclusion, segregation (`every a :: every b :: (active(a) and active(b)) implies a = b`) — an
/// action that modifies one entity `_e` can break it against some OTHER entity `_f`. We instantiate the
/// invariant at the pairs `(_e, _f)` and `(_f, _e)` with `_f` a distinct symbolic other (its state framed),
/// assume both held pre, and check whether the action's effect on `_e` can make either fail. Sound bounded
/// two-entity instantiation (the action touches only `_e`, so pairs not involving `_e` are unaffected).
/// Boolean fragment only; single-entity invariants are handled by [`preservation`].
pub fn relational_preservation(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let state_names: HashSet<String> =
            d.items.iter().filter(|it| it.kind == ItemKind::State).filter_map(|it| it.name.clone()).collect();
        let all_obs: HashSet<String> =
            d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)).filter_map(|it| it.name.clone()).collect();
        let bool_base = bool_names_of(d, src);
        let mut bnames = bool_base.clone();
        for n in bool_base.clone() {
            bnames.insert(format!("{n}'"));
        }

        // Observables any action writes — so we only flag an unchecked invariant an action can actually
        // disturb (a 3+-entity invariant over pure inputs is an assumption, not a preservation risk).
        let mut written: HashSet<String> = HashSet::new();
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            if let Some(e) = it.ensures_expr(src) {
                collect_writes(&e, false, &state_names, &mut written);
            }
        }
        // Two-entity universal invariants, each as its two ordered instances (pre and unprimed).
        let mut invs: Vec<(String, Expr, Expr)> = Vec::new(); // (name, inst_ef, inst_fe)
        // each carries its own invariant's span, so the warning points at that invariant, not the component
        let mut unchecked: Vec<(String, crate::span::Span)> = Vec::new(); // 2-entity, beyond the boolean fragment
        let mut unchecked_multi: Vec<(String, usize, crate::span::Span)> = Vec::new(); // 3+-entity, an action can disturb
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Invariant) {
            let (name, body) = match (&it.name, it.effective_body_src(src)) {
                (Some(n), Some(bs)) => (n.clone(), parse_predicate(&bs).0), // rely-conditioned: (Y) implies (B)
                _ => continue,
            };
            let (vars, qf) = match universal_body(&body) {
                Some(x) => x,
                None => continue,
            };
            if vars.len() >= 3 {
                // Beyond the two-entity relational fragment the checker discharges. Record it (if an action
                // can disturb the state it mentions) so its preservation is reported unchecked, not silently
                // assumed — the >2-entity EPR discharge is a frontier, and a silent green here would mislead.
                if mentions_any(&qf, &written) {
                    unchecked_multi.push((name.clone(), vars.len(), it.span));
                }
                continue;
            }
            if vars.len() != 2 {
                continue; // single-entity handled elsewhere
            }
            if !boolean_fragment_rel(&qf, &bool_base, &all_obs) {
                // A two-entity invariant over a numeric key (uniqueness/ordering) is beyond the boolean
                // relational fragment, and nothing else checks it (arith preservation is single-entity).
                // Record it so its preservation is reported as unchecked rather than silently assumed.
                unchecked.push((name, it.span));
                continue;
            }
            let map_ef: HashMap<String, String> = [(vars[0].clone(), ENT.into()), (vars[1].clone(), ENT2.into())].into();
            let map_fe: HashMap<String, String> = [(vars[0].clone(), ENT2.into()), (vars[1].clone(), ENT.into())].into();
            let inst_ef = simplify(&resolve_entity_eq(&rename_vars(&qf, &map_ef)));
            let inst_fe = simplify(&resolve_entity_eq(&rename_vars(&qf, &map_fe)));
            invs.push((name, inst_ef, inst_fe));
        }
        // Report any two-entity invariant whose preservation is not checked, so the coverage report does
        // not over-claim. Only meaningful when an action exists that could disturb it.
        let has_action = d.items.iter().any(|it| it.kind == ItemKind::Action);
        if has_action {
            for (name, span) in &unchecked {
                out.push(Diagnostic::warning(
                    *span,
                    format!("relational invariant `{name}` in `{}` is NOT preservation-checked: a two-entity property over a numeric key is beyond the boolean relational fragment, and the arithmetic tier is single-entity. No action is verified to preserve it, so a rule that duplicates the key would pass unflagged. Do not read a clean result as assurance for this invariant: cover it with a `monitor` run over real traces, and have the invariant's owner confirm the gap is acceptable rather than assuming it.", d.name),
                ).with_code("unchecked-relational"));
            }
            for (name, nvars, span) in &unchecked_multi {
                out.push(Diagnostic::warning(
                    *span,
                    format!("relational invariant `{name}` in `{}` is NOT preservation-checked: it relates {nvars} entities, beyond the two-entity relational fragment the checker discharges (the >2-entity EPR discharge is not yet built). No action is verified to preserve it, so a clean result is not assurance for this invariant: cover it with a `monitor` run over real traces, and have the invariant's owner confirm the gap is acceptable rather than assuming it.", d.name),
                ).with_code("unchecked-relational"));
            }
        }
        if invs.is_empty() {
            continue;
        }

        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            let ens_raw = match it.ensures_expr(src) {
                Some(e) => e,
                None => continue,
            };
            let grd_raw = it.requires.map(|sp| parse_predicate(sp.slice(src)).0);
            // The action subject is one entity, mapped to _e.
            let mut ev = HashSet::new();
            collect_entity_vars(&ens_raw, &mut ev);
            if let Some(g) = &grd_raw {
                collect_entity_vars(g, &mut ev);
            }
            if ev.len() > 1 {
                continue;
            }
            let subj: HashMap<String, String> = ev.iter().map(|v| (v.clone(), ENT.to_string())).collect();
            let ensures = rename_vars(&ens_raw, &subj);
            let guard = grd_raw.map(|g| rename_vars(&g, &subj));
            let mut modified = HashSet::new();
            collect_writes(&ensures, false, &state_names, &mut modified);
            if modified.is_empty() {
                continue;
            }
            let effect = to_post(&ensures, &modified, false);

            for (iname, inst_ef, inst_fe) in &invs {
                // Only relevant if the action's writes can affect the pair.
                if !mentions_any(inst_ef, &modified) && !mentions_any(inst_fe, &modified) {
                    continue;
                }
                let post_ef = to_post(inst_ef, &modified, false);
                let post_fe = to_post(inst_fe, &modified, false);
                let mut broke = false;
                for post in [&post_ef, &post_fe] {
                    let violation = Expr::Unary { op: UnOp::Not, e: Box::new(post.clone()) };
                    let mut es: Vec<&Expr> = vec![inst_ef, inst_fe, &effect, &violation];
                    if let Some(g) = &guard {
                        es.push(g);
                    }
                    if crate::sat::satisfiable(&es, &bnames).is_some() {
                        broke = true;
                        break;
                    }
                }
                if broke {
                    let aname = it.name.clone().unwrap_or_else(|| "<anon>".into());
                    out.push(Diagnostic::warning(
                        it.span,
                        format!("action `{aname}` in `{}` can break relational invariant `{iname}`: acting on one entity can violate it against another entity. Guard the action so the relation is preserved.", d.name),
                    ).with_code("relational-unsafe"));
                }
            }
        }
    }
    out
}

/// Boolean fragment test that additionally allows entity equality (`a = b` between the two bound
/// variables), which relational invariants use and which is resolved to a constant before solving.
fn boolean_fragment_rel(e: &Expr, bool_names: &HashSet<String>, obs: &HashSet<String>) -> bool {
    match e {
        Expr::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs } if matches!(&**lhs, Expr::Name(_)) && matches!(&**rhs, Expr::Name(_)) => true,
        Expr::Binary { op: BinOp::And | BinOp::Or | BinOp::Implies, lhs, rhs } => boolean_fragment_rel(lhs, bool_names, obs) && boolean_fragment_rel(rhs, bool_names, obs),
        Expr::Unary { op: UnOp::Not, e } => boolean_fragment_rel(e, bool_names, obs),
        _ => boolean_fragment(e, bool_names, obs),
    }
}

/// The state name at the head of an application/field/name atom.
fn atom_head(e: &Expr) -> Option<String> {
    match e {
        Expr::App { head, .. } => match &**head {
            Expr::Name(h) => Some(h.clone()),
            _ => None,
        },
        Expr::Field { name, .. } => Some(name.clone()),
        Expr::Name(n) => Some(n.clone()),
        _ => None,
    }
}

/// Entity-normalise every variable in `e` to the canonical entity `ENT`.
fn normalize(e: &Expr) -> Expr {
    let mut ev = HashSet::new();
    collect_entity_vars(e, &mut ev);
    rename_entity(e, &ev)
}

/// Bounded model checking: for each boolean safety invariant, search for a concrete execution from `init`
/// that reaches a state violating it, up to `BMC_MAX` steps, by iterative deepening (so the reported trace
/// is minimal). Where inductive preservation proves safety and reports a *possible* one-step break, BMC
/// answers the complementary question — is a violating state actually REACHABLE? — with a witness action
/// sequence. Sound within the bound: a reported trace is a genuine execution; silence means no violation
/// of length <= BMC_MAX (not a proof of safety, which is what preservation provides). Restricted to the
/// literal-conjunction state-machine fragment with a fully-pinned init; declines other specs cleanly.
pub fn bmc(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let state_names: HashSet<String> =
            d.items.iter().filter(|it| it.kind == ItemKind::State).filter_map(|it| it.name.clone()).collect();
        let all_obs: HashSet<String> =
            d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)).filter_map(|it| it.name.clone()).collect();
        let bool_base = bool_names_of(d, src);
        if state_names.is_empty() || state_names.iter().any(|s| !bool_base.contains(s)) {
            continue; // BMC models boolean state machines; a non-boolean state is out of this fragment
        }

        // init, as a full assignment of every state literal (must pin all states, else skip).
        let init_item = match d.items.iter().find(|it| it.kind == ItemKind::Init).and_then(|it| it.body) {
            Some(sp) => {
                let t = sp.slice(src);
                parse_predicate(t.trim().strip_prefix("means").unwrap_or(t)).0
            }
            None => continue,
        };
        let mut init_lits = Vec::new();
        if !as_literals(&normalize(&init_item), &state_names, &mut init_lits) {
            continue;
        }
        if init_lits.len() < state_names.len() {
            continue; // init leaves a state free: reachability would be an over-approximation
        }

        struct Act {
            name: String,
            guard: Option<Expr>,
            writes: Vec<(Expr, bool)>,
            modified: HashSet<String>,
        }
        let mut acts: Vec<Act> = Vec::new();
        let mut literal_ok = true;
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            let ens = match it.ensures_expr(src) {
                Some(e) => normalize(&e),
                None => continue,
            };
            let mut writes = Vec::new();
            if !as_literals(&ens, &state_names, &mut writes) {
                literal_ok = false;
                break;
            }
            let modified: HashSet<String> = writes.iter().filter_map(|(a, _)| atom_head(a)).collect();
            let guard = it.requires.map(|sp| normalize(&parse_predicate(sp.slice(src)).0));
            acts.push(Act { name: it.name.clone().unwrap_or_else(|| "<anon>".into()), guard, writes, modified });
        }
        if !literal_ok || acts.is_empty() {
            continue;
        }

        // Representative atom per state name (for framing and violation terms).
        let mut atoms: HashMap<String, Expr> = HashMap::new();
        for (a, _) in init_lits.iter().chain(acts.iter().flat_map(|a| a.writes.iter())) {
            if let Some(h) = atom_head(a) {
                atoms.entry(h).or_insert_with(|| a.clone());
            }
        }

        let invs: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| {
                let sp = it.body?;
                let raw = parse_predicate(sp.slice(src)).0;
                // Exclude transition invariants (they use `old`): BMC's per-step state model cannot
                // represent `old`, so it would treat it as a free atom and could report a false trace.
                // Action-preservation checks these soundly instead.
                if uses_old_expr(&raw) {
                    return None;
                }
                checkable_invariant(&raw, &bool_base, &all_obs)
                    .map(|e| (it.name.clone().unwrap_or_else(|| "<anon>".into()), e))
            })
            .collect();
        // Note: no early return on empty `invs` — the invariant loop below is then a no-op, but
        // dead-action detection still runs (it needs only the actions, not the invariants).

        // Boolean names for every stamped atom, so `=` frames encode as biconditionals.
        let step_name = |n: &str, t: usize| format!("{n}@{t}");
        let mut bnames = HashSet::new();
        for s in &state_names {
            for t in 0..=BMC_MAX {
                bnames.insert(step_name(s, t));
            }
        }
        let stamp = |e: &Expr, t: usize| rename_states(e, &|n: &str| state_names.contains(n).then(|| step_name(n, t)));

        // One step of the transition relation at time `t`: exactly one action fires, its guard holds at
        // t, its literal effects hold at t+1, and the frame equates every unmodified state across the step.
        let mk_trans = |t: usize| -> Vec<Expr> {
            let mut v = Vec::new();
            let fire = |i: usize| Expr::Name(format!("fire@{t}#{i}"));
            let mut some = fire(0);
            for i in 1..acts.len() {
                some = Expr::Binary { op: BinOp::Or, lhs: Box::new(some), rhs: Box::new(fire(i)) };
            }
            v.push(some);
            for i in 0..acts.len() {
                for j in (i + 1)..acts.len() {
                    v.push(Expr::Unary { op: UnOp::Not, e: Box::new(Expr::Binary { op: BinOp::And, lhs: Box::new(fire(i)), rhs: Box::new(fire(j)) }) });
                }
            }
            for (i, act) in acts.iter().enumerate() {
                let imp = |body: Expr| Expr::Binary { op: BinOp::Implies, lhs: Box::new(fire(i)), rhs: Box::new(body) };
                if let Some(g) = &act.guard {
                    v.push(imp(stamp(g, t)));
                }
                for (a, pol) in &act.writes {
                    let at = stamp(a, t + 1);
                    v.push(imp(if *pol { at } else { Expr::Unary { op: UnOp::Not, e: Box::new(at) } }));
                }
                for (name, atom) in &atoms {
                    if !act.modified.contains(name) {
                        v.push(imp(Expr::Binary { op: BinOp::Eq, lhs: Box::new(stamp(atom, t + 1)), rhs: Box::new(stamp(atom, t)) }));
                    }
                }
            }
            v
        };

        for (iname, inv) in &invs {
            // (1) BMC: search for a concrete reachable counterexample, shortest first.
            let mut counterexample = false;
            'depth: for k in 1..=BMC_MAX {
                let mut cx: Vec<Expr> = Vec::new();
                for (a, pol) in &init_lits {
                    let at = stamp(a, 0);
                    cx.push(if *pol { at } else { Expr::Unary { op: UnOp::Not, e: Box::new(at) } });
                }
                for t in 0..k {
                    cx.extend(mk_trans(t));
                }
                cx.push(Expr::Unary { op: UnOp::Not, e: Box::new(stamp(inv, k)) });
                let refs: Vec<&Expr> = cx.iter().collect();
                if let Some(m) = crate::sat::satisfiable(&refs, &bnames) {
                    let mut trace = Vec::new();
                    for t in 0..k {
                        for (i, act) in acts.iter().enumerate() {
                            if *m.get(&format!("fire@{t}#{i}")).unwrap_or(&false) {
                                trace.push(act.name.clone());
                            }
                        }
                    }
                    out.push(Diagnostic::warning(
                        d.span,
                        format!(
                            "invariant `{iname}` in `{}` is REACHABLY VIOLATED in {k} step(s): init -> {} -> a state where it fails. This is a concrete counterexample the implementation can reach. Guard an action on that path so the violating state is unreachable, or correct the invariant if it is stated wrongly.",
                            d.name,
                            trace.join(" -> ")
                        ),
                    ).with_code("reachably-violated"));
                    counterexample = true;
                    break 'depth;
                }
            }
            if counterexample {
                continue;
            }
            // (2) k-INDUCTION: no bounded counterexample, so try to PROVE the invariant safe unboundedly.
            // Step case at length kk: no path of kk transitions where the invariant holds in the first kk
            // states but fails at the (kk+1)-th. With the base case (BMC found no violation up to BMC_MAX
            // >= kk), UNSAT of the step case proves the invariant holds in every reachable state. kk=1 is
            // ordinary 1-induction, which the preservation pass already reports as INDUCTIVE, so only the
            // stronger kk>=2 proof is announced here (and it supersedes preservation's 1-step break note).
            for kk in 1..=BMC_MAX {
                let mut step: Vec<Expr> = Vec::new();
                for t in 0..kk {
                    step.extend(mk_trans(t));
                }
                for j in 0..kk {
                    step.push(stamp(inv, j));
                }
                step.push(Expr::Unary { op: UnOp::Not, e: Box::new(stamp(inv, kk)) });
                let refs: Vec<&Expr> = step.iter().collect();
                if crate::sat::satisfiable(&refs, &bnames).is_none() {
                    if kk >= 2 {
                        out.push(
                            Diagnostic::info(
                                d.span,
                                format!("invariant `{iname}` in `{}` is SAFE (proved by {kk}-induction): no reachable state violates it, though it is not 1-inductive. It holds in every reachable state.", d.name),
                            )
                            .with_code("invariant-safe"),
                        );
                    }
                    break;
                }
            }
        }

        // Dead-action detection: an action whose guard holds in no state reachable within BMC_MAX steps
        // can never fire — dead spec code. For each prefix length t, ask whether the guard is satisfiable
        // at step t of a t-step execution from init; if some length works the action is live. Checking each
        // length separately avoids forcing the machine to keep stepping past a terminal state (which would
        // spuriously make the query UNSAT). A guardless action is always enabled and is skipped.
        for act in acts.iter().filter(|a| a.guard.is_some()) {
            let g = act.guard.as_ref().unwrap();
            let mut live = false;
            for t in 0..=BMC_MAX {
                let mut cx: Vec<Expr> = Vec::new();
                for (a, pol) in &init_lits {
                    let at = stamp(a, 0);
                    cx.push(if *pol { at } else { Expr::Unary { op: UnOp::Not, e: Box::new(at) } });
                }
                for s in 0..t {
                    cx.extend(mk_trans(s));
                }
                cx.push(stamp(g, t));
                let refs: Vec<&Expr> = cx.iter().collect();
                if crate::sat::satisfiable(&refs, &bnames).is_some() {
                    live = true;
                    break;
                }
            }
            if !live {
                out.push(Diagnostic::warning(
                    d.span,
                    format!("action `{}` in `{}` is never enabled in any reachable state (within {BMC_MAX} steps): its guard is never satisfied, so the action can never fire. Correct the guard so a reachable state enables it, or remove the action if it is genuinely dead.", act.name, d.name),
                ).with_code("action-never-enabled"));
            }
        }
    }
    out
}

/// Evaluate an enum/boolean predicate against a concrete single-representative assignment of enum
/// observables to variant tags. Returns None when the expression falls outside the evaluable fragment
/// (arithmetic, aggregates, unresolved names): the caller declines rather than guess.
fn eval_enum(e: &Expr, st: &HashMap<String, String>) -> Option<bool> {
    match e {
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => Some(eval_enum(lhs, st)? && eval_enum(rhs, st)?),
            BinOp::Or => Some(eval_enum(lhs, st)? || eval_enum(rhs, st)?),
            BinOp::Implies => Some(!eval_enum(lhs, st)? || eval_enum(rhs, st)?),
            BinOp::Eq | BinOp::Ne => {
                let obs = atom_head(lhs)?;
                let val = match rhs.as_ref() {
                    Expr::Name(v) => v,
                    _ => return None,
                };
                let eq = st.get(&obs)? == val;
                Some(if *op == BinOp::Eq { eq } else { !eq })
            }
            _ => None,
        },
        Expr::Unary { op: UnOp::Not, e } => Some(!eval_enum(e, st)?),
        // A universal over the single representative entity is just its body; matches how the rest of the
        // analysis reasons over one entity. `some`/`no` are not evaluated on one representative.
        Expr::Quant { q: Quant::Every, body, .. } => eval_enum(body, st),
        Expr::Name(n) if n == "true" => Some(true),
        Expr::Name(n) if n == "false" => Some(false),
        _ => None,
    }
}

/// Collect `obs = tag` enum assignments from a conjunction (an `init` or an action `ensures`). Returns
/// false if any conjunct is not such an assignment over a declared enum observable, so a body mixing in
/// arithmetic or a non-enum effect makes the caller decline the whole declaration.
fn enum_assignments(e: &Expr, evals: &HashMap<String, Vec<String>>, out: &mut HashMap<String, String>) -> bool {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            enum_assignments(lhs, evals, out) && enum_assignments(rhs, evals, out)
        }
        Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
            if let (Some(obs), Expr::Name(val)) = (atom_head(lhs), rhs.as_ref()) {
                if evals.get(&obs).is_some_and(|vs| vs.contains(val)) {
                    out.insert(obs, val.clone());
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Keywords that break predicate parsing when used as a bare value (an enum variant tag). A tag in value
/// position (`status(e) = no`) is read as the start of this keyword's construct, so init/guards parse
/// wrongly and the tier declines with confusing downstream noise. Reject the tag with a pointed message.
const RESERVED_TAGS: &[&str] = &[
    "every", "some", "no", "exists", "not", "and", "or", "implies", "in", "if", "then", "else", "means",
    "old", "sum", "true", "false",
];

/// Flag an enum/variant tag that is a reserved word (`{ yes | no }` — `no` is the negation quantifier).
/// Such a tag silently breaks parsing at every use site; name the tag and the collision directly.
pub fn reserved_tag_check(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        for it in d.items.iter().filter(|it| matches!(it.kind, ItemKind::State | ItemKind::Given)) {
            let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
            let Some(variants) = parse_variants(bsp.slice(src).trim()) else { continue };
            for (tag, _) in variants {
                if RESERVED_TAGS.contains(&tag.as_str()) {
                    out.push(Diagnostic::error(
                        it.span,
                        format!("variant tag `{tag}` of `{name}` in `{}` is a reserved word: used as a value (`{name}(e) = {tag}`) it is parsed as the `{tag}` keyword, silently breaking every guard and init that mentions it. Rename the tag.", d.name),
                    ));
                }
            }
        }
    }
    out
}

/// Collect `obs = <tag-valued expr>` action effects from a conjunction. Like [`enum_assignments`] but the
/// RHS may be an `if/then/else` over tags (a branching transition, e.g. `status = if ok then done else
/// failed`), resolved to a concrete tag at fire time by [`resolve_tag`]. Returns false if any conjunct is
/// not such an effect over a declared enum observable.
fn enum_effect(e: &Expr, evals: &HashMap<String, Vec<String>>, out: &mut Vec<(String, Expr)>) -> bool {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            enum_effect(lhs, evals, out) && enum_effect(rhs, evals, out)
        }
        Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
            if let Some(obs) = atom_head(lhs) {
                if let Some(tags) = evals.get(&obs) {
                    if tag_valued(rhs, tags) {
                        out.push((obs, (**rhs).clone()));
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// True if `e` yields a variant tag: a bare tag name, or an `if/then/else` whose branches do (recursively).
/// The branch conditions are not checked here — [`resolve_tag`] evaluates them against a concrete state.
fn tag_valued(e: &Expr, tags: &[String]) -> bool {
    match e {
        Expr::Name(t) => tags.contains(t),
        Expr::Cond { then_, els, .. } => tag_valued(then_, tags) && tag_valued(els, tags),
        _ => false,
    }
}

/// Resolve a tag-valued effect expression to a concrete tag against a state, evaluating `if/then/else`
/// conditions with [`eval_enum`]. None if a condition cannot be settled from the state.
fn resolve_tag(e: &Expr, st: &HashMap<String, String>) -> Option<String> {
    match e {
        Expr::Name(t) => Some(t.clone()),
        Expr::Cond { cond, then_, els } => {
            if eval_enum(cond, st)? {
                resolve_tag(then_, st)
            } else {
                resolve_tag(els, st)
            }
        }
        _ => None,
    }
}

/// Explicit-state reachability for enum lifecycles — the counterexample-trace complement to preservation,
/// for the state machines the SAT-based [`bmc`] declines (its states must all be boolean). When every
/// `observable state` is enum-typed, `init` pins them all, and actions are guarded enum transitions, this
/// walks the reachable state graph breadth-first from `init` (deduping visited states) and reports the
/// shortest action sequence that reaches a state violating an invariant. Exact, not an over-approximation:
/// a reported trace is a real execution. Silence is not a proof — preservation and k-induction prove; this
/// witnesses. Transition invariants (`old`) are excluded (a single reached state cannot represent `old`).
pub fn bmc_enum(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let evals = enum_values_of(d, src, false);
        if evals.is_empty() {
            continue;
        }
        let states: Vec<String> =
            d.items.iter().filter(|it| it.kind == ItemKind::State).filter_map(|it| it.name.clone()).collect();
        // Every state must be enum-typed to enumerate the graph; a Money/Number state cannot be walked.
        if states.is_empty() || states.iter().any(|s| !evals.contains_key(s)) {
            continue;
        }
        let init_body = match d.items.iter().find(|it| it.kind == ItemKind::Init).and_then(|it| it.body) {
            Some(sp) => {
                let t = sp.slice(src);
                parse_predicate(t.trim().strip_prefix("means").unwrap_or(t)).0
            }
            None => continue,
        };
        let mut init_state = HashMap::new();
        if !enum_assignments(&normalize(&init_body), &evals, &mut init_state) {
            continue;
        }
        if states.iter().any(|s| !init_state.contains_key(s)) {
            continue; // init leaves a state free: reachability would be an over-approximation
        }

        struct Act {
            name: String,
            guard: Option<Expr>,
            // Each effect is `obs = <tag-valued expr>`, where the RHS is a variant tag or an `if/then/else`
            // over tags: resolved to a concrete tag against the current state when the action fires.
            eff: Vec<(String, Expr)>,
        }
        let mut acts: Vec<Act> = Vec::new();
        let mut ok = true;
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            let ens = match it.ensures_expr(src) {
                Some(e) => normalize(&e),
                None => continue,
            };
            let mut eff = Vec::new();
            if !enum_effect(&ens, &evals, &mut eff) {
                ok = false;
                break;
            }
            let guard = it.requires.map(|sp| normalize(&parse_predicate(sp.slice(src)).0));
            acts.push(Act { name: it.name.clone().unwrap_or_else(|| "<anon>".into()), guard, eff });
        }
        if !ok || acts.is_empty() {
            continue;
        }

        let invs: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| {
                let raw = parse_predicate(it.body?.slice(src)).0;
                if uses_old_expr(&raw) {
                    return None;
                }
                Some((it.name.clone().unwrap_or_else(|| "<anon>".into()), normalize(&raw)))
            })
            .collect();
        if invs.is_empty() {
            continue;
        }

        let key = |st: &HashMap<String, String>| {
            let mut v: Vec<(String, String)> = st.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
            v.sort();
            v
        };
        // Render a concrete state as `a = x, b = y` (sorted) for the counterexample.
        let render = |st: &HashMap<String, String>| {
            let mut kv: Vec<String> = st.iter().map(|(k, v)| format!("{k} = {v}")).collect();
            kv.sort();
            kv.join(", ")
        };
        let mut reported: HashSet<String> = HashSet::new();
        // An invariant that eval_enum cannot settle (Some/None) in some reachable state — e.g. its
        // consequent is arithmetic — is neither witnessed nor proven here; arith_preservation owns it.
        let mut indeterminate: HashSet<String> = HashSet::new();
        let mut seen: HashSet<Vec<(String, String)>> = HashSet::new();
        seen.insert(key(&init_state));
        let mut frontier: Vec<(HashMap<String, String>, Vec<String>)> = vec![(init_state, Vec::new())];
        // `closed` becomes true only if the reachable set is fully explored (a step produced no new state)
        // before the depth bound: then the safe invariants hold over *every* reachable state, an exact proof.
        let mut closed = false;
        // Cleared if a conditional effect ever fails to resolve to a tag from a concrete state: the graph
        // is then under-explored, so no exact-proof claim can be made (witnesses stay sound).
        let mut sound_closure = true;
        for depth in 0..=BMC_MAX {
            for (st, path) in &frontier {
                for (iname, inv) in &invs {
                    if reported.contains(iname) {
                        continue;
                    }
                    match eval_enum(inv, st) {
                        Some(false) => {
                            let trace = if path.is_empty() {
                                "init".to_string()
                            } else {
                                format!("init -> {}", path.join(" -> "))
                            };
                            out.push(Diagnostic::warning(
                                d.span,
                                format!(
                                    "invariant `{iname}` in `{}` is REACHABLY VIOLATED in {} step(s): {} reaches {{{}}}, where it fails. This is a concrete counterexample the implementation can reach. Guard an action on that path so the violating state is unreachable, or correct the invariant if it is stated wrongly.",
                                    d.name,
                                    path.len(),
                                    trace,
                                    render(st)
                                ),
                            ).with_code("reachably-violated"));
                            reported.insert(iname.clone());
                        }
                        None => {
                            indeterminate.insert(iname.clone());
                        }
                        Some(true) => {}
                    }
                }
            }
            if reported.len() == invs.len() || depth == BMC_MAX {
                break; // all invariants already witnessed, or the bound is reached with states still open
            }
            let mut next = Vec::new();
            for (st, path) in &frontier {
                for act in &acts {
                    let fires = match &act.guard {
                        Some(g) => eval_enum(g, st) == Some(true),
                        None => true,
                    };
                    if !fires {
                        continue;
                    }
                    let mut ns = st.clone();
                    let mut resolved = true;
                    for (obs, rhs) in &act.eff {
                        match resolve_tag(rhs, st) {
                            Some(tag) => {
                                ns.insert(obs.clone(), tag);
                            }
                            None => {
                                resolved = false; // a branch condition we cannot settle from this state
                                break;
                            }
                        }
                    }
                    if !resolved {
                        sound_closure = false;
                        continue;
                    }
                    if seen.insert(key(&ns)) {
                        let mut np = path.clone();
                        np.push(act.name.clone());
                        next.push((ns, np));
                    }
                }
            }
            if next.is_empty() {
                closed = true; // reachable set exhausted within the bound
                break;
            }
            frontier = next;
        }
        // Each invariant with no witnessed violation over the fully-explored reachable set is proven safe.
        if closed && sound_closure {
            for (iname, _) in &invs {
                if !reported.contains(iname) && !indeterminate.contains(iname) {
                    // A positive proof result, like the k-induction verdict above: advisory, never a problem
                    // to fix, so it must not gate the exit code. Info, not warning.
                    out.push(
                        Diagnostic::info(
                            d.span,
                            format!(
                                "invariant `{iname}` in `{}` is PROVED SAFE: no reachable state violates it (explicit-state, {} reachable state(s) explored to fixpoint). An exact proof over the whole lifecycle, not a bounded search.",
                                d.name,
                                seen.len()
                            ),
                        )
                        .with_code("invariant-safe"),
                    );
                }
            }
        }
    }
    out
}

/// A canonical single entity: all entity variables are normalised to this so an invariant written over
/// `p` and an action written over `t` line up (an action touches one entity, so the interesting instance
/// of a universal invariant is that entity). Underscore-led so it cannot clash with a real spec name.
const ENT: &str = "_e";

/// Collect entity-variable names: quantifier-bound variables and bare-name arguments of applications.
pub(crate) fn collect_entity_vars(e: &Expr, out: &mut HashSet<String>) {
    match e {
        Expr::Quant { vars, body, .. } | Expr::Sum { vars, body, .. } => {
            out.extend(vars.iter().cloned());
            collect_entity_vars(body, out);
        }
        Expr::App { head, args } => {
            for a in args {
                if let Expr::Name(n) = a {
                    out.insert(n.clone());
                } else {
                    collect_entity_vars(a, out);
                }
            }
            collect_entity_vars(head, out);
        }
        Expr::Field { base, .. } => collect_entity_vars(base, out),
        Expr::Unary { e, .. } => collect_entity_vars(e, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_entity_vars(lhs, out);
            collect_entity_vars(rhs, out);
        }
        Expr::Cond { cond, then_, els } => {
            collect_entity_vars(cond, out);
            collect_entity_vars(then_, out);
            collect_entity_vars(els, out);
        }
        _ => {}
    }
}

/// Gather, per observable, the set of DISTINCT entity variables it is applied to in `e`. Used to decide
/// whether collapsing an action's entities to one canonical is sound.
fn collect_obs_entities(
    e: &Expr,
    obs: &HashSet<String>,
    ev: &HashSet<String>,
    map: &mut HashMap<String, HashSet<String>>,
) {
    match e {
        Expr::App { head, args } => {
            if let Expr::Name(h) = &**head {
                if obs.contains(h) {
                    for a in args {
                        if let Expr::Name(v) = a {
                            if ev.contains(v) {
                                map.entry(h.clone()).or_default().insert(v.clone());
                            }
                        }
                    }
                }
            }
            for a in args {
                collect_obs_entities(a, obs, ev, map);
            }
            collect_obs_entities(head, obs, ev, map);
        }
        Expr::Field { base, .. } => collect_obs_entities(base, obs, ev, map),
        Expr::Unary { e, .. } => collect_obs_entities(e, obs, ev, map),
        Expr::Binary { lhs, rhs, .. } => {
            collect_obs_entities(lhs, obs, ev, map);
            collect_obs_entities(rhs, obs, ev, map);
        }
        Expr::Cond { cond, then_, els } => {
            collect_obs_entities(cond, obs, ev, map);
            collect_obs_entities(then_, obs, ev, map);
            collect_obs_entities(els, obs, ev, map);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_obs_entities(body, obs, ev, map),
        _ => {}
    }
}

/// Whether collapsing every entity variable in `exprs` to one canonical would be UNSOUND: it is, exactly
/// when some observable is applied to two distinct entity variables (e.g. `balance(from)` and
/// `balance(to)`), because the collapse would then conflate two different entities into one symbol. When
/// no observable is shared across entities, the collapse is sound even with several entities in play, so a
/// single-entity preservation check may proceed rather than skipping a multi-entity action outright (which
/// silently passes it). The genuinely relational case is left to the relational pass.
pub(crate) fn collapse_conflates_entities(exprs: &[&Expr], obs: &HashSet<String>, ev: &HashSet<String>) -> bool {
    let mut map: HashMap<String, HashSet<String>> = HashMap::new();
    for e in exprs {
        collect_obs_entities(e, obs, ev, &mut map);
    }
    map.values().any(|s| s.len() > 1)
}

/// Rename every name in `vars` to the canonical entity `ENT`.
pub(crate) fn rename_entity(e: &Expr, vars: &HashSet<String>) -> Expr {
    match e {
        Expr::Name(n) if vars.contains(n) => Expr::Name(ENT.into()),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(rename_entity(e, vars)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(rename_entity(lhs, vars)), rhs: Box::new(rename_entity(rhs, vars)) },
        Expr::App { head, args } => Expr::App { head: Box::new(rename_entity(head, vars)), args: args.iter().map(|a| rename_entity(a, vars)).collect() },
        Expr::Field { base, name } => Expr::Field { base: Box::new(rename_entity(base, vars)), name: name.clone() },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(rename_entity(cond, vars)), then_: Box::new(rename_entity(then_, vars)), els: Box::new(rename_entity(els, vars)) },
        other => other.clone(),
    }
}

/// The boolean body a preservation check should run for this invariant, entity-normalised to `ENT`, or
/// `None` if out of scope: a plain (quantifier-free) boolean invariant, or a single-variable `every`/`no`
/// over a boolean body (a universal safety property). Multi-entity, `some`/`exists`, nested-quantifier,
/// and arithmetic invariants are skipped (sound: the check simply says nothing about them).
fn checkable_invariant(inv: &Expr, bool_base: &HashSet<String>, obs: &HashSet<String>) -> Option<Expr> {
    checkable_invariant_e(inv, bool_base, obs, &HashSet::new())
}

/// As [`checkable_invariant`], additionally admitting enum-observable equalities as decidable atoms.
fn checkable_invariant_e(inv: &Expr, bool_base: &HashSet<String>, obs: &HashSet<String>, enum_names: &HashSet<String>) -> Option<Expr> {
    let body = match inv {
        Expr::Quant { q, vars, body, .. } if vars.len() == 1 && !has_quant(body) => match q {
            Quant::Every => (**body).clone(),
            Quant::No => Expr::Unary { op: UnOp::Not, e: body.clone() },
            _ => return None,
        },
        _ if !has_quant(inv) => inv.clone(),
        _ => return None,
    };
    let mut ev = HashSet::new();
    collect_entity_vars(&body, &mut ev);
    if ev.len() > 1 {
        return None; // relates distinct entities; cannot collapse to one symbolic entity
    }
    if !boolean_fragment_e(&body, bool_base, obs, enum_names) {
        return None;
    }
    Some(rename_entity(&body, &ev))
}

/// Replace `old(sub)` with `sub` throughout — the reading at the initial state, where there is no prior
/// step, so `old(X)` is just the current `X` (a stutter). Used to check init-establishment of a
/// transition invariant without treating `old X` as a free atom.
pub(crate) fn strip_old(e: &Expr) -> Expr {
    match e {
        Expr::Unary { op: UnOp::Old, e } => strip_old(e),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(strip_old(e)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(strip_old(lhs)), rhs: Box::new(strip_old(rhs)) },
        Expr::App { head, args } => Expr::App { head: Box::new(strip_old(head)), args: args.iter().map(strip_old).collect() },
        Expr::Field { base, name } => Expr::Field { base: Box::new(strip_old(base)), name: name.clone() },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(strip_old(cond)), then_: Box::new(strip_old(then_)), els: Box::new(strip_old(els)) },
        other => other.clone(),
    }
}

/// Does `e` mention `old(...)` anywhere? Such an invariant is a two-state TRANSITION invariant (e.g.
/// finality, `old(settled) implies settled`), handled soundly by action-preservation (via `prime`, which
/// maps `old`→pre and bare→post) but NOT by the reachability model of BMC/k-induction, whose per-step
/// state atoms cannot represent `old` — so those passes exclude it rather than risk a false counterexample.
pub(crate) fn uses_old_expr(e: &Expr) -> bool {
    match e {
        Expr::Unary { op: UnOp::Old, .. } => true,
        Expr::Unary { e, .. } => uses_old_expr(e),
        Expr::Binary { lhs, rhs, .. } => uses_old_expr(lhs) || uses_old_expr(rhs),
        Expr::App { head, args } => uses_old_expr(head) || args.iter().any(uses_old_expr),
        Expr::Field { base, .. } => uses_old_expr(base),
        Expr::Cond { cond, then_, els } => uses_old_expr(cond) || uses_old_expr(then_) || uses_old_expr(els),
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => uses_old_expr(body),
        _ => false,
    }
}

/// True if `e` contains an explicit quantifier or aggregate (deferred by the preservation check).
pub(crate) fn has_quant(e: &Expr) -> bool {
    match e {
        Expr::Quant { .. } | Expr::Sum { .. } => true,
        Expr::Binary { lhs, rhs, .. } => has_quant(lhs) || has_quant(rhs),
        Expr::Unary { e, .. } => has_quant(e),
        Expr::Cond { cond, then_, els } => has_quant(cond) || has_quant(then_) || has_quant(els),
        Expr::App { head, args } => has_quant(head) || args.iter().any(has_quant),
        Expr::Field { base, .. } => has_quant(base),
        _ => false,
    }
}

/// Collect the state observables an `ensures` WRITES, understanding assignment form. A conjunct is a
/// write of `X` when it is a bare state app `X` (sets it true), `not X` (false), or an equation `X = e`
/// (X is the target; the right-hand side is a READ, not a write). This distinction matters for arithmetic
/// effects like `balance(a) = old(balance(a)) - amount(a)`, where `amount` on the RHS is read, not written.
/// The `in_old` parameter is retained for signature compatibility and ignored (writes are top-level).
/// Debug-level notes: an observable that no action writes and `init` does not constrain is treated as a
/// free environmental input (the checker lets its value be anything the environment supplies). Verbose by
/// nature — many specs legitimately read inputs — so emitted at `debug` severity, hidden unless
/// `--min-severity debug`. It helps a reader see what the checker is assuming comes from outside, the exact
/// thing that made a required-but-unwritten observable read as "always potentially enabled".
fn free_input_notes(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in module.decls.iter() {
        let states: Vec<(String, crate::span::Span)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::State)
            .filter_map(|it| Some((it.name.clone()?, it.span)))
            .collect();
        if states.is_empty() {
            continue;
        }
        let state_names: HashSet<String> = states.iter().map(|(n, _)| n.clone()).collect();
        // Observables any action writes (appears on the left of an `ensures` effect).
        let mut written: HashSet<String> = HashSet::new();
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            if let Some(e) = it.ensures_expr(src) {
                collect_writes(&e, false, &state_names, &mut written);
            }
        }
        // Observables `init` constrains (mentions at all).
        let init_expr = d
            .items
            .iter()
            .find(|it| it.kind == ItemKind::Init)
            .and_then(|it| it.body)
            .map(|sp| {
                let t = sp.slice(src);
                parse_predicate(t.trim().strip_prefix("means").unwrap_or(t)).0
            });
        for (name, span) in &states {
            if written.contains(name) {
                continue;
            }
            let one: HashSet<String> = std::iter::once(name.clone()).collect();
            let constrained_by_init = init_expr.as_ref().map_or(false, |e| mentions_any(e, &one));
            if !constrained_by_init {
                out.push(
                    Diagnostic::debug(
                        *span,
                        format!(
                            "observable `{name}` in `{}` is never written by an action and not constrained by `init`, so it is treated as a free environmental input (its value may be anything the environment supplies at each step). If it is meant to be this component's own state, set it in an action or pin it in `init`.",
                            d.name
                        ),
                    )
                    .with_code("free-input"),
                );
            }
        }
    }
    out
}

pub(crate) fn collect_writes(e: &Expr, _in_old: bool, state: &HashSet<String>, out: &mut HashSet<String>) {
    let head_name = |x: &Expr| -> Option<String> {
        match x {
            Expr::App { head, .. } => match &**head {
                Expr::Name(h) if state.contains(h) => Some(h.clone()),
                _ => None,
            },
            Expr::Field { name, .. } if state.contains(name) => Some(name.clone()),
            Expr::Name(n) if state.contains(n) => Some(n.clone()),
            _ => None,
        }
    };
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            collect_writes(lhs, false, state, out);
            collect_writes(rhs, false, state, out);
        }
        Expr::Unary { op: UnOp::Not, e } => {
            if let Some(n) = head_name(e) {
                out.insert(n);
            }
        }
        Expr::Binary { op: BinOp::Eq, lhs, .. } => {
            if let Some(n) = head_name(lhs) {
                out.insert(n);
            }
        }
        _ => {
            if let Some(n) = head_name(e) {
                out.insert(n);
            }
        }
    }
}

/// The read/write FOOTPRINT of an action (frames): which state relations it WRITES (constrains in
/// `ensures`, outside `old`) and READS (from `requires`, from `old(...)`, from conditions in `ensures`, and
/// transitively through `given … means` bodies). Relation-name granularity — a SOUND over-approximation for
/// independence: disjoint footprints ⇒ genuinely independent, so it never falsely calls two actions
/// independent. Writes come from the same `collect_writes` the preservation VCs use (extended here to bulk
/// `every v :: f(v)=…` and conditional effects), so the footprint agrees with the frame the checker already
/// commits to. Infrastructure for confluence / consistency / fault-composition; no Z3 dependency.
///
/// KNOWN LIMIT (increment 1): relation granularity, not location. `balance(from)` and `balance(to)` both
/// read/write the relation `balance`; distinguishing per-argument locations (needed to see that two events
/// touching *different* accounts are independent) is the next increment — port the location-aware `Write`
/// model from `z3epr.rs`.
/// A single location accessed: a state relation applied to (canonicalised) argument terms. Location
/// granularity — `balance(from)` and `balance(to)` are DISTINCT accesses to the same relation `balance`,
/// which is what lets two operations on different accounts be seen as independent (increment 2).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Access {
    pub relation: String,
    pub args: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Footprint {
    pub action: String,
    /// The action's parameter names (used to build the "distinct instances" assumption for independence).
    pub params: Vec<String>,
    /// Relation-granularity write/read sets (coarse; READS include those through `given … means` bodies).
    pub writes: BTreeSet<String>,
    pub reads: BTreeSet<String>,
    /// Location-granularity accesses (increment 2). DIRECT accesses in `requires`/`ensures` — not yet
    /// substituted through `given` bodies (increment 2b). Feed [`footprints_conflict`] for read-aware,
    /// argument-sensitive independence: the account-overdraft / write-skew hazard shows up here as a shared
    /// READ location, so two operations on different accounts are correctly NOT independent when a shared
    /// constraint makes each read the other's account.
    pub write_locs: Vec<Access>,
    pub read_locs: Vec<Access>,
}

/// Write-set of an `ensures` expression at relation granularity. Extends `collect_writes` (tuned for the SAT
/// preservation encoder, which only descends `and`) with bulk quantified updates (`every v :: f(v)=…`),
/// conditional effects, and the consequent of an implication — writes the base collector would miss.
fn collect_writes_deep(e: &Expr, state: &HashSet<String>, out: &mut HashSet<String>) {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            collect_writes_deep(lhs, state, out);
            collect_writes_deep(rhs, state, out);
        }
        Expr::Binary { op: BinOp::Implies, rhs, .. } => collect_writes_deep(rhs, state, out),
        Expr::Quant { body, .. } => collect_writes_deep(body, state, out),
        Expr::Cond { then_, els, .. } => {
            collect_writes_deep(then_, state, out);
            collect_writes_deep(els, state, out);
        }
        // leaf effect forms (`f(x)`, `not f(x)`, `f(x)=rhs`): defer to the base collector
        _ => collect_writes(e, false, state, out),
    }
}

/// Record a name read: a state relation is a read; a `given … means` name is expanded into the state its
/// body reads (transitively, `seen`-guarded against recursive defs); anything else is ignored.
fn visit_read_name(n: &str, state: &HashSet<String>, defs: &HashMap<String, Expr>, seen: &mut HashSet<String>, out: &mut BTreeSet<String>) {
    if state.contains(n) {
        out.insert(n.to_string());
    } else if let Some(body) = defs.get(n) {
        if seen.insert(n.to_string()) {
            collect_reads_into(body, state, defs, seen, out);
            seen.remove(n);
        }
    }
}

/// Collect every state-relation head read anywhere in `e`, expanding derived-relation bodies via `defs`.
fn collect_reads_into(e: &Expr, state: &HashSet<String>, defs: &HashMap<String, Expr>, seen: &mut HashSet<String>, out: &mut BTreeSet<String>) {
    match e {
        Expr::App { head, args } => {
            match &**head {
                Expr::Name(h) => visit_read_name(h, state, defs, seen, out),
                other => collect_reads_into(other, state, defs, seen, out),
            }
            for a in args {
                collect_reads_into(a, state, defs, seen, out);
            }
        }
        Expr::Field { base, name } => {
            visit_read_name(name, state, defs, seen, out);
            collect_reads_into(base, state, defs, seen, out);
        }
        Expr::Name(n) => visit_read_name(n, state, defs, seen, out),
        Expr::Unary { e, .. } => collect_reads_into(e, state, defs, seen, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_reads_into(lhs, state, defs, seen, out);
            collect_reads_into(rhs, state, defs, seen, out);
        }
        Expr::Cond { cond, then_, els } => {
            collect_reads_into(cond, state, defs, seen, out);
            collect_reads_into(then_, state, defs, seen, out);
            collect_reads_into(els, state, defs, seen, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_reads_into(body, state, defs, seen, out),
        _ => {}
    }
}

/// Collect state-relation heads appearing UNDER an `old(...)` in `e` (pre-state reads).
fn reads_under_old(e: &Expr, state: &HashSet<String>, defs: &HashMap<String, Expr>, out: &mut BTreeSet<String>) {
    match e {
        Expr::Unary { op: UnOp::Old, e } => {
            let mut seen = HashSet::new();
            collect_reads_into(e, state, defs, &mut seen, out);
        }
        Expr::Unary { e, .. } => reads_under_old(e, state, defs, out),
        Expr::App { head, args } => {
            reads_under_old(head, state, defs, out);
            for a in args {
                reads_under_old(a, state, defs, out);
            }
        }
        Expr::Field { base, .. } => reads_under_old(base, state, defs, out),
        Expr::Binary { lhs, rhs, .. } => {
            reads_under_old(lhs, state, defs, out);
            reads_under_old(rhs, state, defs, out);
        }
        Expr::Cond { cond, then_, els } => {
            reads_under_old(cond, state, defs, out);
            reads_under_old(then_, state, defs, out);
            reads_under_old(els, state, defs, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => reads_under_old(body, state, defs, out),
        _ => {}
    }
}

/// The [`Access`] a single expression names, if it is a state-relation application. `f(x, y)` → the location
/// `f[x, y]`; a bare `f` → `f[]`; `base.f` → `f[base]`.
fn access_of(e: &Expr, state: &HashSet<String>) -> Option<Access> {
    match e {
        Expr::App { head, args } => match &**head {
            Expr::Name(h) if state.contains(h) => Some(Access { relation: h.clone(), args: args.iter().map(canon).collect() }),
            _ => None,
        },
        Expr::Field { base, name } if state.contains(name) => Some(Access { relation: name.clone(), args: vec![canon(base)] }),
        Expr::Name(n) if state.contains(n) => Some(Access { relation: n.clone(), args: vec![] }),
        _ => None,
    }
}

/// Location-granularity write-set of an `ensures` expression — the `collect_writes_deep` structure, but
/// recording each write's argument tuple, not just its relation name.
fn collect_write_locs(e: &Expr, state: &HashSet<String>, out: &mut Vec<Access>) {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            collect_write_locs(lhs, state, out);
            collect_write_locs(rhs, state, out);
        }
        Expr::Binary { op: BinOp::Implies, rhs, .. } => collect_write_locs(rhs, state, out),
        Expr::Quant { body, .. } => collect_write_locs(body, state, out),
        Expr::Cond { then_, els, .. } => {
            collect_write_locs(then_, state, out);
            collect_write_locs(els, state, out);
        }
        Expr::Unary { op: UnOp::Not, e } => {
            if let Some(a) = access_of(e, state) {
                out.push(a);
            }
        }
        Expr::Binary { op: BinOp::Eq, lhs, .. } => {
            if let Some(a) = access_of(lhs, state) {
                out.push(a);
            }
        }
        _ => {
            if let Some(a) = access_of(e, state) {
                out.push(a);
            }
        }
    }
}

/// Every state-relation access appearing anywhere in `e`, at location granularity (recursing into args for
/// nested accesses like `balance(sibling(x))`).
fn collect_access(e: &Expr, state: &HashSet<String>, out: &mut Vec<Access>) {
    match e {
        Expr::App { head, args } => {
            if let Expr::Name(h) = &**head {
                if state.contains(h) {
                    out.push(Access { relation: h.clone(), args: args.iter().map(canon).collect() });
                }
            } else {
                collect_access(head, state, out);
            }
            for a in args {
                collect_access(a, state, out);
            }
        }
        Expr::Field { base, name } => {
            if state.contains(name) {
                out.push(Access { relation: name.clone(), args: vec![canon(base)] });
            }
            collect_access(base, state, out);
        }
        Expr::Name(n) => {
            if state.contains(n) {
                out.push(Access { relation: n.clone(), args: vec![] });
            }
        }
        Expr::Unary { e, .. } => collect_access(e, state, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_access(lhs, state, out);
            collect_access(rhs, state, out);
        }
        Expr::Cond { cond, then_, els } => {
            collect_access(cond, state, out);
            collect_access(then_, state, out);
            collect_access(els, state, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => collect_access(body, state, out),
        _ => {}
    }
}

/// State accesses appearing UNDER an `old(...)` in `e` (pre-state reads), at location granularity.
fn reads_under_old_locs(e: &Expr, state: &HashSet<String>, out: &mut Vec<Access>) {
    match e {
        Expr::Unary { op: UnOp::Old, e } => collect_access(e, state, out),
        Expr::Unary { e, .. } => reads_under_old_locs(e, state, out),
        Expr::App { head, args } => {
            reads_under_old_locs(head, state, out);
            for a in args {
                reads_under_old_locs(a, state, out);
            }
        }
        Expr::Field { base, .. } => reads_under_old_locs(base, state, out),
        Expr::Binary { lhs, rhs, .. } => {
            reads_under_old_locs(lhs, state, out);
            reads_under_old_locs(rhs, state, out);
        }
        Expr::Cond { cond, then_, els } => {
            reads_under_old_locs(cond, state, out);
            reads_under_old_locs(then_, state, out);
            reads_under_old_locs(els, state, out);
        }
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => reads_under_old_locs(body, state, out),
        _ => {}
    }
}

/// May two argument terms denote the same value? No if the unordered pair is asserted distinct; otherwise
/// conservatively yes (two syntactically different variables could still be equal — the reason
/// independence needs the assumption threaded in, not inferred from surface distinctness).
fn args_may_alias(x: &str, y: &str, distinct: &HashSet<(String, String)>) -> bool {
    x == y
        || !(distinct.contains(&(x.to_string(), y.to_string())) || distinct.contains(&(y.to_string(), x.to_string())))
}

/// Do two accesses touch a location that could coincide, given the assumed-distinct facts? Same relation,
/// same arity, and every argument position may-alias (no position is provably distinct).
fn accesses_conflict(a: &Access, b: &Access, distinct: &HashSet<(String, String)>) -> bool {
    a.relation == b.relation
        && a.args.len() == b.args.len()
        && a.args.iter().zip(&b.args).all(|(x, y)| args_may_alias(x, y, distinct))
}

/// Do two footprints CONFLICT — a write of one aliasing a read or write of the other — under the assumed
/// distinctness facts? Returns the first conflicting `(location-of-fp1, location-of-fp2)`, or `None` if the
/// operations are independent (their footprints are disjoint and hence they commute). `distinct` carries the
/// independence assumption (e.g. `group(e1) ≠ group(e2)`, or the non-sibling facts an overdraft needs):
/// disjoint locations are only *known* disjoint relative to it. Read-read pairs never conflict.
pub fn footprints_conflict(fp1: &Footprint, fp2: &Footprint, distinct: &HashSet<(String, String)>) -> Option<(Access, Access)> {
    // write(fp1) vs write/read(fp2) — covers write-write and write-read.
    for w in &fp1.write_locs {
        for x in fp2.write_locs.iter().chain(fp2.read_locs.iter()) {
            if accesses_conflict(w, x, distinct) {
                return Some((w.clone(), x.clone()));
            }
        }
    }
    // write(fp2) vs read(fp1) — the remaining read-write direction.
    for w in &fp2.write_locs {
        for x in &fp1.read_locs {
            if accesses_conflict(w, x, distinct) {
                return Some((x.clone(), w.clone()));
            }
        }
    }
    None
}

/// Local commutativity verdict for two operations — the input to the Newman/confluence lifting.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Commutativity {
    /// The two operations' effects are order-independent under the assumed facts.
    Commute,
    /// They conflict on these two locations (a write of one aliasing a read/write of the other).
    Conflict(Access, Access),
}

/// Do two operations COMMUTE (reach the same state in either order) under the assumed distinctness facts?
///
/// This is the LOCAL-confluence oracle. The **Newman lifting** is the soundness argument built on it: for a
/// TERMINATING system in which every pair of REORDERABLE (independent) operations commutes, all schedules
/// respecting the dependency order reach the same final state — i.e. parallel = sequential. This function
/// supplies only the "commutes" premise (via footprint disjointness); the caller supplies termination and the
/// independence/reorderability relation (the `distinct` facts). Read-read pairs never conflict, so
/// purely-reading operations always commute. Two operations touching disjoint relations commute
/// unconditionally (empty `distinct`); operations on a shared relation commute only where their argument
/// locations are provably distinct.
pub fn commute(a: &Footprint, b: &Footprint, distinct: &HashSet<(String, String)>) -> Commutativity {
    match footprints_conflict(a, b, distinct) {
        None => Commutativity::Commute,
        Some((x, y)) => Commutativity::Conflict(x, y),
    }
}

/// Rename a parameter/variable token throughout a footprint's location arguments — used to compare an action
/// against ANOTHER INSTANCE of itself (e.g. two `apply` events on different causal groups). Whole-token only,
/// so `a` in `sibling(a)` renames but the `a` inside `sibling` does not. The coarse relation-name sets are
/// unaffected (they carry no arguments).
pub fn rename_footprint(fp: &Footprint, from: &str, to: &str) -> Footprint {
    let ren = |acc: &Access| Access {
        relation: acc.relation.clone(),
        args: acc.args.iter().map(|s| replace_token(s, from, to)).collect(),
    };
    Footprint {
        action: fp.action.clone(),
        params: fp.params.iter().map(|p| replace_token(p, from, to)).collect(),
        writes: fp.writes.clone(),
        reads: fp.reads.clone(),
        write_locs: fp.write_locs.iter().map(ren).collect(),
        read_locs: fp.read_locs.iter().map(ren).collect(),
    }
}

/// Compute the read/write [`Footprint`] of every action in `module`. See [`Footprint`].
pub fn footprints(module: &Module, src: &str) -> Vec<Footprint> {
    let mut out = Vec::new();
    for d in &module.decls {
        let state_names: HashSet<String> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::State)
            .filter_map(|it| it.name.clone())
            .collect();
        // Derived relations (`given NAME(..) means BODY`). Fixed symbols (`given le(Id,Id)`, no `means`
        // body) have no body span and are skipped — they carry no state reads to expand.
        let defs: HashMap<String, Expr> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Given)
            .filter_map(|it| Some((it.name.clone()?, parse_predicate(it.body?.slice(src)).0)))
            .collect();
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
            let action = it.name.clone().unwrap_or_else(|| "<anon>".into());
            let ens = it.ensures_expr(src);
            let guard = it.requires.map(|sp| parse_predicate(sp.slice(src)).0);

            // --- relation granularity (coarse; READS include reads through `given` bodies) ---
            let mut writes_h: HashSet<String> = HashSet::new();
            if let Some(ens) = &ens {
                collect_writes_deep(ens, &state_names, &mut writes_h);
            }
            let mut reads: BTreeSet<String> = BTreeSet::new();
            // `requires`: every state head is a read.
            if let Some(g) = &guard {
                let mut seen = HashSet::new();
                collect_reads_into(g, &state_names, &defs, &mut seen, &mut reads);
            }
            // `ensures`: a state head is a read if it is under `old(...)`, or it appears but is not itself
            // written (a condition) — never the bare write-target.
            if let Some(ens) = &ens {
                let mut all_ens: BTreeSet<String> = BTreeSet::new();
                let mut seen = HashSet::new();
                collect_reads_into(ens, &state_names, &defs, &mut seen, &mut all_ens);
                for h in all_ens {
                    if !writes_h.contains(&h) {
                        reads.insert(h);
                    }
                }
                reads_under_old(ens, &state_names, &defs, &mut reads);
            }

            // --- location granularity (increment 2; DIRECT accesses; no `given` substitution yet) ---
            let mut write_locs: Vec<Access> = Vec::new();
            if let Some(ens) = &ens {
                collect_write_locs(ens, &state_names, &mut write_locs);
            }
            let mut read_locs: Vec<Access> = Vec::new();
            if let Some(g) = &guard {
                collect_access(g, &state_names, &mut read_locs);
            }
            if let Some(ens) = &ens {
                let mut all_ens: Vec<Access> = Vec::new();
                collect_access(ens, &state_names, &mut all_ens);
                for a in all_ens {
                    if !write_locs.contains(&a) {
                        read_locs.push(a);
                    }
                }
                reads_under_old_locs(ens, &state_names, &mut read_locs);
            }
            write_locs.sort();
            write_locs.dedup();
            read_locs.sort();
            read_locs.dedup();

            out.push(Footprint { action, params: it.params.clone(), writes: writes_h.into_iter().collect(), reads, write_locs, read_locs });
        }
    }
    out
}

/// A potential conflict between two actions, computed from their footprints — the design-time
/// anomaly-possibility surface. Reported only for pairs that conflict even when their entity arguments are
/// DISTINCT (a genuine cross-key conflict, not the trivial same-key self-conflict every writer has).
/// `write_skew` = crossing read/write (each reads state the other writes), the SI-vs-serializable gap;
/// `lost_update` = a shared written relation (ww); `anti_dependency` = read/write overlap relations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairConflict {
    pub a: String,
    pub b: String,
    pub write_skew: bool,
    pub lost_update: Vec<String>,
    pub anti_dependency: Vec<String>,
    /// Invariants whose read-footprint the conflict touches (a state relation the conflict writes and the
    /// invariant reads). These are the invariants the conflict could put at risk — the first, structural step
    /// of invariant-confluence: if empty, the conflict is BENIGN (no invariant cares, so no coordination is
    /// needed for correctness). If non-empty, coordination MAY be needed to preserve them; whether a merge
    /// actually violates one is the precise (semantic) I-confluence check, still to come.
    pub affects: Vec<String>,
}

/// The design-time anomaly surface of a spec. If `coordination_free` (no cross-key conflicts), every
/// interleaving is serializable by construction and the actions are safe to run coordination-free — a
/// design-time consistency result the runtime-only tools (Jepsen/Elle) cannot give. Built purely from
/// footprints (frames); no runtime trace. Relation granularity for the classification, but each reported
/// pair is confirmed by a location-granularity [`footprints_conflict`] under the distinct-instances
/// assumption, so same-key-only self-conflicts (which just need ordinary per-key ordering) are not reported.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnomalyReport {
    pub coordination_free: bool,
    pub conflicts: Vec<PairConflict>,
}

/// Compute the [`AnomalyReport`] for `module`: which action pairs can conflict across distinct keys, and how.
pub fn anomaly_surface(module: &Module, src: &str) -> AnomalyReport {
    let fps = footprints(module, src);
    // Invariant read-footprints: which state relations each invariant reads. A conflict touching one of these
    // relations is a conflict that could put that invariant at risk (the structural I-confluence bridge).
    let state_names: HashSet<String> = module
        .decls
        .iter()
        .flat_map(|d| d.items.iter())
        .filter(|it| it.kind == ItemKind::State)
        .filter_map(|it| it.name.clone())
        .collect();
    let defs: HashMap<String, Expr> = module
        .decls
        .iter()
        .flat_map(|d| d.items.iter())
        .filter(|it| it.kind == ItemKind::Given)
        .filter_map(|it| Some((it.name.clone()?, parse_predicate(it.body?.slice(src)).0)))
        .collect();
    let inv_reads: Vec<(String, BTreeSet<String>)> = module
        .decls
        .iter()
        .flat_map(|d| d.items.iter())
        .filter(|it| it.kind == ItemKind::Invariant)
        .filter_map(|it| {
            let name = it.name.clone().unwrap_or_else(|| "<invariant>".into());
            let body = parse_predicate(&it.effective_body_src(src)?).0;
            let mut reads = BTreeSet::new();
            let mut seen = HashSet::new();
            collect_reads_into(&body, &state_names, &defs, &mut seen, &mut reads);
            Some((name, reads))
        })
        .collect();
    let mut conflicts = Vec::new();
    for i in 0..fps.len() {
        for j in i..fps.len() {
            let a = &fps[i];
            let orig = &fps[j];
            // A fresh instance of the second action with entity args renamed apart from the first, and the
            // assumption that those instances are distinct. A conflict that survives this is a genuine
            // cross-key conflict; one that vanishes only needed same-key (per-key) ordering.
            let mut b = orig.clone();
            let mut distinct: HashSet<(String, String)> = HashSet::new();
            for p in &orig.params {
                let fresh = format!("{p}~2");
                b = rename_footprint(&b, p, &fresh);
                for pa in &a.params {
                    distinct.insert((pa.clone(), fresh.clone()));
                }
            }
            if footprints_conflict(a, &b, &distinct).is_none() {
                continue; // independent across distinct keys — coordination-free for this pair
            }
            let lost_update: Vec<String> = a.writes.intersection(&orig.writes).cloned().collect();
            let a_reads_b_writes = a.reads.intersection(&orig.writes).next().is_some();
            let b_reads_a_writes = orig.reads.intersection(&a.writes).next().is_some();
            let mut anti: BTreeSet<String> = a.reads.intersection(&orig.writes).cloned().collect();
            anti.extend(orig.reads.intersection(&a.writes).cloned());
            // relations this conflict writes; an invariant reading any of them is put at risk.
            let touched: BTreeSet<String> = a.writes.union(&orig.writes).cloned().collect();
            let affects: Vec<String> = inv_reads
                .iter()
                .filter(|(_, reads)| reads.intersection(&touched).next().is_some())
                .map(|(n, _)| n.clone())
                .collect();
            conflicts.push(PairConflict {
                a: a.action.clone(),
                b: orig.action.clone(),
                write_skew: a_reads_b_writes && b_reads_a_writes,
                lost_update,
                anti_dependency: anti.into_iter().collect(),
                affects,
            });
        }
    }
    AnomalyReport { coordination_free: conflicts.is_empty(), conflicts }
}

/// Rename the head of every state observable via `f` (applied to the state name; `None` leaves it as is).
/// Renames application heads `X(..)`, bare names `X`, and record fields `.X`. Used to stamp a step index
/// onto every state atom for bounded model checking (`X` -> `X@t`).
fn rename_states(e: &Expr, f: &impl Fn(&str) -> Option<String>) -> Expr {
    match e {
        Expr::App { head, args } => {
            let head = match &**head {
                Expr::Name(h) => Box::new(Expr::Name(f(h).unwrap_or_else(|| h.clone()))),
                other => Box::new(rename_states(other, f)),
            };
            Expr::App { head, args: args.iter().map(|a| rename_states(a, f)).collect() }
        }
        Expr::Field { base, name } => Expr::Field { base: Box::new(rename_states(base, f)), name: f(name).unwrap_or_else(|| name.clone()) },
        Expr::Name(n) => Expr::Name(f(n).unwrap_or_else(|| n.clone())),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(rename_states(e, f)) },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: Box::new(rename_states(lhs, f)), rhs: Box::new(rename_states(rhs, f)) },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: Box::new(rename_states(cond, f)), then_: Box::new(rename_states(then_, f)), els: Box::new(rename_states(els, f)) },
        other => other.clone(),
    }
}

/// Rewrite `e` to its post-state reading: an observable in `modified`, appearing outside `old`, is
/// primed (`X` -> `X'`); `old(X)` is stripped to the pre reading `X`; everything else is unchanged.
pub(crate) fn prime(e: &Expr, modified: &HashSet<String>, in_old: bool) -> Expr {
    match e {
        Expr::Unary { op: UnOp::Old, e } => prime(e, modified, true),
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(prime(e, modified, in_old)) },
        Expr::App { head, args } => {
            let head = match &**head {
                Expr::Name(h) if !in_old && modified.contains(h) => Box::new(Expr::Name(format!("{h}'"))),
                other => Box::new(prime(other, modified, in_old)),
            };
            Expr::App { head, args: args.iter().map(|a| prime(a, modified, in_old)).collect() }
        }
        Expr::Field { base, name } => {
            let name = if !in_old && modified.contains(name) { format!("{name}'") } else { name.clone() };
            Expr::Field { base: Box::new(prime(base, modified, in_old)), name }
        }
        Expr::Name(n) if !in_old && modified.contains(n) => Expr::Name(format!("{n}'")),
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: op.clone(),
            lhs: Box::new(prime(lhs, modified, in_old)),
            rhs: Box::new(prime(rhs, modified, in_old)),
        },
        Expr::Cond { cond, then_, els } => Expr::Cond {
            cond: Box::new(prime(cond, modified, in_old)),
            then_: Box::new(prime(then_, modified, in_old)),
            els: Box::new(prime(els, modified, in_old)),
        },
        other => other.clone(),
    }
}

/// Does `e` reference any name in `names` (as an application head, field, or bare name)?
pub(crate) fn mentions_any(e: &Expr, names: &HashSet<String>) -> bool {
    match e {
        Expr::Name(n) => names.contains(n),
        Expr::App { head, args } => {
            (matches!(&**head, Expr::Name(h) if names.contains(h))) || mentions_any(head, names) || args.iter().any(|a| mentions_any(a, names))
        }
        Expr::Field { base, name } => names.contains(name) || mentions_any(base, names),
        Expr::Unary { e, .. } => mentions_any(e, names),
        Expr::Binary { lhs, rhs, .. } => mentions_any(lhs, names) || mentions_any(rhs, names),
        Expr::Cond { cond, then_, els } => mentions_any(cond, names) || mentions_any(then_, names) || mentions_any(els, names),
        _ => false,
    }
}

pub(crate) fn canon(e: &Expr) -> String {
    match e {
        Expr::Name(s) => s.clone(),
        Expr::Int(n) => n.to_string(),
        Expr::Dec(num, den) => format!("{num}/{den}"),
        Expr::SetLit(s) => s.clone(),
        Expr::Field { base, name } => format!("{}.{}", canon(base), name),
        Expr::App { head, args } => {
            let a: Vec<String> = args.iter().map(canon).collect();
            format!("{}({})", canon(head), a.join(", "))
        }
        Expr::Unary { op, e } => match op {
            UnOp::Not => format!("not {}", canon(e)),
            UnOp::Old => format!("old {}", canon(e)),
        },
        Expr::Binary { op, lhs, rhs } => format!("{} {} {}", canon(lhs), binop_str(op), canon(rhs)),
        Expr::Quant { .. } => "<quantified>".to_string(),
        Expr::Sum { body, .. } => format!("sum({})", canon(body)),
        Expr::Cond { cond, then_, els } => format!("if {} then {} else {}", canon(cond), canon(then_), canon(els)),
        Expr::Error => "<error>".to_string(),
    }
}

fn binop_str(op: &BinOp) -> &'static str {
    match op {
        BinOp::Implies => "implies",
        BinOp::Or => "or",
        BinOp::And => "and",
        BinOp::Eq => "=",
        BinOp::Ne => "<>",
        BinOp::In => "in",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::Le => "<=",
        BinOp::Ge => ">=",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Pow => "^",
    }
}

/// Collect the leaf boolean atoms of a guard (splitting on and/or/not/implies).
fn collect_atoms(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Binary { op: BinOp::And | BinOp::Or | BinOp::Implies, lhs, rhs } => {
            collect_atoms(lhs, out);
            collect_atoms(rhs, out);
        }
        Expr::Unary { op: UnOp::Not, e } => collect_atoms(e, out),
        _ => {
            out.insert(canon(e));
        }
    }
}

/// Evaluate a guard under a boolean assignment to atoms.
fn eval(e: &Expr, assign: &HashMap<String, bool>) -> bool {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => eval(lhs, assign) && eval(rhs, assign),
        Expr::Binary { op: BinOp::Or, lhs, rhs } => eval(lhs, assign) || eval(rhs, assign),
        Expr::Binary { op: BinOp::Implies, lhs, rhs } => !eval(lhs, assign) || eval(rhs, assign),
        Expr::Unary { op: UnOp::Not, e } => !eval(e, assign),
        other => *assign.get(&canon(other)).unwrap_or(&false),
    }
}

fn describe(atoms: &[String], mask: u64) -> String {
    atoms
        .iter()
        .enumerate()
        .map(|(i, a)| format!("{a}={}", if (mask >> i) & 1 == 1 { "T" } else { "F" }))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The literals of a purely-conjunctive guard: (atom canonical string, polarity).
/// `None` if the guard is not a conjunction of (possibly negated) atoms.
fn literals(e: &Expr) -> Option<Vec<(String, bool)>> {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            let mut a = literals(lhs)?;
            a.extend(literals(rhs)?);
            Some(a)
        }
        Expr::Unary { op: UnOp::Not, e } => match e.as_ref() {
            Expr::Binary { op: BinOp::And | BinOp::Or | BinOp::Implies, .. }
            | Expr::Unary { .. }
            | Expr::Quant { .. } => None,
            atom => Some(vec![(canon(atom), false)]),
        },
        Expr::Binary { op: BinOp::Or | BinOp::Implies, .. } | Expr::Quant { .. } => None,
        atom => Some(vec![(canon(atom), true)]),
    }
}

/// Two literal-sets contradict if some atom appears with opposite polarity in each.
fn contradict(a: &[(String, bool)], b: &[(String, bool)]) -> bool {
    a.iter().any(|(name, pol)| b.iter().any(|(n2, p2)| n2 == name && p2 != pol))
}

/// Dump, for every boolean assignment to the guards' atoms, which actions fire — so an
/// external oracle can check ROUTING FIDELITY (does the case-split send each state to the
/// intended outcome), a stronger property than the structural disjoint+exhaustive check.
/// v4-only; JSON: `{"atoms":[...ordered], "rows":[[firing action names] per mask]}` where
/// bit i of the mask is `atoms[i]`. Bounded to 16 atoms (65536 rows).
pub fn route_json(source: &str) -> String {
    let module = crate::check::check(source).module;
    let mut named: Vec<(String, Expr)> = Vec::new();
    for d in &module.decls {
        for it in &d.items {
            if it.kind == ItemKind::Action {
                if let Some(sp) = it.requires {
                    named.push((
                        it.name.clone().unwrap_or_else(|| "<anon>".into()),
                        crate::expr::parse_predicate(sp.slice(source)).0,
                    ));
                }
            }
        }
    }
    let mut set = BTreeSet::new();
    for (_, e) in &named {
        collect_atoms(e, &mut set);
    }
    let atoms: Vec<String> = set.into_iter().collect();
    let n = atoms.len();
    if n == 0 || n > 16 {
        return format!("{{\"error\":\"{n} atoms (route needs 1..=16)\",\"atoms\":[],\"rows\":[]}}");
    }
    let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
    let mut rows = String::new();
    for mask in 0u64..(1u64 << n) {
        let assign: HashMap<String, bool> =
            atoms.iter().enumerate().map(|(i, a)| (a.clone(), (mask >> i) & 1 == 1)).collect();
        let firing: Vec<String> =
            named.iter().filter(|(_, e)| eval(e, &assign)).map(|(nm, _)| format!("\"{}\"", esc(nm))).collect();
        if mask > 0 {
            rows.push(',');
        }
        rows.push('[');
        rows.push_str(&firing.join(","));
        rows.push(']');
    }
    let atoms_json: Vec<String> = atoms.iter().map(|a| format!("\"{}\"", esc(a))).collect();
    format!("{{\"atoms\":[{}],\"rows\":[{}]}}", atoms_json.join(","), rows)
}

/// Joint satisfiability of a component's stated constraints (invariant/requirement/axiom).
/// A rule set that NO state satisfies is contradictory: the rules cannot hold together.
/// This is a bug that emerges from rule INTERACTION and is invisible in any single rule,
/// which is why reading a dozen rules cannot settle it and enumeration can. Bounded, so
/// exact for independent boolean atoms; a `means` body using quantifiers is treated as an
/// opaque atom (imprecise but never a false alarm). On UNSAT, a minimal conflicting core
/// is reported by greedy removal so the operator sees exactly which rules clash.
pub fn consistency(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        // Invariants and axioms must JOINTLY hold; requirements are handled by feasibility().
        let rules: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| matches!(it.kind, ItemKind::Invariant | ItemKind::Axiom))
            .filter_map(|it| {
                it.body
                    .map(|sp| (it.name.clone().unwrap_or_else(|| "<anon>".into()), crate::expr::parse_predicate(sp.slice(src)).0))
            })
            .collect();
        if rules.len() < 2 {
            continue;
        }
        let bnames = bool_names_of(d, src);
        let evals = enum_values_of(d, src, false);

        // Joint satisfiability via the dependency-free SAT engine (scales past enumeration).
        let subset = |active: &[bool]| -> Vec<&Expr> {
            rules.iter().enumerate().filter(|(k, _)| active[*k]).map(|(_, (_, e))| e).collect()
        };
        match crate::sat::satisfiable_enum(&subset(&vec![true; rules.len()]), &bnames, &evals) {
            Some(m) => out.push(
                Diagnostic::info(
                    d.span,
                    format!("rule set in `{}` is jointly satisfiable (e.g. {}).", d.name, crate::sat::describe(&m)),
                )
                .with_code("rules-satisfiable"),
            ),
            None => {
                // Minimal UNSAT core: drop each rule; keep it only if its removal restores SAT.
                let mut active = vec![true; rules.len()];
                for k in 0..rules.len() {
                    active[k] = false;
                    if crate::sat::satisfiable_enum(&subset(&active), &bnames, &evals).is_some() {
                        active[k] = true;
                    }
                }
                let core: Vec<String> =
                    rules.iter().enumerate().filter(|(k, _)| active[*k]).map(|(_, (nm, _))| nm.clone()).collect();
                out.push(
                    Diagnostic::warning(
                        d.span,
                        format!("rule set in `{}` is CONTRADICTORY: no state satisfies all constraints. Minimal conflicting core: {}.", d.name, core.join(", ")),
                    )
                    .with_code("contradictory-rules")
                    .with_fix(format!(
                        "Remove or reconcile at least one rule in the conflicting core ({}) so a state can satisfy them together.",
                        core.join(", ")
                    )),
                );
            }
        }
    }
    out
}

/// Per-scenario feasibility against a contract. `axiom` items are background truths that
/// hold of every report; `requirement` items are report shapes the integrating system
/// declares it will emit. A requirement is INFEASIBLE if no report satisfies it together
/// with the axioms — the system plans to send reports the contract can never accept, an
/// integration defect surfaced at design time. On infeasibility a minimal blocking core of
/// axioms is reported (greedy). Bounded; exact for independent boolean atoms.
pub fn feasibility(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        let pick = |kind: ItemKind| -> Vec<(String, Expr)> {
            d.items
                .iter()
                .filter(|it| it.kind == kind)
                .filter_map(|it| {
                    it.body
                        .map(|sp| (it.name.clone().unwrap_or_else(|| "<anon>".into()), crate::expr::parse_predicate(sp.slice(src)).0))
                })
                .collect()
        };
        let axioms = pick(ItemKind::Axiom);
        let reqs = pick(ItemKind::Requirement);
        if reqs.is_empty() {
            continue;
        }
        let bnames = bool_names_of(d, src);
        let evals = enum_values_of(d, src, false);

        // Does some report satisfy `req` together with every active axiom? (SAT engine.)
        let sat = |rexpr: &Expr, active: &[bool]| -> Option<BTreeMap<String, bool>> {
            let mut es: Vec<&Expr> = axioms.iter().enumerate().filter(|(k, _)| active[*k]).map(|(_, (_, e))| e).collect();
            es.push(rexpr);
            crate::sat::satisfiable_enum(&es, &bnames, &evals)
        };

        for (rname, rexpr) in &reqs {
            match sat(rexpr, &vec![true; axioms.len()]) {
                Some(m) => out.push(
                    Diagnostic::info(
                        d.span,
                        format!("requirement `{}` in `{}` is feasible under the contract (e.g. {}).", rname, d.name, crate::sat::describe(&m)),
                    )
                    .with_code("requirement-feasible"),
                ),
                None => {
                    // Minimal blocking core: axioms whose removal restores feasibility.
                    let mut active = vec![true; axioms.len()];
                    for k in 0..axioms.len() {
                        active[k] = false;
                        if sat(rexpr, &active).is_some() {
                            active[k] = true; // removing k restored feasibility -> k is a blocker
                        }
                    }
                    let core: Vec<String> =
                        axioms.iter().enumerate().filter(|(k, _)| active[*k]).map(|(_, (nm, _))| nm.clone()).collect();
                    out.push(Diagnostic::warning(
                        d.span,
                        format!("requirement `{}` in `{}` is INFEASIBLE under the contract: no acceptable report satisfies it, so the integration would emit reports the contract rejects. Blocked by: {}. Change the requirement to a report the contract accepts, or reconcile the blocking axiom(s) with the contract's owner.", rname, d.name, core.join(", ")),
                    ).with_code("requirement-infeasible"));
                }
            }
        }
    }
    out
}

/// Case-split exhaustiveness + disjointness over each declaration's guarded actions.
pub fn coverage(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &module.decls {
        // RATIFIED 2026-09-19 (DECISIONS.md): a component's ACTION set is a nondeterministic, PARTIAL
        // guarded-transition set by default, NOT a case-analysis — overlap is nondeterminism and gaps are
        // partiality, so disjoint-and-exhaustive is a category error on actions. `coverage` therefore no
        // longer derives a case-split from actions. Disjoint-and-exhaustive remains the right check for the
        // genuine case-analysis carriers (function-by-cases, predicate-by-cases, fault-split,
        // discharge-dispatch); wiring those here is recorded follow-on work, and the bounded enumeration
        // machinery below is retained for them.
        let named: Vec<(String, Expr)> = Vec::new();
        if named.len() < 2 {
            continue; // no case-analysis carrier wired (actions are not one)
        }
        // A lifecycle is not a decision table. When every guarded action is a transition — its guard reads
        // an enum state that its own `ensures` writes — disjointness and exhaustiveness of the guards are
        // the wrong properties (overlap is nondeterminism, gaps are terminal states). Stuck-state detection
        // and bmc own the lifecycle; skip the case-split verdict rather than raise a category-error alarm.
        let evals = enum_values_of(d, src, false);
        if !evals.is_empty() {
            let all_transitions = d
                .items
                .iter()
                .filter(|it| it.kind == ItemKind::Action && it.requires.is_some())
                .all(|it| {
                    let guard = parse_predicate(it.requires.unwrap().slice(src)).0;
                    let mut gatoms = BTreeSet::new();
                    collect_atoms(&guard, &mut gatoms);
                    let reads_enum = gatoms.iter().any(|a| evals.keys().any(|e| a.contains(e.as_str())));
                    // Writes at least one enum state — even if it also updates arithmetic state (`settle`
                    // sets `phase = settled and paid = amount`). A lifecycle transition need not be a pure
                    // enum assignment.
                    let writes_enum = it.ensures_expr(src).is_some_and(|e| {
                        let ens = normalize(&e);
                        let mut w = HashSet::new();
                        let enum_states: HashSet<String> = evals.keys().cloned().collect();
                        collect_writes(&ens, false, &enum_states, &mut w);
                        !w.is_empty()
                    });
                    reads_enum && writes_enum
                });
            if all_transitions {
                continue;
            }
        }
        let names: Vec<String> = named.iter().map(|(n, _)| n.clone()).collect();
        let guards: Vec<Expr> = named.into_iter().map(|(_, e)| e).collect();

        let mut set = BTreeSet::new();
        for g in &guards {
            collect_atoms(g, &mut set);
        }
        let atoms: Vec<String> = set.into_iter().collect();
        let n = atoms.len();
        if n == 0 || n > MAX_ATOMS {
            out.push(Diagnostic::warning(
                d.span,
                format!("case-split in `{}` not checked: {n} atoms (bounded coverage needs 1..={MAX_ATOMS})", d.name),
            ).with_code("case-split-unchecked"));
            continue;
        }

        // Sound disjointness shortcut: two conjunctive guards are mutually exclusive if
        // they share a contradicting condition, and that holds regardless of domain.
        let lits: Vec<Option<Vec<(String, bool)>>> = guards.iter().map(literals).collect();
        let all_pairwise_contradict = (0..guards.len()).all(|i| {
            (i + 1..guards.len()).all(|j| matches!((&lits[i], &lits[j]), (Some(a), Some(b)) if contradict(a, b)))
        });

        // Bounded enumeration over the atom space: uncovered (gap) and multiply-covered
        // (overlap) combinations, each with a witness. EXACT for independent boolean
        // atoms (the decision-table case); OVER-APPROXIMATE where atoms are enum-exclusive
        // or relational, which is why exhaustiveness is reported as axiom-relative.
        let mut gaps = 0u64;
        let mut overlaps = 0u64;
        let mut gap_eg = None;
        let mut over_eg = None;
        let mut over_names: Vec<String> = Vec::new();
        for mask in 0u64..(1u64 << n) {
            let assign: HashMap<String, bool> =
                atoms.iter().enumerate().map(|(i, a)| (a.clone(), (mask >> i) & 1 == 1)).collect();
            let firing: Vec<usize> = guards.iter().enumerate().filter(|(_, g)| eval(g, &assign)).map(|(i, _)| i).collect();
            if firing.is_empty() {
                gaps += 1;
                gap_eg.get_or_insert_with(|| describe(&atoms, mask));
            } else if firing.len() >= 2 {
                overlaps += 1;
                if over_eg.is_none() {
                    over_eg = Some(describe(&atoms, mask));
                    over_names = firing.iter().map(|&i| names[i].clone()).collect();
                }
            }
        }
        let combos = 1u64 << n;

        // Disjointness verdict — one line always emitted for a detected case-split.
        if all_pairwise_contradict {
            out.push(
                Diagnostic::info(
                    d.span,
                    format!("case-split in `{}` is DISJOINT (sound: every guard pair shares a contradicting condition).", d.name),
                )
                .with_code("case-split-disjoint"),
            );
        } else if overlaps > 0 {
            out.push(Diagnostic::warning(
                d.span,
                format!("case-split in `{}` is NOT disjoint: actions {} both fire in {overlaps}/{combos} condition-combinations (e.g. {}), an ambiguous classification.", d.name, over_names.join(" + "), over_eg.unwrap()),
            ).with_code("case-split-not-disjoint"));
        } else {
            out.push(
                Diagnostic::info(
                    d.span,
                    format!("case-split in `{}` is disjoint over the bounded atom space (no combination matches two guards; exact for independent boolean conditions).", d.name),
                )
                .with_code("case-split-disjoint"),
            );
        }
        // Exhaustiveness verdict — one line always emitted.
        if gaps > 0 {
            out.push(Diagnostic::warning(
                d.span,
                format!("case-split in `{}` may leave {gaps}/{combos} atom-combinations uncovered (e.g. {}), a subject in that state matches no action. Bounded/axiom-relative: state the domain axioms (e.g. every cleared trade has a CCP) for a sound verdict.", d.name, gap_eg.unwrap()),
            ).with_code("case-split-incomplete"));
        } else {
            out.push(Diagnostic::warning(
                d.span,
                format!("case-split in `{}` is exhaustive over the bounded atom space (every combination matches an action).", d.name),
            ).with_code("case-split-exhaustive"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::analyse;

    fn msgs(src: &str) -> Vec<String> {
        analyse(src).diagnostics.into_iter().map(|d| d.message).collect()
    }
    fn any(src: &str, needle: &str) -> bool {
        msgs(src).iter().any(|m| m.contains(needle))
    }
    /// Error-severity messages only — for asserting a problem is LOUD (gates), not a soft warning.
    fn errs(src: &str) -> Vec<String> {
        analyse(src).diagnostics.into_iter().filter(|d| d.is_error()).map(|d| d.message).collect()
    }

    // ---- frames / footprint (#45) ----
    fn fp(src: &str) -> Vec<super::Footprint> {
        let r = crate::parser::parse(src);
        super::footprints(&r.module, src)
    }
    fn sset(xs: &[&str]) -> std::collections::BTreeSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }
    fn find_fp<'a>(fps: &'a [super::Footprint], name: &str) -> &'a super::Footprint {
        fps.iter().find(|f| f.action == name).unwrap_or_else(|| panic!("no footprint for `{name}`"))
    }

    #[test]
    fn footprint_writes_from_ensures_reads_from_requires() {
        let src = "-- allium: 4\n\
            component Store\n  entity Booking\n\
            observable state paid(Booking) : bool\n  observable state settled(Booking) : bool\n\
            action pay(b : Booking) ensures paid(b)\n\
            action settle(b : Booking) requires paid(b) ensures settled(b)\nend\n";
        let fps = fp(src);
        let pay = find_fp(&fps, "pay");
        assert_eq!(pay.writes, sset(&["paid"]));
        assert!(pay.reads.is_empty(), "pay reads nothing, got {:?}", pay.reads);
        let settle = find_fp(&fps, "settle");
        assert_eq!(settle.writes, sset(&["settled"]));
        assert_eq!(settle.reads, sset(&["paid"]));
    }

    #[test]
    fn footprint_old_is_a_read_not_a_write() {
        let src = "-- allium: 4\n\
            component Store\n  entity Booking\n\
            observable state paid(Booking) : bool\n\
            action toggle(b : Booking) ensures paid(b) = not old(paid(b))\nend\n";
        let fps = fp(src);
        let f = find_fp(&fps, "toggle");
        assert_eq!(f.writes, sset(&["paid"]), "paid is the write target");
        assert_eq!(f.reads, sset(&["paid"]), "paid is also read, via old()");
    }

    #[test]
    fn footprint_reads_through_given_bodies() {
        let src = "-- allium: 4\n\
            component Consensus\n  entity Node\n  entity Grp\n\
            observable state member(Node, Grp) : bool\n  observable state vote(Node) : bool\n  observable state decided(Grp) : bool\n\
            given chosen(g : Grp) means every n : Node :: member(n, g) implies vote(n)\n\
            action decide(g : Grp) requires chosen(g) ensures decided(g)\nend\n";
        let fps = fp(src);
        let f = find_fp(&fps, "decide");
        assert_eq!(f.writes, sset(&["decided"]));
        // `chosen` is a derived relation; reading it reads the state its body reads.
        assert_eq!(f.reads, sset(&["member", "vote"]));
    }

    #[test]
    fn footprint_descends_bulk_quantified_writes() {
        let src = "-- allium: 4\n\
            component Ring\n  entity Node\n\
            observable state left(Node) : bool\n  observable state active(Node) : bool\n\
            action sweep ensures every n : Node :: left(n) = active(n)\nend\n";
        let fps = fp(src);
        let f = find_fp(&fps, "sweep");
        assert_eq!(f.writes, sset(&["left"]), "bulk `every n :: left(n)=...` writes left");
        assert_eq!(f.reads, sset(&["active"]), "and reads active on the rhs");
    }

    // ---- increment 2: location granularity + read-aware conflict ----
    fn distinct(pairs: &[(&str, &str)]) -> std::collections::HashSet<(String, String)> {
        pairs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect()
    }

    #[test]
    fn footprint_location_records_argument_tuples() {
        let src = "-- allium: 4\n\
            component Bank\n  entity Account\n\
            observable state balance(Account) : bool\n\
            action pay(a : Account) requires balance(a) ensures not balance(a)\nend\n";
        let fps = fp(src);
        let f = find_fp(&fps, "pay");
        assert_eq!(f.write_locs, vec![super::Access { relation: "balance".into(), args: vec!["a".into()] }]);
        assert_eq!(f.read_locs, vec![super::Access { relation: "balance".into(), args: vec!["a".into()] }]);
    }

    #[test]
    fn footprint_distinct_accounts_are_independent_but_only_given_the_assumption() {
        let src = "-- allium: 4\n\
            component Bank\n  entity Account\n\
            observable state balance(Account) : bool\n\
            action payA(a : Account) ensures not balance(a)\n\
            action payB(b : Account) ensures not balance(b)\nend\n";
        let fps = fp(src);
        let (pa, pb) = (find_fp(&fps, "payA"), find_fp(&fps, "payB"));
        // Given a≠b, the two writes are to disjoint locations → independent.
        assert!(super::footprints_conflict(pa, pb, &distinct(&[("a", "b")])).is_none());
        // WITHOUT the assumption, `a` and `b` might be the same account → conservatively a conflict.
        assert!(super::footprints_conflict(pa, pb, &distinct(&[])).is_some());
    }

    #[test]
    fn footprint_overdraft_conflicts_via_the_shared_read_not_a_shared_write() {
        // Each debit reads its own account AND its sibling (a shared cross-account overdraft constraint),
        // and writes only its own account. Different accounts is NOT enough for independence.
        let src = "-- allium: 4\n\
            component Bank\n  entity Account\n\
            observable state balance(Account) : bool\n  given sibling(Account) : Account\n\
            action debitA(a : Account) requires balance(a) and balance(sibling(a)) ensures not balance(a)\n\
            action debitB(b : Account) requires balance(b) and balance(sibling(b)) ensures not balance(b)\nend\n";
        let fps = fp(src);
        let (da, db) = (find_fp(&fps, "debitA"), find_fp(&fps, "debitB"));
        // Sanity: each reads its own and its sibling's balance; writes only its own.
        assert!(da.read_locs.contains(&super::Access { relation: "balance".into(), args: vec!["sibling(a)".into()] }),
            "debitA reads its sibling's balance: {:?}", da.read_locs);
        // a≠b ALONE is not enough — a could be b's sibling, so a write still aliases a shared read.
        assert!(super::footprints_conflict(da, db, &distinct(&[("a", "b")])).is_some(),
            "different accounts alone leaves a possible sibling conflict");
        // Only the full non-sibling assumption makes them independent — the user's point, in code.
        let non_sibling = distinct(&[("a", "b"), ("a", "sibling(b)"), ("sibling(a)", "b")]);
        assert!(super::footprints_conflict(da, db, &non_sibling).is_none(),
            "non-sibling distinct accounts are genuinely independent");
    }

    /// Gallery `37-cross-account-frame`: the fix's whole content is a cross-account READ, so the fix ENLARGES
    /// the frame. Relation granularity can't tell bug from fixed (both touch `spent`); location granularity
    /// reveals the fix reads `spent(sibling(a))`. Run with `--nocapture` to see the frames printed.
    #[test]
    fn footprint_cross_account_frame_gallery_bug_vs_fixed() {
        let base = |guard: &str| format!(
            "-- allium: 4\n\
             component Ledger\n  entity Account\n\
             observable state spent(Account) : Number\n  given sibling(Account) : Account\n\
             invariant within_cap means every a : Account :: spent(a) + spent(sibling(a)) <= 100\n\
             init every a : Account :: spent(a) = 0\n\
             action spend(a : Account, amt : Number) requires {guard} ensures spent(a) = old(spent(a)) + amt\nend\n");
        let bug_src = base("amt > 0 and spent(a) + amt <= 100");
        let fixed_src = base("amt > 0 and spent(a) + amt + spent(sibling(a)) <= 100");
        let bug = find_fp(&fp(&bug_src), "spend").clone();
        let fixed = find_fp(&fp(&fixed_src), "spend").clone();
        let loc = |a: &str| super::Access { relation: "spent".into(), args: vec![a.into()] };

        eprintln!("BUG   spend: writes={:?} reads(coarse)={:?} read_locs={:?}", bug.writes, bug.reads, bug.read_locs);
        eprintln!("FIXED spend: writes={:?} reads(coarse)={:?} read_locs={:?}", fixed.writes, fixed.reads, fixed.read_locs);

        // Relation granularity CANNOT tell them apart — both read and write `spent`.
        assert_eq!(bug.reads, fixed.reads);
        assert_eq!(bug.writes, fixed.writes);
        // Location granularity reveals the fix's enlarged frame: it reads the sibling; the bug does not.
        assert_eq!(bug.read_locs, vec![loc("a")]);
        assert_eq!(fixed.read_locs, vec![loc("a"), loc("sibling(a)")]);
    }

    // ---- #46: confluence lifting — the commutativity oracle over footprints ----
    fn commutes(a: &super::Footprint, b: &super::Footprint, d: &[(&str, &str)]) -> bool {
        matches!(super::commute(a, b, &distinct(d)), super::Commutativity::Commute)
    }

    #[test]
    fn commute_disjoint_relations_unconditionally() {
        let src = "-- allium: 4\n\
            component Warehouse\n  entity Order\n\
            observable state paid(Order) : bool\n  observable state shipped(Order) : bool\n\
            action pay(x : Order) ensures paid(x)\n\
            action ship(y : Order) ensures shipped(y)\nend\n";
        let fps = fp(src);
        let (pay, ship) = (find_fp(&fps, "pay"), find_fp(&fps, "ship"));
        assert!(commutes(pay, ship, &[]), "disjoint relations commute with no assumptions");
    }

    #[test]
    fn commute_same_relation_needs_distinct_args() {
        let src = "-- allium: 4\n\
            component Toggle\n  entity Order\n\
            observable state paid(Order) : bool\n\
            action pay(x : Order) ensures paid(x)\n\
            action unpay(y : Order) ensures not paid(y)\nend\n";
        let fps = fp(src);
        let (pay, unpay) = (find_fp(&fps, "pay"), find_fp(&fps, "unpay"));
        assert!(!commutes(pay, unpay, &[]), "same relation, args may alias -> conflict");
        assert!(commutes(pay, unpay, &[("x", "y")]), "distinct locations -> commute");
    }

    #[test]
    fn commute_causal_apply_self_commutes_across_groups() {
        // Achronic's parallelise-independent-chains result, mechanised: two `apply` events commute iff they
        // are in different causal groups. This is the LOCAL premise the Newman lifting turns into
        // parallel = sequential.
        let src = "-- allium: 4\n\
            component CausalIntake\n  entity Event\n  entity Entity\n\
            given group(Event) : Entity\n\
            observable state value(Entity) : bool\n  observable state applied(Event) : bool\n\
            action apply(e : Event) requires not applied(e) ensures applied(e) and value(group(e))\nend\n";
        let base = find_fp(&fp(src), "apply").clone();
        let e1 = super::rename_footprint(&base, "e", "e1");
        let e2 = super::rename_footprint(&base, "e", "e2");
        // Same group: the two events conflict on the group's value — causally ordered, not parallelisable.
        assert!(!commutes(&e1, &e2, &[("e1", "e2")]), "same-group events conflict on the group's value");
        // Different groups: independent -> commute.
        assert!(commutes(&e1, &e2, &[("e1", "e2"), ("group(e1)", "group(e2)")]),
            "different-group events commute");
    }

    #[test]
    fn anomaly_surface_clears_disjoint_actions_and_flags_write_skew() {
        // Actions on their own per-key state, distinct keys -> coordination-free by construction.
        let cf = "-- allium: 4\n\
            component Bank\n  entity Account\n\
            observable state balance(Account) : Number\n\
            action credit(a : Account, amt : Number) requires amt > 0 ensures balance(a) = old(balance(a)) + amt\n\
            action debit(a : Account, amt : Number) requires amt > 0 and balance(a) >= amt ensures balance(a) = old(balance(a)) - amt\nend\n";
        let r = super::anomaly_surface(&crate::parser::parse(cf).module, cf);
        assert!(r.coordination_free, "same-key credit/debit need only per-key ordering: {:?}", r.conflicts);

        // Each go_off reads another doctor's on_call and writes its own — a cross-key read/write both ways ->
        // write skew, even for distinct doctors — and it touches the state `coverage` reads, so it puts
        // `coverage` at risk (the invariant-confluence bridge).
        let ws = "-- allium: 4\n\
            component OnCall\n  entity Doctor\n\
            observable state on_call(Doctor) : bool\n  given other(Doctor) : Doctor\n\
            invariant coverage means some d : Doctor :: on_call(d)\n\
            action go_off(d : Doctor) requires on_call(other(d)) ensures not on_call(d)\nend\n";
        let r = super::anomaly_surface(&crate::parser::parse(ws).module, ws);
        assert!(!r.coordination_free);
        assert!(
            r.conflicts.iter().any(|c| c.write_skew
                && c.anti_dependency.contains(&"on_call".to_string())
                && c.affects.contains(&"coverage".to_string())),
            "go_off can write-skew on on_call and put coverage at risk: {:?}",
            r.conflicts
        );
    }

    // #37: a rely-conditioned invariant `X assuming Y means B` is the effective invariant `Y implies B` —
    // B is required only where the rely Y holds. It holds where the unconditional B does not.
    const RELY_BASE: &str = "-- allium: 4\n\
        component Recodable\n  entity Room\n\
        observable state entered(Room) : bool\n  observable state authorised(Room) : bool\n\
        observable state no_intervening : bool\n\
        invariant safe_entry {COND}means every r : Room :: entered(r) implies authorised(r)\n\
        init every r : Room :: not entered(r)\n\
        action enter(r : Room) requires no_intervening ensures entered(r) and authorised(r)\n\
        action rekey ensures not no_intervening\n\
        action enter_stale(r : Room) requires not no_intervening ensures entered(r)\nend\n";

    #[test]
    fn pretty_replaces_placeholder_only_as_a_whole_token() {
        use super::pretty;
        // standalone representative -> e/f
        assert_eq!(pretty("status(_e) and rank(_f)"), "status(e) and rank(f)");
        assert_eq!(pretty("_e=T, _f=F"), "e=T, f=F");
        // never a substring of a real identifier
        assert_eq!(pretty("can break invariant `safe_entry`"), "can break invariant `safe_entry`");
        assert_eq!(pretty("is_empty and no_error"), "is_empty and no_error");
    }

    #[test]
    fn rely_conditioned_invariant_holds_under_its_rely() {
        let fixed = RELY_BASE.replace("{COND}", "assuming no_intervening ");
        assert!(!any(&fixed, "can break invariant"), "the rely-conditioned invariant holds: {:?}", msgs(&fixed));
    }

    #[test]
    fn unconditional_version_of_the_same_invariant_breaks() {
        let bug = RELY_BASE.replace("{COND}", "");
        assert!(
            any(&bug, "`enter_stale`") && any(&bug, "can break invariant `safe_entry`"),
            "without the rely, enter_stale breaks it: {:?}",
            msgs(&bug)
        );
    }

    #[test]
    fn malformed_content_is_loud() {
        // A predicate that does not parse is an ERROR, not a soft warning: analysis would otherwise
        // run against a body that constrains nothing and report a meaningless green.
        let dangling = "-- allium: 4\ncomponent C\n  entity A\n  observable state x(A) : bool\n  invariant i means every a : A :: x(a) and\nend\n";
        assert!(errs(dangling).iter().any(|m| m.contains("does not parse")), "malformed predicate must be an error: {:?}", errs(dangling));
        // A repeated `requires` is a loud error (the second guard was previously dropped silently).
        let two_req = "-- allium: 4\ncomponent C\n  entity A\n  observable state r(A) : bool\n  observable state s(A) : bool\n  observable state d(A) : bool\n  action go(a : A)\n    requires r(a)\n    requires s(a)\n    ensures d(a)\nend\n";
        assert!(errs(two_req).iter().any(|m| m.contains("single `requires`")), "repeated requires must be an error: {:?}", errs(two_req));
        // Stray input at an item boundary (after an entity line, so no preceding raw read swallows it)
        // is reported, not silently swallowed as a phantom bodyless given.
        let stray = "-- allium: 4\ncomponent C\n  entity A\n  gibberish\n  entity B\nend\n";
        assert!(errs(stray).iter().any(|m| m.contains("unexpected input")), "stray item must be reported: {:?}", errs(stray));
        // Arbitrary text absorbed into a type span is an error (types are validated, not free text).
        let bad_type = "-- allium: 4\ncomponent C\n  entity A\n  observable state x(A) : bool frobnicate\n  invariant i means every a : A :: x(a)\nend\n";
        assert!(errs(bad_type).iter().any(|m| m.contains("type of `x`")), "junk in a type must be an error: {:?}", errs(bad_type));
        // An unknown glyph is surfaced, not silently dropped by the lexer.
        let glyph = "-- allium: 4\ncomponent C\n  entity A\n  observable state x(A) : bo@ol\n  invariant i means every a : A :: x(a)\nend\n";
        assert!(!errs(glyph).is_empty(), "an unknown glyph must be reported: {:?}", errs(glyph));
    }

    /// Every distinct diagnostic (by code, span, severity, message) that `analyse` returns for `src`,
    /// paired with how many times it occurs — for asserting nothing comes back twice.
    fn dup_counts(src: &str) -> Vec<(String, usize)> {
        let mut counts: std::collections::HashMap<(Option<&str>, usize, usize, u8, String), usize> =
            std::collections::HashMap::new();
        for d in analyse(src).diagnostics {
            *counts.entry((d.code, d.span.start, d.span.end, d.severity as u8, d.message.clone())).or_insert(0) += 1;
        }
        counts.into_iter().filter(|(_, n)| *n > 1).map(|((_, _, _, _, m), n)| (m, n)).collect()
    }

    #[test]
    fn contract_refusal_supersedes_raw_invariant_break() {
        // demo14 shape. A consumer that `satisfies` a contract declares each obligation as an invariant to
        // earn entailment, so an action that breaks it is reported by BOTH the preservation pass ("can break
        // invariant `keep_ok`") and the contract pass ("does not preserve expectation `keep_ok`"): the same
        // finding, twice. Keep the richer contract message; the raw duplicate must be dropped.
        let src = "-- allium: 4\ncontract V\n  entity I\n  observable state settles(I) : bool\n  observable state ok(I) : bool\n  expects keep_ok means settles(i) implies ok(i)\nend\ncomponent C satisfies (v : V)\n  entity I\n  observable state settles(I) : bool\n  observable state ok(I) : bool\n  invariant keep_ok means settles(i) implies ok(i)\n  action go(i : I)\n    ensures settles(i)\nend\n";
        assert!(any(src, "does not preserve expectation `keep_ok`"), "the contract refusal must remain: {:?}", msgs(src));
        assert!(!any(src, "can break invariant `keep_ok`"), "the raw invariant-break duplicate must be superseded: {:?}", msgs(src));
        // The supersession is scoped to contract-satisfying components: a plain component with the same
        // invariant break, no `satisfies`, still gets the raw diagnostic (nothing else reports it there).
        let plain = "-- allium: 4\ncomponent P\n  entity I\n  observable state settles(I) : bool\n  observable state ok(I) : bool\n  invariant keep_ok means settles(i) implies ok(i)\n  action go(i : I)\n    ensures settles(i)\nend\n";
        assert!(any(plain, "can break invariant `keep_ok`"), "a non-contract break must still be reported: {:?}", msgs(plain));
    }

    #[test]
    fn analyse_returns_no_duplicate_diagnostics() {
        // No pass may surface a byte-identical finding twice. Guard the demo14-shaped cross-module case
        // (two obligations broken by one action) and an ordinary arithmetic spec, where a name checked under
        // two tiers, or a pass run over both the raw and the observable-augmented module, could otherwise
        // repeat itself.
        let cross = "-- allium: 4\ncontract V\n  entity I\n  observable state settles(I) : bool\n  observable state ok(I) : bool\n  observable state safe(I) : bool\n  expects keep_ok means settles(i) implies ok(i)\n  expects keep_safe means settles(i) implies safe(i)\nend\ncomponent C satisfies (v : V)\n  entity I\n  observable state settles(I) : bool\n  observable state ok(I) : bool\n  observable state safe(I) : bool\n  invariant keep_ok means settles(i) implies ok(i)\n  invariant keep_safe means settles(i) implies safe(i)\n  action go(i : I)\n    ensures settles(i)\nend\n";
        let arith = "-- allium: 4\ncomponent B\n  entity L\n  observable state balance(L) : Money\n  invariant nn means balance(l) >= 0\n  action withdraw(l : L, amt : Money)\n    requires amt > 0\n    ensures balance(l) = old(balance(l)) - amt\nend\n";
        for src in [cross, arith] {
            let dupes = dup_counts(src);
            assert!(dupes.is_empty(), "analyse returned duplicate diagnostics: {dupes:?}");
        }
    }

    #[test]
    fn at_previous_step_invariant_parses_and_is_checked() {
        // Grammar gap from the v3->v4 sweep: `X at previous` (the two-state step-invariant surface, ratified
        // 2026-08-06) was rejected. It now parses as the postfix spelling of `old(X)` AND is genuinely
        // preservation-checked: an action that decreases the value breaks a monotone step invariant, one
        // that increases does not (so it is not merely accepted-then-dropped — no illusory green).
        let src = "-- allium: 4\ncomponent T\n  entity A\n  observable state bal(A) : Number\n  invariant mono means every a : A :: bal(a) at previous <= bal(a)\n  action grow(a : A) ensures bal(a) = old(bal(a)) + 1\n  action shrink(a : A) ensures bal(a) = old(bal(a)) - 1\nend\n";
        assert!(!errs(src).iter().any(|m| m.contains("does not parse")), "`at previous` must parse: {:?}", errs(src));
        assert!(any(src, "`shrink` in `T` can break arithmetic invariant `mono`"), "a decreasing action must break the monotone step invariant: {:?}", msgs(src));
        assert!(!any(src, "`grow` in `T` can break arithmetic invariant `mono`"), "an increasing action must not break it: {:?}", msgs(src));
    }

    #[test]
    fn when_clause_least_fixpoint_desugars_to_or() {
        // Grammar gap from the v3->v4 sweep (zen descendant, mst reaches): the ratified P2 least-fixpoint
        // rule form `means when <r1> when <r2>` errored `malformed-given`. It now parses as the disjunction
        // of its rules — byte-identical analysis to the plain `means r1 or r2` form.
        let when_form = "-- allium: 4\ncomponent G\n  entity N\n  observable state edge(N, N) : bool\n  given reaches(a : N, b : N) means\n      when edge(a, b)\n      when some z : N :: edge(a, z) and reaches(z, b)\n  invariant i means every a : N :: every b : N :: reaches(a, b) implies reaches(a, b)\nend\n";
        let or_form = "-- allium: 4\ncomponent G\n  entity N\n  observable state edge(N, N) : bool\n  given reaches(a : N, b : N) means edge(a, b) or (some z : N :: edge(a, z) and reaches(z, b))\n  invariant i means every a : N :: every b : N :: reaches(a, b) implies reaches(a, b)\nend\n";
        assert!(errs(when_form).is_empty(), "when-clause form must parse clean: {:?}", errs(when_form));
        let mut w = msgs(when_form);
        let mut o = msgs(or_form);
        w.sort();
        o.sort();
        assert_eq!(w, o, "when-clause form must analyse identically to the `or` form");
    }

    #[test]
    fn recursive_means_does_not_overflow_the_stack() {
        // A recursive `means` (the least-fixpoint over relations — zen's `descendant`, a reachability
        // relation) used to inline into itself forever and overflow the stack (SIGABRT). The guarded
        // inliner leaves a self-reference opaque, so analyse returns normally rather than aborting.
        let src = "-- allium: 4\ncomponent G\n  entity N\n  observable state edge(N, N) : bool\n  given reaches(a : N, b : N) means edge(a, b) or (some z : N :: edge(a, z) and reaches(z, b))\n  invariant i means every a : N :: every b : N :: reaches(a, b) implies reaches(a, b)\nend\n";
        let _ = msgs(src); // before the fix this aborted the test process; now it returns
    }

    #[test]
    fn namespaced_sort_as_value_type_parses() {
        // A namespaced imported sort in the VALUE-TYPE position (`rank(Node) : Order/Item`) must parse, like
        // a dotted type — it was falsely rejected as malformed-type (the `/` split). Entity-valued
        // observables over an imported sort are part of the parameterised-module capability.
        let src = "-- allium: 4\ncomponent C\n  entity Node\n  observable state rank(Node) : Order/Item\n  invariant t means every n : Node :: rank(n) = rank(n)\nend\n";
        assert!(!errs(src).iter().any(|m| m.contains("does not parse")), "a namespaced value-type must parse: {:?}", errs(src));
        // dotted types still parse (regression).
        let dotted = "-- allium: 4\ncomponent C\n  entity A\n  observable state amt(A) : Cur.Amount\n  invariant t means every a : A :: amt(a) = amt(a)\nend\n";
        assert!(!errs(dotted).iter().any(|m| m.contains("does not parse")), "dotted types must still parse: {:?}", errs(dotted));
    }

    #[test]
    fn namespaced_sort_in_state_domain_is_one_param() {
        // Resolver gap from the v3->v4 sweep (toy-consensus, paxos): `state vote(Q/Node, Value)` split the
        // namespaced sort `Q/Node` into two params (Q, Node) so the domain resolved to `Q` and was reported
        // undeclared. It must be captured as ONE namespaced sort.
        let src = "-- allium: 4\ncomponent C\n  entity Value\n  observable state vote(Q/Node, Value) : bool\nend\n";
        let m = crate::parse(src).module;
        let st = m.decls[0]
            .items
            .iter()
            .find(|it| it.kind == crate::ast::ItemKind::State && it.name.as_deref() == Some("vote"))
            .expect("vote state");
        assert_eq!(st.params, vec!["Q/Node".to_string(), "Value".to_string()], "the namespaced sort stays one param");
    }

    #[test]
    fn establish_assuming_except_when_clauses_parse() {
        // Grammar gap from the v3->v4 sweep (kafka durability): `establish` only had `by <witness>`; the
        // ratified P4 `assuming <rely>` and `except when <residual>` clauses were rejected. They now parse
        // (in any order) and are captured on the item; a bare `establish … by …` still parses.
        let src = "-- allium: 4\ncomponent R\n  entity B\n  observable state isr(B) : bool\n  observable state caught_up(B) : bool\n  given ready means some b : B :: isr(b) and caught_up(b)\n  guarantee no_loss means ready\n  establish no_loss\n    assuming some b : B :: isr(b)\n    by ready\n    except when no b : B :: isr(b) and caught_up(b)\nend\n";
        assert!(errs(src).is_empty(), "establish with assuming/by/except must parse clean: {:?}", errs(src));
        let m = crate::parse(src).module;
        let est = m.decls[0].items.iter().find(|it| it.kind == crate::ast::ItemKind::Establish).expect("an establish item");
        assert!(est.assuming.is_some(), "the assuming clause is captured");
        assert!(est.residual.is_some(), "the except-when residual is captured");
        assert_eq!(est.witnesses, vec!["ready".to_string()], "the by-witness is captured");
    }

    #[test]
    fn count_aggregate_binder_parses() {
        // Grammar gap from the v3->v4 sweep: `count(x : T :: pred)` was a reserved keyword but only
        // sum/total were dispatched, so a quorum-via-count (zen) failed to parse. It now parses (desugared
        // to a 0/1 indicator sum), in the real zen quorum shape comparing two counts.
        let src = "-- allium: 4\ncomponent T\n  entity Node\n  observable state votes(Node) : bool\n  observable state config(Node) : bool\n  given has_quorum means count(x : Node :: votes(x) and config(x)) * 2 > count(x : Node :: config(x))\n  invariant q means has_quorum\nend\n";
        assert!(!errs(src).iter().any(|m| m.contains("does not parse") || m.contains("count")), "count aggregate must parse: {:?}", errs(src));
        // And in an invariant directly.
        let inv = "-- allium: 4\ncomponent T\n  entity Node\n  observable state up(Node) : bool\n  invariant q means count(x : Node :: up(x)) >= 1\nend\n";
        assert!(!errs(inv).iter().any(|m| m.contains("does not parse")), "count in an invariant must parse: {:?}", errs(inv));
    }

    #[test]
    fn three_entity_relational_is_flagged_not_silent() {
        // A 3+-entity relational invariant is beyond the two-entity fragment the checker discharges. It must
        // be reported NOT-preservation-checked (not a silent green) when an action can disturb the state it
        // mentions — otherwise a clean result would be illusory assurance.
        let disturbed = "-- allium: 4\ncomponent T\n  entity N\n  observable state r(N, N) : bool\n  invariant transitive means every a : N :: every b : N :: every c : N :: (r(a,b) and r(b,c)) implies r(a,c)\n  action link(a : N, b : N) ensures r(a, b)\nend\n";
        assert!(any(disturbed, "relational invariant `transitive` in `T` is NOT preservation-checked"), "a 3-entity invariant an action disturbs must be flagged unchecked: {:?}", msgs(disturbed));
        // But a 3+-entity invariant over inputs no action writes is an assumption, not a preservation risk: quiet.
        let inputs = "-- allium: 4\ncomponent T\n  entity N\n  observable state r(N, N) : bool\n  observable state x(N) : bool\n  invariant transitive means every a : N :: every b : N :: every c : N :: (r(a,b) and r(b,c)) implies r(a,c)\n  action flip(n : N) ensures x(n)\nend\n";
        assert!(!any(inputs, "`transitive` in `T` is NOT preservation-checked"), "an input-only 3-entity invariant should not be flagged: {:?}", msgs(inputs));
    }

    #[test]
    fn free_input_note_is_debug_and_scoped() {
        // An observable no action writes and `init` doesn't constrain is a free environmental input — noted
        // at DEBUG severity (hidden by default at the CLI; shown with --min-severity debug), and never a
        // problem (it can't gate). A written observable gets no such note.
        let src = "-- allium: 4\ncomponent C\n  entity B\n  observable state settles(B) : bool\n  observable state paid(B) : bool\n  invariant i means settles(b) implies paid(b)\n  action settle(b : B) requires paid(b) ensures settles(b)\nend\n";
        let ds = analyse(src).diagnostics;
        let fi: Vec<_> = ds.iter().filter(|d| d.code == Some("free-input")).collect();
        assert!(fi.iter().any(|d| d.message.contains("`paid`")), "paid is a free input: {:?}", msgs(src));
        assert!(!fi.iter().any(|d| d.message.contains("`settles`")), "settles is written by `settle`, not a free input");
        assert!(fi.iter().all(|d| matches!(d.severity, crate::diagnostic::Severity::Debug)), "free-input notes must be debug severity");
        assert!(fi.iter().all(|d| !d.is_problem()), "debug notes never gate the exit code");
    }

    #[test]
    fn prevent_by_citation_parses_and_is_recorded() {
        // Grammar gap from the v3->v4 sweep: `prevent <fault> by <invariant-list>` used to error `found by`.
        // It must now parse, and the cited invariants ride in the Prevent item's `cited` field (the fault
        // stays in `witnesses`), without over-claiming a discharge.
        let src = "-- allium: 4\ncomponent T\n  entity P\n  observable state loc(P) : { ncs | cs }\n  invariant mutex means every i : P :: every j : P :: (loc(i) = cs and loc(j) = cs) implies i = j\n  fault both_in_cs(i : P, j : P) means loc(i) = cs and loc(j) = cs\n  prevent both_in_cs by mutex\nend\n";
        assert!(!errs(src).iter().any(|m| m.contains("found `by`")), "prevent-by must parse (no `found by` error): {:?}", errs(src));
        let m = crate::parse(src).module;
        let prev = m.decls[0].items.iter().find(|it| it.kind == crate::ast::ItemKind::Prevent).expect("a prevent item");
        assert_eq!(prev.witnesses, vec!["both_in_cs".to_string()], "the fault stays in witnesses");
        assert_eq!(prev.cited, vec!["mutex".to_string()], "the cited invariant is recorded");
        // A bare `prevent` (no `by`) still parses and leaves `cited` empty.
        let bare = "-- allium: 4\ncomponent T\n  entity P\n  observable state loc(P) : { ncs | cs }\n  fault both_in_cs(i : P, j : P) means loc(i) = cs and loc(j) = cs\n  prevent both_in_cs\nend\n";
        let mb = crate::parse(bare).module;
        let pb = mb.decls[0].items.iter().find(|it| it.kind == crate::ast::ItemKind::Prevent).expect("a prevent item");
        assert!(pb.cited.is_empty(), "bare prevent has no citation");
    }

    #[test]
    fn inline_lifecycle_markers_desugar_to_init_and_terminal() {
        // `{ initial fresh | checked | terminal done }` must behave exactly like a separate
        // `init means pc = fresh` + `terminal pc = done`: fresh is the start (not flagged unreachable),
        // done is terminal (not flagged stuck), and a two-step withdraw's overdraft is still caught.
        let marked = "-- allium: 4\ncomponent Bank\n  entity Acct\n  entity W\n  observable state balance(Acct) : Number\n  observable state amount(W) : Number\n  observable state pc(W) : { initial fresh | checked | terminal done }\n  invariant nn means balance(a) >= 0\n  action check(w : W, a : Acct)\n    requires pc(w) = fresh and amount(w) <= balance(a)\n    ensures pc(w) = checked\n  action withdraw(w : W, a : Acct)\n    requires pc(w) = checked\n    ensures pc(w) = done and balance(a) = old(balance(a)) - amount(w)\nend\n";
        assert!(any(marked, "can break arithmetic invariant `nn`"), "the overdraft must still be caught: {:?}", msgs(marked));
        assert!(!any(marked, "unreachable"), "the `initial` marker must make `fresh` reachable: {:?}", msgs(marked));
        assert!(!any(marked, "stuck"), "the `terminal` marker must mark `done` terminal: {:?}", msgs(marked));
        // The parser of the marker itself: an ordinary enum and a non-enum are left untouched.
        assert_eq!(super::parse_lifecycle_enum("{ open | closed }"), None);
        assert_eq!(super::parse_lifecycle_enum("Number"), None);
        let (clean, init, term) = super::parse_lifecycle_enum("{ initial fresh | checked | terminal done }").unwrap();
        assert_eq!(clean, "{ fresh | checked | done }");
        assert_eq!(init, Some("fresh".to_string()));
        assert_eq!(term, vec!["done".to_string()]);
    }

    #[test]
    fn multi_entity_action_is_preservation_checked() {
        // Regression: the boolean preservation pass used to skip EVERY action touching more than one
        // entity, silently passing it. A single-entity invariant (paid implies reserved) must be checked
        // even when the action also touches another entity, as long as no observable is shared across them.
        let bad = "-- allium: 4\ncomponent M\n  entity B\n  entity E\n  observable state sold(E) : Number\n  observable state reserved(B) : bool\n  observable state paid(B) : bool\n  invariant paid_needs_seat means paid(b) implies reserved(b)\n  action bad_pay(b : B, e : E)\n    ensures paid(b) and sold(e) = old(sold(e)) + 1\nend\n";
        assert!(any(bad, "can break invariant `paid_needs_seat`"), "a multi-entity action that breaks a single-entity invariant must be caught: {:?}", msgs(bad));
        // Same action but establishing reserved too -> genuinely preserving -> clean, no false alarm.
        let good = "-- allium: 4\ncomponent M\n  entity B\n  entity E\n  observable state sold(E) : Number\n  observable state reserved(B) : bool\n  observable state paid(B) : bool\n  invariant paid_needs_seat means paid(b) implies reserved(b)\n  action pay(b : B, e : E)\n    ensures paid(b) and reserved(b) and sold(e) = old(sold(e)) + 1\nend\n";
        assert!(!any(good, "can break invariant `paid_needs_seat`"), "a preserving multi-entity action must be clean: {:?}", msgs(good));
    }

    #[test]
    fn valid_type_shapes_still_parse() {
        // The strict type check must accept every real type form: bare, dotted, set/enum literal, and
        // the parametric money type. Regression against over-tightening.
        let ok = "-- allium: 4\ncomponent C\n  entity A\n  observable state a(A) : bool\n  observable state b(A) : Cur.Amount\n  observable state c(A) : Money(gbp)\n  observable state d(A) : set { Pending | Done }\n  observable state e(A) : { open | closed }\n  invariant i means every x : A :: a(x)\nend\n";
        assert!(!errs(ok).iter().any(|m| m.contains("does not parse")), "valid types must not be flagged: {:?}", errs(ok));
    }

    #[test]
    fn arith_preservation_treats_action_params_as_free_vars() {
        // A caller-chosen numeric parameter can drive a bound past its limit; preservation must catch
        // an unguarded parametric effect and clear the guarded one. Without this, a naturally-modelled
        // `repay(l, amount)` escapes the balance-floor check entirely.
        let bad = "-- allium: 4\ncomponent C\n  entity L\n  observable state balance(L) : Money\n  invariant nn means balance(l) >= 0\n  action withdraw(l : L, amt : Money)\n    requires amt > 0\n    ensures balance(l) = old(balance(l)) - amt\nend\n";
        assert!(any(bad, "can break arithmetic invariant `nn`"), "unguarded param effect must be caught: {:?}", msgs(bad));
        let ok = "-- allium: 4\ncomponent C\n  entity L\n  observable state balance(L) : Money\n  invariant nn means balance(l) >= 0\n  action withdraw(l : L, amt : Money)\n    requires amt > 0 and amt <= balance(l)\n    ensures balance(l) = old(balance(l)) - amt\nend\n";
        assert!(!any(ok, "can break arithmetic invariant `nn`"), "guarded param effect must be clean: {:?}", msgs(ok));
    }

    const HDR: &str = "-- allium: 4\ncomponent R\n  entity T\n  observable state a(T) : bool\n  observable state b(T) : bool\n  observable state c(T) : bool\n";

    #[test]
    fn fault_restating_an_invariant_is_flagged() {
        // fault `bad` = a ∧ ¬b is exactly ¬(a ⟹ b), the complement of invariant `good`.
        let src = format!("{HDR}  invariant good means a(t) implies b(t)\n  fault bad means a(t) and not b(t)\nend\n");
        assert!(any(&src, "restates invariant `good`"), "expected restatement warning, got: {:?}", msgs(&src));
    }

    #[test]
    fn fault_distinct_from_invariant_is_not_flagged() {
        // fault `bad` = a ∧ ¬c is NOT the complement of invariant `good` = a ⟹ b.
        let src = format!("{HDR}  invariant good means a(t) implies b(t)\n  fault bad means a(t) and not c(t)\nend\n");
        assert!(!any(&src, "restates invariant"), "unexpected restatement warning: {:?}", msgs(&src));
    }

    #[test]
    fn objective_and_budget_parse() {
        let obj = format!("{HDR}  action act\n    ensures a(t)\n  objective a(t) within deadline\n    measure b(t) decreasing\nend\n");
        assert!(!any(&obj, "expected"), "objective should parse cleanly: {:?}", msgs(&obj));
        let bud = "-- allium: 4\ncomponent Api\n  observable state responded : bool\n  budget latency p95 <= 100ms over 1d\nend\n";
        assert!(!any(bud, "expected"), "budget should parse cleanly: {:?}", msgs(bud));
    }

    #[test]
    fn ceiling_without_floor_is_flagged() {
        // A component that acts and constrains but states no objective is vacuously satisfiable.
        let src = format!("{HDR}  invariant safe means a(t) implies b(t)\n  action act\n    ensures a(t)\nend\n");
        assert!(any(&src, "does nothing"), "expected anti-vacuity warning, got: {:?}", msgs(&src));
    }

    #[test]
    fn objective_disposition_is_reported_honestly() {
        // measure present -> dischargeable, not-yet-verified
        let m = format!("{HDR}  observable state n : Number\n  action act\n    ensures a(t)\n  objective a(t) within d\n    measure n decreasing\nend\n");
        assert!(any(&m, "can be discharged at design time") && any(&m, "has not verified it yet"), "{:?}", msgs(&m));
        // no measure -> monitored
        let mon = format!("{HDR}  action act\n    ensures a(t)\n  objective a(t) within d\nend\n");
        assert!(any(&mon, "gives no measure"), "{:?}", msgs(&mon));
        // no bound -> malformed
        let nb = format!("{HDR}  action act\n    ensures a(t)\n  objective a(t)\nend\n");
        assert!(any(&nb, "has no `within"), "{:?}", msgs(&nb));
        // measure not numeric -> malformed
        let bad = format!("{HDR}  action act\n    ensures a(t)\n  objective a(t) within d\n    measure b(t) decreasing\nend\n");
        assert!(any(&bad, "not a declared numeric observable"), "{:?}", msgs(&bad));
    }

    #[test]
    fn an_objective_supplies_the_floor() {
        // The same component with an objective is no longer flagged.
        let src = format!("{HDR}  invariant safe means a(t) implies b(t)\n  action act\n    ensures a(t)\n  objective a(t) within deadline\nend\n");
        assert!(!any(&src, "does nothing"), "objective should suppress the warning: {:?}", msgs(&src));
    }

    #[test]
    fn use_without_alias_is_an_error() {
        // Namespaced-imports decision: every `use` requires an alias.
        let src = "-- allium: 4\nuse \"lib.allium\"\ncomponent C\n  entity E\n  observable state a(E) : bool\nend\n";
        assert!(any(src, "requires an alias"), "expected mandatory-alias error, got: {:?}", msgs(src));
    }

    const KLIB: &str = "-- allium: 4\ncontract KafkaAtLeastOnce\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  guarantee apply_needs_dedup means applied(e) implies deduped(e)\nend\n";

    fn kafka_imports() -> crate::arith::Imports {
        // Mirror the CLI resolver: imported contracts keyed under the alias.
        let mut imports = crate::arith::Imports::default();
        imports
            .contracts
            .extend(super::extract_contracts(KLIB).into_iter().map(|(k, v)| (format!("kafka/{k}"), v)));
        imports
    }

    #[test]
    fn qualified_import_reference_resolves() {
        let src = "-- allium: 4\ncomponent W satisfies (k : kafka/KafkaAtLeastOnce)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\nend\n";
        let m = crate::parse(src).module;
        let ds: Vec<String> = super::refinement(&m, src, &kafka_imports()).into_iter().map(|d| d.message).collect();
        assert!(ds.iter().any(|m| m.contains("SATISFIES contract `kafka/KafkaAtLeastOnce`")), "{ds:?}");
    }

    #[test]
    fn unqualified_import_reference_is_flagged_with_suggestion() {
        let src = "-- allium: 4\ncomponent W satisfies (k : KafkaAtLeastOnce)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\nend\n";
        let m = crate::parse(src).module;
        let ds: Vec<String> = super::refinement(&m, src, &kafka_imports()).into_iter().map(|d| d.message).collect();
        assert!(
            ds.iter().any(|m| m.contains("unqualified") && m.contains("kafka/KafkaAtLeastOnce")),
            "expected an unqualified-reference suggestion, got: {ds:?}"
        );
    }

    #[test]
    fn satisfies_requires_action_preserves_promise() {
        // Increment 1, the key case. `Sneaky` declares the contract's promise as an invariant (so the pure
        // entailment check is satisfied), but its `apply` action establishes `applied` without `deduped`,
        // stepping from a good state to one that violates the promise. Behavioural satisfaction must REFUSE
        // it, naming the action, and must NOT emit the bare SATISFIES.
        let src = "-- allium: 4\ncomponent Sneaky satisfies (k : kafka/KafkaAtLeastOnce)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\n  action apply(e : Event)\n    ensures applied(e)\nend\n";
        let m = crate::parse(src).module;
        let ds: Vec<String> = super::refinement(&m, src, &kafka_imports()).into_iter().map(|d| d.message).collect();
        assert!(
            ds.iter().any(|x| x.contains("does NOT satisfy") && x.contains("apply_needs_dedup") && x.contains("action `apply`")),
            "the action-violated promise must be refused, naming `apply`: {ds:?}"
        );
        assert!(!ds.iter().any(|x| x.contains("SATISFIES contract")), "must not certify SATISFIES: {ds:?}");
    }

    #[test]
    fn satisfies_when_actions_preserve_promise() {
        // The consumer's `apply` establishes BOTH applied and deduped, so no action can step to a state
        // violating `applied => deduped`. Behaviour preserves the promise: SATISFIES.
        let src = "-- allium: 4\ncomponent Good satisfies (k : kafka/KafkaAtLeastOnce)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\n  action apply(e : Event)\n    ensures applied(e) and deduped(e)\nend\n";
        let m = crate::parse(src).module;
        let ds: Vec<String> = super::refinement(&m, src, &kafka_imports()).into_iter().map(|d| d.message).collect();
        assert!(
            ds.iter().any(|x| x.contains("SATISFIES contract `kafka/KafkaAtLeastOnce`") && x.contains("every action preserves them")),
            "a promise-preserving machine must SATISFY: {ds:?}"
        );
        assert!(!ds.iter().any(|x| x.contains("does NOT satisfy")), "no refusal expected: {ds:?}");
    }

    #[test]
    fn satisfies_no_actions_still_entailment() {
        // Backward compatibility: a consumer with NO actions whose invariants entail the promise still
        // passes on entailment alone (nothing to check for preservation).
        let src = "-- allium: 4\ncomponent Decl satisfies (k : kafka/KafkaAtLeastOnce)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\nend\n";
        let m = crate::parse(src).module;
        let ds: Vec<String> = super::refinement(&m, src, &kafka_imports()).into_iter().map(|d| d.message).collect();
        assert!(
            ds.iter().any(|x| x.contains("SATISFIES contract `kafka/KafkaAtLeastOnce`")),
            "an actionless entailing consumer must still SATISFY: {ds:?}"
        );
    }

    #[test]
    fn expects_obligation_must_be_preserved_by_actions() {
        // `expects` names the consumer-obligation direction. A local contract's `expects dedup` is an
        // obligation the consumer must behaviourally uphold: its `apply` action establishes `applied`
        // without `deduped`, stepping to a state that violates it. Must be REFUSED, naming the action,
        // and worded as an "expectation".
        let src = "-- allium: 4\ncontract Dedup\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  expects dedup means applied(e) implies deduped(e)\nend\ncomponent Sneaky satisfies (c : Dedup)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\n  action apply(e : Event)\n    ensures applied(e)\nend\n";
        assert!(
            any(src, "does NOT satisfy") && any(src, "action `apply`") && any(src, "expectation `dedup`"),
            "the action-violated expectation must be refused, naming `apply` and the expectation: {:?}",
            msgs(src)
        );
        assert!(!any(src, "SATISFIES contract `Dedup`"), "must not certify SATISFIES: {:?}", msgs(src));
    }

    #[test]
    fn expects_obligation_satisfied_when_preserved() {
        // A consumer whose `apply` establishes BOTH applied and deduped preserves the contract's `expects`
        // obligation, so it SATISFIES.
        let src = "-- allium: 4\ncontract Dedup\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  expects dedup means applied(e) implies deduped(e)\nend\ncomponent Good satisfies (c : Dedup)\n  entity Event\n  observable state applied(Event) : bool\n  observable state deduped(Event) : bool\n  invariant apply_needs_dedup means applied(e) implies deduped(e)\n  action apply(e : Event)\n    ensures applied(e) and deduped(e)\nend\n";
        assert!(any(src, "SATISFIES contract `Dedup`"), "an expectation-preserving machine must SATISFY: {:?}", msgs(src));
        assert!(!any(src, "does NOT satisfy"), "no refusal expected: {:?}", msgs(src));
    }

    #[test]
    fn expects_is_not_a_provision_for_rely() {
        // `expects` is an obligation, not a provision. A consumer that `rely`s on a property which only the
        // contract's `expects` (not its guarantee) would supply must NOT have that rely discharged — the
        // expects is never pooled into `rely_discharge`'s provisions. The contract carries a real guarantee
        // too, so rely_discharge runs; the rely leans only on the expects-only property.
        let src = "-- allium: 4\ncontract Lib\n  entity Event\n  observable state ordered(Event) : bool\n  observable state fresh(Event) : bool\n  guarantee is_ordered means ordered(e)\n  expects consumer_fresh means fresh(e)\nend\ncomponent Consumer\n  entity Event\n  observable state fresh(Event) : bool\n  rely needs_fresh means fresh(e)\nend\n";
        // No message may say `needs_fresh` is DISCHARGED: the only thing that would supply `fresh` is the
        // contract's `expects`, and expects is never pooled as a provision.
        assert!(
            !msgs(src).iter().any(|m| m.contains("needs_fresh") && m.contains("DISCHARGED")),
            "a rely met only by a contract's `expects` must not be discharged: {:?}",
            msgs(src)
        );
    }

    #[test]
    fn boolean_rely_is_a_pre_hypothesis_and_reported_conditional() {
        // Decision 2, slice 2: a boolean/enum rely enters the boolean preservation VC as a pre-state
        // hypothesis, so an invariant preserved only under it (here vacuous under `not p`) is not
        // false-flagged; the verdict is reported conditional; dropping the rely re-exposes the break.
        let with = "-- allium: 4\ncomponent C\n  entity E\n  observable state p(E) : Boolean\n  observable state q(E) : Boolean\n  rely env_not_p means every e :: not p(e)\n  invariant q_when_p means every e :: p(e) implies q(e)\n  action clear_q\n    ensures not q(e)\nend\n";
        assert!(!any(with, "can break"), "the rely must be assumed as a pre-hypothesis: {:?}", msgs(with));
        assert!(any(with, "conditional on assumed rely(s): env_not_p"), "the assumed rely must be reported: {:?}", msgs(with));
        let without = with.lines().filter(|l| !l.contains("rely env_not_p")).collect::<Vec<_>>().join("\n");
        assert!(any(&without, "can break invariant `q_when_p`"), "without the rely the break must show: {:?}", msgs(&without));
    }

    #[test]
    fn preservation_flags_missing_guard_and_clears_guarded_action() {
        // An action that writes `captured` with no guard can break `captured => authed`.
        let bad = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  action capture\n    ensures captured(t)\n  invariant no_cap_without_auth means captured(t) implies authed(t)\nend\n";
        assert!(any(bad, "can break invariant `no_cap_without_auth`"), "{:?}", msgs(bad));
        assert!(any(bad, "action `capture`"), "{:?}", msgs(bad));
        // Adding the guard `requires authed(t)` makes it safe: no preservation finding.
        let good = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  action capture\n    requires authed(t)\n    ensures captured(t)\n  invariant no_cap_without_auth means captured(t) implies authed(t)\nend\n";
        assert!(!any(good, "can break"), "{:?}", msgs(good));
    }

    #[test]
    fn enum_membership_guard_is_expanded_and_checked() {
        // `role in {user,admin} implies active` is a guarded safety invariant. It must be preservation-
        // checked (not silently skipped), and the set literal must expand to real enum tags — a stray
        // brace element (`admin }`) would float free of the exactly-one axiom and false-alarm the guard-off
        // case.
        let hdr = "-- allium: 4\ncomponent C\n  entity X\n  observable state role(X) : { guest | user | admin }\n  observable state active(X) : Boolean\n  init means role(x) = guest and active(x) = false\n  invariant privileged means role(x) in { user, admin } implies active(x)\n";
        // promote into the set without activating breaks it.
        let bad = format!("{hdr}  action promote\n    ensures role(x) = admin\nend\n");
        assert!(any(&bad, "can break invariant `privileged`"), "in-guard break must be caught: {:?}", msgs(&bad));
        // demote out of the set turns the guard off — no false break.
        let good = format!("{hdr}  action demote\n    ensures role(x) = guest\nend\n");
        assert!(!any(&good, "can break"), "guard-off must not false-alarm: {:?}", msgs(&good));
    }

    #[test]
    fn boolean_literal_true_is_a_constant_not_a_free_atom() {
        // `ensures logged(x) = true` must set logged true. Previously `true` was encoded as a free
        // SAT atom, so the solver could pick `true = false` and manufacture a spurious break of a
        // guarded invariant. The action records the fault, so it PRESERVES `fail => logged`.
        let src = "-- allium: 4\ncomponent C\n  entity X\n  observable state outcome(X) : { pass | fail }\n  observable state logged(X) : Boolean\n  invariant note means outcome(x) = fail implies logged(x)\n  action record\n    requires outcome(x) = fail\n    ensures logged(x) = true\nend\n";
        assert!(!any(src, "can break"), "`= true` must not manufacture a break: {:?}", msgs(src));
    }

    #[test]
    fn multiple_ensures_clauses_read_as_their_conjunction() {
        // Separate `ensures` lines are the conjunction of their clauses. A balanced transfer written as
        // three lines must verify PRESERVED — the same as the `and`-joined form — with no parse error.
        let multi = "-- allium: 4\ncomponent Book\n  entity Acct\n  observable state bal(Acct) : Money\n  observable state total : Money\n  invariant conserved means total = sum a :: bal(a)\n  action transfer\n    ensures bal(a) = old(bal(a)) - 100\n    ensures bal(b) = old(bal(b)) + 100\n    ensures total = old(total)\nend\n";
        assert!(!any(multi, "takes a single `ensures` clause"), "multi-ensures must be accepted: {:?}", msgs(multi));
        assert!(any(multi, "is PRESERVED"), "balanced multi-line transfer must be PRESERVED: {:?}", msgs(multi));
        // Every clause participates: a break in the SECOND clause is caught (would be missed if dropped).
        let broken = "-- allium: 4\ncomponent C\n  entity X\n  observable state a(X) : Money\n  observable state b(X) : Money\n  invariant nn means b(x) >= 0\n  action act\n    ensures a(x) = old(a(x)) + 1\n    ensures b(x) = old(b(x)) - 1000000\nend\n";
        assert!(any(broken, "can break arithmetic invariant `nn`"), "the second clause must be checked: {:?}", msgs(broken));
    }

    #[test]
    fn preservation_suggests_the_weakest_guard() {
        let bad = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  action capture\n    ensures captured(t)\n  invariant no_cap_without_auth means captured(t) implies authed(t)\nend\n";
        assert!(any(bad, "requires authed(e)"), "should suggest the weakest guard: {:?}", msgs(bad));
    }

    #[test]
    fn init_and_preservation_prove_inductive() {
        // init establishes the invariant AND the guarded action preserves it -> a full inductive proof.
        let src = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  init means not authed(t) and not captured(t)\n  action capture\n    requires authed(t)\n    ensures captured(t)\n  invariant no_cap means captured(t) implies authed(t)\nend\n";
        assert!(any(src, "is INDUCTIVE"), "{:?}", msgs(src));
        assert!(!any(src, "can break"), "{:?}", msgs(src));
        assert!(!any(src, "does not establish"), "{:?}", msgs(src));
    }

    #[test]
    fn preservation_handles_quantified_invariant_with_mismatched_var() {
        // `every p :: ...` invariant (var p) against an action written over t: normalisation unifies them.
        let bad = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  action capture\n    ensures captured(t)\n  invariant no_cap means every p :: captured(p) implies authed(p)\nend\n";
        assert!(any(bad, "can break invariant `no_cap`"), "{:?}", msgs(bad));
        let good = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  init means not authed(t) and not captured(t)\n  action capture\n    requires authed(t)\n    ensures captured(t)\n  invariant no_cap means every p :: captured(p) implies authed(p)\nend\n";
        assert!(any(good, "is INDUCTIVE"), "{:?}", msgs(good));
        assert!(!any(good, "can break"), "{:?}", msgs(good));
    }

    #[test]
    fn preservation_uses_the_invariant_conjunction() {
        // `ship_needs_paid` (shipped => paid) is NOT inductive alone: `ship` sets shipped from a paid=F
        // state. But `always_paid` forbids paid=F, so together they are inductive. No break must be
        // reported, and both must be certified inductive.
        let src = "-- allium: 4\ncomponent Order\n  entity O\n  observable state paid(O) : bool\n  observable state shipped(O) : bool\n  init means paid(o) and not shipped(o)\n  action ship\n    ensures shipped(o)\n  invariant always_paid means paid(o)\n  invariant ship_needs_paid means shipped(o) implies paid(o)\nend\n";
        assert!(!any(src, "can break"), "conjunction should exclude the bad pre-state: {:?}", msgs(src));
        assert!(any(src, "`ship_needs_paid` in `Order` is INDUCTIVE"), "{:?}", msgs(src));
    }

    #[test]
    fn bmc_finds_a_minimal_reachable_counterexample_trace() {
        // capture with no auth guard: BMC reaches the violation in one step (init -> capture).
        let bad = "-- allium: 4\ncomponent Pay\n  entity P\n  observable state authed(P) : bool\n  observable state captured(P) : bool\n  init means not authed(p) and not captured(p)\n  action authorize\n    requires not authed(p)\n    ensures authed(p)\n  action capture\n    ensures captured(p)\n  invariant no_cap means captured(p) implies authed(p)\nend\n";
        assert!(any(bad, "REACHABLY VIOLATED"), "{:?}", msgs(bad));
        assert!(any(bad, "1 step"), "should be a one-step trace: {:?}", msgs(bad));
    }

    #[test]
    fn k_induction_proves_a_non_one_inductive_but_safe_invariant() {
        // `r implies p` is safe but not 1-inductive: `setr` breaks it from p=F,q=T, which is unreachable
        // (q is only set by `advance`, which requires p). No helper invariant is declared, so conjunction-
        // strengthening cannot prove it — only 2-induction (one step back forces p=T). The 1-step break
        // must be suppressed and replaced by the k-induction safety proof; no reachable counterexample.
        let src = "-- allium: 4\ncomponent Staged\n  entity S\n  observable state p(S) : bool\n  observable state q(S) : bool\n  observable state r(S) : bool\n  init means not p(s) and not q(s) and not r(s)\n  action start\n    requires not p(s)\n    ensures p(s)\n  action advance\n    requires p(s) and not q(s)\n    ensures q(s)\n  action setr\n    requires q(s) and not r(s)\n    ensures r(s)\n  invariant r_implies_p means r(s) implies p(s)\nend\n";
        assert!(any(src, "SAFE (proved by 2-induction)"), "{:?}", msgs(src));
        assert!(!any(src, "can break invariant `r_implies_p`"), "the 1-step break must be superseded: {:?}", msgs(src));
        assert!(!any(src, "REACHABLY VIOLATED"), "no reachable counterexample exists: {:?}", msgs(src));
    }

    #[test]
    fn relational_preservation_catches_uniqueness_break() {
        // "at most one active": an unguarded acquire that sets `active` can make two distinct holders both
        // active, violating the relation. A deactivating action cannot, and an unrelated write cannot.
        let bad = "-- allium: 4\ncomponent L\n  entity H\n  observable state active(H) : bool\n  action acquire\n    ensures active(h)\n  invariant at_most_one means every a :: every b :: (active(a) and active(b)) implies a = b\nend\n";
        assert!(any(bad, "can break relational invariant `at_most_one`"), "{:?}", msgs(bad));
        let release = "-- allium: 4\ncomponent L\n  entity H\n  observable state active(H) : bool\n  action release\n    requires active(h)\n    ensures not active(h)\n  invariant at_most_one means every a :: every b :: (active(a) and active(b)) implies a = b\nend\n";
        assert!(!any(release, "can break relational"), "deactivation cannot break at-most-one: {:?}", msgs(release));
    }

    #[test]
    fn refinement_entailment_check() {
        // The detailed component's two invariants (settle->cash, cash->funded) entail the contract's
        // promise (settled->funded); dropping the second breaks refinement.
        let ok = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state funded(T) : bool\n  invariant a means settled(t) implies cash(t)\n  invariant b means cash(t) implies funded(t)\nend\n";
        assert!(any(ok, "`Impl` SATISFIES contract `Settle`"), "{:?}", msgs(ok));
        let bad = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state funded(T) : bool\n  invariant a means settled(t) implies cash(t)\nend\n";
        assert!(any(bad, "does NOT satisfy contract `Settle`"), "{:?}", msgs(bad));
    }

    #[test]
    fn refinement_boolean_tier_grounds_quantified_invariants() {
        // A boolean promise must entail identically whether the consumer writes its invariant in the
        // bare free-variable form or the natural quantified `every p :: ...` form. Regression for the
        // validation finding: the quantified form previously failed to entail a promise the bare form
        // discharged. Soundness: a quantified invariant with the WRONG consequent must still NOT entail.
        let quant_ok = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  invariant a means every t : T :: settled(t) implies funded(t)\nend\n";
        assert!(any(quant_ok, "`Impl` SATISFIES contract `Settle`"), "quantified invariant must entail like the bare form: {:?}", msgs(quant_ok));
        let quant_bad = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state funded(T) : bool\n  invariant a means every t : T :: settled(t) implies cash(t)\nend\n";
        assert!(any(quant_bad, "does NOT satisfy contract `Settle`"), "grounding must not manufacture entailment from the wrong consequent: {:?}", msgs(quant_bad));
    }

    #[test]
    fn refinement_reveals_obligation_and_fix() {
        // A failing `satisfies` must REVEAL the promise's predicate, the vocabulary it is over, and a
        // structural fix, not just name the promise — so a consumer that cannot read the contract's
        // source can still model the obligation. Vocabulary gap: consumer lacks `funded`.
        let vocab_gap = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  invariant a means settled(t) implies cash(t)\nend\n";
        let m = msgs(vocab_gap);
        assert!(m.iter().any(|s| s.contains("Obligation: `settled(t) implies funded(t)`")), "reveals predicate: {m:?}");
        assert!(m.iter().any(|s| s.contains("over funded, settled")), "reveals vocabulary: {m:?}");
        assert!(m.iter().any(|s| s.contains("does not model: funded")), "names the missing observable: {m:?}");
        assert!(m.iter().any(|s| s.contains("given funded means")), "suggests the given-mapping fix: {m:?}");
        // Logical gap: consumer models both names but its invariant does not force the promise.
        let logic_gap = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sif means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state funded(T) : bool\n  invariant a means settled(t) implies cash(t)\nend\n";
        assert!(msgs(logic_gap).iter().any(|s| s.contains("models these names but its invariants do not force")), "logical-gap hint: {:?}", msgs(logic_gap));
    }

    #[test]
    fn refinement_across_vocabularies_via_given_mapping() {
        // The abstract `funded` is bridged to detail terms by a `given` definition (no new construct);
        // refinement inlines it, so the layers may use different words. Dropping a leg breaks it.
        let ok = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sf means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state sec(T) : bool\n  given funded(t) means cash(t) and sec(t)\n  invariant a means settled(t) implies cash(t)\n  invariant b means settled(t) implies sec(t)\nend\n";
        assert!(any(ok, "`Impl` SATISFIES contract `Settle`"), "{:?}", msgs(ok));
        let bad = "-- allium: 4\ncontract Settle\n  entity T\n  observable state settled(T) : bool\n  observable state funded(T) : bool\n  guarantee sf means settled(t) implies funded(t)\nend\ncomponent Impl satisfies (s : Settle)\n  entity T\n  observable state settled(T) : bool\n  observable state cash(T) : bool\n  observable state sec(T) : bool\n  given funded(t) means cash(t) and sec(t)\n  invariant a means settled(t) implies cash(t)\nend\n";
        assert!(any(bad, "does NOT satisfy contract `Settle`"), "{:?}", msgs(bad));
    }

    #[test]
    fn refinement_assume_guarantee_via_rely() {
        // Service delivers `ok` only ASSUMING the environment keeps it `up` (a rely). With the rely it
        // satisfies the contract, and the verdict states the assumption; without it, `ok` is not entailed.
        let ok = "-- allium: 4\ncontract Avail\n  entity R\n  observable state ok(R) : bool\n  guarantee dok means ok(r)\nend\ncomponent Svc satisfies (a : Avail)\n  entity R\n  observable state up(R) : bool\n  observable state ok(R) : bool\n  rely env_up means up(r)\n  invariant okwhenup means up(r) implies ok(r)\nend\n";
        assert!(any(ok, "`Svc` SATISFIES contract `Avail`"), "{:?}", msgs(ok));
        assert!(any(ok, "Assuming its rely-conditions (env_up)"), "verdict must state the assumption: {:?}", msgs(ok));
        let bad = "-- allium: 4\ncontract Avail\n  entity R\n  observable state ok(R) : bool\n  guarantee dok means ok(r)\nend\ncomponent Svc satisfies (a : Avail)\n  entity R\n  observable state up(R) : bool\n  observable state ok(R) : bool\n  invariant okwhenup means up(r) implies ok(r)\nend\n";
        assert!(any(bad, "does NOT satisfy contract `Avail`"), "without the rely, ok is not entailed: {:?}", msgs(bad));
    }

    #[test]
    fn rely_discharged_by_library_guarantee() {
        // Decision 2's deferred compositional discharge (the dual of `satisfies`): a consumer's `rely` is
        // BACKED when a library guarantee entails it, and flagged when no guarantee provides it.
        let backed = "-- allium: 4\ncontract KafkaGuarantees\n  entity M\n  observable state consumed(M) : bool\n  observable state in_order(M) : bool\n  guarantee ordered means consumed(m) implies in_order(m)\nend\ncomponent C\n  entity M\n  observable state consumed(M) : bool\n  observable state in_order(M) : bool\n  rely needs_order means consumed(m) implies in_order(m)\nend\n";
        assert!(any(backed, "rely `needs_order` in `C` is DISCHARGED by a library guarantee in scope"), "a rely a library guarantees must be discharged: {:?}", msgs(backed));
        // A rely on a property no guarantee provides (exactly-once vs Kafka's at-least-once) is flagged.
        let unbacked = "-- allium: 4\ncontract KafkaGuarantees\n  entity M\n  observable state consumed(M) : bool\n  observable state in_order(M) : bool\n  observable state unique(M) : bool\n  guarantee ordered means consumed(m) implies in_order(m)\nend\ncomponent C\n  entity M\n  observable state consumed(M) : bool\n  observable state unique(M) : bool\n  rely needs_exactly_once means consumed(m) implies unique(m)\nend\n";
        assert!(any(unbacked, "rely `needs_exactly_once` in `C` is NOT discharged by any library guarantee in scope"), "a rely no guarantee provides must be flagged: {:?}", msgs(unbacked));
        // An ARITHMETIC rely is discharged by a numeric library guarantee (via the LRA entailment).
        let arith = "-- allium: 4\ncontract Store\n  entity U\n  observable state committed(U) : bool\n  observable state bal(U) : Money\n  guarantee nn means committed(u) implies bal(u) >= 0\nend\ncomponent R\n  entity U\n  observable state committed(U) : bool\n  observable state bal(U) : Money\n  rely relies_nn means committed(u) implies bal(u) >= 0\nend\n";
        assert!(any(arith, "rely `relies_nn` in `R` is DISCHARGED by a library guarantee in scope"), "an arithmetic rely a numeric guarantee entails must be discharged: {:?}", msgs(arith));
    }

    #[test]
    fn refinement_arithmetic_entailment_via_lra() {
        // Contract promises net >= 0; the component defines net = assets - liabilities and asserts
        // assets >= liabilities. The simplex proves the promise entailed; dropping coverage breaks it.
        let ok = "-- allium: 4\ncontract Solvent\n  entity A\n  observable state net(A) : Money\n  guarantee nn means every a :: net(a) >= 0\nend\ncomponent Impl satisfies (s : Solvent)\n  entity A\n  observable state assets(A) : Money\n  observable state liabilities(A) : Money\n  observable state net(A) : Money\n  invariant d means every a :: net(a) = assets(a) - liabilities(a)\n  invariant c means every a :: assets(a) >= liabilities(a)\nend\n";
        assert!(any(ok, "`Impl` SATISFIES contract `Solvent`"), "{:?}", msgs(ok));
        let bad = "-- allium: 4\ncontract Solvent\n  entity A\n  observable state net(A) : Money\n  guarantee nn means every a :: net(a) >= 0\nend\ncomponent Impl satisfies (s : Solvent)\n  entity A\n  observable state assets(A) : Money\n  observable state liabilities(A) : Money\n  observable state net(A) : Money\n  invariant d means every a :: net(a) = assets(a) - liabilities(a)\nend\n";
        assert!(any(bad, "does NOT satisfy contract `Solvent`"), "{:?}", msgs(bad));
    }

    #[test]
    fn refinement_state_guarded_promise() {
        // A guarded promise `active => balance >= 0`: a component whose bound under the same guard is
        // stronger (>= 100) or unconditional (>= 100) satisfies it; a weaker guarded bound (>= -50) does not.
        let c = "-- allium: 4\ncontract Solvent\n  entity A\n  observable state active(A) : bool\n  observable state balance(A) : Money\n  guarantee solvent means active(a) implies balance(a) >= 0\nend\n";
        let strong = format!("{c}component Account satisfies (s : Solvent)\n  entity A\n  observable state active(A) : bool\n  observable state balance(A) : Money\n  invariant strong means active(a) implies balance(a) >= 100\nend\n");
        assert!(any(&strong, "`Account` SATISFIES contract `Solvent`"), "{:?}", msgs(&strong));
        let uncond = format!("{c}component Account satisfies (s : Solvent)\n  entity A\n  observable state active(A) : bool\n  observable state balance(A) : Money\n  invariant always means balance(a) >= 100\nend\n");
        assert!(any(&uncond, "`Account` SATISFIES contract `Solvent`"), "{:?}", msgs(&uncond));
        let weak = format!("{c}component Account satisfies (s : Solvent)\n  entity A\n  observable state active(A) : bool\n  observable state balance(A) : Money\n  invariant weak means active(a) implies balance(a) >= 0 - 50\nend\n");
        assert!(any(&weak, "does NOT satisfy contract `Solvent`"), "{:?}", msgs(&weak));
    }

    #[test]
    fn tier_report_classifies_each_invariant_transparently() {
        // A boolean invariant, a linear-arithmetic one, and a nonlinear one (rate x balance). The coverage
        // report must place the first two at their tiers and name the third as not-statically-checked with
        // its reason — no silent skip.
        let src = "-- allium: 4\ncomponent C\n  entity P\n  observable state paid(P) : bool\n  observable state settled(P) : bool\n  observable state bal(P) : Money\n  observable state amt(P) : Money\n  observable state rate(P) : Rate\n  observable state interest(P) : Money\n  invariant flag_ok means every p :: settled(p) implies paid(p)\n  invariant sum_ok means every p :: bal(p) = amt(p)\n  invariant int_ok means every p :: interest(p) = rate(p) * bal(p)\nend\n";
        let cov = msgs(src).into_iter().find(|m| m.starts_with("Checked ")).unwrap();
        assert!(cov.contains("Boolean tier: flag_ok"), "{cov}");
        assert!(cov.contains("Linear-arithmetic tier: sum_ok"), "{cov}");
        assert!(cov.contains("int_ok (a product of two unknowns"), "{cov}");
        assert!(cov.contains("use `monitor`"), "{cov}");
    }

    #[test]
    fn mixed_arith_bool_checked_via_contrapositive() {
        // A numeric threshold guarding a boolean requirement (`notional > 1000000 implies has_lei`) is now
        // CHECKED via the sound contrapositive rewrite (`not has_lei implies notional <= 1M`). A violating
        // action must be caught, and the coverage note must tier it as checked (linear-arithmetic), NOT list
        // it as not-statically-checked.
        let mixed = "-- allium: 4\ncomponent R\n  entity T\n  observable state notional : Money\n  observable state has_lei : bool\n  invariant large_needs_lei means notional > 1000000 implies has_lei = true\n  action book_large_no_lei\n    ensures notional = 2000000 and has_lei = false\nend\n";
        assert!(any(mixed, "`book_large_no_lei` in `R` can break"), "mixed rule violation must be caught: {:#?}", msgs(mixed));
        let cov = msgs(mixed).into_iter().find(|s| s.starts_with("Checked ")).unwrap();
        assert!(cov.contains("Linear-arithmetic tier: large_needs_lei"), "mixed rule must now be tiered as checked: {cov}");
        assert!(!cov.contains("Not checked statically"), "mixed rule is checked, not skipped: {cov}");

        // A COMPLIANT spec must not false-alarm.
        let ok = "-- allium: 4\ncomponent R\n  entity T\n  observable state notional : Money\n  observable state has_lei : bool\n  invariant large_needs_lei means notional > 1000000 implies has_lei = true\n  action book_large_with_lei\n    ensures notional = 2000000 and has_lei = true\nend\n";
        assert!(!any(ok, "can break"), "compliant mixed rule must not false-alarm: {:#?}", msgs(ok));

        // A pattern we cannot cleanly rewrite (compound arithmetic antecedent) must still be reported
        // honestly as not-statically-checked — never silently listed as covered.
        let compound = "-- allium: 4\ncomponent R\n  entity T\n  observable state a : Money\n  observable state b : Money\n  observable state flag : bool\n  invariant needs_flag means (a > 100 and b > 100) implies flag = true\nend\n";
        let cov3 = msgs(compound).into_iter().find(|m| m.starts_with("Checked ")).unwrap();
        assert!(cov3.contains("Not checked statically"), "un-rewritable compound mixed rule must stay honest: {cov3}");

        // The reverse direction (finite guard implying an arithmetic bound) stays checked as before.
        let guarded = "-- allium: 4\ncomponent A\n  entity X\n  observable state kind : { spot | swap }\n  observable state count : Number\n  invariant swap_nonneg means kind = swap implies count >= 0\nend\n";
        let cov2 = msgs(guarded).into_iter().find(|m| m.starts_with("Checked ")).unwrap();
        assert!(!cov2.contains("Not checked statically"), "enum-guard->arith must stay checked: {cov2}");
    }

    #[test]
    fn finality_transition_invariant() {
        // `old(settled) implies settled` (finality: never un-settle). An `unsettle` action breaks it; with
        // no such action it is INDUCTIVE. Crucially, init is NOT falsely reported as violating it (old at
        // init reads the current value), and BMC does not fabricate a violation from an idle step.
        let bad = "-- allium: 4\ncomponent L\n  entity T\n  observable state settled(T) : bool\n  init means not settled(t)\n  action settle\n    requires not settled(t)\n    ensures settled(t)\n  action unsettle\n    requires settled(t)\n    ensures not settled(t)\n  invariant finality means old(settled(t)) implies settled(t)\nend\n";
        assert!(any(bad, "`unsettle` in `L` can break invariant `finality`"), "{:?}", msgs(bad));
        assert!(!any(bad, "does not establish invariant `finality`"), "init must not falsely fail: {:?}", msgs(bad));
        let good = "-- allium: 4\ncomponent L\n  entity T\n  observable state settled(T) : bool\n  observable state logged(T) : bool\n  init means not settled(t) and not logged(t)\n  action settle\n    requires not settled(t)\n    ensures settled(t)\n  action log\n    ensures logged(t)\n  invariant finality means old(settled(t)) implies settled(t)\nend\n";
        assert!(any(good, "`finality` in `L` is INDUCTIVE"), "{:?}", msgs(good));
        assert!(!any(good, "can break"), "no false break from an idle step: {:?}", msgs(good));
        assert!(!any(good, "REACHABLY VIOLATED"), "BMC must not fabricate a transition-invariant trace: {:?}", msgs(good));
    }

    #[test]
    fn dead_action_detection() {
        // `deadact` requires `a and b`, but `b` is only ever set by `deadact` itself — so `b` is never
        // reachably true and the guard can never hold. It is dead code, and a live action is not flagged.
        let src = "-- allium: 4\ncomponent M\n  entity X\n  observable state a(X) : bool\n  observable state b(X) : bool\n  init means not a(x) and not b(x)\n  action seta\n    requires not a(x)\n    ensures a(x)\n  action deadact\n    requires a(x) and b(x)\n    ensures b(x)\nend\n";
        assert!(any(src, "`deadact` in `M` is never enabled"), "{:?}", msgs(src));
        assert!(!any(src, "`seta` in `M` is never enabled"), "live action must not be flagged: {:?}", msgs(src));
    }

    #[test]
    fn bmc_is_silent_when_no_violation_is_reachable() {
        // With the guard, the violating state is unreachable: BMC must find no counterexample.
        let good = "-- allium: 4\ncomponent Pay\n  entity P\n  observable state authed(P) : bool\n  observable state captured(P) : bool\n  init means not authed(p) and not captured(p)\n  action authorize\n    requires not authed(p)\n    ensures authed(p)\n  action capture\n    requires authed(p)\n    ensures captured(p)\n  invariant no_cap means captured(p) implies authed(p)\nend\n";
        assert!(!any(good, "REACHABLY VIOLATED"), "no counterexample should exist: {:?}", msgs(good));
    }

    #[test]
    fn init_that_violates_invariant_is_flagged() {
        // init leaves captured true but authed false: it already violates captured => authed.
        let src = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  init means captured(t) and not authed(t)\n  invariant no_cap means captured(t) implies authed(t)\nend\n";
        assert!(any(src, "`init` in `Pay` does not establish invariant `no_cap`"), "{:?}", msgs(src));
    }

    #[test]
    fn arithmetic_transition_invariant_monotone() {
        // `old(total) <= total` (a non-decreasing / append-only total). With `amt >= 0`, `record` (adds)
        // preserves it and `rollback` (subtracts) breaks it. The arithmetic preservation path handles the
        // two-state invariant via the same pre/post priming, soundly, with no init or BMC misfire.
        let src = "-- allium: 4\ncomponent Meter\n  entity M\n  observable state total(M) : Money\n  observable state amt(M) : Money\n  action record\n    requires amt(m) >= 0\n    ensures total(m) = old(total(m)) + amt(m)\n  action rollback\n    requires amt(m) >= 0\n    ensures total(m) = old(total(m)) - amt(m)\n  invariant monotone means old(total(m)) <= total(m)\nend\n";
        assert!(any(src, "`rollback` in `Meter` can break arithmetic invariant `monotone`"), "{:?}", msgs(src));
        assert!(!any(src, "`record` in `Meter` can break"), "adding a non-negative amount preserves it: {:?}", msgs(src));
    }

    #[test]
    fn arithmetic_preservation_catches_and_clears_via_lra() {
        // The LRA tier catches value-safety: unguarded withdraw can drive balance below zero.
        let bad = "-- allium: 4\ncomponent Bank\n  entity A\n  observable state bal(A) : Money\n  observable state amt(A) : Money\n  action withdraw\n    ensures bal(a) = old(bal(a)) - amt(a)\n  invariant non_negative means bal(a) >= 0\nend\n";
        assert!(any(bad, "can break arithmetic invariant `non_negative`"), "{:?}", msgs(bad));
        // Guarding it (requires amt <= bal) makes it safe — the simplex proves the post stays >= 0.
        let good = "-- allium: 4\ncomponent Bank\n  entity A\n  observable state bal(A) : Money\n  observable state amt(A) : Money\n  action withdraw\n    requires amt(a) <= bal(a)\n    ensures bal(a) = old(bal(a)) - amt(a)\n  invariant non_negative means bal(a) >= 0\nend\n";
        assert!(!any(good, "can break"), "{:?}", msgs(good));
    }

    #[test]
    fn boolean_preservation_ignores_arithmetic_invariants() {
        // The BOOLEAN preservation pass must stay silent on an arithmetic invariant (no opaque-atom
        // false alarm); the LRA pass owns it. Assert no *boolean* break message is emitted.
        let src = "-- allium: 4\ncomponent Bank\n  entity A\n  observable state bal(A) : Money\n  observable state amt(A) : Money\n  action withdraw\n    requires amt(a) <= bal(a)\n    ensures bal(a) = old(bal(a)) - amt(a)\n  invariant non_negative means bal(a) >= 0\nend\n";
        assert!(!any(src, "can break invariant"), "boolean pass should be silent: {:?}", msgs(src));
    }

    #[test]
    fn preservation_ignores_actions_that_write_unrelated_state() {
        // `authorize` writes `authed`, which cannot break `captured => authed` (it can only help).
        let src = "-- allium: 4\ncomponent Pay\n  entity Txn\n  observable state authed(Txn) : bool\n  observable state captured(Txn) : bool\n  action authorize\n    ensures authed(t)\n  invariant no_cap_without_auth means captured(t) implies authed(t)\nend\n";
        assert!(!any(src, "can break"), "{:?}", msgs(src));
    }

    #[test]
    fn consistency_flags_contradiction_with_minimal_core() {
        let src = format!(
            "{HDR}  invariant r1 means a(t) implies b(t)\n  invariant r2 means b(t) implies not c(t)\n  invariant r3 means a(t) and c(t)\n  invariant r4 means a(t) implies a(t)\nend\n"
        );
        assert!(any(&src, "is CONTRADICTORY"));
        // core is the three interacting rules, not the tautology r4
        let core = msgs(&src).into_iter().find(|m| m.contains("CONTRADICTORY")).unwrap();
        assert!(core.contains("r1") && core.contains("r2") && core.contains("r3"));
        assert!(!core.contains("r4"));
    }

    #[test]
    fn boolean_satisfiable_suppressed_when_arithmetic_overrules() {
        // Guarded floor-above-cap: boolean consistency (opaque) would say "jointly satisfiable",
        // but the arithmetic tier reports VACUOUSLY. The misleading boolean line must be dropped.
        let src = "-- allium: 4\ncomponent F\n  entity I\n  observable state fee(I) : Money\n  observable state on(I) : bool\n  invariant cap means every i :: on(i) implies fee(i) <= 10\n  invariant floor means every i :: on(i) implies fee(i) >= 20\nend\n";
        assert!(any(src, "VACUO"), "{:?}", msgs(src));
        assert!(!any(src, "jointly satisfiable"), "{:?}", msgs(src));
    }

    #[test]
    fn bmc_enum_witnesses_a_reachable_lifecycle_violation() {
        // A one-step reachable violation: `ship` from `created` reaches `shipped` without `paid`.
        let bad = "-- allium: 4\ncomponent Order\n  entity O\n  observable state status(O) : { created | paid | shipped }\n  init means status(o) = created\n  action pay\n    requires status(o) = created\n    ensures status(o) = paid\n  action ship\n    requires status(o) = created\n    ensures status(o) = shipped\n  invariant no_unpaid_ship means status(o) = shipped implies status(o) = paid\nend\n";
        assert!(any(bad, "`no_unpaid_ship` in `Order` is REACHABLY VIOLATED in 1 step(s): init -> ship"), "{:?}", msgs(bad));
    }

    #[test]
    fn bmc_enum_reports_the_shortest_trace() {
        // The only route to `bad` is a -> b -> bad; BFS must report the 2-step trace, not a longer one.
        let src = "-- allium: 4\ncomponent Flow\n  entity F\n  observable state s(F) : { a | b | bad }\n  init means s(f) = a\n  action t1\n    requires s(f) = a\n    ensures s(f) = b\n  action t2\n    requires s(f) = b\n    ensures s(f) = bad\n  invariant never_bad means s(f) <> bad\nend\n";
        assert!(any(src, "REACHABLY VIOLATED in 2 step(s): init -> t1 -> t2"), "{:?}", msgs(src));
    }

    #[test]
    fn bmc_enum_is_silent_on_a_safe_lifecycle() {
        // A monotone lifecycle with no reachable violation must produce no trace (no false counterexample).
        let good = "-- allium: 4\ncomponent Cyc\n  entity C\n  observable state status(C) : { partitioning | processing | delivering }\n  init means status(c) = partitioning\n  action partition\n    requires status(c) = partitioning\n    ensures status(c) = processing\n  action deliver\n    requires status(c) = processing\n    ensures status(c) = delivering\n  invariant deliver_after_process means status(c) = delivering implies status(c) <> partitioning\nend\n";
        assert!(!any(good, "REACHABLY VIOLATED"), "no reachable violation exists: {:?}", msgs(good));
        // The reachable graph closes (3 states), so the invariant is proven exactly, not just unwitnessed.
        assert!(any(good, "`deliver_after_process` in `Cyc` is PROVED SAFE"), "graph closes → exact proof: {:?}", msgs(good));
    }

    #[test]
    fn reserved_word_variant_tag_is_flagged() {
        // `no` is the negation quantifier: as a tag it silently breaks parsing, so name the collision.
        let bad = "-- allium: 4\ncomponent Eval\n  entity E\n  observable state ok(E) : { yes | no }\n  init means ok(e) = yes\nend\n";
        assert!(any(bad, "variant tag `no` of `ok` in `Eval` is a reserved word"), "{:?}", msgs(bad));
        // A tag set with no reserved words is clean.
        let good = "-- allium: 4\ncomponent Eval\n  entity E\n  observable state ok(E) : { good | bad }\n  init means ok(e) = good\nend\n";
        assert!(!any(good, "reserved word"), "clean tags must not be flagged: {:?}", msgs(good));
    }

    #[test]
    fn dead_enum_state_is_flagged_but_not_inputs() {
        // `archived` is declared but no init/action produces it -> flagged. `active`/`closed` are.
        let dead = "-- allium: 4\ncomponent D\n  entity O\n  observable state status(O) : { active | closed | archived }\n  init means status(o) = active\n  action close\n    requires status(o) = active\n    ensures status(o) = closed\n  terminal status(o) = closed\nend\n";
        assert!(any(dead, "enum value `archived` of `status` in `D` is never produced"), "{:?}", msgs(dead));
        assert!(!any(dead, "value `active`"), "init value not dead: {:?}", msgs(dead));
        // An enum INPUT (no action writes it) has all values valid — never flagged.
        let input = "-- allium: 4\ncomponent E\n  entity O\n  observable state mode(O) : { fast | slow }\n  observable state count(O) : Number\n  invariant m means mode(o) = fast implies count(o) >= 0\nend\n";
        assert!(!any(input, "dead lifecycle state"), "enum input not flagged: {:?}", msgs(input));
    }

    #[test]
    fn enum_terminal_proved_despite_arithmetic_init_and_invariant() {
        // A mixed spec: init pins both an enum state and a numeric one, and an arithmetic invariant is
        // present. The enum terminal must still be certified INDUCTIVE (init is projected to its enum part).
        let src = "-- allium: 4\ncomponent S\n  entity T\n  observable state phase(T) : { pending | settled }\n  observable state paid(T) : Money\n  observable state amount(T) : Money\n  init means phase(t) = pending and paid(t) = 0\n  invariant settled_paid means phase(t) = settled implies paid(t) >= amount(t)\n  action settle\n    requires phase(t) = pending\n    ensures phase(t) = settled and paid(t) = amount(t)\n  terminal phase(t) = settled\nend\n";
        assert!(any(src, "invariant `terminal[phase(t) = settled]` in `S` is INDUCTIVE"), "{:?}", msgs(src));
    }

    #[test]
    fn transitions_block_is_desugared_and_checked() {
        // The block desugars to edge-actions + a legality invariant + finality; it is no longer warned as
        // unmodelled, and the invariant AFTER it still parses (capture stopped at the next real item).
        let src = "-- allium: 4\ncomponent Node\n  entity I\n  observable state status(I) : { starting | running | dead }\n  init means status(i) = starting\n  transitions status(i)\n    starting -> running\n    running -> dead\n    terminal: dead\n  invariant sane means status(i) = dead implies status(i) <> starting\nend\n";
        assert!(!any(src, "not yet modelled"), "the block must now be modelled: {:?}", msgs(src));
        assert!(any(src, "invariant `sane`"), "the invariant after the block must still be analysed: {:?}", msgs(src));
        // A move that is not a declared edge (starting -> dead) breaks the generated legality invariant.
        let illegal = "-- allium: 4\ncomponent Node\n  entity I\n  observable state status(I) : { starting | running | dead }\n  transitions status\n    starting -> running\n    running -> dead\n  action jump\n    requires status(i) = starting\n    ensures status(i) = dead\nend\n";
        assert!(any(illegal, "can break invariant `status_transitions_legal`"), "an illegal transition must break legality: {:?}", msgs(illegal));
    }

    #[test]
    fn transitions_initial_and_edge_guards() {
        let hdr = "-- allium: 4\ncomponent Order\n  entity O\n  observable state status(O) : { created | paid | shipped | delivered }\n  observable state funds_cleared(O) : Boolean\n  transitions status\n    initial created\n    created -> paid\n    paid -> shipped when funds_cleared(e)\n    shipped -> delivered\n    terminal delivered\n";
        // `initial created` makes the start explicit — it must not read as dead, and init is established.
        let clean = format!("{hdr}end\n");
        assert!(!any(&clean, "never produced"), "initial must make the start reachable: {:?}", msgs(&clean));
        assert!(!any(&clean, "does not establish"), "{:?}", msgs(&clean));
        assert!(!any(&clean, "can break"), "{:?}", msgs(&clean));
        // A `when` guard is part of legality: shipping without funds_cleared breaks it; with it is clean.
        // Each guarded edge is now its OWN legality invariant, so shipping without the guard breaks the
        // precise `status_paid_shipped_legal` (not the combined enum legality).
        let bad = format!("{hdr}  action rush\n    requires status(o) = paid\n    ensures status(o) = shipped\nend\n");
        assert!(any(&bad, "can break invariant `status_paid_shipped_legal`"), "guard must be enforced: {:?}", msgs(&bad));
        let ok = format!("{hdr}  action ship\n    requires status(o) = paid and funds_cleared(o)\n    ensures status(o) = shipped\nend\n");
        assert!(!any(&ok, "can break"), "a guard-satisfying transition is legal: {:?}", msgs(&ok));
    }

    #[test]
    fn transitions_arithmetic_edge_guard_is_enforced() {
        // An arithmetic edge guard `closing -> closed when balance <= 0` must be enforced in legality: an
        // action closing without the bound breaks it, one that requires the bound does not, and an enum
        // non-edge is still caught (the arith guard no longer drops the whole legality).
        let hdr = "-- allium: 4\ncomponent Loan\n  entity L\n  observable state phase(L) : { open | closing | closed }\n  observable state balance(L) : Money\n  transitions phase\n    initial open\n    open -> closing\n    closing -> closed when balance(e) <= 0\n";
        let bad = format!("{hdr}  action force_close\n    requires phase(l) = closing\n    ensures phase(l) = closed\nend\n");
        assert!(any(&bad, "can break invariant `phase_closing_closed_legal`"), "arith guard must be enforced: {:?}", msgs(&bad));
        let ok = format!("{hdr}  action force_close\n    requires phase(l) = closing and balance(l) <= 0\n    ensures phase(l) = closed\nend\n");
        assert!(!any(&ok, "can break"), "a bound-satisfying close is legal: {:?}", msgs(&ok));
        // The enum non-edge open -> closed is still caught even though an arith-guarded edge exists.
        let skip = format!("{hdr}  action skip\n    requires phase(l) = open\n    ensures phase(l) = closed\nend\n");
        assert!(any(&skip, "can break invariant `phase_transitions_legal`"), "enum legality must survive alongside an arith guard: {:?}", msgs(&skip));
    }

    #[test]
    fn lifecycle_actions_are_not_a_case_split() {
        // A lifecycle's overlapping transitions (both fireable from `running`) are nondeterminism, not an
        // ambiguous classification: no disjointness/exhaustiveness verdict should be raised.
        let life = "-- allium: 4\ncomponent Node\n  entity I\n  observable state status(I) : { starting | running | dead }\n  init means status(i) = starting\n  action go\n    requires status(i) = starting\n    ensures status(i) = running\n  action drain\n    requires status(i) = running\n    ensures status(i) = dead\n  action die\n    requires status(i) = running\n    ensures status(i) = dead\nend\n";
        assert!(!any(life, "case-split"), "a lifecycle is not a case-split: {:?}", msgs(life));
        // RATIFIED 2026-09-19: even a decision-table-shaped ACTION set is no longer a case-split — the
        // action set is nondeterministic and partial by default. (Checking a genuine case-analysis needs a
        // function-by-cases/predicate-by-cases carrier, or the deferred opt-in determinism assertion.)
        let table = "-- allium: 4\ncomponent Rate\n  entity L\n  observable state tier(L) : Number\n  observable state rate(L) : Number\n  action low\n    requires tier(l) < 100\n    ensures rate(l) = 2\n  action high\n    requires tier(l) >= 100\n    ensures rate(l) = 5\nend\n";
        assert!(!any(table, "case-split"), "actions are not a case-split (ratified): {:?}", msgs(table));
        // A transition that ALSO updates arithmetic state (`settle` sets phase AND paid) is still a
        // lifecycle transition, not a case-split.
        let mixed = "-- allium: 4\ncomponent S\n  entity T\n  observable state phase(T) : { pending | settled | failed }\n  observable state paid(T) : Money\n  observable state amount(T) : Money\n  init means phase(t) = pending\n  action settle\n    requires phase(t) = pending\n    ensures phase(t) = settled and paid(t) = amount(t)\n  action fail\n    requires phase(t) = pending\n    ensures phase(t) = failed\nend\n";
        assert!(!any(mixed, "case-split"), "a transition with an arithmetic effect is not a case-split: {:?}", msgs(mixed));
    }

    #[test]
    fn numeric_key_relational_uniqueness_is_reported_unchecked() {
        // A 2-entity uniqueness over a numeric key is beyond the boolean relational fragment; its
        // preservation is unchecked and must be reported so, not silently implied covered.
        let numeric = "-- allium: 4\ncomponent Clerk\n  entity Copy\n  observable state prio(Copy) : Number\n  observable state reg(Copy) : bool\n  invariant unique_prio means every a :: every b :: reg(a) and reg(b) and a <> b implies prio(a) <> prio(b)\n  action register\n    ensures reg(a) and prio(a) = 5\nend\n";
        assert!(any(numeric, "relational invariant `unique_prio` in `Clerk` is NOT preservation-checked"), "{:?}", msgs(numeric));
        // A boolean relational uniqueness IS checked, so it must NOT carry the unchecked note.
        let boolean = "-- allium: 4\ncomponent C\n  entity X\n  observable state leader(X) : bool\n  invariant one means every a :: every b :: leader(a) and leader(b) implies a = b\n  action elect\n    ensures leader(a)\nend\n";
        assert!(!any(boolean, "NOT preservation-checked"), "boolean relational is checked: {:?}", msgs(boolean));
    }

    #[test]
    fn refinement_type_is_not_critiqued_as_unstated_assumption() {
        // A `where` refinement is a stated constraint, not a hidden assumption: the entailment probe must
        // not flag it as "relies on an unstated assumption".
        let src = "-- allium: 4\ncomponent Ev\n  entity E\n  observable state gap(E) : Number where gap(e) >= 1\n  observable state idx(E) : Number where idx(e) >= 0\nend\n";
        assert!(!any(src, "`refine[gap]` in `Ev` is NOT entailed"), "refinement is definitional: {:?}", msgs(src));
    }

    #[test]
    fn bmc_enum_handles_conditional_effects() {
        // A branching transition `phase = if ok = good then done else failed`: the branch is resolved
        // against the concrete state, so a `bad` init reaches `failed` and violates `never_failed`.
        let bad = "-- allium: 4\ncomponent Eval\n  entity E\n  observable state phase(E) : { pending | done | failed }\n  observable state ok(E) : { good | bad }\n  init means phase(e) = pending and ok(e) = bad\n  action run\n    requires phase(e) = pending\n    ensures phase(e) = if ok(e) = good then done else failed\n  invariant never_failed means phase(e) <> failed\nend\n";
        assert!(any(bad, "`never_failed` in `Eval` is REACHABLY VIOLATED in 1 step(s): init -> run"), "{:?}", msgs(bad));
        // The other branch (`good`) never reaches `failed`, and the graph closes: exact proof.
        let good = "-- allium: 4\ncomponent Eval\n  entity E\n  observable state phase(E) : { pending | done | failed }\n  observable state ok(E) : { good | bad }\n  init means phase(e) = pending and ok(e) = good\n  action run\n    requires phase(e) = pending\n    ensures phase(e) = if ok(e) = good then done else failed\n  invariant never_failed means phase(e) <> failed\nend\n";
        assert!(any(good, "`never_failed` in `Eval` is PROVED SAFE"), "good branch never fails: {:?}", msgs(good));
    }

    #[test]
    fn bmc_enum_does_not_prove_an_arithmetic_invariant() {
        // With a Money state present the decl leaves the enum-only fragment, so bmc_enum must not claim to
        // have proved the arithmetic invariant `pos` (arith_preservation owns it).
        let src = "-- allium: 4\ncomponent M\n  entity C\n  observable state status(C) : { open | closed }\n  observable state bal(C) : Money\n  init means status(c) = open\n  action shut\n    requires status(c) = open\n    ensures status(c) = closed\n  invariant pos means status(c) = closed implies bal(c) >= 0\nend\n";
        assert!(!any(src, "`pos` in `M` is PROVED SAFE"), "must not prove an arithmetic invariant: {:?}", msgs(src));
    }

    #[test]
    fn refinement_type_where_clause() {
        // `state balance : Money where balance(a) >= 0` pins the invariant to the type; an unguarded
        // withdraw that could go negative breaks it, a guarded one does not.
        let bad = "-- allium: 4\ncomponent Acct\n  entity A\n  observable state balance(A) : Money where balance(a) >= 0\n  observable state amt(A) : Money\n  action withdraw\n    ensures balance(a) = old(balance(a)) - amt(a)\nend\n";
        assert!(any(bad, "`withdraw` in `Acct` can break arithmetic invariant `refine[balance]`"), "{:?}", msgs(bad));
        let good = "-- allium: 4\ncomponent Acct\n  entity A\n  observable state balance(A) : Money where balance(a) >= 0\n  observable state amt(A) : Money\n  action withdraw\n    requires amt(a) >= 0 and amt(a) <= balance(a)\n    ensures balance(a) = old(balance(a)) - amt(a)\nend\n";
        assert!(!any(good, "can break arithmetic invariant `refine[balance]`"), "a guarded withdraw preserves it: {:?}", msgs(good));
    }

    #[test]
    fn stuck_state_detection_respects_terminal() {
        // `delivered` is reachable and no action leaves it: a stuck state — UNLESS declared `terminal`.
        let stuck = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\nend\n";
        assert!(any(stuck, "state `status(e) = delivered` in `O` is reachable but no action can fire"), "{:?}", msgs(stuck));
        let terminal = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\n  terminal status(x) = delivered\nend\n";
        assert!(!any(terminal, "stuck state"), "a declared terminal must not be flagged: {:?}", msgs(terminal));
    }

    #[test]
    fn variant_payload_field_guarded_access() {
        // A sum type `outcome : { success { outputs } | failure { error } }`. Reading `outputs` under the
        // `success` guard is well-formed; reading `error` without the `failure` guard is ill-formed.
        let src = "-- allium: 4\ncomponent H\n  entity E\n  observable state outcome(E) : { success { outputs : Number } | failure { error : Number } }\n  observable state done(E) : bool\n  invariant ok means outcome(e) = success implies outputs(e) >= 0\n  invariant bad means done(e) implies error(e) >= 0\nend\n";
        assert!(any(src, "field `error` is only present when `outcome(e) = failure`"), "{:?}", msgs(src));
        assert!(!any(src, "field `outputs`"), "guarded read must be well-formed: {:?}", msgs(src));
    }

    #[test]
    fn terminal_marker_desugars_to_finality() {
        // `terminal status = delivered` means the state is never left. Proven INDUCTIVE for a legal
        // machine; a `reopen` action that leaves it is caught.
        let ok = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\n  terminal status(x) = delivered\nend\n";
        assert!(any(ok, "`terminal[status(x) = delivered]` in `O` is INDUCTIVE"), "{:?}", msgs(ok));
        let bad = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\n  action reopen\n    requires status(x) = delivered\n    ensures status(x) = created\n  terminal status(x) = delivered\nend\n";
        assert!(any(bad, "`reopen` in `O` can break invariant `terminal[status(x) = delivered]`"), "{:?}", msgs(bad));
    }

    #[test]
    fn enum_state_lifecycle_preservation() {
        // A lifecycle over an ENUM status (not boolean flags). The finality invariant is proven INDUCTIVE
        // for a legal machine; a `reopen` action that regresses from `delivered` breaks it. The exactly-one
        // axiom makes `status = a` and `status = b` mutually exclusive, so preservation reasons over it.
        let ok = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\n  invariant fin means old(status(x) = delivered) implies status(x) = delivered\nend\n";
        assert!(any(ok, "`fin` in `O` is INDUCTIVE"), "{:?}", msgs(ok));
        assert!(any(ok, "Boolean tier: fin"), "enum invariant should be boolean tier: {:?}", msgs(ok));
        let bad = "-- allium: 4\ncomponent O\n  entity X\n  observable state status(X) : { created | paid | delivered }\n  init means status(x) = created\n  action pay\n    requires status(x) = created\n    ensures status(x) = paid\n  action deliver\n    requires status(x) = paid\n    ensures status(x) = delivered\n  action reopen\n    requires status(x) = delivered\n    ensures status(x) = created\n  invariant fin means old(status(x) = delivered) implies status(x) = delivered\nend\n";
        assert!(any(bad, "`reopen` in `O` can break invariant `fin`"), "{:?}", msgs(bad));
    }

    #[test]
    fn enum_state_exactly_one_value() {
        // An enum observable takes exactly one value, so `flag` forcing status to be both `created` and
        // `paid` is INFEASIBLE — before enum support, those were independent atoms and it looked feasible.
        let bad = "-- allium: 4\ncomponent C\n  entity O\n  observable state status(O) : { created | paid | shipped }\n  observable state flag(O) : bool\n  axiom a1 means flag(o) implies status(o) = created\n  axiom a2 means flag(o) implies status(o) = paid\n  requirement r means flag(o)\nend\n";
        assert!(any(bad, "requirement `r` in `C` is INFEASIBLE"), "{:?}", msgs(bad));
        // Forcing a single value is fine (feasible).
        let ok = "-- allium: 4\ncomponent C\n  entity O\n  observable state status(O) : { created | paid | shipped }\n  observable state flag(O) : bool\n  axiom a1 means flag(o) implies status(o) = created\n  requirement r means flag(o)\nend\n";
        assert!(any(ok, "requirement `r` in `C` is feasible"), "{:?}", msgs(ok));
    }

    #[test]
    fn consistency_accepts_satisfiable_rule_set() {
        let src = format!(
            "{HDR}  invariant r1 means a(t) implies b(t)\n  invariant r2 means b(t) implies not c(t)\n  invariant r3 means a(t) implies c(t)\nend\n"
        );
        assert!(any(&src, "jointly satisfiable"));
        assert!(!any(&src, "is CONTRADICTORY"));
    }

    #[test]
    fn feasibility_flags_infeasible_requirement_with_emergent_core() {
        // c requires b; d forbids b -> a report that is c-and-d is infeasible via a 2-rule
        // core, with no single axiom forbidding it.
        let src = format!(
            "{HDR}  axiom needs_b means c(t) implies b(t)\n  axiom forbids_b means a(t) implies not b(t)\n  requirement can_ship means c(t) and a(t)\n  requirement plain means b(t)\nend\n"
        );
        assert!(any(&src, "`can_ship`") && any(&src, "INFEASIBLE"));
        let bad = msgs(&src).into_iter().find(|m| m.contains("can_ship")).unwrap();
        assert!(bad.contains("needs_b") && bad.contains("forbids_b"));
        assert!(any(&src, "`plain`") && any(&src, "feasible under the contract"));
    }

    #[test]
    fn disjoint_actions_are_not_a_case_split() {
        // RATIFIED 2026-09-19: an action set — even with disjoint, exhaustive guards — is not a
        // case-analysis, so no case-split verdict (disjoint/exhaustive) is emitted for actions.
        let src = format!(
            "{HDR}  action x(t : T) requires a(t) ; ensures done(t)\n  action y(t : T) requires not a(t) ; ensures done(t)\nend\n"
        );
        assert!(!any(&src, "case-split"), "actions are not a case-split (ratified): {:?}", msgs(&src));
    }

    #[test]
    fn overlapping_partial_actions_are_not_flagged() {
        // RATIFIED 2026-09-19: overlapping guards are nondeterminism and gaps are partiality — expected
        // for an action set, not an ambiguous/incomplete case-split. No case-split verdict is emitted.
        let src = format!(
            "{HDR}  action x(t : T) requires a(t) ; ensures done(t)\n  action y(t : T) requires b(t) ; ensures done(t)\nend\n"
        );
        assert!(!any(&src, "case-split"), "overlapping/partial actions are not a case-split (ratified): {:?}", msgs(&src));
    }

    #[test]
    fn circular_reliance_two_node_cycle_is_flagged() {
        // W2: A's rely `p` is discharged by B's guarantee `p`, and B's rely `q` by A's guarantee `q`.
        // The reliance relation cycles A -> B -> A: neither guarantee is grounded. Must be flagged.
        let src = "-- allium: 4\n\
            component A\n  entity E\n  observable state p(E) : bool\n  observable state q(E) : bool\n  guarantee gA means every e :: q(e)\n  rely rA means every e :: p(e)\nend\n\
            component B\n  entity E\n  observable state p(E) : bool\n  observable state q(E) : bool\n  guarantee gB means every e :: p(e)\n  rely rB means every e :: q(e)\nend\n";
        assert!(
            analyse(src).diagnostics.iter().any(|d| d.code == Some("circular-reliance")),
            "genuine reliance cycle must be flagged: {:?}",
            msgs(src)
        );
        assert!(any(src, "circular reliance"), "message must name the circularity: {:?}", msgs(src));
    }

    #[test]
    fn circular_reliance_acyclic_chain_is_not_flagged() {
        // A relies on B (B's guarantee `p` discharges A's rely `p`); B relies on C (C's guarantee `q`
        // discharges B's rely `q`); C has no rely. The graph A -> B -> C is a DAG: no cycle, no flag.
        let src = "-- allium: 4\n\
            component A\n  entity E\n  observable state p(E) : bool\n  rely rA means every e :: p(e)\nend\n\
            component B\n  entity E\n  observable state p(E) : bool\n  observable state q(E) : bool\n  guarantee gB means every e :: p(e)\n  rely rB means every e :: q(e)\nend\n\
            component C\n  entity E\n  observable state q(E) : bool\n  guarantee gC means every e :: q(e)\nend\n";
        assert!(
            !analyse(src).diagnostics.iter().any(|d| d.code == Some("circular-reliance")),
            "an acyclic reliance chain must not be flagged: {:?}",
            msgs(src)
        );
    }

    #[test]
    fn circular_reliance_no_relies_never_false_alarms() {
        // No `rely` items anywhere: there is no reliance graph, so the pass must be silent. This is the
        // critical never-false-alarm guarantee — the tool's discipline.
        let src = "-- allium: 4\n\
            component A\n  entity E\n  observable state p(E) : bool\n  guarantee gA means every e :: p(e)\nend\n\
            component B\n  entity E\n  observable state q(E) : bool\n  guarantee gB means every e :: q(e)\nend\n";
        assert!(
            !analyse(src).diagnostics.iter().any(|d| d.code == Some("circular-reliance")),
            "a spec with no relies must never trigger circular-reliance: {:?}",
            msgs(src)
        );
    }

    // --- guarantee weakening across a baseline ------------------------------------------------------

    fn weakening_codes(new_src: &str, baseline_src: &str) -> Vec<Option<&'static str>> {
        super::guarantee_weakening_check(new_src, baseline_src)
            .into_iter()
            .map(|d| d.code)
            .collect()
    }
    fn weakening_msgs(new_src: &str, baseline_src: &str) -> Vec<String> {
        super::guarantee_weakening_check(new_src, baseline_src)
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn guarantee_weakened_is_flagged() {
        // Numeric (LRA path): baseline promises bal >= 10, new promises the weaker bal >= 5. new ⇏ old.
        let baseline = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 10\nend\n";
        let new = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 5\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("guarantee-weakened")), "numeric weakening must fire: {:?}", weakening_msgs(new, baseline));
        assert!(weakening_msgs(new, baseline).iter().any(|m| m.contains("Acct.floor")), "names decl.guarantee: {:?}", weakening_msgs(new, baseline));

        // Boolean variant: baseline promises (a implies b); new drops the antecedent to just `a` — which
        // does NOT entail `a implies b` (weaker in the b direction). new ⇏ old.
        let bl_bool = "-- allium: 4\ncomponent C\n  entity E\n  observable state a(E) : bool\n  observable state b(E) : bool\n  guarantee g means every e :: a(e) implies b(e)\nend\n";
        let nw_bool = "-- allium: 4\ncomponent C\n  entity E\n  observable state a(E) : bool\n  observable state b(E) : bool\n  guarantee g means every e :: a(e) or b(e)\nend\n";
        assert!(weakening_codes(nw_bool, bl_bool).contains(&Some("guarantee-weakened")), "boolean weakening must fire: {:?}", weakening_msgs(nw_bool, bl_bool));
    }

    #[test]
    fn guarantee_strengthened_is_not_flagged() {
        // Baseline bal >= 5, new bal >= 10 (strictly stronger): new ⊨ old, so no diagnostic.
        let baseline = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 5\nend\n";
        let new = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 10\nend\n";
        assert!(weakening_codes(new, baseline).is_empty(), "a strengthened guarantee must not be flagged: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn guarantee_unchanged_is_not_flagged() {
        let spec = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 10\nend\n";
        assert!(weakening_codes(spec, spec).is_empty(), "an unchanged guarantee must not be flagged: {:?}", weakening_msgs(spec, spec));
    }

    #[test]
    fn guarantee_removed_is_flagged() {
        // Baseline has guarantee `floor`; new omits it entirely (decl still present).
        let baseline = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  guarantee floor means every u :: bal(u) >= 10\nend\n";
        let new = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("guarantee-removed")), "a removed guarantee must fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("guarantee-weakened")), "removal is not weakening: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn guarantee_weakening_undecidable_does_not_false_alarm() {
        // A guarantee body outside the boolean and linear fragments (nonlinear multiplication) is UNDECIDED:
        // even though the two forms differ, we cannot prove weakening, so nothing is flagged. Soundness.
        let baseline = "-- allium: 4\ncomponent Q\n  entity U\n  observable state x(U) : Money\n  observable state y(U) : Money\n  guarantee g means every u :: x(u) * y(u) >= 100\nend\n";
        let new = "-- allium: 4\ncomponent Q\n  entity U\n  observable state x(U) : Money\n  observable state y(U) : Money\n  guarantee g means every u :: x(u) * y(u) >= 1\nend\n";
        assert!(weakening_codes(new, baseline).is_empty(), "an undecidable guarantee must never false-alarm: {:?}", weakening_msgs(new, baseline));
    }

    // --- invariant weakening across a baseline ------------------------------------------------------

    #[test]
    fn invariant_weakened_is_flagged() {
        // Baseline invariant is bal >= 0; new relaxes the floor to bal >= 0 - 100 (LRA path). new ⇏ old.
        let baseline = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\n  invariant floor means every a :: bal(a) >= 0\nend\n";
        let new = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\n  invariant floor means every a :: bal(a) >= 0 - 100\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("invariant-weakened")), "invariant weakening must fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("guarantee-weakened")), "invariant must not be reported as a guarantee: {:?}", weakening_msgs(new, baseline));
        assert!(weakening_msgs(new, baseline).iter().any(|m| m.contains("Ledger.floor")), "names decl.invariant: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn invariant_strengthened_is_not_flagged() {
        // Baseline bal >= 0, new bal >= 10 (strictly tighter ceiling): new ⊨ old, so no diagnostic.
        let baseline = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\n  invariant floor means every a :: bal(a) >= 0\nend\n";
        let new = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\n  invariant floor means every a :: bal(a) >= 10\nend\n";
        assert!(weakening_codes(new, baseline).is_empty(), "a strengthened invariant must not be flagged: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn invariant_removed_is_flagged() {
        // Baseline has invariant `floor`; new omits it entirely (decl still present).
        let baseline = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\n  invariant floor means every a :: bal(a) >= 0\nend\n";
        let new = "-- allium: 4\ncomponent Ledger\n  entity A\n  observable state bal(A) : Money\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("invariant-removed")), "a removed invariant must fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("invariant-weakened")), "removal is not weakening: {:?}", weakening_msgs(new, baseline));
    }

    // --- requirement weakening across a baseline ----------------------------------------------------

    #[test]
    fn requirement_weakened_is_flagged() {
        // A requirement carries a `means <pred>` body, so the same entailment test applies. Baseline demands
        // (a and b); new demands only `a`, which does NOT entail `a and b`. new ⇏ old — a weaker demand.
        let baseline = "-- allium: 4\ncomponent C\n  entity T\n  observable state a(T) : bool\n  observable state b(T) : bool\n  requirement r means a(t) and b(t)\nend\n";
        let new = "-- allium: 4\ncomponent C\n  entity T\n  observable state a(T) : bool\n  observable state b(T) : bool\n  requirement r means a(t)\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("requirement-weakened")), "requirement weakening must fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("guarantee-weakened")), "requirement must not be reported as a guarantee: {:?}", weakening_msgs(new, baseline));
        assert!(weakening_msgs(new, baseline).iter().any(|m| m.contains("C.r")), "names decl.requirement: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn requirement_removed_is_flagged() {
        let baseline = "-- allium: 4\ncomponent C\n  entity T\n  observable state a(T) : bool\n  observable state b(T) : bool\n  requirement r means a(t) and b(t)\nend\n";
        let new = "-- allium: 4\ncomponent C\n  entity T\n  observable state a(T) : bool\n  observable state b(T) : bool\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("requirement-removed")), "a removed requirement must fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("requirement-weakened")), "removal is not weakening: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn roles_are_not_crossed() {
        // A guarantee in the baseline and a same-named invariant in the new spec are DIFFERENT roles: neither
        // a weakening nor a removal should be reported across the role boundary.
        let baseline = "-- allium: 4\ncomponent C\n  entity U\n  observable state bal(U) : Money\n  guarantee g means every u :: bal(u) >= 10\nend\n";
        let new = "-- allium: 4\ncomponent C\n  entity U\n  observable state bal(U) : Money\n  invariant g means every u :: bal(u) >= 0\nend\n";
        let codes = weakening_codes(new, baseline);
        // The guarantee is genuinely gone → guarantee-removed. The invariant is new, no baseline counterpart.
        assert!(codes.contains(&Some("guarantee-removed")), "the dropped guarantee is removed: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("invariant-weakened")), "the guarantee must not weaken the invariant: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("invariant-removed")), "the new invariant has no baseline to remove: {:?}", weakening_msgs(new, baseline));
    }

    // --- prevent / objective baseline regressions ---------------------------------------------------

    #[test]
    fn prevent_removed_is_flagged() {
        // Baseline prevents fault `overdrawn`; the new spec still declares the fault but drops the prevent.
        let baseline = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  fault overdrawn(u : U) means bal(u) < 0\n  prevent overdrawn\nend\n";
        let new = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  fault overdrawn(u : U) means bal(u) < 0\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("prevent-removed")), "a dropped prevent must fire: {:?}", weakening_msgs(new, baseline));
        assert!(weakening_msgs(new, baseline).iter().any(|m| m.contains("overdrawn") && m.contains("Acct")), "names the fault and decl: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn prevent_kept_is_not_flagged() {
        // Both versions declare the fault and prevent it: no regression.
        let baseline = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  fault overdrawn(u : U) means bal(u) < 0\n  prevent overdrawn\nend\n";
        let new = "-- allium: 4\ncomponent Acct\n  entity U\n  observable state bal(U) : Money\n  fault overdrawn(u : U) means bal(u) < 0\n  prevent overdrawn\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(!codes.contains(&Some("prevent-removed")), "a kept prevent must not fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("fault-weakened")), "an unchanged fault must not fire: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn objective_removed_is_flagged() {
        let baseline = "-- allium: 4\ncomponent Q\n  entity R\n  observable state pending : Number\n  observable state drained(R) : bool\n  objective drained(r) within eod\nend\n";
        let new = "-- allium: 4\ncomponent Q\n  entity R\n  observable state pending : Number\n  observable state drained(R) : bool\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("objective-removed")), "a dropped objective must fire: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn objective_deadline_loosened_is_flagged() {
        // within 5 -> within 10: a larger bound demands less, a weaker liveness promise.
        let baseline = "-- allium: 4\ncomponent Q\n  entity R\n  observable state done : bool\n  objective done within 5\nend\n";
        let new = "-- allium: 4\ncomponent Q\n  entity R\n  observable state done : bool\n  objective done within 10\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(codes.contains(&Some("objective-deadline-loosened")), "a loosened deadline must fire: {:?}", weakening_msgs(new, baseline));
        assert!(weakening_msgs(new, baseline).iter().any(|m| m.contains("`5`") && m.contains("`10`")), "names old and new bounds: {:?}", weakening_msgs(new, baseline));
    }

    #[test]
    fn objective_deadline_tightened_is_not_flagged() {
        // within 10 -> within 5: a smaller bound is stronger, fine.
        let baseline = "-- allium: 4\ncomponent Q\n  entity R\n  observable state done : bool\n  objective done within 10\nend\n";
        let new = "-- allium: 4\ncomponent Q\n  entity R\n  observable state done : bool\n  objective done within 5\nend\n";
        let codes = weakening_codes(new, baseline);
        assert!(!codes.contains(&Some("objective-deadline-loosened")), "a tightened deadline must not fire: {:?}", weakening_msgs(new, baseline));
        assert!(!codes.contains(&Some("objective-removed")), "an unchanged objective must not be removed: {:?}", weakening_msgs(new, baseline));
    }
}
