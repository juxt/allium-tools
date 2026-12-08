//! The verdict ledger: one entry per claim, combining the elaborator's proofs (every size) with
//! the explorer (every instance within the scope), over the whole design space.
//!
//! The design space is every combination of the spec's settings and of its relies, each on or
//! off. "Off" is the same spec elaborated without that rely: the elaborator and the explorer
//! read the same declarations, minus the rely, so no second spelling of the system exists.
//!
//! For each guarantee and each cell the strongest verdict available is recorded:
//! `placeholder:holds` (a proof the kernel checked, for every size), `placeholder:fails` (a run,
//! shortest first), `placeholder:no-violation-within` (the whole scope searched),
//! `placeholder:unknown-within` (the search was cut short or could not run the claim), or
//! `placeholder:not-claimed` (the guarantee's `assuming` excludes the cell). Claims the
//! elaborator did not elaborate are entries too (`placeholder:not-elaborated`), and so are the
//! tool's own failures and limits.

use crate::explore::{explore, CellOutcome, Exploration, Trace};
use crate::instance::Scope;
use crate::json::J;
use crate::model::Model;
use allium_elab::proofs::{read_proof_file, Discharge, ProofFile, Verdict as ProofVerdict};
use allium_elab::{ClaimRole, Elaborated, NoteKind};
use allium_surface::ast::{ClaimKind, Item, Member, Spec};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::time::Duration;

/// The verdict words. Placeholders by decision of the authority (increment-1 brief, decision 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Holds,
    Fails,
    NoViolationWithin,
    Vacuous,
    NotClaimed,
    UnknownWithin,
    NotElaborated,
}

impl Word {
    pub fn text(self) -> &'static str {
        match self {
            Word::Holds => "placeholder:holds",
            Word::Fails => "placeholder:fails",
            Word::NoViolationWithin => "placeholder:no-violation-within",
            Word::Vacuous => "placeholder:vacuous",
            Word::NotClaimed => "placeholder:not-claimed",
            Word::UnknownWithin => "placeholder:unknown-within",
            Word::NotElaborated => "placeholder:not-elaborated",
        }
    }
}

/// A proof file, by name, with its text.
#[derive(Clone, Debug)]
pub struct ProofSource {
    pub name: String,
    pub text: String,
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub scope: Scope,
    pub proofs: Vec<ProofSource>,
}

/// One cell of the design space: an alternative per setting, and each rely on or off.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub alts: Vec<String>,
    pub relies: Vec<bool>,
}

#[derive(Clone, Debug)]
pub struct CellVerdict {
    pub cell: Cell,
    pub word: Word,
    pub bound: String,
    pub rests_on: Vec<String>,
    /// What the proof side established for this cell.
    pub proof: String,
    /// What the search established for this cell.
    pub search: String,
    pub trace: Option<Trace>,
    pub exercised: Option<Trace>,
    pub warnings: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct ClaimEntry {
    /// `guarantee`, `rely`, `watch`, or what the elaborator did with it.
    pub kind: String,
    pub name: String,
    pub text: String,
    pub cells: Vec<CellVerdict>,
    /// For a claim with one verdict for the whole design (not elaborated).
    pub word: Option<Word>,
    pub lines: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct HazardCheck {
    pub hazard: String,
    pub relies: Vec<String>,
    pub word: Word,
    pub summary: String,
    /// Per cell with the relies on: firings that changed the state, that changed nothing, and
    /// that would have changed it but the rely refused.
    pub per_cell: Vec<(Cell, u64, u64, u64)>,
    pub example_unchanged: Option<Trace>,
    pub example_refused: Option<Trace>,
    /// With the relies off: the hazard changing the state.
    pub example_without: Option<Trace>,
    pub proof: String,
    pub tolerated_by: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct StepLine {
    pub step: String,
    pub origin: String,
    /// Firings per cell.
    pub fired: Vec<(Cell, u64)>,
    /// For a hazard: firings per cell that changed the state.
    pub changed: Option<Vec<(Cell, u64)>>,
}

#[derive(Clone, Debug)]
pub struct Ledger {
    pub component: String,
    pub scope: String,
    pub settings: Vec<(String, Vec<String>)>,
    pub relies: Vec<String>,
    pub hazards: Vec<String>,
    pub guarantees: Vec<String>,
    pub cells: Vec<Cell>,
    pub entries: Vec<ClaimEntry>,
    pub hazard_checks: Vec<HazardCheck>,
    pub steps: Vec<StepLine>,
    pub assumed: Vec<String>,
    pub tool: Vec<String>,
    pub performance: Vec<String>,
    pub symmetry: String,
}

struct ProofRun {
    source: String,
    fixed: Vec<(String, String)>,
    verdicts: Vec<ProofVerdict>,
}

struct Design {
    relies: Vec<bool>,
    model: Model,
    runs: Vec<ProofRun>,
    exploration: Exploration,
    notes: Vec<allium_elab::Note>,
}

/// The spec with the named relies left out.
fn without_relies(spec: &Spec, off: &[String]) -> Spec {
    let mut s = spec.clone();
    for item in &mut s.items {
        if let Item::Component(c) = item {
            c.members.retain(|m| !matches!(m, Member::Claim(cl) if cl.kind == ClaimKind::Rely && off.contains(&cl.name.text)));
        }
    }
    s
}

fn world_word(n: &str) -> String {
    if let Some(x) = n.strip_suffix(".decide") {
        format!("values of {x} can be told apart")
    } else if let Some(x) = n.strip_suffix(".opening") {
        format!("the opening value of {x}")
    } else if let Some(x) = n.strip_suffix(".where") {
        format!("the `where` of {x}")
    } else {
        n.to_string()
    }
}

fn errors_text(errs: &[allium_elab::ElabError]) -> Vec<String> {
    errs.iter().map(|e| e.to_string()).collect()
}

fn run_proofs(e: &mut Elaborated, opts: &Options, cells: &[Vec<String>], payload_free: &dyn Fn(&str) -> bool, tool: &mut Vec<String>, tag: &str) -> Vec<ProofRun> {
    let gs: Vec<String> = e.guarantees.iter().map(|g| g.name.clone()).collect();
    let gr: Vec<&str> = gs.iter().map(String::as_str).collect();
    let mut runs = Vec::new();
    let mut attempts: Vec<(String, ProofFile)> = Vec::new();
    for p in &opts.proofs {
        match read_proof_file(&p.text) {
            Ok(f) => attempts.push((p.name.clone(), f)),
            Err(m) => tool.push(format!("proof file {}: {m}", p.name)),
        }
    }
    attempts.push(("the elaborator's search alone".into(), ProofFile { settings: vec![], lemmas: vec![], proofs: vec![] }));
    for alts in cells {
        if alts.iter().all(|a| payload_free(a)) {
            let fixed: Vec<(String, String)> = e.settings.iter().map(|s| s.name.clone()).zip(alts.iter().cloned()).collect();
            attempts.push(("the elaborator's search alone".into(), ProofFile { settings: fixed, lemmas: vec![], proofs: vec![] }));
        }
    }
    for (source, file) in attempts {
        let fixed = file.settings.clone();
        match e.check_proofs(&file, &gr) {
            Ok(v) => runs.push(ProofRun { source, fixed, verdicts: v }),
            Err(m) => tool.push(format!("{source} ({tag}): the proofs could not be checked: {m}")),
        }
    }
    runs
}

fn matches_cell(fixed: &[(String, String)], settings: &[(String, Vec<String>)], alts: &[String]) -> bool {
    fixed.iter().all(|(k, v)| {
        settings
            .iter()
            .position(|(n, _)| n == k)
            .is_some_and(|i| &alts[i] == v)
    })
}

/// Elaborate, prove, explore and assemble the ledger.
pub fn run(src: &str, opts: &Options) -> Result<Ledger, Vec<String>> {
    let spec = allium_surface::parse(src).map_err(|errs| errs.iter().map(|e| e.to_string()).collect::<Vec<_>>())?;
    let first = allium_elab::elaborate(&spec).map_err(|e| errors_text(&e))?;
    let rely_names: Vec<String> = first.claims.iter().filter(|c| c.role == ClaimRole::Rely).map(|c| c.name.clone()).collect();
    if rely_names.len() > 3 {
        return Err(vec![format!("{} relies: the design space would have {} rely combinations; at most 3 relies for now", rely_names.len(), 1 << rely_names.len())]);
    }
    let mut tool = Vec::new();
    let mut designs: Vec<Design> = Vec::new();
    for mask in (0..(1u32 << rely_names.len())).rev() {
        let on: Vec<bool> = (0..rely_names.len()).map(|i| mask & (1 << i) != 0).collect();
        let off: Vec<String> = rely_names.iter().zip(&on).filter(|(_, o)| !**o).map(|(n, _)| n.clone()).collect();
        let tag = if rely_names.is_empty() {
            "as written".to_string()
        } else {
            rely_names.iter().zip(&on).map(|(n, o)| format!("{n} {}", if *o { "on" } else { "off" })).collect::<Vec<_>>().join(", ")
        };
        let mut e = if off.is_empty() {
            allium_elab::elaborate(&spec).map_err(|e| errors_text(&e))?
        } else {
            match allium_elab::elaborate(&without_relies(&spec, &off)) {
                Ok(e) => e,
                Err(errs) => {
                    tool.push(format!("the spec does not elaborate with {tag}: {}", errors_text(&errs).join("; ")));
                    continue;
                }
            }
        };
        let model = Model::new(&e).map_err(|m| vec![format!("the explorer cannot read the elaboration: {m}")])?;
        let settings: Vec<(String, Vec<String>)> = model.settings.iter().map(|(n, a)| (n.clone(), a.iter().map(|x| x.0.clone()).collect())).collect();
        let mut cells: Vec<Vec<String>> = vec![vec![]];
        for (_, alts) in &settings {
            cells = cells.iter().flat_map(|c| alts.iter().map(move |a| { let mut d = c.clone(); d.push(a.clone()); d })).collect();
        }
        let payload_free = |a: &str| -> bool {
            model.settings.iter().flat_map(|(_, xs)| xs.iter()).any(|(n, k)| {
                n == a && matches!(&model.prog.entries[*k as usize], crate::exec::Entry::Ctor { nfields: 0, .. })
            })
        };
        let runs = run_proofs(&mut e, opts, &cells, &payload_free, &mut tool, &tag);
        let exploration = explore(&model, &opts.scope);
        designs.push(Design { relies: on, model, runs, exploration, notes: e.notes.clone() });
    }
    Ok(assemble(&first, designs, rely_names, opts, tool))
}

/// What runs a guarantee is claimed for (decision 6, provisional): every run, or the runs in
/// which no hazard it leaves out of `tolerates` occurs.
fn claimed_for(e: &Elaborated, g: &str) -> String {
    let tolerates = e.claims.iter().find(|c| c.name == g).map(|c| c.tolerates.clone()).unwrap_or_default();
    let excluded = e.guarantees.iter().find(|x| x.name == g).map(|x| x.excluded.clone()).unwrap_or_default();
    let quoted = |xs: &[String]| allium_elab::system::and_list(&xs.iter().map(|h| format!("`{h}`")).collect::<Vec<_>>());
    match (excluded.is_empty(), tolerates.is_empty()) {
        (true, true) => "claimed for: every run (the spec has no hazard)".into(),
        (true, false) => format!("claimed for: every run (it tolerates {})", quoted(&tolerates)),
        (false, _) => format!(
            "claimed for: only the runs in which {} never {} (not in its `tolerates`); every verdict below is about those runs",
            quoted(&excluded),
            if excluded.len() == 1 { "occurs" } else { "occur" }
        ),
    }
}

fn cell_label(settings: &[(String, Vec<String>)], relies: &[String], c: &Cell) -> String {
    let mut parts: Vec<String> = settings.iter().zip(&c.alts).map(|((n, _), a)| format!("{n} = {a}")).collect();
    for (r, on) in relies.iter().zip(&c.relies) {
        parts.push(format!("{r} {}", if *on { "on" } else { "off" }));
    }
    parts.join(", ")
}

fn assemble(first: &Elaborated, designs: Vec<Design>, rely_names: Vec<String>, opts: &Options, mut tool: Vec<String>) -> Ledger {
    let m0 = &designs[0].model;
    let settings: Vec<(String, Vec<String>)> = m0.settings.iter().map(|(n, a)| (n.clone(), a.iter().map(|x| x.0.clone()).collect())).collect();
    let guarantees: Vec<String> = first.claims.iter().filter(|c| c.role == ClaimRole::Guarantee).map(|c| c.name.clone()).collect();
    let scope_text = opts.scope.describe(m0);
    // Cells, in order: settings as declared, relies on before off.
    let mut cells = Vec::new();
    let mut combos: Vec<Vec<String>> = vec![vec![]];
    for (_, alts) in &settings {
        combos = combos.iter().flat_map(|c| alts.iter().map(move |a| { let mut d = c.clone(); d.push(a.clone()); d })).collect();
    }
    for alts in &combos {
        for d in &designs {
            cells.push(Cell { alts: alts.clone(), relies: d.relies.clone() });
        }
    }
    let design_of = |c: &Cell| designs.iter().find(|d| d.relies == c.relies);
    let outcome_of = |d: &'_ Design, c: &Cell| -> Option<CellOutcome> { d.exploration.cells.iter().find(|x| x.alts == c.alts).cloned() };
    let mut hazards = Vec::new();
    for s in &m0.steps {
        if !s.is_action && s.origin != "hazard" && s.origin.starts_with("raised") {
            hazards.push(format!("{} ({})", s.name, s.origin));
        }
    }
    for s in &m0.steps {
        if s.hazard {
            hazards.push(format!("{} (declared)", s.name));
        }
    }
    // ---- The rely against each hazard --------------------------------------------------
    let mut hazard_checks = Vec::new();
    for (si, s) in m0.steps.iter().enumerate() {
        if !s.hazard || rely_names.is_empty() {
            continue;
        }
        for d in designs.iter().filter(|d| d.relies.iter().any(|x| *x)) {
            let in_force: Vec<String> = rely_names.iter().zip(&d.relies).filter(|(_, o)| **o).map(|(n, _)| n.clone()).collect();
            let mut per_cell = Vec::new();
            let (mut ch, mut un, mut rf) = (0, 0, 0);
            let mut ex_un: Option<Trace> = None;
            let mut ex_rf: Option<Trace> = None;
            let mut incomplete = false;
            let mut ex_kept: Option<Trace> = None;
            for co in &d.exploration.cells {
                let h = &co.hazards[si];
                per_cell.push((Cell { alts: co.alts.clone(), relies: d.relies.clone() }, h.changing, h.unchanged, h.refused));
                ch += h.changing;
                un += h.unchanged;
                rf += h.refused;
                incomplete |= !co.complete();
                for (slot, ex) in [(&mut ex_kept, &h.example_kept), (&mut ex_un, &h.example_unchanged)] {
                    if let Some(t) = ex {
                        if slot.as_ref().is_none_or(|o| (t.len, t.coincidences) < (o.len, o.coincidences)) {
                            *slot = Some(t.clone());
                        }
                    }
                }
                for (slot, ex) in [(&mut ex_rf, &h.example_refused)] {
                    if let Some(t) = ex {
                        if slot.as_ref().is_none_or(|o| (t.len, t.coincidences) < (o.len, o.coincidences)) {
                            *slot = Some(t.clone());
                        }
                    }
                }
            }
            // A run where the rely is seen at work beats one where nothing could have been lost.
            let ex_un = ex_kept.or(ex_un);
            let mut ex_without: Option<Trace> = None;
            for od in designs.iter().filter(|x| x.relies.iter().all(|o| !o)) {
                for co in &od.exploration.cells {
                    if let Some(t) = &co.hazards[si].example_changing {
                        if ex_without.as_ref().is_none_or(|o| (t.len, t.coincidences) < (o.len, o.coincidences)) {
                            ex_without = Some(t.clone());
                        }
                    }
                }
            }
            let tolerated_by: Vec<String> = m0.claims.iter().filter(|c| c.tolerates.contains(&s.name)).map(|c| c.name.clone()).collect();
            let (word, summary) = if ch > 0 {
                (Word::Holds, format!("`{}` can change the state while {} holds: the rely is not vacuous for it (within the scope)", s.name, in_force.join(", ")))
            } else if incomplete {
                (Word::UnknownWithin, format!("no change by `{}` found while {} holds, but the search was cut short", s.name, in_force.join(", ")))
            } else {
                let fires = if un > 0 {
                    format!("it occurs {un} times, and only where it loses nothing; {rf} occurrences that would lose something are refused by the rely")
                } else {
                    format!("it never occurs at all; {rf} occurrences that would lose something are refused by the rely")
                };
                (Word::Vacuous, format!("while {} holds, `{}` never changes the state in any reachable state within the scope: {fires}", in_force.join(", "), s.name))
            };
            hazard_checks.push(HazardCheck {
                hazard: s.name.clone(),
                relies: in_force,
                word,
                summary,
                per_cell,
                example_unchanged: ex_un,
                example_refused: ex_rf,
                example_without: ex_without,
                proof: "not covered for every size: the elaborator states no obligation of the form \"this hazard changes nothing while the rely holds\"; the verdict is the search's, within the scope".into(),
                tolerated_by,
            });
        }
    }
    let vacuous_for = |hazard: &str, relies: &[bool]| -> bool {
        hazard_checks.iter().any(|h| h.hazard == hazard && h.word == Word::Vacuous && rely_names.iter().zip(relies).filter(|(_, o)| **o).map(|(n, _)| n.clone()).collect::<Vec<_>>() == h.relies)
    };
    // ---- Guarantees --------------------------------------------------------------------
    let mut entries = Vec::new();
    for c in first.claims.iter() {
        if c.role == ClaimRole::Rely {
            continue;
        }
        let mut vs = Vec::new();
        for cell in &cells {
            let Some(d) = design_of(cell) else { continue };
            let Some(co) = outcome_of(d, cell) else { continue };
            let ci = d.model.claims.iter().position(|x| x.name == c.name).unwrap();
            let cm = &d.model.claims[ci];
            let o = &co.claims[ci];
            let in_force: Vec<String> = rely_names.iter().zip(&cell.relies).filter(|(_, o)| **o).map(|(n, _)| format!("rely {n}")).collect();
            // The proof side.
            let mut proved: Option<(&ProofRun, &ProofVerdict)> = None;
            let mut fewest_open: Option<(usize, Vec<String>, &str)> = None;
            for r in &d.runs {
                if !matches_cell(&r.fixed, &settings, &cell.alts) {
                    continue;
                }
                if let Some(v) = r.verdicts.iter().find(|v| v.guarantee == c.name) {
                    if v.checked.is_some() {
                        if proved.is_none() {
                            proved = Some((r, v));
                        }
                    } else {
                        let open: Vec<String> = v.obligations.iter().filter_map(|(h, d)| match d {
                            Discharge::Open(why) => Some(format!("{h} ({why})")),
                            _ => None,
                        }).collect();
                        if fewest_open.as_ref().is_none_or(|(n, _, _)| open.len() < *n) {
                            fewest_open = Some((open.len(), open, r.source.as_str()));
                        }
                    }
                }
            }
            let proof_text = match (&proved, &fewest_open) {
                (Some((r, v)), _) => format!("proved for every size ({}; covers {}); checked by the proof kernel", r.source, v.covers),
                (None, Some((_, open, src))) => format!("not proved: {} obligation(s) open with {src}: {}", open.len(), open.join("; ")),
                (None, None) => "not proved: no proof attempt covers this cell".into(),
            };
            let search_text;
            let mut warnings = Vec::new();
            let mut rests_on = Vec::new();
            let (word, bound, trace) = if o.claimed == 0 && o.not_claimed > 0 {
                search_text = "not searched: the claim is not made here".into();
                (Word::NotClaimed, format!("assuming {}", cm.assuming.iter().map(|(t, _)| t.clone()).collect::<Vec<_>>().join(", ")), None)
            } else {
                search_text = match (&o.violation, co.complete()) {
                    (Some(t), _) => format!("a violation in {} steps", t.len),
                    (None, true) => format!("no violation in {} explorations ({})", co.explorations, scope_text),
                    (None, false) => "no violation found, but the search was cut short".into(),
                };
                if let Some((r, v)) = proved {
                    let (facts, world): (Vec<&String>, Vec<&String>) =
                        v.rests_on.iter().partition(|n| n.contains('.'));
                    rests_on = facts.iter().map(|n| world_word(n)).collect();
                    rests_on.extend(in_force.iter().cloned());
                    if !world.is_empty() {
                        rests_on.push(format!(
                            "the world as declared ({})",
                            world.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(", ")
                        ));
                    }
                    rests_on.push(format!("the proofs in {}", r.source));
                    if let Some(t) = &o.violation {
                        tool.push(format!(
                            "DISAGREEMENT on `{}` ({}): the proof kernel accepted a proof, yet the search found a violation in {} steps. One of them is wrong.",
                            c.name,
                            cell_label(&settings, &rely_names, cell),
                            t.len
                        ));
                    }
                    (Word::Holds, "every size, every run length".to_string(), None)
                } else if let Some(t) = &o.violation {
                    rests_on.extend(in_force.iter().cloned());
                    for a in &t.assumed {
                        warnings.push(format!("the run passes through a step the elaborator assumed: {a}"));
                    }
                    (Word::Fails, format!("{} steps", t.len), Some(t.clone()))
                } else if !co.complete() || !o.errors.is_empty() {
                    rests_on.extend(in_force.iter().cloned());
                    (Word::UnknownWithin, scope_text.clone(), None)
                } else {
                    rests_on.extend(in_force.iter().cloned());
                    rests_on.push("the search of every instance in the scope".into());
                    (Word::NoViolationWithin, scope_text.clone(), None)
                }
            };
            for e in &o.errors {
                warnings.push(format!("the explorer could not run the claim: {e}"));
            }
            if matches!(word, Word::Holds | Word::NoViolationWithin) {
                for h in &cm.tolerates {
                    if vacuous_for(h, &cell.relies) {
                        warnings.push(format!(
                            "⚠ `tolerates {h}` is vacuous here: under the rely, `{h}` never changes the state (see the rely against `{h}`); the tolerance is assumed, not shown"
                        ));
                    }
                }
            }
            vs.push(CellVerdict {
                cell: cell.clone(),
                word,
                bound,
                rests_on,
                proof: proof_text,
                search: search_text,
                trace,
                exercised: o.exercised.clone(),
                warnings,
            });
        }
        // † where the verdict needs a rely that is vacuous for some hazard: the same settings
        // with every rely off fail.
        let vac_hazards: Vec<&HazardCheck> = hazard_checks.iter().filter(|h| h.word == Word::Vacuous).collect();
        let snapshot: Vec<(Cell, Word)> = vs.iter().map(|v| (v.cell.clone(), v.word)).collect();
        for v in vs.iter_mut() {
            if !matches!(v.word, Word::Holds | Word::NoViolationWithin) || !v.cell.relies.iter().any(|x| *x) {
                continue;
            }
            let off_fails = snapshot.iter().any(|(c, w)| c.alts == v.cell.alts && c.relies.iter().all(|x| !x) && *w == Word::Fails);
            let in_force: Vec<String> = rely_names.iter().zip(&v.cell.relies).filter(|(_, o)| **o).map(|(n, _)| n.clone()).collect();
            for h in &vac_hazards {
                if off_fails && h.relies == in_force {
                    v.warnings.push(format!(
                        "† this verdict needs {}, which is vacuous for hazard `{}`: with it off, the same settings fail",
                        in_force.join(", "),
                        h.hazard
                    ));
                }
            }
        }
        entries.push(ClaimEntry {
            kind: "guarantee".into(),
            name: c.name.clone(),
            text: c.text.clone(),
            cells: vs,
            word: None,
            lines: vec![claimed_for(first, &c.name)],
        });
    }
    // Relies: their own entries.
    for r in &rely_names {
        let text = first.claims.iter().find(|c| &c.name == r).map(|c| c.text.clone()).unwrap_or_default();
        let mut lines = vec!["an assumption about the environment: each environment step counts only if it holds afterwards".to_string()];
        let mut word = None;
        for h in &hazard_checks {
            if h.relies.contains(r) {
                lines.push(format!("against hazard `{}`: {} ({})", h.hazard, h.word.text(), h.summary));
                if h.word == Word::Vacuous {
                    word = Some(Word::Vacuous);
                }
            }
        }
        entries.push(ClaimEntry { kind: "rely".into(), name: r.clone(), text, cells: Vec::new(), word, lines });
    }
    // Everything the elaborator recorded instead of elaborating.
    let mut assumed = Vec::new();
    for n in &first.notes {
        match n.kind {
            NoteKind::NotElaborated | NoteKind::Deferred | NoteKind::NotYetExpressible => entries.push(ClaimEntry {
                kind: n.kind.heading().to_string(),
                name: format!("{}:{}", n.line, n.column),
                text: n.text.clone(),
                cells: Vec::new(),
                word: Some(Word::NotElaborated),
                lines: Vec::new(),
            }),
            NoteKind::Assumed => assumed.push(format!("{}:{}  {}", n.line, n.column, n.text)),
            NoteKind::Finding => assumed.push(format!("{}:{}  noticed: {}", n.line, n.column, n.text)),
        }
    }
    let measure = if first.notes.iter().any(|n| n.text.contains("elaborated as unconstrained")) {
        format!(", and an undeclared measure as any number up to {}", opts.scope.numbers)
    } else {
        String::new()
    };
    assumed.push(format!(
        "the explorer reads opening values and givens as part of each instance (every value within the scope){measure}"
    ));
    // ---- Steps -------------------------------------------------------------------------
    let mut steps = Vec::new();
    for (si, s) in m0.steps.iter().enumerate() {
        let mut fired = Vec::new();
        let mut changed = Vec::new();
        for cell in &cells {
            let Some(d) = design_of(cell) else { continue };
            let Some(co) = outcome_of(d, cell) else { continue };
            fired.push((cell.clone(), co.fired[si]));
            changed.push((cell.clone(), co.hazards[si].changing));
        }
        let changed = s.hazard.then_some(changed);
        steps.push(StepLine { step: s.signature.clone(), origin: s.origin.clone(), fired, changed });
    }
    // ---- The tool's own limits and failures ---------------------------------------------
    let mut performance = Vec::new();
    for d in &designs {
        let x = &d.exploration;
        let tag = if rely_names.is_empty() {
            "as written".into()
        } else {
            rely_names.iter().zip(&d.relies).map(|(n, o)| format!("{n} {}", if *o { "on" } else { "off" })).collect::<Vec<_>>().join(", ")
        };
        let again: u64 = x.cells.iter().map(|c| c.restricted_states).sum();
        if again > 0 {
            performance.push(format!(
                "{tag}: {again} further states explored for the guarantees claimed only for runs without some hazard"
            ));
        }
        performance.push(format!(
            "{tag}: {} instances ({} interpretations, {} refused by a `where`); {:.1} s",
            x.instances,
            x.census.interpretations,
            x.census.rejected_by_where,
            x.elapsed.as_secs_f64()
        ));
        for co in &x.cells {
            performance.push(format!(
                "  {}: {} explorations, {} states, {} steps taken, {:.2} s",
                co.alts.join(", "),
                co.explorations,
                co.states,
                co.transitions,
                co.elapsed.as_secs_f64()
            ));
            for cap in &co.capped {
                tool.push(format!("{tag}, {}: {cap}; the verdicts there are at best unknown within the scope", co.alts.join(", ")));
            }
            for e in &co.errors {
                tool.push(format!("{tag}, {}: the explorer could not run a step: {e}", co.alts.join(", ")));
            }
            if co.not_run > 0 {
                tool.push(format!("{tag}, {}: {} explorations not run", co.alts.join(", "), co.not_run));
            }
        }
        if let Some(t) = &x.timed_out {
            tool.push(format!("{tag}: {t}"));
        }
        for e in x.census.errors.iter().chain(&x.errors) {
            tool.push(format!("{tag}: {e}"));
        }
        for u in &d.model.unread {
            tool.push(format!("{tag}: the explorer cannot interpret `{u}`"));
        }
        let _ = &d.notes;
    }
    if tool.is_empty() {
        tool.push("none: every exploration ran to its bound, within the state cap and the time cap".into());
    }
    let _ = Duration::ZERO;
    Ledger {
        component: first.component.clone(),
        scope: scope_text,
        settings,
        relies: rely_names,
        hazards,
        guarantees,
        cells,
        entries,
        hazard_checks,
        steps,
        assumed,
        tool,
        performance,
        symmetry: if opts.scope.symmetry {
            "instances that differ only by renaming the elements of an open type are explored once (the least of each class); the spec cannot name an element, so renaming preserves every verdict".into()
        } else {
            "off: every instance is explored".into()
        },
    }
}

// ---- Printing ------------------------------------------------------------------------------

fn short(v: &CellVerdict) -> String {
    let mut s = match v.word {
        Word::Fails => format!("{} ({})", v.word.text(), v.bound),
        w => w.text().to_string(),
    };
    if v.warnings.iter().any(|w| w.starts_with('⚠')) {
        s.push_str(" ⚠");
    }
    if v.warnings.iter().any(|w| w.starts_with('†')) {
        s.push_str(" †");
    }
    s
}

fn trace_lines(o: &mut String, t: &Trace, indent: &str) {
    let _ = writeln!(o, "{indent}settings: {}", t.settings);
    let _ = writeln!(o, "{indent}instance: {}", t.instance);
    for (i, s) in t.steps.iter().enumerate() {
        let _ = writeln!(o, "{indent}  {}. {s}", i + 1);
    }
    let _ = writeln!(o, "{indent}in short: {}", t.summary);
    if !t.note.is_empty() {
        let _ = writeln!(o, "{indent}{}", t.note);
    }
}

impl Ledger {
    fn label(&self, c: &Cell) -> String {
        cell_label(&self.settings, &self.relies, c)
    }

    /// A group of cells, as briefly as the spec's settings allow: `dedup-memory = forever,
    /// crash-preserves-lockstep on (any ack-point)`.
    fn group_label(&self, cs: &[&Cell]) -> String {
        let mut dims: Vec<(String, Vec<String>, BTreeSet<String>)> = Vec::new();
        for (i, (n, alts)) in self.settings.iter().enumerate() {
            dims.push((n.clone(), alts.clone(), cs.iter().map(|c| c.alts[i].clone()).collect()));
        }
        for (i, r) in self.relies.iter().enumerate() {
            dims.push((r.clone(), vec!["on".into(), "off".into()], cs.iter().map(|c| if c.relies[i] { "on".to_string() } else { "off".to_string() }).collect()));
        }
        let product: usize = dims.iter().map(|d| d.2.len()).product();
        if product != cs.len() {
            return cs.iter().map(|c| self.label(c)).collect::<Vec<_>>().join("; ");
        }
        let mut fixed = Vec::new();
        let mut any = Vec::new();
        for (i, (n, alts, vals)) in dims.iter().enumerate() {
            let is_rely = i >= self.settings.len();
            if vals.len() == alts.len() {
                any.push(format!("any {n}"));
            } else {
                let v: Vec<String> = vals.iter().cloned().collect();
                fixed.push(if is_rely { format!("{n} {}", v.join(" or ")) } else { format!("{n} = {}", v.join(" or ")) });
            }
        }
        match (fixed.is_empty(), any.is_empty()) {
            (true, _) => "every cell".into(),
            (false, true) => fixed.join(", "),
            (false, false) => format!("{} ({})", fixed.join(", "), any.join(", ")),
        }
    }

    pub fn human(&self) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "{} · verdict ledger", self.component);
        let dims: Vec<String> = self.settings.iter().map(|(n, _)| n.clone()).chain(self.relies.iter().cloned()).collect();
        let _ = writeln!(o, "design space: {} ({} cells)", dims.join(" × "), self.cells.len());
        let _ = writeln!(o, "hazards: {}", self.hazards.join("; "));
        let _ = writeln!(o, "scope: {}", self.scope);
        let _ = writeln!(o, "symmetry: {}", self.symmetry);
        // The table.
        let _ = writeln!(o, "\n== design-space table ==\n");
        let mut header: Vec<String> = dims.clone();
        header.extend(self.guarantees.iter().cloned());
        let mut rows: Vec<Vec<String>> = Vec::new();
        for c in &self.cells {
            let mut r: Vec<String> = c.alts.clone();
            r.extend(c.relies.iter().map(|x| if *x { "on".to_string() } else { "off".to_string() }));
            for g in &self.guarantees {
                let e = self.entries.iter().find(|e| &e.name == g).unwrap();
                r.push(e.cells.iter().find(|v| &v.cell == c).map(short).unwrap_or_default());
            }
            rows.push(r);
        }
        let widths: Vec<usize> = (0..header.len())
            .map(|i| rows.iter().map(|r| r[i].chars().count()).chain([header[i].chars().count()]).max().unwrap_or(0))
            .collect();
        let line = |cells: &[String]| -> String {
            cells.iter().zip(&widths).map(|(c, w)| format!("{c:<w$}")).collect::<Vec<_>>().join("  ").trim_end().to_string()
        };
        let _ = writeln!(o, "{}", line(&header));
        for r in &rows {
            let _ = writeln!(o, "{}", line(r));
        }
        let _ = writeln!(o, "\n⚠ = the guarantee tolerates a hazard, and the rely in force is vacuous for that hazard: the tolerance is assumed, not shown");
        let _ = writeln!(o, "† = the verdict needs a rely that is vacuous for a hazard: with the rely off, the same settings fail");
        let _ = writeln!(o, "a guarantee is claimed only for runs in which no hazard missing from its `tolerates` occurs (provisional):");
        for e in self.entries.iter().filter(|e| e.kind == "guarantee") {
            if let Some(l) = e.lines.first() {
                let _ = writeln!(o, "  {}: {}", e.name, l.trim_start_matches("claimed for: "));
            }
        }
        // Per guarantee.
        let _ = writeln!(o, "\n== guarantees ==");
        for e in self.entries.iter().filter(|e| e.kind == "guarantee") {
            let _ = writeln!(o, "\nguarantee {} : {}", e.name, e.text);
            for l in &e.lines {
                let _ = writeln!(o, "  {l}");
            }
            let mut groups: Vec<(String, Vec<&CellVerdict>)> = Vec::new();
            for v in &e.cells {
                let key = self.cell_body(v, false);
                match groups.iter_mut().find(|(k, _)| *k == key) {
                    Some(g) => g.1.push(v),
                    None => groups.push((key, vec![v])),
                }
            }
            for (_, vs) in &groups {
                let body = self.cell_body(vs[0], true);
                let cs: Vec<&Cell> = vs.iter().map(|v| &v.cell).collect();
                let _ = writeln!(o, "  {}", self.group_label(&cs));
                let mut lines = body.lines();
                if let Some(first) = lines.next() {
                    let _ = writeln!(o, "{first}");
                }
                // What the proof side established, once per distinct outcome.
                let mut proofs: Vec<(&str, Vec<&Cell>)> = Vec::new();
                for v in vs {
                    match proofs.iter_mut().find(|(p, _)| *p == v.proof) {
                        Some(p) => p.1.push(&v.cell),
                        None => proofs.push((&v.proof, vec![&v.cell])),
                    }
                }
                if proofs.len() == 1 {
                    let _ = writeln!(o, "      proof: {}", proofs[0].0);
                } else {
                    for (p, pcs) in &proofs {
                        let _ = writeln!(o, "      proof ({}): {p}", self.group_label(pcs));
                    }
                }
                for l in lines {
                    let _ = writeln!(o, "{l}");
                }
            }
            // Non-vacuity.
            // Prefer a run from a cell where the guarantee holds (or no violation was found).
            let good = |v: &&CellVerdict| matches!(v.word, Word::Holds | Word::NoViolationWithin);
            let ex = e
                .cells
                .iter()
                .filter(good)
                .filter_map(|v| v.exercised.as_ref())
                .min_by_key(|t| (t.len, t.coincidences))
                .or_else(|| e.cells.iter().filter_map(|v| v.exercised.as_ref()).min_by_key(|t| (t.len, t.coincidences)));
            let never: Vec<&Cell> = e.cells.iter().filter(|v| v.exercised.is_none() && v.word != Word::NotClaimed).map(|v| &v.cell).collect();
            match ex {
                Some(t) => {
                    let _ = writeln!(o, "  non-vacuity: exercised in {} steps: {} ({})", t.len, t.summary, t.settings);
                }
                None => {
                    let _ = writeln!(o, "  non-vacuity: {} never exercised within the scope", Word::Vacuous.text());
                }
            }
            if !never.is_empty() && ex.is_some() {
                let _ = writeln!(o, "    not exercised within the scope in: {}", self.group_label(&never));
            }
        }
        // The relies.
        let _ = writeln!(o, "\n== relies against the hazards they accompany ==");
        for e in self.entries.iter().filter(|e| e.kind == "rely") {
            let _ = writeln!(o, "\nrely {} : {}", e.name, e.text);
            for l in &e.lines {
                let _ = writeln!(o, "  {l}");
            }
        }
        for h in &self.hazard_checks {
            let _ = writeln!(o, "\nhazard `{}` with {} in force: {}", h.hazard, h.relies.join(", "), h.word.text());
            let _ = writeln!(o, "  {}", h.summary);
            let _ = writeln!(o, "  proof side: {}", h.proof);
            for (c, ch, un, rf) in &h.per_cell {
                let _ = writeln!(o, "    {}: {ch} occurrences change the state, {un} change nothing, {rf} refused by the rely", c.alts.join(", "));
            }
            if let Some(t) = &h.example_unchanged {
                let _ = writeln!(o, "  the hazard occurs, losing nothing (the last step; an occurrence from the same state that would lose something is refused by the rely):");
                trace_lines(&mut o, t, "    ");
            }
            if let Some(t) = &h.example_refused {
                let _ = writeln!(o, "  an occurrence the rely refuses (it would lose something):");
                trace_lines(&mut o, t, "    ");
            }
            if let Some(t) = &h.example_without {
                let _ = writeln!(o, "  with the rely off, the same hazard loses something:");
                trace_lines(&mut o, t, "    ");
            }
            if !h.tolerated_by.is_empty() && h.word == Word::Vacuous {
                let _ = writeln!(
                    o,
                    "  guarantees that tolerate `{}` and so hold under this rely by definition: {}",
                    h.hazard,
                    h.tolerated_by.join(", ")
                );
            }
        }
        // Steps.
        let _ = writeln!(o, "\n== does every step occur? ==\n");
        for s in &self.steps {
            let never: Vec<&Cell> = s.fired.iter().filter(|(_, n)| *n == 0).map(|(c, _)| c).collect();
            let total: u64 = s.fired.iter().map(|(_, n)| n).sum();
            let where_ = if never.is_empty() {
                "occurs in every cell".to_string()
            } else if never.len() == s.fired.len() {
                "NEVER occurs in any cell".to_string()
            } else {
                format!("never occurs in: {}", self.group_label(&never))
            };
            let _ = writeln!(o, "  {:<22} ({}) {where_}; {total} occurrences in all", s.step, s.origin);
            if let Some(ch) = &s.changed {
                let none: Vec<&Cell> = ch.iter().filter(|(_, n)| *n == 0).map(|(c, _)| c).collect();
                if !none.is_empty() {
                    let _ = writeln!(o, "  {:<22} but it never changes the state in: {}", "", self.group_label(&none));
                }
            }
        }
        // Not elaborated.
        let _ = writeln!(o, "\n== not elaborated (nothing silent) ==\n");
        for e in self.entries.iter().filter(|e| e.word == Some(Word::NotElaborated)) {
            let _ = writeln!(o, "  {}  {}  [{}]  {}", Word::NotElaborated.text(), e.name, e.kind, e.text);
        }
        let _ = writeln!(o, "\n== assumed where the spec is silent ==\n");
        for a in &self.assumed {
            let _ = writeln!(o, "  {a}");
        }
        let _ = writeln!(o, "\n== the tool's own limits and failures ==\n");
        for t in &self.tool {
            let _ = writeln!(o, "  {t}");
        }
        let _ = writeln!(o, "\n== performance ==\n");
        for p in &self.performance {
            let _ = writeln!(o, "  {p}");
        }
        o
    }

    /// A cell's verdict and evidence; `with_settings` adds the settings line of its run (left out
    /// when grouping cells whose runs agree in everything else).
    fn cell_body(&self, v: &CellVerdict, with_settings: bool) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "    {}  {}", v.word.text(), v.bound);
        if !v.rests_on.is_empty() {
            let _ = writeln!(o, "      rests on: {}", v.rests_on.join("; "));
        }
        let _ = writeln!(o, "      search: {}", v.search);
        for w in &v.warnings {
            let _ = writeln!(o, "      {w}");
        }
        if let Some(t) = &v.trace {
            let _ = writeln!(o, "      shortest counterexample:");
            let mut lines = String::new();
            trace_lines(&mut lines, t, "        ");
            for l in lines.lines() {
                if with_settings || !l.trim_start().starts_with("settings:") {
                    let _ = writeln!(o, "{l}");
                }
            }
        }
        o
    }

    pub fn json(&self) -> String {
        let trace = |t: &Trace| {
            J::obj(vec![
                ("length", J::Num(t.len as u64)),
                ("settings", J::s(&t.settings)),
                ("instance", J::s(&t.instance)),
                ("steps", J::strs(t.steps.iter().cloned())),
                ("summary", J::s(&t.summary)),
                ("note", J::s(&t.note)),
                ("assumed", J::strs(t.assumed.iter().cloned())),
            ])
        };
        let cell = |c: &Cell| {
            let mut pairs: Vec<(String, J)> = self.settings.iter().zip(&c.alts).map(|((n, _), a)| (n.clone(), J::s(a))).collect();
            for (r, on) in self.relies.iter().zip(&c.relies) {
                pairs.push((format!("rely {r}"), J::Bool(*on)));
            }
            J::Obj(pairs)
        };
        let entries: Vec<J> = self
            .entries
            .iter()
            .map(|e| {
                J::obj(vec![
                    ("kind", J::s(&e.kind)),
                    ("name", J::s(&e.name)),
                    ("text", J::s(&e.text)),
                    ("verdict", J::opt(e.word, |w| J::s(w.text()))),
                    ("lines", J::strs(e.lines.iter().cloned())),
                    (
                        "cells",
                        J::Arr(
                            e.cells
                                .iter()
                                .map(|v| {
                                    J::obj(vec![
                                        ("cell", cell(&v.cell)),
                                        ("verdict", J::s(v.word.text())),
                                        ("bound", J::s(&v.bound)),
                                        ("rests_on", J::strs(v.rests_on.iter().cloned())),
                                        ("proof", J::s(&v.proof)),
                                        ("search", J::s(&v.search)),
                                        ("warnings", J::strs(v.warnings.iter().cloned())),
                                        ("counterexample", J::opt(v.trace.as_ref(), trace)),
                                        ("exercised", J::opt(v.exercised.as_ref(), trace)),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect();
        let hazards: Vec<J> = self
            .hazard_checks
            .iter()
            .map(|h| {
                J::obj(vec![
                    ("hazard", J::s(&h.hazard)),
                    ("relies", J::strs(h.relies.iter().cloned())),
                    ("verdict", J::s(h.word.text())),
                    ("summary", J::s(&h.summary)),
                    ("proof", J::s(&h.proof)),
                    (
                        "per_cell",
                        J::Arr(
                            h.per_cell
                                .iter()
                                .map(|(c, ch, un, rf)| {
                                    J::obj(vec![("cell", cell(c)), ("changing", J::Num(*ch)), ("unchanged", J::Num(*un)), ("refused", J::Num(*rf))])
                                })
                                .collect(),
                        ),
                    ),
                    ("example_unchanged", J::opt(h.example_unchanged.as_ref(), trace)),
                    ("example_refused", J::opt(h.example_refused.as_ref(), trace)),
                    ("example_without_rely", J::opt(h.example_without.as_ref(), trace)),
                    ("tolerated_by", J::strs(h.tolerated_by.iter().cloned())),
                ])
            })
            .collect();
        let steps: Vec<J> = self
            .steps
            .iter()
            .map(|s| {
                J::obj(vec![
                    ("step", J::s(&s.step)),
                    ("origin", J::s(&s.origin)),
                    ("occurred", J::Arr(s.fired.iter().map(|(c, n)| J::obj(vec![("cell", cell(c)), ("occurrences", J::Num(*n))])).collect())),
                    (
                        "changed_state",
                        J::opt(s.changed.as_ref(), |ch| J::Arr(ch.iter().map(|(c, n)| J::obj(vec![("cell", cell(c)), ("occurrences", J::Num(*n))])).collect())),
                    ),
                ])
            })
            .collect();
        J::obj(vec![
            ("component", J::s(&self.component)),
            ("scope", J::s(&self.scope)),
            ("symmetry", J::s(&self.symmetry)),
            ("settings", J::Obj(self.settings.iter().map(|(n, a)| (n.clone(), J::strs(a.iter().cloned()))).collect())),
            ("relies", J::strs(self.relies.iter().cloned())),
            ("hazards", J::strs(self.hazards.iter().cloned())),
            ("entries", J::Arr(entries)),
            ("rely_against_hazard", J::Arr(hazards)),
            ("steps", J::Arr(steps)),
            ("assumed", J::strs(self.assumed.iter().cloned())),
            ("tool", J::strs(self.tool.iter().cloned())),
            ("performance", J::strs(self.performance.iter().cloned())),
        ])
        .pretty()
    }
}
