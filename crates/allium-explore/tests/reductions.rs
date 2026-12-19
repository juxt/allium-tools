//! The reductions within an instance (partial-order reduction and symmetry, 2026-12-11) lose
//! nothing: on every cell of the payment intake's design space, at the scope of the report of
//! 2026-12-11 (scope A: one record, transfer and key, two accounts, numbers up to 1, runs up to
//! 12 steps), and on the regression and gate specs, the reduced search gives every claim the
//! same verdict as the unreduced search. A counterexample's length may differ only as the ledger
//! reports it: a run found with partial-order reduction is either a shortest one, or marked with
//! a lower bound that the unreduced search's shortest run respects.
//!
//! Run with `--nocapture` to see states and time, reduced against unreduced, per cell.

mod common;
use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Ledger, LibrarySource, Options, Word};
use std::path::Path;
use std::time::Instant;

const INTAKE: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");

fn intake() -> String {
    INTAKE.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn intake_libraries() -> Vec<LibrarySource> {
    ["log", "kafka-3-7-1", "store"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

/// Scope A: `--size 1 --size Account=2 --size Value=2 --numbers 1 --steps 12 --state-cap 200000`,
/// with both reductions on.
fn scope_a() -> Scope {
    let mut s = Scope { numbers: 1, steps: 12, default_size: 1, state_cap: 200_000, por: true, state_symmetry: true, ..Scope::default() };
    s.sizes.insert("Account".into(), 2);
    s.sizes.insert("Value".into(), 2);
    s
}

fn off(s: &Scope) -> Scope {
    Scope { por: false, state_symmetry: false, ..s.clone() }
}

fn timed(src: &str, scope: Scope, libraries: Vec<LibrarySource>) -> (Ledger, f64) {
    let t = Instant::now();
    let opts = Options { scope, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
    let l = run(src, &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    (l, t.elapsed().as_secs_f64())
}

/// Every claim, in every cell: the same verdict; a counterexample's length as reported. Where
/// the reduced search was cut short by a cap (its verdict is "unknown within"), it may not
/// confirm "no violation within", but every violation the unreduced search finds must still be
/// found, and every one the reduced search finds is a real run, so found by both.
fn same_verdicts(full: &Ledger, reduced: &Ledger) -> Vec<String> {
    let mut diffs = Vec::new();
    for (e, r) in full.entries.iter().zip(&reduced.entries) {
        assert_eq!(e.name, r.name);
        assert_eq!(e.word, r.word, "{}", e.name);
        for (v, w) in e.cells.iter().zip(&r.cells) {
            assert_eq!(v.cell, w.cell);
            let at = format!("{} [{}]", e.name, v.cell.values().join(", "));
            if w.word == Word::UnknownWithin && v.word == Word::NoViolationWithin {
                diffs.push(format!("{at}: the reduced search was cut short by a cap (no violation within, unreduced)"));
                continue;
            }
            assert_eq!(v.word, w.word, "verdict of {at}: unreduced {:?}, reduced {:?}", v.trace.as_ref().map(|t| &t.summary), w.trace.as_ref().map(|t| &t.summary));
            if let (Some(a), Some(b)) = (&v.trace, &w.trace) {
                match b.at_least {
                    // Reported as a shortest run: exactly as long as the unreduced search's.
                    None => assert_eq!(a.len, b.len, "{at}: {} against {}", a.summary, b.summary),
                    // Reported with a lower bound: the shortest lies between the bound and its length.
                    Some(k) => {
                        assert!(k <= a.len && a.len <= b.len, "{at}: shortest {} outside [{k}, {}]", a.len, b.len);
                        diffs.push(format!("{at}: shortest {} steps; found with partial-order reduction in {} (at least {k})", a.len, b.len));
                    }
                }
            }
        }
    }
    diffs
}

/// States and time per cell, reduced against unreduced.
fn table(name: &str, full: &Ledger, tf: f64, reduced: &Ledger, tr: f64) {
    println!("== {name}: unreduced {tf:.1} s, reduced {tr:.1} s");
    // The reduced search also reports the states of its searches restricted to some claims.
    let main = |l: &Ledger| -> Vec<String> { l.performance.iter().filter(|p| !p.trim_start().starts_with("and ")).cloned().collect() };
    let extra: Vec<&String> = reduced.performance.iter().filter(|p| p.trim_start().starts_with("and ")).collect();
    for (a, b) in main(full).iter().zip(main(reduced)) {
        println!("  unreduced {}\n    reduced {}", a.trim(), b.trim());
    }
    for e in extra {
        println!("    reduced, {}", e.trim());
    }
    for r in &reduced.reductions {
        println!("  {r}");
    }
}

fn scope_a_compared(reduced_scope: Scope, name: &str) {
    let (full, tf) = timed(&intake(), off(&scope_a()), intake_libraries());
    let (reduced, tr) = timed(&intake(), reduced_scope, intake_libraries());
    table(name, &full, tf, &reduced, tr);
    assert_eq!(full.cells.len(), 12);
    assert!(full.tool.iter().all(|t| !t.contains("was hit")), "{:?}", full.tool);
    for d in same_verdicts(&full, &reduced) {
        println!("  {d}");
    }
}

#[test]
fn scope_a_with_symmetry_every_cell_keeps_its_verdicts() {
    scope_a_compared(Scope { por: false, ..scope_a() }, "intake, scope A, symmetry within instances");
}

/// Both reductions at scope A. Long (about a quarter of an hour: on the intake partial-order
/// reduction costs more than it saves), so run on demand:
/// `cargo test -p allium-explore --test reductions -- --ignored --nocapture`.
#[test]
#[ignore]
fn scope_a_with_both_reductions_every_cell_keeps_its_verdicts() {
    scope_a_compared(Scope { time_cap: std::time::Duration::from_secs(3600), ..scope_a() }, "intake, scope A, both reductions");
}

#[test]
fn each_reduction_alone_keeps_the_verdicts() {
    // At a shorter bound, each reduction on its own.
    let s = Scope { steps: 8, ..scope_a() };
    let (full, _) = timed(&intake(), off(&s), intake_libraries());
    let (por, _) = timed(&intake(), Scope { state_symmetry: false, ..s.clone() }, intake_libraries());
    let (sym, _) = timed(&intake(), Scope { por: false, ..s.clone() }, intake_libraries());
    same_verdicts(&full, &por);
    same_verdicts(&full, &sym);
    // Symmetry alone never lengthens a run.
    for (e, r) in full.entries.iter().zip(&sym.entries) {
        for (v, w) in e.cells.iter().zip(&r.cells) {
            assert_eq!(v.trace.as_ref().map(|t| t.len), w.trace.as_ref().map(|t| t.len), "{}", e.name);
            assert!(w.trace.as_ref().is_none_or(|t| t.at_least.is_none()));
        }
    }
}

#[test]
fn the_regression_specs_keep_their_verdicts() {
    // The regression record's two scopes, on the earlier intake and its library, and the
    // claims the sequence combinators are tested with.
    let mut two = Scope { por: true, ..common::small(4) };
    two.sizes.insert("Transfer".into(), 2);
    two.sizes.insert("IdempotencyKey".into(), 2);
    for (name, scope) in [("regression, one transfer, 6 steps", Scope { por: true, ..common::small(6) }), ("regression, two transfers, 4 steps", two)] {
        let (full, tf) = timed(common::TARGET, off(&scope), common::libraries());
        let (reduced, tr) = timed(common::TARGET, scope, common::libraries());
        table(name, &full, tf, &reduced, tr);
        for d in same_verdicts(&full, &reduced) {
            println!("  length: {d}");
        }
    }
}

#[test]
fn two_transfers_have_renamings_that_merge_states() {
    // Two transfers with the same givens, keys and accounts: swapping them (with their keys and
    // records) fixes the instance, so some states are merged. The ledger names the renamings.
    let mut two = common::small(4);
    two.sizes.insert("Transfer".into(), 2);
    two.sizes.insert("IdempotencyKey".into(), 2);
    let (l, _) = timed(common::TARGET, Scope { por: false, ..two }, common::libraries());
    let line = l.reductions.iter().find(|r| r.starts_with("within an instance")).unwrap();
    assert!(line.contains("explorations had such renamings"), "{line}");
    assert!(line.contains("t1 → t2"), "{line}");
}

#[test]
fn the_ledger_records_a_reduction_turned_off() {
    let s = Scope { steps: 3, ..scope_a() };
    let (on, _) = timed(&intake(), s.clone(), intake_libraries());
    let (no, _) = timed(&intake(), off(&s), intake_libraries());
    assert!(on.scope_options.iter().any(|o| o == "--por"));
    assert!(!on.scope_options.iter().any(|o| o == "--no-symmetry"));
    assert!(!no.scope_options.iter().any(|o| o == "--por"));
    assert!(no.scope_options.iter().any(|o| o == "--no-symmetry"));
    assert!(on.human().contains("partial-order reduction (strong stubborn sets"));
    assert!(no.human().contains("partial-order reduction: off"));
}

#[test]
fn random_runs_are_reported_apart_from_the_verdicts() {
    // A violation a random run finds is shown as such; the verdicts are the search's.
    let s = Scope { steps: 3, random_runs: 20, random_depth: 10, ..scope_a() };
    let (l, _) = timed(&intake(), s, intake_libraries());
    let v = l
        .entries
        .iter()
        .find(|e| e.name == "lockstep")
        .unwrap()
        .cells
        .iter()
        .find(|v| v.cell.values().join(", ") == "VolatileStore, payments-out, on-applied")
        .unwrap()
        .clone();
    // Within 3 steps nothing fails; a random run of 10 steps may find the 5-step failure.
    assert_eq!(v.word, Word::NoViolationWithin);
    if let Some(t) = &v.random {
        assert!(t.len >= 5 && t.len <= 10, "{}", t.summary);
        assert!(l.human().contains("found by a random run"));
    }
    assert!(l.reductions.iter().any(|r| r.starts_with("random runs:")));
}
