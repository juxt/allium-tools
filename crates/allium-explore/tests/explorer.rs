//! The explorer's own behaviour, at small scopes: it runs the elaborated definitions (change the
//! spec and the runs change), its rely-against-hazard check tells a vacuous rely from one that
//! is not, its caps are reported, symmetry reduction changes no verdict, and what it cannot run
//! it reports rather than guesses.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, Ledger, Options, Word};
use std::time::Duration;

const FIXTURE: &str = include_str!("../../allium-surface/tests/fixtures/PaymentIntake.allium");

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

fn small() -> Scope {
    Scope { numbers: 1, steps: 4, ..Scope::default() }
}

fn ledger(src: &str, scope: Scope) -> Ledger {
    run(src, &Options { scope, proofs: vec![] }).unwrap_or_else(|e| panic!("{e:?}"))
}

fn verdict(l: &Ledger, g: &str, ack: &str, dedup: &str, rely: bool) -> (Word, Option<usize>, String) {
    let want = Cell { alts: vec![ack.into(), dedup.into()], relies: vec![rely] };
    let v = l
        .entries
        .iter()
        .find(|e| e.name == g)
        .unwrap()
        .cells
        .iter()
        .find(|v| v.cell == want)
        .unwrap()
        .clone();
    let s = v.trace.as_ref().map(|t| t.summary.clone()).unwrap_or_default();
    (v.word, v.trace.map(|t| t.len), s)
}

#[test]
fn the_runs_follow_the_elaborated_guard() {
    // Without the dedup guard, a redelivered transfer is applied again even under the rely
    // (applying takes the delivery, so the second application needs the redelivery).
    let src = variant(FIXTURE, "when delivered(t), not seen(key(t)), balance", "when delivered(t), balance");
    let l = ledger(&src, small());
    let (w, n, s) = verdict(&l, "exactly-once", "on-applied", "forever", true);
    assert_eq!((w, n), (Word::Fails, Some(4)));
    assert_eq!(s, "deliver(t1), apply(t1), redelivery(t1), apply(t1)");
    // With the guard, the same scope finds nothing.
    let l = ledger(FIXTURE, small());
    assert_eq!(verdict(&l, "exactly-once", "on-applied", "forever", true).0, Word::NoViolationWithin);
}

#[test]
fn a_rely_that_lets_the_hazard_lose_something_is_not_vacuous() {
    // This rely constrains counts, not the dedup record, so a crash may still lose seen(k1).
    let src = variant(
        FIXTURE,
        "    every t. seen(key(t)) = (applied(t) >= 1)      -- must still hold after a crash",
        "    every t. applied(t) <= 1",
    );
    let l = ledger(&src, small());
    let h = l.hazard_checks.iter().find(|h| h.hazard == "crash").unwrap();
    assert_ne!(h.word, Word::Vacuous);
    assert!(h.per_cell.iter().all(|(_, changing, _, _)| *changing > 0));
    // And so exactly-once and lockstep, which tolerate the crash, carry no ⚠ under it.
    for g in ["exactly-once", "lockstep"] {
        let e = l.entries.iter().find(|e| e.name == g).unwrap();
        assert!(e.cells.iter().all(|v| !v.warnings.iter().any(|w| w.starts_with('⚠'))));
    }
}

#[test]
fn caps_are_reported_never_silent() {
    let scope = Scope { state_cap: 3, ..small() };
    let l = ledger(FIXTURE, scope);
    assert!(l.tool.iter().any(|t| t.contains("the state cap (3) was hit")), "{:?}", l.tool);
    // Where nothing was found before the cap, the verdict is unknown, not "no violation".
    assert_eq!(verdict(&l, "exactly-once", "on-applied", "forever", true).0, Word::UnknownWithin);
    let scope = Scope { time_cap: Duration::ZERO, ..small() };
    let l = ledger(FIXTURE, scope);
    assert!(l.tool.iter().any(|t| t.contains("the time cap (0 s) was hit")), "{:?}", l.tool);
    assert!(l.tool.iter().any(|t| t.contains("explorations not run")), "{:?}", l.tool);
    assert_eq!(verdict(&l, "lockstep", "on-applied", "forever", true).0, Word::UnknownWithin);
}

#[test]
fn symmetry_reduction_changes_no_verdict() {
    let scope = Scope { steps: 3, ..small() };
    let with = ledger(FIXTURE, scope.clone());
    let without = ledger(FIXTURE, Scope { symmetry: false, ..scope });
    type Row = (String, Vec<String>, Vec<bool>, Word, Option<usize>);
    let table = |l: &Ledger| -> Vec<Row> {
        l.entries
            .iter()
            .flat_map(|e| e.cells.iter().map(move |v| (e.name.clone(), v.cell.alts.clone(), v.cell.relies.clone(), v.word, v.trace.as_ref().map(|t| t.len))))
            .collect()
    };
    assert_eq!(table(&with), table(&without));
    assert!(with.performance[0] != without.performance[0]);
}

#[test]
fn a_claim_the_explorer_cannot_run_is_reported() {
    let src = variant(
        FIXTURE,
        "  guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1",
        "  guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1\n  guarantee numbers : every n. n >= 1",
    );
    let l = ledger(&src, Scope { steps: 2, ..small() });
    let e = l.entries.iter().find(|e| e.name == "numbers").unwrap();
    for v in &e.cells {
        assert_eq!(v.word, Word::UnknownWithin);
        assert!(v.warnings.iter().any(|w| w.contains("quantifies over every number")), "{:?}", v.warnings);
    }
}

#[test]
fn a_hazard_not_tolerated_is_left_out_of_the_runs_searched() {
    // Decision 6: drop both `tolerates` lines. `lockstep` and `exactly-once` are then claimed only
    // for runs with no crash and no redelivery, and in those runs nothing breaks them, rely or no
    // rely; the ledger says what the claim leaves out.
    let src = variant(FIXTURE, "    tolerates crash, redelivery                    -- decision 6\n", "");
    let src = variant(&src, "    tolerates crash, redelivery                    -- decision 6: `redelivery` added\n", "");
    let l = ledger(&src, small());
    for g in ["lockstep", "exactly-once"] {
        assert_eq!(verdict(&l, g, "on-applied", "forever", false).0, Word::NoViolationWithin, "{g}");
        let e = l.entries.iter().find(|e| e.name == g).unwrap();
        assert!(e.lines[0].contains("only the runs in which `redelivery` and `crash` never occur"), "{:?}", e.lines);
    }
    // The hazards still occur in the design space: the steps are counted on the whole system.
    let crash = l.steps.iter().find(|s| s.step == "crash").unwrap();
    assert!(crash.fired.iter().all(|(_, n)| *n > 0));
}
