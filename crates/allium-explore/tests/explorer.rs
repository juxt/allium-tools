//! The explorer's own behaviour, at small scopes: it runs the elaborated definitions of the
//! composed design (change the spec and the runs change), its caps are reported, symmetry
//! reduction changes no verdict, and what it cannot run it reports rather than guesses.

mod common;
use allium_explore::ledger::{Ledger, Word};
use common::*;
use std::time::Duration;

#[test]
fn the_runs_follow_the_elaborated_guard() {
    // Without the dedup guard, a transfer the log hands over again is applied again, even
    // where the store keeps `seen` with the balances.
    let src = variant(TARGET, "    t -> when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)\n", "    t -> when waiting(t), balance(from(t)) >= amount(t)\n");
    let l = ledger(&src, small(6), false);
    let v = cell(&l, "exactly-once", "TransactionalStore", "on-applied");
    assert_eq!((v.word, v.trace.as_ref().map(|t| t.len)), (Word::Fails, Some(6)));
    // With the guard, the same scope finds nothing.
    let l = ledger(TARGET, small(6), false);
    assert_eq!(cell(&l, "exactly-once", "TransactionalStore", "on-applied").word, Word::NoViolationWithin);
}

#[test]
fn caps_are_reported_never_silent() {
    // A memory budget of one state (O1, 2026-12-21: no fixed state cap).
    let scope = allium_explore::instance::Scope { memory_budget: 1, ..small(4) };
    let l = ledger(TARGET, scope, false);
    assert!(l.tool.iter().any(|t| t.contains("the memory budget (1 bytes an exploration) stopped an exploration; how far it got: ")), "{:?}", l.tool);
    // Where nothing was found before the cap, the verdict is unknown, not "no violation".
    let v = cell(&l, "exactly-once", "TransactionalStore", "on-applied");
    assert_eq!(v.word, Word::UnknownWithin);
    // What would raise confidence: more room for the search, not a wider scope.
    let r = v.to_raise.as_ref().unwrap();
    assert_eq!((r.search_kind, r.search.as_slice()), ("room", ["--memory-budget 2".to_string()].as_slice()));
    let scope = allium_explore::instance::Scope { time_cap: Duration::ZERO, ..small(4) };
    let l = ledger(TARGET, scope, false);
    assert!(l.tool.iter().any(|t| t.contains("the time budget (0 s) stopped an exploration")), "{:?}", l.tool);
    assert!(l.tool.iter().any(|t| t.contains("explorations not run")), "{:?}", l.tool);
    assert_eq!(cell(&l, "lockstep", "TransactionalStore", "on-applied").word, Word::UnknownWithin);
}

#[test]
fn symmetry_reduction_changes_no_verdict() {
    let scope = small(3);
    let with = ledger(TARGET, scope.clone(), false);
    let without = ledger(TARGET, allium_explore::instance::Scope { symmetry: false, ..scope }, false);
    type Row = (String, Vec<String>, Word, Option<usize>);
    let table = |l: &Ledger| -> Vec<Row> {
        l.entries
            .iter()
            .flat_map(|e| e.cells.iter().map(move |v| (e.name.clone(), v.cell.alts.clone(), v.word, v.trace.as_ref().map(|t| t.len))))
            .collect()
    };
    assert_eq!(table(&with), table(&without));
    assert!(with.performance[0] != without.performance[0]);
}

#[test]
fn a_claim_the_explorer_cannot_run_is_reported() {
    let src = variant(
        TARGET,
        "  guarantee acked-means-applied : Transfer |> all(t -> acked(t) implies applied(t) >= 1)",
        "  guarantee acked-means-applied : Transfer |> all(t -> acked(t) implies applied(t) >= 1)\n  guarantee numbers : Natural |> all(n -> n >= 1)",
    );
    let l = ledger(&src, small(2), false);
    let e = l.entries.iter().find(|e| e.name == "numbers").unwrap();
    for v in &e.cells {
        assert_eq!(v.word, Word::UnknownWithin);
        assert!(v.warnings.iter().any(|w| w.contains("quantifies over every number")), "{:?}", v.warnings);
    }
}

#[test]
fn the_settings_the_deployment_fixes_are_explored_at_that_value_only() {
    let l = ledger(TARGET, small(3), false);
    assert_eq!(l.fixed, ["source.acks = all-in-sync", "source.min-in-sync-replicas = 2"]);
    assert_eq!(l.settings, [("ack-point".to_string(), vec!["on-take".to_string(), "on-applied".to_string()])]);
    assert_eq!(l.bindings, [("db".to_string(), vec!["VolatileStore".to_string(), "DurableStore".to_string(), "TransactionalStore".to_string()])]);
    assert_eq!(l.cells.len(), 6);
}

#[test]
fn every_step_is_counted_and_the_landing_reads_as_the_stores_own_action() {
    let l = ledger(TARGET, small(5), false);
    let lands = l.steps.iter().find(|s| s.step == "db.write-lands-balance(a)").unwrap();
    assert!(lands.origin.contains("DurableStore `write-lands` (bound to `db`) lands a write of `balance`"), "{}", lands.origin);
    // It exists only in the durable design.
    assert!(lands.fired.iter().all(|(c, n)| (c.bindings[0] == "DurableStore") == n.is_some()));
    let restart = l.steps.iter().find(|s| s.step == "intake.restarts").unwrap();
    assert!(restart.fired.iter().all(|(_, n)| n.unwrap_or(0) > 0));
    let human = l.human();
    assert!(human.contains("db.write-lands(balance(a1))"), "{human}");
}
