//! Race-gallery specimen 01 (allium-rnd frontier/race-gallery/01-lost-update.allium, evening revision
//! of 2026-12-12): two tellers, one database reached through two rendezvous queues, the isolation
//! level as the design space. The fixture's changes from the specimen are listed in its `FIXTURE`
//! comments (allium-rnd frontier/race-gallery/results/01-ledger.txt has the full ledger and the
//! comparison with the specimen's `predicted:` lines).
//!
//! Since 2026-12-13 an `asserts` must assert: `SteadyMemory.never-restarts` is written as the claim
//! `never(process-restarts)`, which narrows the model (runs that restart a teller's memory are not
//! explored), and the main predictions are reproduced as written. With the tellers' scratch bound
//! to plain `Memory` (the roughest provider), the specimen's "without SteadyMemory" run appears.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Overrides, Request, Word};
use std::path::Path;

const SPEC: &str = include_str!("fixtures/race-gallery/01-lost-update.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

const READ_COMMITTED: &str = "ReadCommittedStore(requests: requests, replies: replies, changes: postings)";
fn snapshot(check: &str) -> String {
    format!("SnapshotStore(requests: requests, replies: replies, changes: postings, check: {check})")
}

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None }
}

fn ledger(src: &str, db: Option<&str>, steps: Option<u32>) -> Ledger {
    let req = Request {
        scope: Some("two-tellers".into()),
        cell: db.map(|d| vec![("db".to_string(), d.to_string())]).unwrap_or_default(),
        overrides: Overrides { steps, ..Overrides::default() },
        ..Request::default()
    };
    run_with(src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str, db: &str) -> CellVerdict {
    let want = Cell { bindings: vec![db.into()], alts: vec![] };
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}"));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?}")).clone()
}

fn shape(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

/// The tellers' scratch in plain `Memory`, which restarts: the roughest provider (METHOD-6).
fn roughest() -> String {
    let src = SPEC.replace("scratch-1: SteadyMemory, scratch-2: SteadyMemory", "scratch-1: Memory, scratch-2: Memory");
    assert_ne!(src, SPEC);
    src
}

#[test]
fn as_written_the_isolation_level_decides_the_lost_update() {
    let l = ledger(SPEC, None, None);
    let f = Word::Fails;
    // Read committed and an unchecked snapshot lose an update: both read, both commit.
    for db in [READ_COMMITTED.to_string(), snapshot("unchecked")] {
        assert_eq!(shape(&verdict(&l, "conserved", &db)), (f, Some(6)), "{db}");
    }
    // First committer wins, and optimistic validation, abort the second writer.
    for db in [snapshot("write-write"), snapshot("read-write")] {
        assert_eq!(verdict(&l, "conserved", &db).word, Word::NoViolationWithin, "{db}");
    }
    for db in [READ_COMMITTED.to_string(), snapshot("unchecked"), snapshot("write-write"), snapshot("read-write")] {
        assert_eq!(verdict(&l, "debited-once", &db).word, Word::NoViolationWithin, "{db}");
    }
}

#[test]
fn the_lost_update_rests_on_the_durability_promise_it_is_read_through() {
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(6));
    let v = verdict(&l, "conserved", READ_COMMITTED);
    assert_eq!(shape(&v), (Word::Fails, Some(6)));
    assert!(v.rests_on.iter().any(|r| r.starts_with("durability promise: `KeptKafka.appended-is-kept`")), "{:?}", v.rests_on);
    // Both withdrawals read the opening balance before either commits.
    let t = v.trace.unwrap();
    assert!(t.summary.contains("db.decide"), "{}", t.summary);
}

#[test]
fn a_written_assertion_narrows_the_model_and_is_listed() {
    // `never(process-restarts)` leaves every run that restarts a teller's memory unexplored: the
    // double debit needs one, so none is found, and the verdict lists the assumption.
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(7));
    let v = verdict(&l, "debited-once", READ_COMMITTED);
    assert_eq!(v.word, Word::NoViolationWithin);
    let line = v.rests_on.iter().find(|r| r.contains("SteadyMemory.never-restarts")).unwrap_or_else(|| panic!("{:?}", v.rests_on));
    assert!(line.starts_with("assumption: ") && line.contains("runs that take it are not explored"), "{line}");
    assert!(l.never_taken.iter().all(|x| !x.contains("process-restarts")), "{:?}", l.never_taken);
}

#[test]
fn at_the_roughest_provider_the_teller_forgets_and_debits_again() {
    // The specimen's "without SteadyMemory" run, 7 events.
    let l = ledger(&roughest(), Some(READ_COMMITTED), Some(7));
    let v = verdict(&l, "debited-once", READ_COMMITTED);
    assert_eq!(shape(&v), (Word::Fails, Some(7)));
    assert!(v.trace.as_ref().unwrap().summary.contains("process-restarts"));
}

#[test]
fn a_placeholder_assertion_is_an_error() {
    let src = SPEC.replace("asserts never-restarts : never(process-restarts)", "asserts never-restarts : <placeholder: process-restarts never happens>");
    assert_ne!(src, SPEC);
    let req = Request { scope: Some("two-tellers".into()), ..Request::default() };
    let errs = run_with(&src, &options(), &req).map(|_| ()).unwrap_err();
    assert!(
        errs.iter().any(|e| e.contains("asserts `never-restarts` of `SteadyMemory`") && e.contains("says nothing the tool can use") && e.contains("Write the claim")),
        "{errs:?}"
    );
}

#[test]
fn never_names_an_action_of_the_provider() {
    let src = SPEC.replace("never(process-restarts)", "never(reboots)");
    let req = Request { scope: Some("two-tellers".into()), ..Request::default() };
    let errs = run_with(&src, &options(), &req).map(|_| ()).unwrap_err();
    assert!(errs.iter().any(|e| e.contains("`never(reboots)`: `Memory` has no action `reboots` of its own (it has `process-restarts`)")), "{errs:?}");
}

#[test]
fn liveness_promises_are_searched_for_runs_ending_in_a_loop() {
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(12));
    // The store's promises, fair to the store's own actions, and each teller's.
    for claim in ["answers-every-read", "answers-every-commit", "takes-every-withdrawal", "teller-2.takes-every-withdrawal"] {
        assert_eq!(verdict(&l, claim, READ_COMMITTED).word, Word::NoViolationWithin, "{claim}");
    }
    // The bank's promise waits for a decline nothing publishes: a placeholder, so not checked.
    let text = l.human();
    assert!(text.contains("guarantee `every-withdrawal-settles` of `Bank` is not checked: a liveness promise with a placeholder in it"), "{text}");
}

#[test]
fn without_the_placeholder_a_declined_withdrawal_never_settles() {
    // Read with the placeholder left out, the promise relies on the store's (checked first) and
    // fails where a withdrawal is declined: nothing more ever happens to it.
    let src = SPEC.replace(
        "every w. eventually(emitted(postings) |> contains(debited(w, _, _, _))\n                        or <placeholder: w was declined; nothing publishes a decline>)",
        "every w. eventually(emitted(postings) |> contains(debited(w, _, _, _)))",
    );
    assert_ne!(src, SPEC);
    let l = ledger(&src, Some(READ_COMMITTED), Some(12));
    let v = verdict(&l, "every-withdrawal-settles", READ_COMMITTED);
    assert_eq!((v.word, v.bound.as_str()), (Word::FailsLoop, "2 steps, then the last state for ever"));
    assert!(v.rests_on.iter().any(|r| r.contains("`answers-every-commit`, `answers-every-read`")), "{:?}", v.rests_on);
    assert!(v.rests_on[0].contains("the actions of `teller-1` and `teller-2` only"), "{:?}", v.rests_on);
}
