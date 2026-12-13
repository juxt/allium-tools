//! Race-gallery specimen 01 (allium-rnd frontier/race-gallery/01-lost-update.allium, evening revision
//! of 2026-12-12): two tellers, one database reached through two rendezvous queues, the isolation
//! level as the design space. The fixture's changes from the specimen are listed in its `FIXTURE`
//! comments (allium-rnd frontier/race-gallery/results/01-ledger.txt has the full ledger and the
//! comparison with the specimen's `predicted:` lines).
//!
//! `SteadyMemory.never-restarts` is a placeholder assertion, so it does not narrow the model: the
//! tellers' memory restarts, and the run lengths below are the specimen's "roughest provider"
//! predictions. With the tellers' scratch in a store their restart leaves untouched, the main
//! predictions are reproduced.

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

/// The tellers' scratch in a store that a restart leaves untouched: what `SteadyMemory` asserts.
fn steady() -> String {
    let src = SPEC.replace("scratch-1: SteadyMemory, scratch-2: SteadyMemory", "scratch-1: TransactionalStore, scratch-2: TransactionalStore");
    assert_ne!(src, SPEC);
    src
}

#[test]
fn with_steady_tellers_the_isolation_level_decides_the_lost_update() {
    let l = ledger(&steady(), None, None);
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
fn a_placeholder_assertion_does_not_stop_a_teller_restarting() {
    // As written, `SteadyMemory.never-restarts` is listed but narrows nothing: the teller forgets
    // and takes a withdrawal again (the specimen's "without SteadyMemory" run, 7 events).
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(7));
    let v = verdict(&l, "debited-once", READ_COMMITTED);
    assert_eq!(shape(&v), (Word::Fails, Some(7)));
    assert!(v.trace.as_ref().unwrap().summary.contains("process-restarts"));
    let line = v.rests_on.iter().find(|r| r.contains("SteadyMemory.never-restarts")).unwrap_or_else(|| panic!("{:?}", v.rests_on));
    assert!(line.contains("not narrowed"), "{line}");
}

#[test]
fn liveness_is_reported_as_not_checked() {
    let l = ledger(&steady(), Some(READ_COMMITTED), Some(2));
    let text = l.human();
    assert!(text.contains("guarantee `every-withdrawal-settles` of `Bank` is not checked: liveness (model loops not built)"), "{text}");
    assert!(text.contains("is not checked: liveness (model loops not built)") && text.contains("takes-every-withdrawal"), "{text}");
}
