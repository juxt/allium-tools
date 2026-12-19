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

const READ_COMMITTED: &str = "ReadCommittedStore(requests := requests, replies := replies, changes := postings)";
fn snapshot(check: &str) -> String {
    format!("SnapshotStore(requests := requests, replies := replies, changes := postings, check := {check})")
}

/// `LEDGER_01_MEMO=off|check` and `LEDGER_01_JOBS=n` change how the search runs (for timing it).
fn options() -> Options {
    let mut scope = Scope { state_cap: 2_000_000, ..Scope::default() };
    match std::env::var("LEDGER_01_MEMO").as_deref() {
        Ok("off") => scope.memo = allium_explore::memo::MemoMode::Off,
        Ok("check") => scope.memo = allium_explore::memo::MemoMode::Check,
        _ => {}
    }
    scope.jobs = std::env::var("LEDGER_01_JOBS").ok().and_then(|v| v.parse().ok());
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope, proofs: vec![], libraries, imports: None, record: None, no_recheck: false }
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
    let src = SPEC.replace("scratch-1 := SteadyMemory, scratch-2 := SteadyMemory", "scratch-1 := Memory, scratch-2 := Memory");
    assert_ne!(src, SPEC);
    src
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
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
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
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
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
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
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn at_the_roughest_provider_the_teller_forgets_and_debits_again() {
    // The specimen's "without SteadyMemory" run, 7 events.
    let l = ledger(&roughest(), Some(READ_COMMITTED), Some(7));
    let v = verdict(&l, "debited-once", READ_COMMITTED);
    assert_eq!(shape(&v), (Word::Fails, Some(7)));
    assert!(v.trace.as_ref().unwrap().summary.contains("process-restarts"));
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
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
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn never_names_an_action_of_the_provider() {
    let src = SPEC.replace("never(process-restarts)", "never(reboots)");
    let req = Request { scope: Some("two-tellers".into()), ..Request::default() };
    let errs = run_with(&src, &options(), &req).map(|_| ()).unwrap_err();
    assert!(errs.iter().any(|e| e.contains("`never(reboots)`: `Memory` has no action `reboots` of its own (it has `process-restarts`)")), "{errs:?}");
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn the_store_s_frames_advance_in_runs_ending_in_a_loop() {
    // Restated 2026-12-13 as bounded responses (`eventually` withdrawn): that each frame advances
    // is the search for a run ending in a loop, the old liveness check, with the same verdict.
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(12));
    for claim in ["answers-every-read: frame advances", "answers-every-commit: frame advances"] {
        assert_eq!(verdict(&l, claim, READ_COMMITTED).word, Word::NoViolationWithin, "{claim}");
    }
    // The teller's duty and the bank's progress are placeholders in the restatement: not checked.
    let text = l.human();
    assert!(text.contains("guarantee `takes-every-withdrawal` : <placeholder:"), "{text}");
    assert!(text.contains("guarantee `every-withdrawal-settles` : <placeholder:"), "{text}");
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn the_store_s_bound_of_two_replies_is_overtaken() {
    // The bound itself, a safety claim: one teller with two withdrawals in flight, the store
    // answers the second first, and the first waits through two replies (the bound 2 is the
    // specimen author's own, PB-17).
    let l = ledger(SPEC, Some(READ_COMMITTED), Some(12));
    let r = verdict(&l, "answers-every-read", READ_COMMITTED);
    assert_eq!(shape(&r), (Word::Fails, Some(4)));
    assert!(r.trace.as_ref().unwrap().note.contains("fails for tx = attempt(w1, first)"), "{}", r.trace.unwrap().note);
    assert_eq!(shape(&verdict(&l, "answers-every-commit", READ_COMMITTED)), (Word::Fails, Some(5)));
}

/// `LEDGER_01=1 cargo test -p allium-explore --test race_01_2026_12_12 print -- --nocapture`
/// prints the ledgers these tests read: every isolation level as written (the `two-tellers`
/// scope), and read committed at 12 steps.
#[test]
fn print() {
    if std::env::var("LEDGER_01").is_err() {
        return;
    }
    println!("{}", ledger(SPEC, None, None).human());
    println!("{}", ledger(SPEC, Some(READ_COMMITTED), Some(12)).human());
}

/// Every isolation level as written, with every step and claim the memo answers run again by the
/// machine (`--memo-check`), and on one thread with every instance explored: what the search
/// finds is the same.
#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn how_the_search_runs_changes_nothing_it_finds() {
    use allium_explore::memo::MemoMode;
    let run = |how: &dyn Fn(&mut Scope)| {
        let mut opts = options();
        how(&mut opts.scope);
        // What is compared is how the search runs; the re-check without each assumption (R1) has a
        // time limit of its own, so it is left out here.
        opts.no_recheck = true;
        let req = Request { scope: Some("two-tellers".into()), ..Request::default() };
        let l = run_with(SPEC, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
        let h = l.human();
        let at = h.find("== performance ==").unwrap_or(h.len());
        // How the run was asked for names the options that differ.
        let found: Vec<&str> = h[..at].lines().filter(|x| !x.starts_with("  asked for with") && !x.starts_with("  the default scope")).collect();
        let untimed: Vec<String> = l.performance.iter().map(|p| p.rsplit_once([',', ';']).map_or(p.as_str(), |(a, _)| a).to_string()).collect();
        format!("{}\n{}", found.join("\n"), untimed.join("\n"))
    };
    let reference = run(&|s| {
        s.memo = MemoMode::Off;
        s.jobs = Some(1);
        s.merge_unread = false;
    });
    assert_eq!(run(&|s| s.memo = MemoMode::Check), reference, "check mode");
    assert_eq!(run(&|_| {}), reference, "the default");
}
