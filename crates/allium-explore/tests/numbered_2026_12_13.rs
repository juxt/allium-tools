//! State keyed by a number (2026-12-13; unblocks race-gallery specimen 10): kept for every key
//! within the scope's numbers; a write at a key beyond them cuts the run there, and the ledger
//! says so (the search is incomplete), never dropping the write silently.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Overrides, Request, Word};
use std::path::Path;

const SPEC: &str = include_str!("fixtures/2026-12-13/numbered.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

fn ledger(numbers: u64) -> Ledger {
    let libraries = ["log"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let opts = Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
    let req = Request { scope: Some("two".into()), overrides: Overrides { numbers: Some(numbers), ..Overrides::default() }, ..Request::default() };
    run_with(SPEC, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let want = Cell { bindings: vec![], alts: vec![] };
    l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap().cells.iter().find(|v| v.cell == want).unwrap().clone()
}

#[test]
fn slots_keyed_by_number_are_kept_within_the_scope() {
    // Two items, numbers up to 2: both slots fit.
    let l = ledger(2);
    assert_eq!(verdict(&l, "first-slot-first").word, Word::NoViolationWithin, "{}", l.human());
    assert!(l.tool.iter().all(|t| !t.contains("beyond the scope's numbers")), "{:?}", l.tool);
    // `all(pattern -> condition)` (2026-12-13): every message matches and its condition holds.
    assert_eq!(verdict(&l, "within-two").word, Word::NoViolationWithin, "{}", l.human());
    // The slot written is shown by its number.
    let steps = l.human();
    assert!(steps.contains("keeper.put"), "{steps}");
}

#[test]
fn a_write_beyond_the_numbers_is_reported_not_dropped() {
    // Numbers up to 0: the second item's slot (1) has no place; the run is cut there and the
    // verdict is no longer "no violation within" the scope.
    let l = ledger(0);
    let line = l.tool.iter().find(|t| t.contains("writes `keeper.slot` at a key beyond the scope's numbers (up to 0)")).unwrap_or_else(|| panic!("{:?}", l.tool));
    assert!(line.contains("the run is cut there, so the search is incomplete") && line.contains("first after 1 steps"), "{line}");
    assert_eq!(verdict(&l, "first-slot-first").word, Word::UnknownWithin);
}

#[test]
fn all_fails_where_one_message_breaks_its_condition() {
    let src = SPEC.replace("all(kept(_, n) -> n <= 1)", "all(kept(_, n) -> n <= 0)");
    let libraries = ["log"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let opts = Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
    let req = Request { scope: Some("two".into()), overrides: Overrides { numbers: Some(2), ..Overrides::default() }, ..Request::default() };
    let l = run_with(&src, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = verdict(&l, "within-two");
    assert_eq!((v.word, v.trace.map(|t| t.len)), (Word::Fails, Some(2)));
}
