//! Race-gallery specimen 04 (allium-rnd frontier/race-gallery/04-timeout-late-reply.allium, revised
//! 2026-12-12): a payment desk and a payment server, composed by `PaymentSystem` through their
//! parameters, over locally written channels and timer and the version-2 libraries, run end to end.
//!
//! The run lengths below are what the explorer finds; they agree with the specimen's `predicted:`
//! lines (allium-rnd frontier/race-gallery/results/04-ledger.txt has the comparison). What each
//! verdict rests on is checked as PRIN-11 asks, and what the search never did as METHOD-6 asks.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;
use std::sync::OnceLock;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-12/04-timeout-late-reply.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12");

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { state_cap: 4_000_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None }
}

fn ledger(scope: &str, cell: &[(&str, &str)]) -> Ledger {
    let req = Request { scope: Some(scope.into()), cell: cell.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(), ..Request::default() };
    run_with(SPEC, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn one_payment() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| ledger("one-payment", &[]))
}

fn verdict(l: &Ledger, claim: &str, dup: &str, db: &str, dedup: &str) -> CellVerdict {
    let want = Cell { bindings: vec![dup.into(), db.into(), dedup.into()], alts: vec![] };
    l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}")).cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?}")).clone()
}

fn shape(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

const CLAIMS: [&str; 3] = ["paid-once", "debited-at-most-once", "same-key-same-answer"];

#[test]
fn the_design_space_is_duplicates_by_store_by_dedup() {
    let l = one_payment();
    assert_eq!(l.cells.len(), 12);
    assert_eq!(l.bindings.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>(), ["requests.duplicates", "dedup-db", "dedup"]);
    assert!(l.tool.iter().all(|t| !t.contains("was hit")), "{:?}", l.tool);
}

#[test]
fn one_payment_verdicts_and_shortest_runs() {
    let l = one_payment();
    let f = Word::Fails;
    for c in CLAIMS {
        for dup in ["false", "true"] {
            for db in ["ledger-db", "VolatileStore"] {
                // No dedup: send, debit, time out and resend, debit again.
                assert_eq!(shape(&verdict(l, c, dup, db, "off")), (f, Some(4)), "{c} {dup} {db}");
                // A cache that restarts forgets the record: five events.
                if db == "VolatileStore" {
                    for k in ["keep-for(1)", "keep-for(8)"] {
                        assert_eq!(shape(&verdict(l, c, dup, db, k)), (f, Some(5)), "{c} {dup} {k}");
                    }
                }
            }
        }
        // The record kept one request: eight events through a desk restart, seven through duplicates.
        assert_eq!(shape(&verdict(l, c, "false", "ledger-db", "keep-for(1)")), (f, Some(8)), "{c}");
        assert_eq!(shape(&verdict(l, c, "true", "ledger-db", "keep-for(1)")), (f, Some(7)), "{c}");
        for dup in ["false", "true"] {
            assert_eq!(verdict(l, c, dup, "ledger-db", "keep-for(8)").word, Word::NoViolationWithin, "{c} {dup}");
        }
    }
}

#[test]
fn every_verdict_states_what_it_rests_on() {
    let l = one_payment();
    // A failure rests on the models its run takes part in, never on a placeholder it does not take.
    let v = verdict(l, "paid-once", "false", "ledger-db", "off");
    assert!(v.rests_on.iter().any(|r| r.starts_with("model: LossyChannel (written in this spec)")), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|r| !r.starts_with("placeholder:")), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|r| !r.contains("Kafka")), "{:?}", v.rests_on);
    // No violation within the scope rests on the scope, every model run, the placeholders the
    // search took, and the model left out.
    let v = verdict(l, "paid-once", "false", "ledger-db", "keep-for(8)");
    for want in ["scope `one-payment`", "placeholder: in action `hear` of `desk`", "placeholder: in TransactionalStore `process-restarts`", "model: TransactionalStore (library store, version 2)", "left out: `postings`", "given `key` where"] {
        assert!(v.rests_on.iter().any(|r| r.contains(want)), "{want} not in {:?}", v.rests_on);
    }
    // No verdict word carries the old `placeholder:` prefix.
    assert!(l.human().lines().all(|x| !x.contains("placeholder:holds") && !x.contains("placeholder:fails") && !x.contains("placeholder:no-violation")));
}

#[test]
fn a_dead_forget_is_linked_to_the_claims_it_could_affect() {
    let l = one_payment();
    let line = l.never_taken.iter().find(|x| x.starts_with("server.forget")).unwrap_or_else(|| panic!("{:?}", l.never_taken));
    assert!(line.contains("dedup = keep-for(8)") && !line.contains("keep-for(1)"), "{line}");
    for c in CLAIMS {
        assert!(line.contains(&format!("`{c}`")), "{line}");
    }
}

#[test]
fn an_input_the_desk_does_not_wait_for_is_ignored_not_refused() {
    let l = one_payment();
    let line = l.ignored.iter().find(|x| x.starts_with("timer.fires / desk ignores it")).unwrap_or_else(|| panic!("{:?}", l.ignored));
    assert!(line.contains("taken in every cell"), "{line}");
}

#[test]
fn another_payment_ages_the_record() {
    let l = ledger("two-payments", &[("requests.duplicates", "false"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(1)")]);
    assert_eq!(shape(&verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)")), (Word::Fails, Some(7)));
}

#[test]
fn deep_enough_for_forget_no_lifetime_survives() {
    let l = ledger("deep", &[("requests.duplicates", "true"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(8)")]);
    let v = verdict(&l, "paid-once", "true", "ledger-db", "keep-for(8)");
    assert_eq!(shape(&v), (Word::Fails, Some(21)));
    assert!(v.trace.unwrap().summary.contains("server.forget(k1)"));
}
