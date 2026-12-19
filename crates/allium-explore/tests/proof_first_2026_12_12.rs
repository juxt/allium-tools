//! Proof first (allium-rnd DECISIONS.md 2026-12-11, "verdict strategy and scopes as values"), on
//! the payment intake at the spec's scope `quick`, every cell of the design space.
//!
//! The gate: every "proved for every size" verdict is kernel-checked and agrees with the search,
//! which runs in full on proved cells too. A proved claim with a violation at any scope run is a
//! soundness bug, so the agreement is asserted for every claim in every cell. The proofs the tool
//! finds today are pinned too, and so are the cells where it must not find one (the search has a
//! counterexample there).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;
use std::sync::OnceLock;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");

fn libraries() -> Vec<LibrarySource> {
    ["log", "kafka-3-7-1", "store"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

fn quick() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let src: String = SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n");
        let opts = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, proofs: vec![], libraries: libraries(), imports: None, record: None, no_recheck: false, failed_proofs: None };
        let req = Request { scope: Some("quick".into()), ..Request::default() };
        run_with(&src, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
    })
}

fn cell<'a>(l: &'a Ledger, claim: &str, store: &str, out: &str, ack: &str) -> &'a CellVerdict {
    let want = Cell { bindings: vec![store.into(), out.into()], alts: vec![ack.into()] };
    l.entries.iter().find(|e| e.name == claim).unwrap_or_else(|| panic!("no claim {claim}")).cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?}"))
}

const ACKS: [&str; 2] = ["on-take", "on-applied"];

#[test]
fn every_proof_agrees_with_the_search_in_every_cell() {
    let l = quick();
    assert!(l.tool.iter().all(|t| !t.contains("SOUNDNESS BUG") && !t.contains("was hit")), "{:?}", l.tool);
    let mut proved = 0;
    for e in &l.entries {
        for v in &e.cells {
            // Proved, plainly or assuming what the verdict lists (PRIN-11 as amended).
            if matches!(v.word, Word::Holds | Word::HoldsAssuming) {
                proved += 1;
                assert!(v.trace.is_none(), "{} {:?}: proved, yet the search found a violation", e.name, v.cell);
                assert!(v.search.starts_with("no violation in"), "{} {:?}: the search did not run in full: {}", e.name, v.cell, v.search);
                let plain = v.word == Word::Holds;
                assert!(v.proof.starts_with(if plain { "proved for every size" } else { "proved, assuming what the verdict lists, for every size" }) && v.proof.contains("checked by the proof kernel"), "{}", v.proof);
                assert_eq!(plain, v.assuming.is_empty(), "{:?}", v.assuming);
                assert!(v.warnings.iter().all(|w| !w.contains("SOUNDNESS")), "{:?}", v.warnings);
            }
        }
    }
    assert!(proved > 0, "nothing was proved: the agreement test would be empty");
}

#[test]
fn lockstep_and_same_entry_are_proved_with_a_transactional_store_and_the_dual_write() {
    let l = quick();
    for ack in ACKS {
        // Proved assuming the `where` of `key` and the placeholders (PRIN-11 as amended).
        let v = cell(l, "lockstep", "TransactionalStore", "payments-out", ack);
        assert_eq!(v.word, Word::HoldsAssuming, "{}", v.proof);
        assert!(v.proof.contains("any part of `payments-out.unsent`"), "{}", v.proof);
        let v = cell(l, "same-entry-for-each-transfer", "TransactionalStore", "payments-out", ack);
        assert_eq!(v.word, Word::HoldsAssuming, "{}", v.proof);
        assert!(v.proof.contains("using `lockstep` as proof steps"), "{}", v.proof);
        assert!(v.depends_on.iter().any(|d| d.contains("`key.where`") || d.contains("the `where` of key")), "{:?}", v.depends_on);
    }
}

#[test]
fn where_the_search_has_a_counterexample_no_proof_is_found() {
    let l = quick();
    let mut failing = 0;
    for e in &l.entries {
        for v in e.cells.iter().filter(|v| v.word == Word::Fails) {
            failing += 1;
            assert!(v.proof.starts_with("not proved"), "{} {:?}: {}", e.name, v.cell, v.proof);
        }
    }
    assert!(failing > 0);
    // lockstep fails on the other stores; the prover stops cleanly at the store's restart.
    for store in ["VolatileStore", "DurableStore"] {
        let v = cell(l, "lockstep", store, "payments-out", "on-applied");
        assert_eq!(v.word, Word::Fails);
        assert!(v.proof.starts_with("not proved"), "{}", v.proof);
    }
}

// ---- Proofs that satisfy `Invariant` (2026-12-12) ----------------------------------------------

#[test]
fn same_key_same_answer_is_proved_through_its_proof_on_transactional_cells_with_the_dual_write() {
    let l = quick();
    for ack in ACKS {
        let v = cell(l, "same-key-same-answer", "TransactionalStore", "payments-out", ack);
        assert_eq!(v.word, Word::HoldsAssuming, "{}", v.proof);
        assert!(v.proof.starts_with("proved, assuming what the verdict lists, for every size by the proof `replies-match-store`, which satisfies `Invariant(PaymentIntake, same-key-same-answer)`"), "{}", v.proof);
        assert!(v.trace.is_none());
        // Its `holds` too, as a claim: proved, and the search agrees.
        let h = cell(l, "replies-match-store", "TransactionalStore", "payments-out", ack);
        assert_eq!(h.word, Word::HoldsAssuming, "{}", h.proof);
    }
}

#[test]
fn where_the_proof_does_not_satisfy_invariant_the_counterexample_to_induction_is_shown() {
    let l = quick();
    // The cache forgets on its own restart; the durable store keeps only what had landed.
    for (store, step) in [("VolatileStore", "ledger-db.restarts"), ("DurableStore", "intake.restarts")] {
        for ack in ACKS {
            let v = cell(l, "same-key-same-answer", store, "payments-out", ack);
            assert_ne!(v.word, Word::Holds);
            assert!(v.proof.starts_with("not proved: the proof `replies-match-store` does not satisfy `Invariant(PaymentIntake, same-key-same-answer)` here"), "{}", v.proof);
            let cti = format!("counterexample to induction (searched among reachable states only): `replies-match-store` is true in every state of the run below up to the last step, and the last step, `{step}`, makes it false, the step whose obligation is open:");
            assert!(v.proof.contains(&cti), "{store} {ack}: {}", v.proof);
            // The `holds` row fails there, at that step.
            let h = cell(l, "replies-match-store", store, "payments-out", ack);
            assert_eq!(h.word, Word::Fails);
            assert!(h.trace.as_ref().unwrap().summary.ends_with(step), "{}", h.trace.as_ref().unwrap().summary);
        }
    }
    // With an outbox and a transactional store, `holds` is not violated in any reachable state, yet
    // automation proves no step that moves a message out of a queue `holds` does not read; the
    // ledger says plainly that only reachable states were searched.
    let v = cell(l, "same-key-same-answer", "TransactionalStore", "Outbox", "on-take");
    assert!(v.proof.contains("counterexample to induction: none among the reachable states within the scope"), "{}", v.proof);
    assert!(v.proof.contains("environment step `out.relay(m)` preserves `replies-match-store`"), "{}", v.proof);
}
