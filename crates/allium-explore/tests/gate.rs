//! The gate of the collapsed claim model, as fixed expectations: the target's expected outcomes
//! (allium-rnd frontier/showcase/allium/PaymentIntakeOnLibrary.allium, "WHAT THE TOOL SHOULD
//! REPORT"), per store binding, at a small scope (one of each open type but two accounts;
//! numbers up to 1; runs up to 6 steps, the length of the shortest double application).
//!
//! Where the tool's run differs in detail from the hand-worked expectation, the cause is
//! recorded at the expectation, never adjusted away.

mod common;
use allium_explore::ledger::{CellVerdict, Ledger, ProofRoute, Word};
use common::*;
use std::sync::OnceLock;

fn gate() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let l = ledger(TARGET, small(6), true);
        println!("{}", l.human());
        l
    })
}

fn word_len(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

const ACKS: [&str; 2] = ["on-take", "on-applied"];
const F: Word = Word::Fails;

#[test]
fn the_design_space_table_matches_the_expectations() {
    let l = gate();
    for ack in ACKS {
        // exactly-once: volatile and durable fail (a restart between the two takes of one
        // record), transactional holds for every size.
        assert_eq!(word_len(&cell(l, "exactly-once", "VolatileStore", ack)), (F, Some(6)), "{ack}");
        assert_eq!(word_len(&cell(l, "exactly-once", "DurableStore", ack)), (F, Some(6)), "{ack}");
        // Proved assuming the `where` of `to` (and of `key`): weakness is contagious (PRIN-11 as
        // amended 2026-12-16).
        assert_eq!(cell(l, "exactly-once", "TransactionalStore", ack).word, Word::HoldsAssuming, "{ack}");
        assert_eq!(cell(l, "lockstep", "TransactionalStore", ack).word, Word::HoldsAssuming, "{ack}");
        // conserved: a volatile restart empties the balances at once; a durable restart can keep
        // the debit without the credit; transactional: no violation within the scope (no proof:
        // the kernel library has no lemmas about finite sums yet).
        assert_eq!(word_len(&cell(l, "conserved", "VolatileStore", ack)), (F, Some(1)), "{ack}");
        assert_eq!(word_len(&cell(l, "conserved", "DurableStore", ack)), (F, Some(5)), "{ack}");
        assert_eq!(cell(l, "conserved", "TransactionalStore", ack).word, Word::NoViolationWithin, "{ack}");
        for store in ["VolatileStore", "DurableStore", "TransactionalStore"] {
            // acked-means-applied: holds under on-applied (applied is ghost, so no restart
            // undoes it), fails under on-take (acknowledged before it is applied).
            let a = cell(l, "acked-means-applied", store, ack);
            if ack == "on-applied" {
                assert_eq!(a.word, Word::HoldsAssuming, "{store}");
                assert!(a.assuming.iter().any(|x| x == "the `where` of to (asserted, not proved)"), "{:?}", a.assuming);
            } else {
                assert_eq!(word_len(&a), (F, Some(3)), "{store}");
            }
            // prompt-answer: not claimed under on-take; under on-applied the intake may commit
            // past a record it has not answered (commit has no guard).
            let p = cell(l, "prompt-answer", store, ack);
            if ack == "on-applied" {
                assert_eq!(word_len(&p), (F, Some(3)), "{store}");
                assert_eq!(p.trace.as_ref().unwrap().summary, "source.append(r1), take(t1), commit(p1)");
            } else {
                assert_eq!(p.word, Word::NotClaimed, "{store}");
            }
        }
    }
}

#[test]
fn the_counterexamples_name_the_providers_steps() {
    let l = gate();
    // Volatile: the second application needs a zero amount, since the restart emptied the
    // balance the first one debited (the previous attempt predicted this).
    let v = cell(l, "exactly-once", "VolatileStore", "on-applied");
    let t = v.trace.as_ref().unwrap();
    assert_eq!(t.summary, "source.append(r1), take(t1), apply(t1), intake.restarts, take(t1), apply(t1)");
    assert!(t.instance.contains("amount 0"), "{}", t.instance);
    assert!(v.fails_under.iter().any(|f| f.starts_with("`intake.restarts`: process `intake` restarts")), "{:?}", v.fails_under);
    // Durable: the shortest run lands nothing at all; the restart takes back the debit, the
    // credit and the dedup record together, and the transfer is applied again from scratch.
    let d = cell(l, "exactly-once", "DurableStore", "on-applied");
    assert_eq!(d.trace.as_ref().unwrap().summary, "source.append(r1), take(t1), apply(t1), intake.restarts, take(t1), apply(t1)");
    // conserved, durable: the debit lands, the restart loses the credit.
    let c = cell(l, "conserved", "DurableStore", "on-applied");
    assert_eq!(c.trace.as_ref().unwrap().summary, "source.append(r1), take(t1), apply(t1), db.write-lands(balance(a1)), intake.restarts");
    assert!(c.fails_under.iter().any(|f| f.contains("DurableStore `write-lands` (bound to `db`) lands a write of `balance`")));
}

#[test]
fn what_each_verdict_depends_on_is_computed() {
    let l = gate();
    let h = cell(l, "exactly-once", "TransactionalStore", "on-applied");
    assert_eq!(h.depends_on[0], "no provider guarantee (the proof covers every provider action directly)");
    assert!(h.depends_on[1].contains("Kafka-3-7-1 (library log, version 1) as `source`"), "{:?}", h.depends_on);
    assert!(h.depends_on[1].contains("TransactionalStore (library store, version 1) as `db`"));
    assert!(h.depends_on.iter().any(|d| d.starts_with("axioms: the spec's conditions on the world (the `where` of key")), "{:?}", h.depends_on);
    assert!(h.proof.starts_with("proved, assuming what the verdict lists, for every size (PaymentIntakeOnLibrary.proofs"), "{}", h.proof);
}

#[test]
fn the_reopened_store_contradicts_its_own_restart() {
    let l = gate();
    let e = l.entries.iter().find(|e| e.name == "crash-preserves-lockstep").unwrap();
    assert_eq!(e.kind, "asserted");
    assert!(e.lines.iter().any(|x| x.starts_with(
        "`crash-preserves-lockstep`, added by this team to VolatileStore (version 1), contradicts VolatileStore's own `process-restarts` (bound to `db`; here part of `intake.restarts`), which empties `seen`"
    )), "{:?}", e.lines);
    // It is checked only where VolatileStore holds `seen`.
    assert_eq!(e.cells.len(), 2);
    assert!(e.lines.iter().any(|x| x.starts_with("db = DurableStore: `crash-preserves-lockstep`") && x.contains("is not checked in this design")));
    assert_eq!(word_len(&cell(l, "crash-preserves-lockstep", "VolatileStore", "on-applied")), (F, Some(4)));
}

#[test]
fn the_providers_guarantees_are_checked_against_the_composed_design() {
    let l = gate();
    for g in ["source.kept", "source.in-order", "source.nothing-skipped"] {
        let e = l.entries.iter().find(|e| e.name == g).unwrap();
        assert_eq!(e.kind, "provider guarantee");
        assert_eq!(e.owner, "Kafka-3-7-1, bound to `source`");
        for v in &e.cells {
            assert_eq!(v.word, Word::NoViolationWithin, "{g}");
        }
    }
}

#[test]
fn nothing_is_silent() {
    let l = gate();
    let not_elab: Vec<&str> = l.entries.iter().filter(|e| e.word == Some(Word::NotElaborated)).map(|e| e.text.as_str()).collect();
    for expected in [
        "watch `ack-latency`",
        "guarantee `finished-writes-survive` of `DurableStore`",
        "guarantee `an-action-commits-whole` of `TransactionalStore`",
        "in library file log.allium: <placeholder: reopen a provider version",
    ] {
        assert!(not_elab.iter().any(|t| t.contains(expected)), "missing {expected}: {not_elab:?}");
    }
    assert!(l.findings.iter().any(|f| f.contains("`acked`, `declined` are not placed in the deployment")), "{:?}", l.findings);
    assert_eq!(l.tool, ["none: every exploration ran to its bound, within the memory budget and the time budget"]);
    // Non-vacuity of the frame bound: a run in which the frame passes a bound with the answer given.
    let p = cell(l, "prompt-answer", "TransactionalStore", "on-applied");
    let ex = p.exercised.as_ref().expect("prompt-answer exercised");
    assert!(ex.summary.ends_with("commit(p1)"), "{}", ex.summary);
}

#[test]
fn the_json_ledger_carries_the_same_entries() {
    let j = gate().json();
    for key in ["\"bindings\"", "\"fixed\"", "\"providers\"", "\"depends_on\"", "\"fails_under\"", "\"findings\"", "\"asserted\""] {
        assert!(j.contains(key), "missing {key}");
    }
}

#[test]
fn cells_with_neither_a_proof_nor_a_counterexample_say_what_would_raise_confidence() {
    let l = gate();
    // conserved, transactional: no proof (one obligation open), no violation within the scope.
    let c = cell(l, "conserved", "TransactionalStore", "on-applied");
    let r = c.to_raise.as_ref().expect("a cell with neither says what would raise confidence");
    match &r.proof {
        ProofRoute::Open { obligations, .. } => assert_eq!(obligations, &["action `apply(t)` preserves `conserved`"]),
        other => panic!("{other:?}"),
    }
    // One more of the type it quantifies over, two more steps (runs reached the bound).
    assert_eq!(r.search, ["--size Currency=2", "--steps 8"]);
    assert_eq!(r.line(), "a proof (obligations open: action `apply(t)` preserves `conserved`), or a wider scope (for example `--size Currency=2 --steps 8`)");
    // Proved and failing cells need nothing more.
    assert!(cell(l, "exactly-once", "DurableStore", "on-applied").to_raise.is_none());
    let h = cell(l, "exactly-once", "TransactionalStore", "on-applied");
    assert!(h.to_raise.is_none());
    // A proved cell is searched in full too (proof first, 2026-12-11): the search agrees.
    assert!(h.search.starts_with("no violation in"), "{}", h.search);
    assert!(h.trace.is_none());
    assert!(h.exercised.is_some());
    let human = l.human();
    assert!(human.contains("  asked for with: `--size 1 --size Account=2 --numbers 1 --steps 6`"), "{human}");
    assert!(human.contains("\n== confidence ==\n"));
}

#[test]
fn the_json_ledger_carries_trust_and_what_would_raise_confidence() {
    let j = gate().json();
    for key in ["\"trust\"", "\"to_raise_confidence\"", "\"obligations_open\"", "\"scope_options\"", "\"scope_is_default\"", "\"cells_by_trust\"", "\"timing_ms\""] {
        assert!(j.contains(key), "missing {key}");
    }
    assert!(j.contains("\"trust\": \"proof-assuming\"") && j.contains("\"trust\": \"counterexample\"") && j.contains("\"trust\": \"search-within-scope\""));
}
