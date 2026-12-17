//! Ground truth: the hand-written proofs of `allium-kernel/tests/payment_intake.kf`, adapted,
//! discharge the obligations of the composed target for `lockstep` and `exactly-once` where the
//! store commits an action's writes whole; and the controls that show the proofs are not
//! passing by accident.

mod common;
use allium_elab::proofs::{read_proof_file, Discharge};
use allium_elab::report::verdict_text;
use common::*;

fn verdicts(src: &str, store: &str, proofs: &str, gs: &[&str]) -> Vec<allium_elab::proofs::Verdict> {
    let mut e = elaborate(src, store);
    let file = read_proof_file(proofs).unwrap_or_else(|m| panic!("{m}"));
    let vs = e.check_proofs(&file, gs).unwrap_or_else(|m| panic!("{m}"));
    for v in &vs {
        println!("{}", verdict_text(v));
    }
    vs
}

fn how<'a>(v: &'a allium_elab::proofs::Verdict, headline: &str) -> &'a Discharge {
    &v.obligations
        .iter()
        .find(|(h, _)| h == headline)
        .unwrap_or_else(|| panic!("no obligation {headline}"))
        .1
}

#[test]
fn lockstep_and_exactly_once_hold_with_a_transactional_store() {
    let vs = verdicts(TARGET, "TransactionalStore", PROOFS, &["lockstep", "exactly-once"]);
    for v in &vs {
        assert!(v.checked.is_some(), "{}", verdict_text(v));
        assert_eq!(v.covers, "any source.acks, any ack-point");
        assert!(v.rests_on.contains(&"key.where".to_string()), "keys unique");
    }
    let (lockstep, exactly_once) = (&vs[0], &vs[1]);
    // Initially, seven actions, eight steps of Kafka and the process restart.
    assert_eq!(lockstep.obligations.len(), 17);
    // exactly-once rests on lockstep's obligations too (by lockstep).
    assert_eq!(exactly_once.obligations.len(), 34);
    assert_eq!(how(lockstep, "action `apply(t)` preserves `lockstep`"), &Discharge::Given);
    assert_eq!(how(exactly_once, "action `apply(t)` preserves `exactly-once`"), &Discharge::Given);
    // Everything else is bookkeeping, found by the search, the restart included: a
    // transactional store keeps `seen` with the balances, and `applied` is ghost.
    assert_eq!(how(lockstep, "environment step `intake.restarts` preserves `lockstep`"), &Discharge::Search);
    for v in &vs {
        let searched = v.obligations.iter().filter(|(_, d)| *d == Discharge::Search).count();
        let given = v.obligations.iter().filter(|(_, d)| *d == Discharge::Given).count();
        assert_eq!(searched + given, v.obligations.len());
    }
}

#[test]
fn the_verdicts_need_the_argument() {
    // With no proofs given, the search discharges the bookkeeping but not the argument.
    let vs = verdicts(TARGET, "TransactionalStore", "(proofs)", &["lockstep"]);
    assert!(vs[0].checked.is_none());
    assert!(matches!(how(&vs[0], "action `apply(t)` preserves `lockstep`"), Discharge::Open(_)));
}

#[test]
fn a_store_that_loses_the_dedup_record_breaks_the_proof_at_the_restart() {
    // The same proofs, the other stores: the argument still checks, and the restart is where
    // the proof stops. A volatile store empties `seen`; a durable one keeps only what had
    // landed. `applied` is ghost, so it survives both.
    for store in ["VolatileStore", "DurableStore"] {
        let vs = verdicts(TARGET, store, PROOFS, &["lockstep"]);
        assert!(vs[0].checked.is_none(), "{store}");
        assert_eq!(how(&vs[0], "action `apply(t)` preserves `lockstep`"), &Discharge::Given);
        assert!(matches!(how(&vs[0], "environment step `intake.restarts` preserves `lockstep`"), Discharge::Open(_)));
    }
}

#[test]
fn acked_means_applied_holds_for_every_store() {
    for store in ["VolatileStore", "DurableStore", "TransactionalStore"] {
        let vs = verdicts(TARGET, store, ACKED_PROOFS, &["acked-means-applied"]);
        assert!(vs[0].checked.is_some(), "{store}");
        assert_eq!(vs[0].covers, "any source.acks, ack-point = on-applied");
        // ack-on-take cannot fire when ack-point = on-applied: found by the search.
        assert_eq!(how(&vs[0], "action `ack-on-take(t)` preserves `acked-means-applied`"), &Discharge::Search);
    }
}

#[test]
fn a_condition_on_settings_scopes_the_claim() {
    // `prompt-answer` is claimed only where ack-point = on-applied: under on-take its
    // condition is not met, which the proof side reports.
    let vs = verdicts(TARGET, "TransactionalStore", "(proofs (settings (ack-point on-take)))", &["prompt-answer"]);
    assert!(vs[0].checked.is_none());
    assert_eq!(
        how(&vs[0], "`prompt-answer` is claimed only where ack-point == on-applied"),
        &Discharge::Open("these settings do not meet its condition `ack-point == on-applied`".into())
    );
}

#[test]
fn a_wrong_proof_is_rejected() {
    // `Or.inl` where the case needs `Or.inr`.
    let wrong = PROOFS.replace("(fun (_) (Or.inr (Eq.congr key same)))", "(fun (_) (Or.inl (Eq.congr key same)))");
    let vs = verdicts(TARGET, "TransactionalStore", &wrong, &["lockstep"]);
    assert!(vs[0].checked.is_none());
    assert!(matches!(how(&vs[0], "action `apply(t)` preserves `lockstep`"), Discharge::Open(_)));
}

// ---- Proof size -------------------------------------------------------------------------

const HAND: &str = include_str!("../../allium-kernel/tests/payment_intake.kf");

fn section<'a>(src: &'a str, from: &str, to: &str) -> &'a str {
    let start = src.find(from).unwrap();
    let end = src[start..].find(to).map_or(src.len(), |i| start + i);
    &src[start..end]
}

fn def<'a>(src: &'a str, name: &str) -> &'a str {
    let at = src.find(&format!("(def {name}\n")).or_else(|| src.find(&format!("(def {name} "))).unwrap();
    let rest = &src[at..];
    let end = rest[1..].find("\n(def ").map_or(rest.len(), |i| i + 1);
    &rest[..end]
}

#[test]
fn the_adapted_proof_is_shorter() {
    let model = section(HAND, "; ---- Small helpers", "; ---- The proof");
    let proof = section(HAND, "; ---- The proof", "; ---- The verdicts");
    let verdicts_ = section(HAND, "; ---- The verdicts", "\u{0}");
    let argument = atoms(def(HAND, "apply_keeps_lockstep")) + atoms(def(HAND, "apply_keeps_exactly_once"));
    let hand_total = atoms(proof) + atoms(verdicts_);
    let mine = atoms(PROOFS);
    let lockstep_part = atoms(section(PROOFS, "(prove \"action `apply(t)` preserves `lockstep`\"", "; ARGUMENT. apply keeps exactly-once"));
    let eo_part = atoms(section(PROOFS, "(prove \"action `apply(t)` preserves `exactly-once`\"", "\u{0}"));
    println!(
        "hand-written (allium-kernel/tests/payment_intake.kf): model {} atoms (now generated); proof {} atoms + verdicts {} atoms = {hand_total}; of which the two argument lemmas {argument}",
        atoms(model),
        atoms(proof),
        atoms(verdicts_)
    );
    println!(
        "adapted (PaymentIntakeOnLibrary.proofs): {mine} atoms in all (apply/lockstep {lockstep_part}, apply/exactly-once {eo_part}, the rest file structure)"
    );
    assert!(mine * 3 < hand_total, "{mine} vs {hand_total}");
}
