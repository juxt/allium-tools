//! Ground truth: the hand-written proofs of `allium-kernel/tests/payment_intake.kf`, adapted,
//! discharge the elaborated obligations of the durable-dedup design (D1 in the showcase
//! ledger) for `lockstep` and `exactly-once`; and the controls that show the proofs are not
//! passing by accident.

mod common;
use allium_elab::proofs::{read_proof_file, Discharge};
use allium_elab::report::verdict_text;
use common::*;

fn verdicts(src: &str, proofs: &str, gs: &[&str]) -> Vec<allium_elab::proofs::Verdict> {
    let mut e = elaborate(src);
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
fn lockstep_and_exactly_once_hold_with_a_durable_dedup_record() {
    let vs = verdicts(DURABLE, DURABLE_PROOFS, &["lockstep", "exactly-once"]);
    for v in &vs {
        assert!(v.checked.is_some(), "{}", verdict_text(v));
        assert_eq!(v.covers, "any ack-point, dedup-memory = forever");
        assert!(v.rests_on.contains(&"key.where".to_string()), "keys unique");
    }
    let (lockstep, exactly_once) = (&vs[0], &vs[1]);
    // Initially, six actions, `deliver` and `redelivery` (tolerated).
    assert_eq!(lockstep.obligations.len(), 9);
    // exactly-once rests on lockstep's obligations too (by lockstep).
    assert_eq!(exactly_once.obligations.len(), 18);
    assert_eq!(
        how(lockstep, "action `apply(t)` preserves `lockstep`"),
        &Discharge::Given
    );
    assert_eq!(
        how(exactly_once, "action `apply(t)` preserves `exactly-once`"),
        &Discharge::Given
    );
    // Everything else is bookkeeping, found by the search: the start, the frames, and `forget`
    // (whose guard `dedup-memory = ttl(w)` contradicts the setting).
    for v in &vs {
        let searched = v.obligations.iter().filter(|(_, d)| *d == Discharge::Search).count();
        let given = v.obligations.iter().filter(|(_, d)| *d == Discharge::Given).count();
        assert_eq!(searched + given, v.obligations.len());
    }
}

#[test]
fn the_verdicts_need_the_argument() {
    // With no proofs given, the search discharges the bookkeeping but not the argument.
    let vs = verdicts(DURABLE, "(proofs (settings (dedup-memory forever)))", &["lockstep"]);
    assert!(vs[0].checked.is_none());
    assert!(matches!(
        how(&vs[0], "action `apply(t)` preserves `lockstep`"),
        Discharge::Open(_)
    ));
}

#[test]
fn a_crash_that_can_lose_a_dedup_record_breaks_the_proof() {
    // The durable design with the fixture's crash hazard put back, tolerated, rely still off.
    let src = variant(
        DURABLE,
        "  -- (durable dedup record: no crash hazard on `seen`)",
        "  hazard crash withdraws persistence(seen)",
    );
    let src = src.replace("    tolerates redelivery\n", "    tolerates crash, redelivery\n");
    let vs = verdicts(&src, DURABLE_PROOFS, &["lockstep"]);
    assert!(vs[0].checked.is_none());
    assert!(matches!(
        how(&vs[0], "hazard `crash` preserves `lockstep`"),
        Discharge::Open(_)
    ));
    assert_eq!(how(&vs[0], "action `apply(t)` preserves `lockstep`"), &Discharge::Given);
}

#[test]
fn a_hazard_not_tolerated_is_left_out_of_the_claim() {
    // Decision 6: the same crash, NOT tolerated. The claim is then only for runs without a crash,
    // so the crash has no obligation and the same proofs give the verdict: what `lockstep` now
    // claims is weaker, and the ledger says so.
    let src = variant(
        DURABLE,
        "  -- (durable dedup record: no crash hazard on `seen`)",
        "  hazard crash withdraws persistence(seen)",
    );
    let e = elaborate(&src);
    let g = e.guarantees.iter().find(|g| g.name == "lockstep").unwrap();
    assert_eq!(g.excluded, ["crash"]);
    assert!(!e.obligations.iter().any(|o| o.headline.contains("hazard `crash`")));
    let vs = verdicts(&src, DURABLE_PROOFS, &["lockstep", "exactly-once"]);
    for v in &vs {
        assert!(v.checked.is_some(), "{}", verdict_text(v));
    }
}

#[test]
fn under_the_rely_the_crash_obligation_is_discharged_by_the_rely_alone() {
    // The fixture as written (volatile dedup record, rely on, keys unique): the crash obligation
    // is discharged with no argument, because the rely assumes what it should show. This is the
    // ledger's warning about `crash-preserves-lockstep`, seen from the proof side.
    let vs = verdicts(FIXTURE, DURABLE_PROOFS, &["lockstep", "exactly-once"]);
    for v in &vs {
        assert!(v.checked.is_some(), "{}", verdict_text(v));
    }
    assert_eq!(how(&vs[0], "hazard `crash` preserves `lockstep`"), &Discharge::Search);
}

#[test]
fn acked_means_applied_holds_on_the_fixture_as_written() {
    // The ledger: on-applied, any dedup-memory, holds.
    let vs = verdicts(FIXTURE, ACKED_PROOFS, &["acked-means-applied"]);
    assert!(vs[0].checked.is_some());
    assert_eq!(vs[0].covers, "ack-point = on-applied, any dedup-memory");
    // ack-on-delivery cannot fire when ack-point = on-applied: found by the search.
    assert_eq!(
        how(&vs[0], "action `ack-on-delivery(t)` preserves `acked-means-applied`"),
        &Discharge::Search
    );
}

#[test]
fn assuming_scopes_the_claim_to_the_settings_it_names() {
    let src = variant(
        FIXTURE,
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1",
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1\n    assuming ack-point = on-applied",
    );
    let e = elaborate(&src);
    let o = e
        .obligations
        .iter()
        .find(|o| o.headline == "action `ack-on-delivery(t)` preserves `acked-means-applied`")
        .unwrap();
    assert_eq!(
        o.details,
        ["when ack-point = on-delivery, delivered(t)", "assuming ack-point = on-applied"]
    );
    // The assumption is a hypothesis of every obligation, so the proofs take it first.
    let proofs = ACKED_PROOFS
        .replace("(fun (cfg-dedup t s", "(fun (cfg-dedup assumed t s");
    let vs = verdicts(&src, &proofs, &["acked-means-applied"]);
    assert!(vs[0].checked.is_some());
    // For on-delivery the claim is not made: its assumption is not met.
    let vs = verdicts(&src, "(proofs (settings (ack-point on-delivery)))", &["acked-means-applied"]);
    assert!(vs[0].checked.is_none());
    assert_eq!(
        how(&vs[0], "`acked-means-applied` assuming ack-point = on-applied"),
        &Discharge::Open("these settings do not meet `assuming ack-point = on-applied`".into())
    );
}

#[test]
fn a_wrong_proof_is_rejected() {
    // `Or.inl` where the case needs `Or.inr`.
    let wrong = DURABLE_PROOFS.replace(
        "(fun (_) (Or.inr (Eq.congr key same)))",
        "(fun (_) (Or.inl (Eq.congr key same)))",
    );
    let vs = verdicts(DURABLE, &wrong, &["lockstep"]);
    assert!(vs[0].checked.is_none());
    assert!(matches!(
        how(&vs[0], "action `apply(t)` preserves `lockstep`"),
        Discharge::Open(_)
    ));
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
    let mine = atoms(DURABLE_PROOFS);
    let lockstep_part = atoms(section(DURABLE_PROOFS, "(prove \"action `apply(t)` preserves `lockstep`\"", "; ARGUMENT. apply keeps exactly-once"));
    let eo_part = atoms(section(DURABLE_PROOFS, "(prove \"action `apply(t)` preserves `exactly-once`\"", "\u{0}"));
    println!(
        "hand-written (allium-kernel/tests/payment_intake.kf): model {} atoms (now generated); proof {} atoms + verdicts {} atoms = {hand_total}; of which the two argument lemmas {argument}",
        atoms(model),
        atoms(proof),
        atoms(verdicts_)
    );
    println!(
        "adapted (PaymentIntakeDurable.proofs): {mine} atoms in all (apply/lockstep {lockstep_part}, apply/exactly-once {eo_part}, the rest file structure)"
    );
    assert!(mine * 3 < hand_total, "{mine} vs {hand_total}");
}
