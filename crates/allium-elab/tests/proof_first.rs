//! Proof first (allium-rnd DECISIONS.md 2026-12-11, "verdict strategy and scopes as values"): the
//! payment intake's claims about its published logs, proved for every size through the stronger
//! claims of `allium_elab::pending`, every proof checked by the kernel.

use allium_elab::compose::{compose, LibraryFile};
use allium_elab::proofs::{read_proof_file, Discharge, Verdict};
use allium_elab::Elaborated;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

fn design(src: &str, choice: &str) -> Elaborated {
    let spec = allium_surface::parse(src).unwrap();
    let libs: Vec<LibraryFile> = LIBRARIES.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect();
    let ds = compose(&spec, &libs).unwrap_or_else(|e| panic!("{e:?}"));
    let d = ds.iter().find(|d| d.choice_text() == choice).unwrap_or_else(|| panic!("no design {choice}"));
    allium_elab::elaborate_composition(d).unwrap_or_else(|e| panic!("{e:?}"))
}

fn spec() -> String {
    SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn prove(e: &mut Elaborated, gs: &[&str]) -> Vec<Verdict> {
    let file = read_proof_file("(proofs (settings (source.acks all-in-sync)))").unwrap();
    e.check_proofs(&file, gs).unwrap_or_else(|m| panic!("{m}"))
}

const DUAL: &str = "ledger-db = TransactionalStore, out = payments-out";

#[test]
fn lockstep_is_proved_for_every_size_through_what_is_pending() {
    let mut e = design(&spec(), DUAL);
    let v = &prove(&mut e, &["lockstep"])[0];
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    let r = v.route.as_ref().expect("through a stronger claim");
    assert_eq!((r.log.as_str(), r.queue.as_str()), ("payments-out", "payments-out.unsent"));
    assert!(r.steps.is_empty());
    // Every obligation closed by the search, none given by hand; the log's own steps among them.
    assert!(v.obligations.iter().all(|(_, d)| *d == Discharge::Search));
    assert!(v.obligations.iter().any(|(h, _)| h == "environment step `payments-out.append(m)` preserves `lockstep` with any part of `payments-out.unsent` appended"));
    // What it rests on: the kernel's axioms, the world's conditions among them, no prelude axiom.
    assert!(v.rests_on.iter().any(|a| a == "key.where"), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|a| !a.starts_with("List.") && a != "finite-sum"), "{:?}", v.rests_on);
}

#[test]
fn same_entry_is_proved_with_lockstep_as_a_proof_step_and_not_without() {
    let mut e = design(&spec(), DUAL);
    let v = &prove(&mut e, &["same-entry-for-each-transfer"])[0];
    assert!(v.checked.is_some());
    assert_eq!(v.route.as_ref().unwrap().steps, ["lockstep"]);
    // The stronger claim alone stopped where `settle` posts an entry: tried, and recorded.
    let alone = v.tried.iter().find(|t| t.route.steps.is_empty()).expect("the claim alone was tried");
    assert!(alone.open.iter().any(|(h, _)| h.starts_with("action `settle [none, true](t)`")), "{:?}", alone.open);
}

#[test]
fn where_the_search_has_a_counterexample_the_prover_stops_cleanly() {
    // lockstep fails with a store that forgets on restart; paid-means-debited fails with the dual
    // write. No proof, every open obligation with a reason, and nothing the kernel rejected.
    for (choice, claim) in [("ledger-db = VolatileStore, out = payments-out", "lockstep"), ("ledger-db = DurableStore, out = payments-out", "lockstep"), (DUAL, "paid-means-debited")] {
        let mut e = design(&spec(), choice);
        let v = &prove(&mut e, &[claim])[0];
        assert!(v.checked.is_none(), "{choice}: {claim}");
        assert!(v.obligations.iter().any(|(_, d)| matches!(d, Discharge::Open(_))));
        assert!(e.internal.is_empty(), "the kernel rejected a term the search built: {:?}", e.internal);
    }
}

#[test]
fn an_outbox_that_relays_again_defeats_the_stronger_claim_by_its_shape() {
    let mut e = design(&spec(), "ledger-db = TransactionalStore, out = Outbox");
    let v = &prove(&mut e, &["lockstep"])[0];
    assert!(v.checked.is_none());
    let all: Vec<&(String, String)> = v.tried.iter().flat_map(|t| &t.open).collect();
    assert!(all.iter().any(|(h, w)| h.starts_with("environment step `out.relay(m)`") && w.contains("may be taken again")), "{all:?}");
}

#[test]
fn a_private_claim_stated_by_the_designer_is_proved_and_offered_as_a_step() {
    // Evidence for the authority: `replies-match` (lockstep's counterpart for replies) is proved
    // automatically. Without a link to a proof, same-key-same-answer is tried through it as a
    // proof step and not proved (the routes have no step from `contains` to `all-equal`).
    let extra = "  guarantee replies-match :\n    Transfer |> all(t -> Answer |> all(a -> replies |> contains(answered(x, y) -> x == t and y == a) implies answer(key(t)) == some(a)))\n";
    let src = spec().replacen("  guarantee lockstep :", &format!("{extra}  guarantee lockstep :"), 1);
    let src = src.replace("\nsame-key-same-answer by replies-match-store\n", "\n");
    let mut e = design(&src, DUAL);
    let vs = prove(&mut e, &["replies-match", "same-key-same-answer"]);
    assert!(vs[0].checked.is_some(), "{:?}", vs[0].obligations);
    assert!(vs[1].checked.is_none());
    assert!(vs[1].tried.iter().any(|t| t.route.steps.contains(&"replies-match".to_string())));
    // Linked to the proof that satisfies `Invariant` (2026-12-12), it is proved.
    let mut e = design(&spec(), DUAL);
    let v = &prove(&mut e, &["same-key-same-answer"])[0];
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    assert_eq!(v.invariant.as_ref().map(|i| i.proof.as_str()), Some("replies-match-store"));
}
