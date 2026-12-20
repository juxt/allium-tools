//! Stable obligation names (night plan item 24): an obligation is named after its claim and the
//! step that raises it, never its position, and a proof after its obligation and its run's count,
//! never the size of the kernel's environment. A recorded proof replays from its term after an
//! unrelated edit adds a step; that held before too (the record is keyed by headline, and the
//! kernel checks a term against its statement, not its name), and is kept as a guard.

use allium_elab::compose::{compose, LibraryFile};
use allium_elab::proofs::{read_proof_file, Verdict};
use allium_elab::record::{Book, Kind};
use allium_elab::{ElabError, Elaborated};

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

const DUAL: &str = "ledger-db = TransactionalStore, out = payments-out";

fn spec() -> String {
    SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn design(src: &str, choice: &str) -> Result<Elaborated, Vec<ElabError>> {
    let spec = allium_surface::parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let libs: Vec<LibraryFile> = LIBRARIES.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect();
    let ds = compose(&spec, &libs)?;
    let d = ds.iter().find(|d| d.choice_text() == choice).unwrap_or_else(|| panic!("no design {choice}"));
    allium_elab::elaborate_composition(d)
}

fn prove(e: &mut Elaborated, gs: &[&str]) -> Vec<Verdict> {
    let file = read_proof_file("(proofs (settings (source.acks all-in-sync)))").unwrap();
    e.check_proofs(&file, gs).unwrap_or_else(|m| panic!("{m}"))
}

fn recorded(entries: Vec<allium_elab::record::Entry>) -> Book {
    Book { enabled: true, accept: false, recheck: false, entries, cell: DUAL.into(), notes: Vec::new(), changed: false }
}

/// The record of every obligation of the proof, from a first run.
fn first_record() -> Vec<allium_elab::record::Entry> {
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(Vec::new());
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    e.record.entries.clone()
}

/// A step added before `commit`, which the existing proofs know nothing of.
fn with_a_new_step() -> String {
    let at = "  action commit\n";
    assert_eq!(spec().matches(at).count(), 1);
    spec().replace(at, "  action drop\n    t -> when waiting(t)\n         then waiting(t) := false\n         end\n  end\n\n  action commit\n")
}

#[test]
fn obligations_are_named_after_their_claim_and_step() {
    let e = design(&spec(), DUAL).unwrap();
    let names: Vec<&str> = e.obligations.iter().map(|o| o.kname.as_str()).collect();
    assert!(names.iter().any(|n| n.ends_with(".initially")), "{names:?}");
    assert!(names.iter().any(|n| n.contains(".settle")), "{names:?}");
    // No name ends in a bare position.
    assert!(names.iter().all(|n| !n.rsplit('.').next().unwrap().chars().all(|c| c.is_ascii_digit())), "{names:?}");
    // And the same obligations keep the same names when a step is added elsewhere.
    let after = design(&with_a_new_step(), DUAL).unwrap();
    let after: Vec<&str> = after.obligations.iter().map(|o| o.kname.as_str()).collect();
    assert!(names.iter().all(|n| after.contains(n)), "{names:?}\n{after:?}");
}

#[test]
fn a_recorded_proof_replays_from_its_term_after_an_unrelated_step_is_added() {
    let entries = first_record();
    let mut e = design(&with_a_new_step(), DUAL).unwrap();
    e.record = recorded(entries.clone());
    let _ = prove(&mut e, &["same-key-same-answer"]);
    let old: Vec<&String> = entries.iter().map(|x| &x.obligation).collect();
    let notes: Vec<_> = e.record.notes.iter().filter(|n| old.contains(&&n.obligation)).collect();
    assert!(!notes.is_empty());
    assert!(notes.iter().all(|n| n.kind == Kind::Same), "{notes:?}");
}
