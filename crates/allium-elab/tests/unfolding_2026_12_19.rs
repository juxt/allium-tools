//! Controlled unfolding (night plan item 23): each recorded proof lists the spec's definitions
//! the kernel unfolded to check it, with a fingerprint of each; a change to one sends that proof
//! to the search, as a changed fact does, and a proof that unfolded nothing that changed replays
//! from its term, checked by the kernel.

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

#[test]
fn a_recorded_proof_lists_the_definitions_it_unfolded() {
    let entries = first_record();
    let with: Vec<&allium_elab::record::Entry> = entries.iter().filter(|x| !x.unfolded.is_empty()).collect();
    assert!(!with.is_empty(), "no entry lists an unfolded definition: {entries:?}");
    // Each is one of the spec's own definitions, with its fingerprint, and survives the file.
    let text = Book { entries: entries.clone(), ..Default::default() }.text("PaymentIntakeOnLibrary.allium");
    assert!(text.lines().any(|l| l.trim_start().starts_with("unfolded PaymentIntake.")), "{text}");
    let mut back = Book::parse(&text).unwrap();
    let mut want = entries.clone();
    back.sort_by(|a, b| a.obligation.cmp(&b.obligation));
    want.sort_by(|a, b| a.obligation.cmp(&b.obligation));
    assert_eq!(back, want);
}

#[test]
fn a_changed_definition_sends_only_the_proofs_that_unfolded_it_to_the_search() {
    let mut entries = first_record();
    let target = entries.iter_mut().find(|x| !x.unfolded.is_empty()).unwrap();
    let definition = target.unfolded[0].0.clone();
    target.unfolded[0].1 = "0000000000000000".into();
    let headline = target.obligation.clone();
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries.clone());
    let v = prove(&mut e, &["same-key-same-answer"]).remove(0);
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    let lines: Vec<String> = e.record.notes.iter().filter(|n| n.obligation == headline).map(|n| n.line()).collect();
    assert!(lines.iter().any(|l| l.contains(&format!("the definition `{definition}`, which the kernel unfolded to check the recorded proof, has changed"))), "{lines:?}");
    assert!(lines.iter().any(|l| l.starts_with("replayed by search") && l.contains("a definition the kernel unfolded to check it changed")), "{lines:?}");
    // Every entry that did not list it replays from its term.
    let listing: Vec<String> = entries.iter().filter(|x| x.unfolded.iter().any(|(d, _)| *d == definition)).map(|x| x.obligation.clone()).collect();
    assert!(e.record.notes.iter().filter(|n| !listing.contains(&n.obligation)).all(|n| n.kind == Kind::Same), "{:?}", e.record.notes);
}
