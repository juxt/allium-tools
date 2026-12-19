//! Variants that must not prove (night plan item 26, after Rattle's "must not prove" tests): for
//! each teaching pair of 2026-12-19 (`fixtures/gallery-2026-12-19`, copied from allium-rnd
//! `frontier/gallery-2026-12-19`), edits of the fixed spec that must fail, each checked to fail for
//! its own reason (the verdict and the run, or the error, that the edit should cause), and a
//! harmless edit (a rename) that must keep every verdict word. A variant that proved, or failed
//! for another reason, would be a wrong verdict. The soundness record
//! (`frontier/soundness-record.md` in allium-rnd) lists them.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::{Path, PathBuf};

const GALLERY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/gallery-2026-12-19");

fn loaded() -> Loaded {
    let dir = Path::new(GALLERY).join("libraries");
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(d.join("allium.library")).unwrap()).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn spec(pair: &str, which: &str) -> String {
    let dir = std::fs::read_dir(GALLERY).unwrap().map(|e| e.unwrap().path()).find(|p| p.file_name().unwrap().to_string_lossy().starts_with(pair)).unwrap_or_else(|| panic!("no pair {pair}"));
    std::fs::read_to_string(dir.join(format!("{which}.allium"))).unwrap()
}

fn run(src: &str) -> Result<Ledger, Vec<String>> {
    let options = Options { scope: Scope { state_cap: 5_000_000, ..Scope::default() }, imports: Some(loaded()), ..Options::default() };
    run_with(src, &options, &Request { scope: Some("small".into()), ..Request::default() })
}

fn ledger(src: &str) -> Ledger {
    run(src).unwrap_or_else(|e| panic!("{}\n{src}", e.join("\n")))
}

fn errors(src: &str) -> String {
    match run(src) {
        Ok(l) => panic!("expected an error, got a ledger:\n{}", l.human()),
        Err(e) => e.join("\n"),
    }
}

/// An edit that must change the text, so a variant never silently equals the fixed spec.
fn edit(src: &str, from: &str, to: &str) -> String {
    assert!(src.contains(from), "`{from}` is not in the spec");
    let out = src.replace(from, to);
    assert_ne!(out, src);
    out
}

/// Each claim's verdict word and run length, in order (names are left out: a rename may rename a
/// claim).
fn words(l: &Ledger) -> Vec<(Word, Option<usize>)> {
    l.entries.iter().flat_map(|e| e.cells.iter().map(|v| (v.word, v.trace.as_ref().map(|t| t.len)))).collect()
}

fn word(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

/// The harmless edit keeps every verdict word and run length, claim by claim, in order.
fn same_verdicts(a: &str, b: &str) {
    assert_eq!(words(&ledger(a)), words(&ledger(b)));
}

#[test]
fn p01_world_cannot_exist() {
    let fixed = spec("01", "fixed");
    assert_eq!(word(&ledger(&fixed), "teller.within-cap").0, Word::Holds);
    // A guard one too generous: the teller serves past its cap, shown by a run of three serves.
    let l = ledger(&edit(&fixed, "when served < cap", "when served <= cap"));
    assert_eq!(word(&l, "teller.within-cap"), (Word::Fails, Some(3)), "{}", l.human());
    // An assumption no world meets: an error before any verdict, not a pass.
    let e = errors(&edit(&fixed, "limit(a) > 0", "limit(a) > limit(a)"));
    assert!(e.contains("the assumptions cannot all hold together"), "{e}");
    same_verdicts(&fixed, &fixed.replace("served", "tally"));
}

#[test]
fn p02_contract_is_a_shape() {
    let fixed = spec("02", "fixed");
    assert_eq!(word(&ledger(&fixed), "at-most-two-credits").0, Word::NoViolationWithin);
    // A third credit: the contract's guarantee fails, with the run that posts three.
    let l = ledger(&edit(&fixed, "when posted < 2", "when posted < 3"));
    assert_eq!(word(&l, "at-most-two-credits"), (Word::Fails, Some(3)), "{}", l.human());
    same_verdicts(&fixed, &fixed.replace("posted", "tally"));
}

#[test]
fn p03_crash_placement_required() {
    let fixed = spec("03", "fixed");
    ledger(&fixed);
    // The other teller unplaced this time: still the placement error.
    let e = errors(&edit(&fixed, "front = Teller(cap := 2) |> fails-with(host)", "front = Teller(cap := 2)"));
    assert!(e.contains("`front` (Teller) can crash and is placed on no machine"), "{e}");
    same_verdicts(&fixed, &fixed.replace("back ", "rear ").replace("front", "first"));
}

#[test]
fn p04_assume_over_arguments() {
    let fixed = spec("04", "fixed");
    let l = ledger(&fixed);
    assert_eq!(word(&l, "teller.within-cap").0, Word::Holds, "{}", l.human());
    // A strict bound the teller reaches: fails, with the run that serves up to the cap.
    let l = ledger(&edit(&fixed, "guarantee within-cap : served <= cap", "guarantee within-cap : served < cap"));
    assert_eq!(word(&l, "teller.within-cap"), (Word::Fails, Some(2)), "{}", l.human());
    // An assumption over behaviour: an error, never "proved, assuming".
    let e = errors(&edit(&fixed, "assume small-cap : cap <= 2", "assume small-cap : served <= 2"));
    assert!(e.contains("assumption `small-cap` of `Teller` talks about behaviour"), "{e}");
    same_verdicts(&fixed, &fixed.replace("small-cap", "cap-is-small"));
}

#[test]
fn p05_no_restart_path() {
    let fixed = spec("05", "fixed");
    assert!(!ledger(&fixed).human().contains("has no restart path"));
    // Recoverable, but nothing wires its restart: it stays down for good, and the report says so.
    let h = ledger(&edit(&fixed, " |> recovers-with(host)", "")).human();
    assert!(h.contains("`teller` (Teller) can crash and has no restart path"), "{h}");
    same_verdicts(&fixed, &fixed.replace("teller", "clerk"));
}

#[test]
fn p06_library_model_todo() {
    let fixed = spec("06", "fixed");
    ledger(&fixed);
    let e = errors(&spec("06", "bug"));
    assert!(e.contains("whose model is not complete: it contains `todo(\"netting rule from treasury\")`"), "{e}");
    same_verdicts(&fixed, &fixed.replace("opened", "tally"));
}

#[test]
fn p07_queue_lost_with_machine() {
    let fixed = spec("07", "fixed");
    assert_eq!(word(&ledger(&fixed), "in-order-without-loss").0, Word::NoViolationWithin);
    // Both ends on the back office this time: the queue is lost with that machine.
    let l = ledger(&edit(&fixed, "Bank(a := front-office, b := back-office)", "Bank(a := back-office, b := back-office)"));
    assert_eq!(word(&l, "in-order-without-loss").0, Word::Fails, "{}", l.human());
    same_verdicts(&fixed, &fixed.replace("posted", "tally"));
}

#[test]
fn p08_frame_advance_assumption() {
    let fixed = spec("08", "fixed");
    let l = ledger(&fixed);
    let v = &l.entries.iter().find(|e| e.name == "every-payment-logged").unwrap().cells[0];
    assert!(v.word == Word::NoViolationWithin && v.breaking.iter().all(|b| b.run.is_none()), "{}", l.human());
    // Paid in one step and logged in the next: no longer plain, but assuming the desk keeps
    // sending, shown with the run in which a crash between the two stops it.
    let l = ledger(&spec("08", "bug"));
    let v = &l.entries.iter().find(|e| e.name == "every-payment-logged").unwrap().cells[0];
    assert!(v.word == Word::NoViolationWithin && v.breaking.iter().any(|b| b.run.is_some()), "{}", l.human());
    same_verdicts(&fixed, &fixed.replace("stage", "phase"));
}

#[test]
fn p09_worth_monitoring() {
    let fixed = spec("09", "fixed");
    assert_eq!(word(&ledger(&fixed), "teller.fee-covered").0, Word::HoldsAssuming);
    // Without the assumption the claim fails at the start: a limit of zero.
    let l = ledger(&edit(&fixed, "assume limits-cover-the-fee : Account |> all(a -> limit(a) >= 1)\n", ""));
    assert_eq!(word(&l, "teller.fee-covered").0, Word::Fails, "{}", l.human());
    // Renamed, the assumption is still the one worth monitoring.
    let renamed = fixed.replace("limits-cover-the-fee", "fee-is-covered");
    same_verdicts(&fixed, &renamed);
    assert!(ledger(&renamed).worth_monitoring().iter().any(|(a, _)| a.contains("fee-is-covered")));
}

#[test]
fn p10_pattern_function_missing_case() {
    let fixed = spec("10", "fixed");
    assert_eq!(word(&ledger(&fixed), "few-paid").0, Word::NoViolationWithin);
    // A third settlement: the count passes two.
    let l = ledger(&edit(&fixed, "when done < 2", "when done < 3"));
    assert_eq!(word(&l, "few-paid"), (Word::Fails, Some(3)), "{}", l.human());
    // The other case left out this time: the arm does not cover `paid`.
    let e = errors(&edit(&fixed, "      paid(x)    -> x\n", ""));
    assert!(e.contains("the match does not cover the case `paid`"), "{e}");
    same_verdicts(&fixed, &fixed.replace("done", "tally"));
}

#[test]
fn p11_stopped_receiver_full_queue() {
    let fixed = spec("11", "fixed");
    ledger(&fixed);
    let l = ledger(&spec("11", "bug"));
    assert_eq!(word(&l, "deadlock-free").0, Word::Fails, "{}", l.human());
    same_verdicts(&fixed, &fixed.replace("posted", "tally"));
}

#[test]
fn p12_fan_out() {
    let fixed = spec("12", "fixed");
    let l = ledger(&fixed);
    assert_eq!(word(&l, "reaches-every-link").0, Word::NoViolationWithin);
    assert_eq!(word(&l, "heard-by-one-sent-to-all").0, Word::NoViolationWithin);
    // One send per step: a crash part-way leaves the first subscriber with a message the others
    // never get, in two steps, and the publisher's count stops.
    let l = ledger(&spec("12", "bug"));
    assert_eq!(word(&l, "heard-by-one-sent-to-all"), (Word::Fails, Some(2)), "{}", l.human());
    assert_eq!(word(&l, "reaches-every-link: frame advances").0, Word::FailsLoop, "{}", l.human());
    same_verdicts(&fixed, &fixed.replace("heard", "tally"));
}

// ---- Corpus specimens with proofs ---------------------------------------------------------------

mod common;

/// The claims each design proves (a verdict the kernel checked), by design and claim.
fn proved(src: &str) -> std::collections::BTreeSet<String> {
    let opts = Options { libraries: common::libraries(), proofs: common::proofs(), ..Options::default() };
    let designs = allium_explore::ledger::prove_only(src, &opts, &Request::default(), &Default::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    designs.iter().flat_map(|d| d.runs.iter().flat_map(move |r| r.verdicts.iter().filter(|v| v.checked.is_some()).map(move |v| format!("{} | {}", d.tag, v.guarantee)))).collect()
}

/// The intake on the library (corpus `intake-on-library`): `exactly-once` is proved in some
/// design. Without the guard that a key not yet seen is applied, it must be proved in none; a
/// note added at the top (every line moves) changes nothing proved. A rename is not harmless
/// here: the proof files name the steps.
#[test]
fn intake_exactly_once_must_not_prove_without_its_guard() {
    let base = proved(common::TARGET);
    assert!(base.iter().any(|p| p.ends_with("| exactly-once")), "{base:?}");
    let unguarded = edit(common::TARGET, "t -> when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)", "t -> when waiting(t), balance(from(t)) >= amount(t)");
    let now = proved(&unguarded);
    assert!(!now.iter().any(|p| p.ends_with("| exactly-once")), "{now:?}");
    assert_eq!(proved(&format!("-- a note\n\n{}", common::TARGET)), base);
}
