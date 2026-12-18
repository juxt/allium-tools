//! The first proofs for every size on race-gallery specimen 04 as written on 2026-12-14 (the
//! reference spec), in the auto-active style: the author writes the invariant, the tool
//! discharges the obligations (allium-rnd DECISIONS.md 2026-12-12, "proofs satisfy the
//! `Invariant` contract"; 2026-12-14 stop 9, "next proof target").
//!
//! `PROOF_04_SPEC=path LEDGER_04=fast cargo test -p allium-explore --test race_04_proof_2026_12_15 print -- --nocapture`
//! prints the ledger of any spec read against the same libraries.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

/// The reference spec as written, with the two proofs and the windowed promise added
/// (`04-timeout-late-reply-proofs.allium`, beside the spec as written; that file is otherwise
/// unchanged, so the specimen's own tests keep their run times).
const SPEC: &str = include_str!("fixtures/as-written-2026-12-14/04-timeout-late-reply-proofs.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-14");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn options() -> Options {
    let mut scope = Scope { state_cap: 50_000_000, ..Scope::default() };
    if std::env::var("LEDGER_04_MEMO").as_deref() == Ok("check") {
        scope.memo = allium_explore::memo::MemoMode::Check;
    }
    Options { scope, imports: Some(loaded()), ..Options::default() }
}

fn ledger_of(src: &str, scope: &str, sizes: &[(&str, u32)], steps: Option<u32>) -> Result<Ledger, Vec<String>> {
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    for (t, n) in sizes {
        req.overrides.sizes.push((t.to_string(), *n));
        req.asked.push(format!("--size {t}={n}"));
    }
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    if !req.asked.is_empty() {
        req.asked.insert(0, format!("--scope {scope}"));
    }
    run_with(src, &options(), &req)
}

#[test]
fn print() {
    let Ok(scope) = std::env::var("LEDGER_04") else { return };
    let src = match std::env::var("PROOF_04_SPEC") {
        Ok(p) => std::fs::read_to_string(p).unwrap(),
        Err(_) => SPEC.to_string(),
    };
    let sizes: Vec<(String, u32)> = std::env::var("LEDGER_04_SIZES")
        .ok()
        .map(|v| v.split(',').filter_map(|p| p.split_once('=').map(|(t, n)| (t.to_string(), n.parse().unwrap()))).collect())
        .unwrap_or_default();
    let sizes: Vec<(&str, u32)> = sizes.iter().map(|(t, n)| (t.as_str(), *n)).collect();
    let steps = std::env::var("LEDGER_04_STEPS").ok().and_then(|v| v.parse().ok());
    match ledger_of(&src, &scope, &sizes, steps) {
        Ok(l) => println!("{}", l.human()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

fn claim_entry<'a>(l: &'a Ledger, name: &str) -> &'a allium_explore::ledger::ClaimEntry {
    l.entries.iter().find(|e| e.name == name && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {name}"))
}

/// One run for both attempts (the windowed proof's search takes minutes): `fast` narrowed to one
/// account, one payment and runs of four steps. The proofs are for every size either way; the
/// narrowing bounds only the search and the reachable states the counterexample to induction starts
/// from.
#[test]
fn the_first_proofs_on_the_reference_04() {
    let l = ledger_of(SPEC, "fast", &[("Account", 1), ("Payment", 1)], Some(4)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();

    // Attempt 1: `init`, every step but `server.forget` and `complete` proved; `forget` breaks it,
    // shown as a counterexample to induction checked by running the model.
    let naive = claim_entry(&l, "debited-at-most-once");
    let proof = &naive.cells[0].proof;
    assert!(proof.contains("the proof `recorded-means-debited-once` does not satisfy `Invariant(PaymentServer, debited-at-most-once)` here: 1 obligation(s) open: action `server.forget [some(t)](k)` preserves `recorded-means-debited-once` (the search found no proof: no rule applied; left to prove after the step `server.forget [some(t)]`, for `recorded-means-debited-once`: `1 = 0`, given"), "{proof}");
    assert!(proof.contains("counterexample to induction (checked by running the model"), "{proof}");
    assert!(proof.contains("then changed, outside any run (a number the step's guard reads, beyond what the scope reached): server.taken 1→9"), "{proof}");
    assert!(proof.contains("the step `server.forget [some(t)](k1)` changes server.answer(k1) some(paid)→none, server.recorded-at(k1) some(1)→none"), "{proof}");
    assert_eq!(naive.cells[0].word, allium_explore::ledger::Word::NoViolationWithin, "{h}");

    // Attempt 2: the windowed promise. What closes and what stays open is the kernel's and the
    // search's; the test pins it so a change shows.
    let windowed = claim_entry(&l, "debited-at-most-once-within-window");
    let proof = &windowed.cells[0].proof;
    WINDOWED_EXPECT.check(proof, &h);
}

/// What the windowed attempt gives (updated with the tool). Since the search's fixes of
/// 2026-12-15 (proofs as folds: forward chaining after instantiation, instances made again on
/// another path, comparisons kept whole, comparisons that chain to a contradiction), this
/// whole-history formulation closes too; the fold formulation is
/// `race_04_folds_2026_12_15.rs`.
struct Expect;
const WINDOWED_EXPECT: Expect = Expect;
impl Expect {
    fn check(&self, proof: &str, h: &str) {
        // "proved, assuming": the default failure model is an assumption (decided 2026-12-18, R1).
        assert!(proof.contains("proved, assuming what the verdict lists, for every size by the proof `debits-follow-the-window`, which satisfies `Invariant(PaymentServer, debited-at-most-once-within-window)`"), "{proof}\n{h}");
        assert!(proof.contains("`init`, `step` and `complete` each proved, and the proof's value checked by the proof kernel"), "{proof}");
        assert!(!h.contains("SOUNDNESS BUG"), "{h}");
    }
}

#[test]
fn a_promise_is_linked_through_the_contract_that_states_it() {
    // An unknown contract or guarantee is an error, not ignored.
    let src = SPEC.replace("PaymentService.debited-at-most-once by", "PaymentService.no-such-promise by");
    let e = ledger_of(&src, "fast", &[("Account", 1), ("Payment", 1)], Some(1)).err().unwrap_or_default().join("\n");
    assert!(e.contains("`PaymentService.no-such-promise` is not a guarantee a component of `PaymentSystem` makes"), "{e}");
    // A proof over a component the composition does not hold.
    let src = SPEC.replace("Invariant(PaymentServer, debited-at-most-once)", "Invariant(PaymentClerk, debited-at-most-once)");
    let e = ledger_of(&src, "fast", &[("Account", 1), ("Payment", 1)], Some(1)).err().unwrap_or_default().join("\n");
    assert!(e.contains("`PaymentClerk` is not a component of `PaymentSystem`"), "{e}");
}
