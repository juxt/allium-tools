//! The windowed proof on race-gallery specimen 04, with the window condition written as a fold
//! (allium-rnd frontier/increments/proofs-as-folds-04.md): `window-so-far` is a `reduce` over the
//! requests delivered, and `holds` is a correspondence between the server's state and the fold's
//! accumulator. Auto-active: the spec gives `holds`; the tool discharges `init`, every `step` and
//! `complete`, each checked by the proof kernel.
//!
//! `LEDGER_04=fast cargo test -p allium-explore --test race_04_folds_2026_12_15 print -- --nocapture`
//! prints the ledger of the fixture (or of `PROOF_04_SPEC=path`).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

/// The reference spec as written, with the fold, the windowed promise and its proof added
/// (`04-timeout-late-reply-folds.allium`, beside the spec as written).
const SPEC: &str = include_str!("fixtures/as-written-2026-12-14/04-timeout-late-reply-folds.allium");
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

/// The proof closes: `init`, every step (the server's three branches on a delivered request, each
/// with the replies queue taking the reply or full; `forget`; every provider step and crash) and
/// `complete`, each checked by the kernel; the promise linked to it is proved for every size. The
/// scope is narrowed (one account, one payment, runs of four steps): the proof does not depend on
/// it, only the search for a counterexample, which agrees (none).
#[test]
fn the_fold_proof_closes_on_the_reference_04() {
    let l = ledger_of(SPEC, "fast", &[("Account", 1), ("Payment", 1)], Some(4)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    for claim in ["debited-at-most-once-within-window", "debits-follow-the-fold"] {
        let e = claim_entry(&l, claim);
        // Proved, assuming the default failure model the proof's model rests on (decided
        // 2026-12-18, R1: the fail-stop default is an assumption like any other).
        for c in &e.cells {
            assert_eq!(c.word, Word::HoldsAssuming, "{claim}: {}\n{h}", c.proof);
            assert!(c.assuming.iter().any(|a| a.starts_with("the failure model: components on `desk-machine`")), "{claim}: {:?}", c.assuming);
        }
    }
    let promise = claim_entry(&l, "debited-at-most-once-within-window");
    let proof = &promise.cells[0].proof;
    assert!(proof.contains("proved, assuming what the verdict lists, for every size by the proof `debits-follow-the-fold`, which satisfies `Invariant(PaymentServer, debited-at-most-once-within-window)`"), "{proof}");
    assert!(proof.contains("`init`, `step` and `complete` each proved, and the proof's value checked by the proof kernel"), "{proof}");
    // The fold's induction principle is what makes each delivery local.
    assert!(h.contains("a step of a fold (fact `List.reduce-snoc`)"), "{h}");
    // Agreement: no proved claim has a counterexample in the scope run.
    assert!(!h.contains("SOUNDNESS BUG"), "{h}");
}

/// The surface the proof is written in elaborates as the note writes it: an accumulator with a
/// function-valued field, `updated`, a definition whose value is the step function, `reduce` over
/// a published view inside `holds`, and fields read from the accumulator.
#[test]
fn the_fold_surface_elaborates() {
    let l = ledger_of(SPEC, "fast", &[("Account", 1), ("Payment", 1)], Some(1)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    assert!(h.contains("guarantee debited-at-most-once-within-window : window-so-far(arrived, 8).ok implies Payment |> all(p -> debits |> filter(d -> d.p == p) |> count <= 1)"), "{h}");
    // A wrong field is an error naming the fields.
    let src = SPEC.replace("window-so-far(arrived, 8).ok implies", "window-so-far(arrived, 8).okay implies");
    let e = ledger_of(&src, "fast", &[("Account", 1), ("Payment", 1)], Some(1)).err().unwrap_or_default().join("\n");
    assert!(e.contains("`Window` has no field `okay`; its fields are `n`, `first`, `ok`"), "{e}");
}
