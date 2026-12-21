//! Predicates elaborated as written (allium-rnd scoping stock-take SC-7; DECISIONS 2026-12-16:
//! patterns only take things apart, comparisons are written as comparisons). Before, the tool
//! read `d -> d.p == p` back into an internal pattern that compared (`debited(p, _, _)`), but
//! only where it could, and printed that form in the ledger, a form the author may not write.
//!
//! Specimen 04 of 2026-12-14 (the reference spec) against the libraries of that day, as
//! `race_04_2026_12_14` runs it.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/as-written-2026-12-14/04-timeout-late-reply.allium");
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

fn ledger(src: &str) -> Ledger {
    let scope = Scope { ..Scope::default() };
    let opts = Options { scope, imports: Some(loaded()), ..Options::default() };
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(src, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

type Verdicts = Vec<(String, Vec<(Word, Option<usize>)>)>;

/// Each claim's verdict word and steps, in the ledger's order.
fn verdicts(l: &Ledger) -> Verdicts {
    l.entries.iter().map(|e| (e.name.clone(), e.cells.iter().map(|c| (c.word, c.trace.as_ref().map(|t| t.len))).collect())).collect()
}

/// The ledger quotes each predicate as the author wrote it, and the response is still read as
/// an obligation starting at each matching message (fails if the read-back is back, or if the
/// trigger `pay(x) -> x == p` were read as a condition).
#[test]
fn the_ledger_quotes_each_predicate_as_written() {
    let l = ledger(SPEC);
    let h = l.human();
    assert!(h.contains("guarantee debited-at-most-once : Payment |> all(p -> debits |> filter(d -> d.p == p) |> count <= 1)"), "{h}");
    assert!(h.contains("responds(pay(x) -> x == p, (answered(x, _) | gave-up(x)) -> x == p, within(sent |> filter(x -> x.p == p), 2))"), "{h}");
    assert!(h.contains("an obligation starts at each message matching `pay(x) -> x == p` and is answered by a later one matching `(answered(x, _) | gave-up(x)) -> x == p`"), "{h}");
    assert!(!h.contains("filter(debited(p, _, _))") && !h.contains("responds(pay(p)"), "{h}");
    // The verdicts of 2026-12-15 (refactor baseline): the response fails in 4 steps, over
    // 28,319,832 states since the fixture's timer forgets its armed keys on a crash (2026-12-18;
    // 27,906,840 before), and 20,231,712 with downtime (2026-12-18, R2).
    assert!(h.contains("20231712 states over 72 explorations"), "{h}");
    let v = verdicts(&l);
    let r = v.iter().find(|(n, c)| n.ends_with("answered-or-given-up") && !c.is_empty()).unwrap();
    // Five steps since D1 (2026-12-21): a bound of 2 sends includes the desk's response to the second.
    assert_eq!(r.1[0], (Word::Fails, Some(5)), "{h}");
}

/// A test written out (`m -> match m debited(x, _, _) -> x == p _ -> false end`, the form of
/// 2026-12-17) and the predicate reading the field (`d -> d.p == p`) are one test: the same
/// verdicts, claim by claim.
#[test]
fn a_test_written_out_and_the_predicate_it_states_agree() {
    let from = "debits |> filter(d -> d.p == p) |> count <= 1";
    let to = "debits |> filter(m -> match m debited(x, _, _) -> x == p _ -> false end) |> count <= 1";
    assert!(SPEC.contains(from));
    let written_out = SPEC.replace(from, to);
    let (a, b) = (ledger(SPEC), ledger(&written_out));
    assert_eq!(verdicts(&a), verdicts(&b), "{}\n----\n{}", a.human(), b.human());
    let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(flat(&b.human()).contains(to), "{}", b.human());
}
