//! Race-gallery specimen 04 on core queues and current libraries (night item 7a, 2026-12-19).
//!
//! The fixture is `04-queues-core` (2026-12-17) moved from the queues-core libraries (network 5,
//! time 4) onto network 6 and time 9 (`library-2026-12-19`), so a crash stops a component until
//! something starts it, and with the server's ledger placed on the server's machine. Each change
//! is a variant here, so every verdict change has one cause:
//!
//! * `before`: `04-queues-core` on `library-2026-12-18-queues` (the merge-queues baseline);
//! * `libraries`: the same spec on `library-2026-12-19` (downtime);
//! * `placed`: the fixture as written (the ledger placed with the server), on `library-2026-12-19`.
//!
//! `LEDGER_0419=fast|thorough LEDGER_0419_DESIGN=before|libraries|placed|rough cargo test -p
//! allium-explore --test timeout_late_reply_2026_12_19 print -- --nocapture` prints a ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-19/04-timeout-late-reply.allium");
const BEFORE: &str = include_str!("fixtures/2026-12-17/04-queues-core.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19");
const LIBRARIES_BEFORE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18-queues");

fn loaded(dir: &str) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

/// The rough deployment: requests and replies through the library's rough connection.
fn rough(spec: &str) -> String {
    let s = spec
        .replace("import time refer [Timeout, AnyTimeTimeout]", "import connection refer [RoughQueue]\nimport time refer [Timeout, AnyTimeTimeout]")
        .replace("requests :=     queue(Request, capacity := bounded(8))", "requests :=     RoughQueue(Request, capacity := 8)")
        .replace("replies :=      queue(Reply, capacity := bounded(8))", "replies :=      RoughQueue(Reply, capacity := 8)");
    assert_ne!(s, spec);
    s
}

fn variant(name: &str) -> (String, &'static str) {
    match name {
        "before" => (BEFORE.to_string(), LIBRARIES_BEFORE),
        "libraries" => (BEFORE.to_string(), LIBRARIES),
        "placed" => (SPEC.to_string(), LIBRARIES),
        "rough" => (rough(SPEC), LIBRARIES),
        other => panic!("no variant {other}"),
    }
}

fn ledger(src: &str, dir: &str, scope: &str, steps: Option<u32>) -> Result<Ledger, Vec<String>> {
    let mut s = Scope { state_cap: 50_000_000, ..Scope::default() };
    s.jobs = Some(std::env::var("LEDGER_0419_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    let options = Options { scope: s, imports: Some(loaded(dir)), ..Options::default() };
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    run_with(src, &options, &req)
}

#[test]
fn print() {
    let Ok(scope) = std::env::var("LEDGER_0419") else { return };
    let design = std::env::var("LEDGER_0419_DESIGN").unwrap_or_else(|_| "placed".into());
    let (src, dir) = variant(&design);
    let t = std::time::Instant::now();
    match ledger(&src, dir, &scope, None) {
        Ok(l) => println!("{}\n[{design} {scope}: {:.1} s]", l.human(), t.elapsed().as_secs_f64()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

fn word_and_steps(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

/// Verdict words are those of the merge-queues baseline. The shortest failure of the desk's bound
/// changes: under network 6 a crash stops the desk for good (it takes on `Crashable` only), so the
/// old run (desk crashes, then sends again) is gone; the new one uses the scratch store's own
/// restart, which drops the desk's pending writes, with no machine crash.
#[test]
fn on_current_libraries_the_desk_breaks_its_bound_through_its_scratch_store() {
    let (src, dir) = variant("placed");
    let l = ledger(&src, dir, "fast", None).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (Word::Fails, Some(4)), "{}", l.human());
    for c in ["debited-at-most-once", "same-key-same-answer", "idempotent", "requests.received-is-a-prefix-of-sent", "replies.received-is-a-prefix-of-sent", "deadlock-free"] {
        assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{c}\n{}", l.human());
    }
    let h = l.human();
    assert!(h.contains("in short: desk.send / requests takes it(p1 (key k1)), timer.fires / desk [waiting, true] / requests takes it(p1 (key k1)), desk-scratch.process-restarts, desk.send"), "{h}");
    assert!(h.contains("library versions run: network 6, store 5, time 9"), "{h}");
}

/// Placing the ledger on the server's machine moves it into that failure domain and out of the
/// "failing alone" list; no verdict changes (the transactional store loses nothing in a crash).
#[test]
fn the_ledger_is_placed_with_the_server() {
    let (src, dir) = variant("placed");
    let h = ledger(&src, dir, "fast", Some(6)).unwrap_or_else(|e| panic!("{}", e.join("\n"))).human();
    assert!(!h.contains("failing alone (placed on no host; METHOD-6): `ledger`"), "{h}");
    let (src, dir) = variant("libraries");
    let h = ledger(&src, dir, "fast", Some(6)).unwrap_or_else(|e| panic!("{}", e.join("\n"))).human();
    assert!(h.contains("failing alone (placed on no host; METHOD-6): `ledger`"), "{h}");
}
