//! Race-gallery specimen 04 moved to core queues (queues as core, 2026-12-17; allium-tools
//! `queues-core`). The fixture is the 2026-12-14 tool copy (`as-written-2026-12-14`) with every
//! connection a core queue: slots typed `Outgoing`/`Incoming` (2026-12-18; were `SendingEnd`/`ReceivingEnd`), histories `sent` and
//! `received`, no `Order` parameters, no Kafka instances bought for visibility. Two deployments:
//!
//! * `perfect`: every connection a perfect core queue (capacity 8 for requests and replies,
//!   unbounded and read outside for postings and outcomes);
//! * `rough`: requests and replies through the library connection `RoughQueue` (a buffer process
//!   between two rendezvous queues that drops the newest when full, loses and delivers again),
//!   standing for queue 3's rough `Queue`, which the 2026-12-14 ledger ran.
//!
//! `LEDGER_Q04=fast|thorough LEDGER_Q04_DESIGN=perfect|rough cargo test -p allium-explore --test
//! queues_core_04_2026_12_18 print -- --nocapture` prints the ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-17/04-queues-core.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18-queues");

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

/// The rough deployment: requests and replies through the library's rough connection.
fn rough() -> String {
    let s = SPEC
        .replace("import time refer [Timeout, AnyTimeTimeout]", "import connection refer [RoughQueue]\nimport time refer [Timeout, AnyTimeTimeout]")
        .replace("requests :=     queue(Request, capacity := bounded(8))", "requests :=     RoughQueue(Request, capacity := 8)")
        .replace("replies :=      queue(Reply, capacity := bounded(8))", "replies :=      RoughQueue(Reply, capacity := 8)");
    assert_ne!(s, SPEC);
    s
}

fn options(jobs: Option<usize>) -> Options {
    let mut scope = Scope { ..Scope::default() };
    scope.jobs = jobs.or_else(|| std::env::var("LEDGER_Q04_JOBS").ok().and_then(|v| v.parse().ok()));
    Options { scope, imports: Some(loaded()), ..Options::default() }
}

fn ledger(src: &str, scope: &str, steps: Option<u32>) -> Result<Ledger, Vec<String>> {
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    run_with(src, &options(Some(4)), &req)
}

#[test]
fn print() {
    let Ok(scope) = std::env::var("LEDGER_Q04") else { return };
    let src = match std::env::var("LEDGER_Q04_DESIGN").as_deref() {
        Ok("rough") => rough(),
        _ => SPEC.to_string(),
    };
    match ledger(&src, &scope, None) {
        Ok(l) => println!("{}", l.human()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

fn word_and_steps(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

/// The bound breaks across a crash of the desk's host as before, in four steps, with perfect
/// queues: the failure needs no rough connection. Every claim stays expressible.
#[test]
fn on_perfect_queues_the_desk_still_breaks_its_bound_in_four_steps() {
    let l = ledger(SPEC, "fast", Some(6)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    // Five steps since D1 (2026-12-21): a bound of 2 sends includes the desk's response to the second.
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (Word::Fails, Some(5)), "{}", l.human());
    for c in ["debited-at-most-once", "same-key-same-answer", "idempotent", "requests.received-is-a-prefix-of-sent", "replies.received-is-a-prefix-of-sent"] {
        assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{c}\n{}", l.human());
    }
    let h = l.human();
    assert!(h.contains("`requests` is a perfect queue between `desk` (on"), "{h}");
}
