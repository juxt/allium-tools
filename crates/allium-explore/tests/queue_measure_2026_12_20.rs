//! The layering audit's first measurement (2026-12-20): one spec, specimen 04 as of 2026-12-18
//! (`fixtures/2026-12-17/04-queues-core.allium`), run with its requests and replies as core queues
//! and as the withdrawn library queue (`Queue` of queue 3, read for files of surface 2026-12-17 or
//! earlier), narrowed to lose nothing and deliver nothing twice, so both are perfect first-in
//! first-out queues of capacity 8. States, steps, time and verdicts, side by side.
//!
//! `QM=core|library QM_SCOPE=fast cargo test -p allium-explore --test queue_measure_2026_12_20
//! print -- --nocapture`.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-17/04-queues-core.allium");
const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");

fn loaded(with_queue: bool) -> Loaded {
    let mut libraries = Vec::new();
    let mut sets = vec![("library-2026-12-18-queues", "network"), ("library-2026-12-18-queues", "store"), ("library-2026-12-18-queues", "log"), ("library-2026-12-18-queues", "time")];
    if with_queue {
        sets.push(("library-2026-12-14", "queue"));
    }
    for (dir, name) in sets {
        let d = PathBuf::from(FIXTURES).join(dir).join(name);
        let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(d.join("allium.library")).unwrap()).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(FIXTURES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

/// The same spec with requests and replies as the library queue, perfect by narrowing.
fn library() -> String {
    let s = SPEC
        .replace("import time refer [Timeout, AnyTimeTimeout]", "import queue refer [Queue, SteadyQueue, FifoQueue, QueueIn, QueueOut]\nimport time refer [Timeout, AnyTimeTimeout]")
        .replace("requests :=     queue(Request, capacity := bounded(8)),", "requests :=     SteadyQueue(Request, capacity := bounded(8), full := drop-newest, delivery := push),")
        .replace("replies :=      queue(Reply, capacity := bounded(8)),", "replies :=      SteadyQueue(Reply, capacity := bounded(8), full := drop-newest, delivery := push),")
        .replace("  requests     : Queue(Request),\n  replies      : Queue(Reply),", "  requests     : FifoQueue(Request),\n  replies      : FifoQueue(Reply),")
        .replace("arrived := requests.received", "arrived := requests.delivered")
        .replace("heard    := replies.received,", "heard    := replies.delivered,")
        .replace("  requests   : Outgoing(Request),", "  requests   : QueueIn(Request),")
        .replace("  replies    : Incoming(Reply),", "  replies    : QueueOut(Reply),")
        .replace("  requests : Incoming(Request),", "  requests : QueueOut(Request),")
        .replace("  replies  : Outgoing(Reply),", "  replies  : QueueIn(Reply),")
        .replace("on requests.receive", "on requests.deliver")
        .replace("on replies.receive", "on replies.deliver")
        .replace("(surface: 2026-12-18)", "(surface: 2026-12-17)")
;
    assert_ne!(s, SPEC);
    s
}

fn ledger(src: &str, scope: &str, with_queue: bool) -> Result<Ledger, Vec<String>> {
    let mut s = Scope { state_cap: 50_000_000, ..Scope::default() };
    s.jobs = Some(4);
    let options = Options { scope: s, imports: Some(loaded(with_queue)), ..Options::default() };
    let req = Request { scope: Some(scope.into()), ..Request::default() };
    run_with(src, &options, &req)
}

#[test]
fn print() {
    let Ok(which) = std::env::var("QM") else { return };
    let scope = std::env::var("QM_SCOPE").unwrap_or_else(|_| "fast".into());
    let src = if which == "library" { library() } else { SPEC.to_string() };
    let t = std::time::Instant::now();
    match ledger(&src, &scope, which == "library") {
        Ok(l) => println!("{}\n[{which} {scope}: {:.1} s]", l.human(), t.elapsed().as_secs_f64()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

fn explored(l: &Ledger) -> String {
    let h = l.human();
    h.lines().find(|x| x.contains("explorations,") && x.contains("steps taken")).unwrap_or("").split(", ").take(3).collect::<Vec<_>>().join(", ")
}

/// The measurement, pinned: the same states and steps, the same verdict on every claim both have.
#[test]
fn the_core_queue_and_the_library_queue_explore_the_same_runs() {
    use allium_explore::ledger::Word;
    let core = ledger(SPEC, "fast", false).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let lib = ledger(&library(), "fast", true).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(explored(&core), explored(&lib), "{}\n{}", core.human(), lib.human());
    for c in ["answered-or-given-up", "idempotent", "debited-at-most-once", "same-key-same-answer"] {
        let w = |l: &Ledger| l.entries.iter().find(|e| e.name == c && !e.cells.is_empty()).map(|e| (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))).unwrap();
        assert_eq!(w(&core), w(&lib), "{c}");
    }
    let _ = Word::Fails;
}
