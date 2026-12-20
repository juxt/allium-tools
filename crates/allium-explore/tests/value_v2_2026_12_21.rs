//! Night plan V2 (2026-12-21): Achronic's two suspected bugs, found by reading on 2026-12-18, run by the tool.
//! Fixture `2026-12-21/achronic-v2.allium` (each step cited to ~/code/achronic at 7f011d3), library set
//! `library-2026-12-19-world` (network 7). Notes: allium-rnd `frontier/increments/value-test-v2-2026-12-21.md`.
//!
//! `V2_STEPS=12 cargo test -p allium-explore --test value_v2_2026_12_21 print -- --nocapture`.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19-world");
const SPEC: &str = include_str!("fixtures/2026-12-21/achronic-v2.allium");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    let dir = std::env::var("V2_LIBS").unwrap_or_else(|_| LIBRARIES.to_string());
    for entry in std::fs::read_dir(&dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn ledger(src: &str, steps: Option<u32>) -> Result<Ledger, Vec<String>> {
    let mut s = Scope { state_cap: 50_000_000, ..Scope::default() };
    s.jobs = Some(std::env::var("V2_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    let options = Options { scope: s, imports: Some(loaded()), ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    // Offsets are numbers: the partition's records, the Usher's position, the watermarks.
    let numbers = std::env::var("V2_NUMBERS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    req.overrides.numbers = Some(numbers);
    req.asked.push(format!("--numbers {numbers}"));
    run_with(src, &options, &req)
}

fn word_and_steps(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

#[test]
fn print() {
    let Ok(steps) = std::env::var("V2_STEPS") else { return };
    let src = match std::env::var("V2_EDIT") { Ok(e) => { let (a, b) = e.split_once("=>").unwrap(); SPEC.replace(a, b) } Err(_) => SPEC.to_string() };
    let t = std::time::Instant::now();
    match ledger(&src, steps.parse().ok()) {
        Ok(l) => println!("{}\n[{steps}: {:.1} s]", l.human(), t.elapsed().as_secs_f64()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

fn run_of(l: &Ledger, claim: &str) -> String {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap();
    e.cells[0].trace.as_ref().map(|t| t.summary.clone()).unwrap_or_default()
}

/// Both suspected bugs, as runs the tool finds at 16 steps (one key, offsets up to 3, one crash).
///
/// 1. A retry left waiting (Clerk.kt:151, Usher.kt:113-115, RecoveryManager.kt:44-49): the event is acknowledged
///    and the checkpoint saved while the shard lags; after the crash replay starts below the event, the Warden takes
///    it again as pending, the Clerk is already past it, and a retry attaches to an entry nothing will resolve.
/// 2. Flush, then checkpoint (AchronicInstance.kt:424 then 431, Clerk.kt:683): an event taken, acknowledged and
///    persisted between the Warden flush and the checkpoint read is covered by the checkpoint but not by the Warden
///    entries on disk; after the crash a retry of it is new, and the event is applied a second time.
#[test]
fn both_suspected_bugs_are_runs_the_tool_finds() {
    let l = ledger(SPEC, Some(16)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "instance.pending-is-answerable"), (Word::Fails, Some(11)), "{}", l.human());
    assert_eq!(word_and_steps(&l, "instance.no-retry-left-waiting"), (Word::Fails, Some(14)), "{}", l.human());
    assert_eq!(word_and_steps(&l, "instance.once-per-key"), (Word::Fails, Some(15)), "{}", l.human());
    let hang = run_of(&l, "instance.no-retry-left-waiting");
    assert!(hang.contains("instance-machine.crashes") && !hang.contains("instance.persists") && hang.ends_with("instance.takes [pending(p), p'3 <= watermark](k1)"), "{hang}");
    let double = run_of(&l, "instance.once-per-key");
    let at = |s: &str| double.find(s).unwrap_or_else(|| panic!("no `{s}` in {double}"));
    assert!(at("instance.flushes") < at("instance.takes [absent]") && at("instance.persists") < at("instance.checkpoints [dirty]") && at("instance.checkpoints [dirty]") < at("instance-machine.crashes"), "{double}");
    // Within 10 steps neither is reachable: both need the crash and the replay.
    let short = ledger(SPEC, Some(10)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    for c in ["instance.pending-is-answerable", "instance.no-retry-left-waiting", "instance.once-per-key"] {
        assert_eq!(word_and_steps(&short, c).0, Word::NoViolationWithin, "{c}");
    }
}
