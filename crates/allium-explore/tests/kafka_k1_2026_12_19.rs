//! Run K1 (KIP-966; night item 33, 2026-12-19): Kafka-3-7-1 version 8 over a set of three
//! machines of a world (`brokers := [world.b1, world.b2, world.b3]`), one per rack. With unclean election off, the last broker in sync loses power, comes back
//! without its unflushed records and leads: an acknowledged record is gone. `acknowledged-kept`
//! does not promise otherwise (its condition asks that no broker in sync loses power); the
//! counter-claim without the condition fails. Fixture `2026-12-19/kafka-world-check.allium`.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19-world");
const SPEC: &str = include_str!("fixtures/2026-12-19/kafka-world-check.allium");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    let dir = std::env::var("K1_LIBS").unwrap_or_else(|_| LIBRARIES.to_string());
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
    s.jobs = Some(std::env::var("K1_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    let options = Options { scope: s, imports: Some(loaded()), ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    if let Some(n) = std::env::var("K1_RACKS").ok().and_then(|v| v.parse().ok()) {
        req.overrides.sizes.push(("Rack".into(), n));
        req.asked.push(format!("--size Rack={n}"));
    }
    run_with(src, &options, &req)
}

fn word_and_steps(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

#[test]
fn print() {
    let Ok(world) = std::env::var("K1_WORLD") else { return };
    let spec = std::env::var("K1_SPEC").map(|f| std::fs::read_to_string(f).unwrap()).unwrap_or_else(|_| SPEC.to_string());
    let src = spec.replace("world    := steady", &format!("world    := {world}"));
    let steps = std::env::var("K1_STEPS").ok().and_then(|s| s.parse().ok());
    let t = std::time::Instant::now();
    match ledger(&src, steps) {
        Ok(l) => println!("{}\n[{world}: {:.1} s]", l.human(), t.elapsed().as_secs_f64()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

/// Without power cuts no acknowledged record is skipped within 13 steps (unclean election off, the
/// brokers fail-stop). With one cut of rack-a, run K1: both followers fall behind, `e1` is
/// acknowledged with `b1` alone in sync, the cut takes `b1` down with `lost-power` before any
/// flush, `b1` comes back and leads without `e1`, and `e2` is acknowledged and handed. The promise
/// holds: its condition asks that no broker in sync loses power.
#[test]
fn a_power_cut_on_the_last_broker_in_sync_loses_an_acknowledged_record() {
    let calm = ledger(SPEC, None).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&calm, "acknowledged-never-skipped").0, Word::NoViolationWithin, "{}", calm.human());
    assert_eq!(word_and_steps(&calm, "acknowledged-kept").0, Word::NoViolationWithin, "{}", calm.human());
    let cut = ledger(&SPEC.replace("world    := steady", "world    := steady |> rack-a-loses-power"), None).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = cut.human();
    // Racks compared by value (2026-12-21): the three racks are givens, so one instance has them as one rack, and
    // there one cut takes all three brokers, at 11 steps. The 13-step run of K1 proper, with `b1` the last in sync
    // on a rack of its own, is no longer the shortest.
    assert_eq!(word_and_steps(&cut, "acknowledged-never-skipped"), (Word::Fails, Some(11)), "{h}");
    assert!(h.contains("rack-a = r1; rack-b = r1; rack-c = r1"), "{h}");
    assert_eq!(word_and_steps(&cut, "acknowledged-kept").0, Word::NoViolationWithin, "{h}");
    let run = h.split("in short:").filter_map(|r| r.lines().next()).find(|r| r.contains("power.cuts-rack-a") && r.contains("kafka.hands")).unwrap_or_else(|| panic!("{h}"));
    let at = |s: &str| run.find(s).unwrap_or_else(|| panic!("no `{s}` in {run}"));
    assert!(at("kafka.commits") < at("power.cuts-rack-a / rack-a loses power") && at("power.cuts-rack-a") < at(".recovers") && at(".recovers") < at("kafka.catches-up") && at("kafka.catches-up") < at("kafka.hands"), "{run}");
}
