//! Timers in their own frame; clocks agree by default, stated (allium-rnd `DECISIONS.md`
//! 2026-12-17, question 3), on allium-rnd's race-gallery `time` 8 (tool fixture
//! `allium-pkg/tests/fixtures/library-2026-12-18`), read as written.
//!
//! The default clock provider, `AgreeingClock`, is a `SkewingClock` that never gains or loses a
//! tick: the tool reads its two assertions as it reads any extension's, so every verdict resting
//! on it lists the agreement (PRIN-8: synchronised time only through an explicit provider, and its
//! assumption shown). Drift is opted into by binding `SkewingClock` itself.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18");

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

/// A watcher counting another site's clock, claiming it never counts more ticks than the
/// reference has made.
const SPEC: &str = "import time refer [Clock, ReferenceClock, AgreeingClock, SkewingClock]

component Watcher(clock : Clock, reference : Clock)
  state counted : Natural := 0
  state made : Natural := 0

  on clock.ticks
    () -> counted := counted + 1
  end

  on reference.ticks
    () -> made := made + 1
  end

  on clock.reads
    _ -> ()
  end

  on reference.reads
    _ -> ()
  end

  guarantee never-ahead : counted <= made
end

component Site(clock : Clock, reference : Clock)
  watcher = Watcher(clock := clock, reference := reference)
end

def ist = ReferenceClock

def production = Site(clock := CLOCK, reference := ist)
";

fn ledger(clock: &str) -> String {
    ledger_capped(clock, allium_explore::instance::DEFAULT_MEMORY_BUDGET)
}

fn ledger_capped(clock: &str, memory_budget: usize) -> String {
    // Written before the model of time (2026-12-19, T1): its watcher hears the clocks in their own
    // steps, which a file of today's surface may not; read as written then.
    let src = format!("{}\n-- (surface: 2026-12-19)\n", SPEC.replace("CLOCK", clock));
    let options = Options { scope: Scope { memory_budget, ..Scope::default() }, imports: Some(loaded()), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(4), numbers: Some(4), ..Default::default() }, asked: vec!["--steps 4".into(), "--numbers 4".into()], ..Request::default() };
    match run_with(&src, &options, &req) {
        Ok(l) => l.human(),
        Err(e) => panic!("{}", e.join("\n")),
    }
}

/// The default clock's agreement is two assertions. The claim rests on one of them, shown with
/// the run that breaks it without it (decided 2026-12-18, R1): a clock that gains a tick runs
/// ahead. It holds without the other (a clock that loses a tick never runs ahead), so that one is
/// not listed for it.
#[test]
fn the_default_clock_states_its_agreement_where_a_verdict_rests_on_it() {
    let l = ledger("AgreeingClock(reference := ist)");
    let rests: Vec<&str> = l.lines().filter(|x| x.trim_start().starts_with("rests on:")).collect();
    assert!(!rests.is_empty(), "{l}");
    for r in &rests {
        assert!(r.contains("`AgreeingClock.gains-nothing` (asserted about `SkewingClock` by `AgreeingClock` extending it; not proved)"), "{r}");
        assert!(!r.contains("`AgreeingClock.loses-nothing`"), "{r}");
    }
    let gains = l.lines().find(|x| x.trim_start().starts_with("without the assertion `AgreeingClock.gains-nothing` about `clock`: fails, with this run")).unwrap_or_else(|| panic!("{l}"));
    assert!(gains.contains("clock.gains"), "{gains}");
    assert!(l.contains("without the assertion `AgreeingClock.loses-nothing` about `clock`: no violation within (the same scope): unused by this claim, so it is not listed"), "{l}");
    let summary = l.split("the whole run rests on:").next().unwrap();
    let line = summary.lines().find(|x| x.contains("never-ahead")).unwrap_or_else(|| panic!("{l}"));
    assert!(line.contains("no violation within, assuming"), "{line}");
}

#[test]
fn a_skewing_clock_is_opted_into_and_its_gain_is_found() {
    let l = ledger("SkewingClock(reference := ist)");
    assert!(!l.contains("gains-nothing"), "{l}");
    let summary = l.split("the whole run rests on:").next().unwrap();
    let line = summary.lines().find(|x| x.contains("never-ahead")).unwrap_or_else(|| panic!("{l}"));
    assert!(line.contains("fails"), "{line}");
}

/// A re-check cut short is not settled (the race_01 bug of 2026-12-18): where the search without
/// an assumption stops at its memory budget before finding a breaking run, the assumption stays listed
/// and the ledger says no breaking run was found, never that the claim holds without it.
#[test]
fn a_recheck_cut_short_keeps_the_assumption_listed() {
    // A memory budget of four states of this width (the state cap of 4 it replaces).
    let l = ledger_capped("AgreeingClock(reference := ist)", 500);
    let summary = l.split("the whole run rests on:").next().unwrap();
    let line = summary.lines().find(|x| x.contains("never-ahead")).unwrap_or_else(|| panic!("{l}"));
    assert!(!line.contains(" fails"), "{line}");
    let rests = l.lines().find(|x| x.trim_start().starts_with("rests on:")).unwrap_or_else(|| panic!("{l}"));
    assert!(rests.contains("`AgreeingClock.loses-nothing`"), "{rests}");
    let without = l.lines().find(|x| x.trim_start().starts_with("without the assertion `AgreeingClock.loses-nothing`")).unwrap_or_else(|| panic!("{l}"));
    assert!(without.contains("no breaking run found within") && without.contains("not settled, so it stays listed"), "{without}");
    assert!(!l.contains("unused by this claim"), "{l}");
}
