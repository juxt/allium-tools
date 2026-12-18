//! Timers in their own frame; clocks agree by default, stated (allium-rnd `DECISIONS.md`
//! 2026-12-17, question 3), on allium-rnd's race-gallery `time` 7 (tool fixture
//! `allium-pkg/tests/fixtures/library-2026-12-17`).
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

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-17");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        // The tool does not yet bring a dimension a contract declares (`Clock`'s `Ticks`) into the
        // scope of a component that satisfies it (reported, 2026-12-17); the clocks' counts are read
        // as `Natural` here, and it cannot yet type a reading (`reads : Ticks`), so readings are left
        // out: neither changes what this test is about, which ticks a clock makes.
        let text = std::fs::read_to_string(&file).unwrap().replace("state count : Ticks := 0", "state count : Natural := 0").replace("  action reads : Ticks\n", "").replace("  action reads\n    v -> when v == count\n         then ()\n         end\n  end\n", "");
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

  guarantee never-ahead : counted <= made
end

component Site(clock : Clock, reference : Clock)
  watcher = Watcher(clock := clock, reference := reference)
end

def ist = ReferenceClock

def production = Site(clock := CLOCK, reference := ist)
";

fn ledger(clock: &str) -> String {
    let src = SPEC.replace("CLOCK", clock);
    let options = Options { scope: Scope { state_cap: 1_000_000, ..Scope::default() }, imports: Some(loaded()), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(4), numbers: Some(4), ..Default::default() }, asked: vec!["--steps 4".into(), "--numbers 4".into()], ..Request::default() };
    match run_with(&src, &options, &req) {
        Ok(l) => l.human(),
        Err(e) => panic!("{}", e.join("\n")),
    }
}

#[test]
fn the_default_clock_states_its_agreement_in_every_verdict() {
    let l = ledger("AgreeingClock(reference := ist)");
    let rests: Vec<&str> = l.lines().filter(|x| x.trim_start().starts_with("rests on:")).collect();
    assert!(!rests.is_empty(), "{l}");
    for r in &rests {
        assert!(r.contains("`AgreeingClock.gains-nothing` (asserted about `SkewingClock` by `AgreeingClock` extending it; not proved)"), "{r}");
        assert!(r.contains("`AgreeingClock.loses-nothing` (asserted about `SkewingClock` by `AgreeingClock` extending it; not proved)"), "{r}");
    }
    let summary = l.split("the whole run rests on:").next().unwrap();
    let line = summary.lines().find(|x| x.contains("never-ahead")).unwrap_or_else(|| panic!("{l}"));
    assert!(!line.contains("fails"), "{line}");
}

#[test]
fn a_skewing_clock_is_opted_into_and_its_gain_is_found() {
    let l = ledger("SkewingClock(reference := ist)");
    assert!(!l.contains("gains-nothing"), "{l}");
    let summary = l.split("the whole run rests on:").next().unwrap();
    let line = summary.lines().find(|x| x.contains("never-ahead")).unwrap_or_else(|| panic!("{l}"));
    assert!(line.contains("fails"), "{line}");
}
