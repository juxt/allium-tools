//! A contract's unit seen by what satisfies it (2026-12-18). `Clock` declares `dimension Ticks of
//! Natural`; a component that satisfies `Clock` counts and reads in `Ticks`, and a component given
//! a clock writes `clock.Ticks`. Each clock's `Ticks` is its own unit: no silent conversion across
//! clocks (allium-rnd `DECISIONS.md` 2026-12-17, questions 3 and 10).
//!
//! On race-gallery `time` 7 (tool fixture `allium-pkg/tests/fixtures/library-2026-12-17`), as
//! written: before this, no clock there ran (`unknown type Ticks`). And on `time` 8
//! (`library-2026-12-18`): a timer's duration is counted in the timer's own ticks, so a duration
//! in its clock's ticks is refused.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-17");
const LIBRARIES_8: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18");

fn loaded() -> Loaded {
    loaded_from(LIBRARIES)
}

fn loaded_from(dir: &str) -> Loaded {
    let libraries_dir = dir;
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(libraries_dir).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(libraries_dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn ledger(src: &str) -> Result<String, String> {
    ledger_with(src, loaded())
}

fn ledger_with(src: &str, imports: Loaded) -> Result<String, String> {
    let options = Options { scope: Scope { state_cap: 1_000_000, ..Scope::default() }, imports: Some(imports), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(5), numbers: Some(4), ..Default::default() }, asked: vec!["--steps 5".into(), "--numbers 4".into()], ..Request::default() };
    run_with(&dated(src), &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

/// A reader keeping the last reading of its clock, in the clock's own unit.
const READER: &str = "import time refer [Clock, CounterClock, WallClock]

component Reader(clock : Clock)
  state last : clock.Ticks := 0
  state went-back : Boolean := false

  on clock.ticks
    () -> ()
  end

  on clock.reads
    v -> went-back := went-back or v < last,
         last := v
  end

  guarantee never-back : went-back == false
end

component Site(clock : Clock)
  reader = Reader(clock := clock)
end

def production = Site(clock := CLOCK)
";

fn verdict(l: &str) -> String {
    let summary = l.split("the whole run rests on:").next().unwrap();
    summary.lines().find(|x| x.contains("never-back")).unwrap_or_else(|| panic!("{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The clocks of time 7 run as written: their counts are `Ticks`, and a reading (`reads : Ticks`)
/// types against them. A monotonic counter never reads back; a wall clock set back does.
#[test]
fn a_clock_counts_and_reads_in_its_contracts_unit() {
    let counter = ledger(&READER.replace("CLOCK", "CounterClock")).unwrap();
    assert!(verdict(&counter).starts_with("reader.never-back no violation within"), "{counter}");
    let wall = ledger(&READER.replace("CLOCK", "WallClock")).unwrap();
    assert!(verdict(&wall).starts_with("reader.never-back fails"), "{wall}");
}

/// Two clocks' ticks are different units: comparing them is a type error, not a silent
/// conversion.
#[test]
fn two_clocks_ticks_do_not_compare() {
    let src = "import time refer [Clock, CounterClock]

component Pair(clock : Clock, other : Clock)
  state a : clock.Ticks := 0
  state b : other.Ticks := 0

  on clock.ticks
    () -> ()
  end

  on clock.reads
    v -> a := v
  end

  on other.ticks
    () -> ()
  end

  on other.reads
    v -> b := v
  end

  guarantee same : a <= b
end

component Site(clock : Clock, other : Clock)
  pair = Pair(clock := clock, other := other)
end

def production = Site(clock := CounterClock, other := CounterClock)
";
    let e = ledger(src).unwrap_err();
    assert!(e.contains("cannot compare `a` and `b`: `a` is `clock.Ticks` but `b` is `other.Ticks`"), "{e}");
}

/// A job waiting on a timer for a duration: `DURATION` is what it passes to `set-for`.
const WAITER: &str = "import time refer [Clock, ReferenceClock, Timer, FaithfulTimer]

type Job

component Waiter(clock : Clock, timer : Timer(Job, clock))
  state seen : clock.Ticks := 0
  state waiting(j : Job) : Boolean := false

  on clock.ticks
    () -> ()
  end

  on clock.reads
    v -> seen := v
  end

  action start
    j -> when waiting(j) == false
         then timer.set-for(j, DURATION),
              waiting(j) := true
         end
  end

  on timer.fires
    j -> waiting(j) := false
  end

  guarantee fine : true
end

component Site(clock : Clock, timer : Timer(Job, clock))
  waiter = Waiter(clock := clock, timer := timer)
end

def ist = ReferenceClock

def production = Site(clock := ist, timer := FaithfulTimer(Key := Job, clock := ist))
";

/// Time 8: `set-for` takes a duration in the timer's own ticks (decided 2026-12-17, questions 3 and
/// 10). A count written as a number is one; a reading of the clock (`clock.Ticks`) is another
/// clock's unit and is refused: no silent conversion across clocks. On time 7, whose `set-for`
/// took `clock.Ticks`, the clock's reading was accepted.
#[test]
fn a_timers_duration_is_counted_in_its_own_ticks() {
    let own = ledger_with(&WAITER.replace("DURATION", "2"), loaded_from(LIBRARIES_8));
    assert!(own.is_ok(), "{}", own.unwrap_err());
    let e = ledger_with(&WAITER.replace("DURATION", "seen"), loaded_from(LIBRARIES_8)).unwrap_err();
    assert!(e.contains("cannot add `timer.now`") && e.contains("is `timer.Ticks` but") && e.contains("is `ist.Ticks`"), "{e}");
    // Time 7 took the clock's reading.
    let seven = ledger_with(&WAITER.replace("DURATION", "seen"), loaded_from(LIBRARIES));
    assert!(seven.is_ok(), "{}", seven.unwrap_err());
}
