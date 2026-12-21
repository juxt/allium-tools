//! V1 (night plan, 2026-12-21): can the tool find 14's bugs on the version before the fixes of
//! 2026-12-20 (`fixtures/value-v1/`)? And the tool fixes the attempt needed: a queue stuck on a
//! message beyond the scope's numbers is reported as a cut search; `--only` searches named claims.
//! The long runs (b, d) are ignored by default and run with `--ignored`; their timings are in
//! allium-rnd `frontier/increments/value-test-v1-2026-12-21.md`.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request, Word};

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");

fn loaded() -> allium_pkg::Loaded {
    use allium_pkg::formats::LibraryManifest;
    use allium_pkg::{Loaded, LoadedLibrary};
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: std::path::PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(format!("{}/tests/fixtures/value-v1/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn run(src: &str, scope: Scope, steps: Option<u32>, numbers: Option<u64>) -> allium_explore::ledger::Ledger {
    let options = Options { scope, imports: Some(loaded()), no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = steps;
    req.overrides.numbers = numbers;
    run_with(src, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn word_and_steps(l: &allium_explore::ledger::Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

const CLOCK: &str = "type Reading = reading(at : Natural)

component ReadClock(readings : Outgoing(Reading))
  state count-now : Natural := 0

  action ticks
    () -> then count-now := count-now + 1
               readings.send(reading(count-now))
          end
  end
end

component Reader(clock : Incoming(Reading))
  state heard : Natural := 0

  on clock.receive
    reading(_) -> heard := heard + 1
  end

  guarantee few : heard <= 3
end

component Site
  readings = queue(Reading, capacity := unbounded)
  clock = ReadClock(readings := readings)
  reader = Reader(clock := readings)
end

@[check small := 12]
def production = Site
";

/// A message carrying a number beyond the scope's numbers is never taken (the receive chooses
/// its message among the scope's values), so its queue is stuck there. It was silent, and the
/// claim read "no violation within" in 12 steps although a run of 8 breaks it; now the search
/// says it was cut, and the verdict is "unknown within".
#[test]
fn a_queue_stuck_on_a_number_beyond_the_scope_is_reported() {
    let options = Options { no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("small".into()), ..Request::default() };
    req.overrides.numbers = Some(1);
    let l = run_with(CLOCK, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "reader.few").0, Word::UnknownWithin, "{}", l.human());
    assert!(l.human().contains("`readings` holds a message with a number beyond the scope's numbers (up to 1)"), "{}", l.human());
    req.overrides.numbers = Some(5);
    let l = run_with(CLOCK, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "reader.few"), (Word::Fails, Some(8)), "{}", l.human());
}

/// `--only`: the named claim is searched as before; another reads "unknown within", not searched.
#[test]
fn only_searches_the_named_claims() {
    let two = CLOCK.replace("  guarantee few : heard <= 3\n", "  guarantee few : heard <= 3\n  guarantee fewer : heard <= 2\n");
    let mut req = Request { scope: Some("small".into()), ..Request::default() };
    req.overrides.numbers = Some(5);
    let scope = Scope { only: Some(vec!["reader.few".into()]), ..Scope::default() };
    let l = run_with(&two, &Options { scope, no_recheck: true, ..Options::default() }, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "reader.few"), (Word::Fails, Some(8)), "{}", l.human());
    let e = l.entries.iter().find(|e| e.name == "reader.fewer").unwrap();
    assert_eq!(e.cells[0].word, Word::UnknownWithin, "{}", l.human());
    assert!(e.cells[0].search.starts_with("not searched in this run"), "{}", l.human());
    assert!(!l.human().contains("reader.fewer  unknown within, vacuous"), "{}", l.human());
}

/// V1 (c): with routing `everything`, the intent of `DomesticStaysHome` stated as a claim
/// (`nothing-domestic-abroad`) fails in 6 steps: a domestic payment's record reaches the foreign site.
#[test]
fn v1_c_domestic_data_is_sent_abroad() {
    let scope = Scope { state_cap: 50_000_000, jobs: Some(4), only: Some(vec!["nothing-domestic-abroad".into()]), ..Scope::default() };
    let l = run(&fixture("c.allium"), scope, Some(6), None);
    assert_eq!(word_and_steps(&l, "nothing-domestic-abroad"), (Word::Fails, Some(6)), "{}", l.human());
}

/// V1 (d), compositionally: 14's India trail as 14 configures it (min-in-sync-replicas 2, three
/// racks, rack a may lose power) with a reference producer: 14's `trail-complete`
/// (`acknowledged-never-skipped`) fails in 15 steps (K1: the in-sync set shrinks after the
/// acknowledgement). With the racks as 14 writes them (givens that may coincide) the shortest run
/// is 14 steps and has all three on one rack; `d-trail-three-racks.allium` states the three racks
/// apart. About three minutes and 7.6 million states in a release build.
#[test]
#[ignore]
fn v1_d_k1_in_fourteen_s_trail() {
    // The sizes as the command line gives them without a named scope (`--size Entry=2 --size
    // Rack=3 --size Site=1 --steps 16`): a named scope sizes `Rack` before `--size` applies.
    let scope = Scope {
        state_cap: 300_000_000,
        jobs: Some(6),
        time_cap: std::time::Duration::from_secs(2000),
        sizes: [("Entry".to_string(), 2), ("Rack".to_string(), 3), ("Site".to_string(), 1)].into_iter().collect(),
        steps: 16,
        ..Scope::default()
    };
    let options = Options { scope, imports: Some(loaded()), no_recheck: true, ..Options::default() };
    let l = run_with(&fixture("d-trail-three-racks.allium"), &options, &Request::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word_and_steps(&l, "acknowledged-never-skipped"), (Word::Fails, Some(15)), "{}", l.human());
    assert_eq!(word_and_steps(&l, "acknowledged-kept").0, Word::NoViolationWithin, "{}", l.human());
}

/// V1 (b), compositionally: 14's foreign site with reference components, the claim as intended,
/// numbers up to 30 so readings pass: it fails in 50 steps. About 7 minutes in a release build.
#[test]
#[ignore]
fn v1_b_a_domestic_copy_is_held_abroad_past_its_bound() {
    let scope = Scope { state_cap: 50_000_000, jobs: Some(6), time_cap: std::time::Duration::from_secs(1500), ..Scope::default() };
    let l = run(&fixture("b-foreign.allium"), scope, Some(52), Some(30));
    assert_eq!(word_and_steps(&l, "no-domestic-copy-stays-abroad"), (Word::Fails, Some(50)), "{}", l.human());
}
