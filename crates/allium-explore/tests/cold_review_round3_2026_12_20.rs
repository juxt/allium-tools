//! The report fixes from the third cold reading of specimen 14 (allium-rnd
//! `frontier/cold-review-14-2026-12-20b/`), on the one 14 at `fast`: (1) a deadline no run of
//! this length can reach says how long a run it needs, and the scope suggested reaches it; (2) what
//! no run reached is listed right after the summary table; (3) "clean" and "proved" say what they
//! do not mean; (4) the summary reads on its own: no line after the table is longer than 120
//! characters, and long per-claim lists move to the detail.

use allium_explore::ledger::{run_with, Options, Request};
use std::sync::OnceLock;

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

/// 14's report at `fast`, once for every test here.
fn report() -> &'static str {
    static R: OnceLock<String> = OnceLock::new();
    R.get_or_init(|| {
        let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium")).unwrap();
        let mut scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..allium_explore::instance::Scope::default() };
        scope.jobs = Some(4);
        let options = Options { scope, imports: Some(loaded()), ..Options::default() };
        run_with(&src, &options, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n"))).human()
    })
}

fn summary() -> &'static str {
    let h = report();
    &h[..h.find("== full detail ==").unwrap()]
}

/// 14's report as the command line prints it.
fn printed() -> &'static str {
    static P: OnceLock<String> = OnceLock::new();
    P.get_or_init(|| {
        let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium")).unwrap();
        let mut scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..allium_explore::instance::Scope::default() };
        scope.jobs = Some(4);
        let options = Options { scope, imports: Some(loaded()), ..Options::default() };
        run_with(&src, &options, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n"))).printed()
    })
}

/// The summary with its wrapping undone (every run of white space one space).
fn flat() -> String {
    summary().split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn a_deadline_no_run_of_this_length_can_reach_says_how_long_a_run_it_needs() {
    let s = flat();
    assert!(s.contains("deadlines no run of this length can reach: `brought-back-or-escalated` (needs runs of at least 29 steps)"), "{s}");
    let h = report();
    assert!(h.contains("a count of 24 cannot be reached in runs of 5 steps"), "{h}");
    // The scope it suggests reaches the bound; two more steps would not.
    let advice = h.lines().find(|l| l.contains("for confidence") && l.contains("preserves `brought-back-or-escalated`")).unwrap_or_else(|| panic!("{h}"));
    // Since V1 (2026-12-21) the quick scope's search is cut where a reading passes the numbers, so
    // the advice asks for the numbers as well as the length.
    assert!(advice.contains("`--numbers 29 --steps 29`") && !advice.contains("--steps 7`"), "{advice}");
}

/// The scope's numbers bound keys, quantified numbers and the messages a step takes, not a number
/// held in the state: a counter passes them (a message carrying such a number is the queue test in
/// `value_v1_2026_12_21.rs`).
#[test]
fn the_scope_s_numbers_do_not_cap_a_number_in_the_state() {
    let src = "component Counter
  state c : Natural := 0

  action up
    () -> then c := c + 1
          end
  end

  guarantee small : c <= 1
end

@[check small := 4]
def production = Counter
";
    let mut scope = allium_explore::instance::Scope::default();
    scope.numbers = 1;
    let l = run_with(src, &Options { scope, no_recheck: true, ..Options::default() }, &Request { scope: Some("small".into()), overrides: allium_explore::ledger::Overrides { numbers: Some(1), ..Default::default() }, ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &l.entries.iter().find(|e| e.name == "small").unwrap().cells[0];
    assert_eq!((v.word, v.trace.as_ref().map(|t| t.len)), (allium_explore::ledger::Word::Fails, Some(2)), "{}", l.human());
}

#[test]
fn what_no_run_reached_is_listed_after_the_summary_table() {
    let s = flat();
    let at = s.find("what no run reached, so no verdict above covers it:").unwrap_or_else(|| panic!("{s}"));
    assert!(at < s.find("the whole run rests on:").unwrap(), "{s}");
    let never = &s[at..];
    assert!(never.contains("`to-abroad.receive`") && never.contains("actions never taken in any run"), "{never}");
    assert!(never.contains("claim(s) never triggered"), "{never}");
}

#[test]
fn clean_and_proved_say_what_they_do_not_mean() {
    let s = flat();
    assert!(s.contains("not that the system is sound or healthy"), "{s}");
    assert!(s.contains("5 proved (checked by the proof kernel; of them, 3 read no state (a fact about settings) and 2"), "{s}");
}

#[test]
fn the_summary_reads_on_its_own() {
    // As printed (`printed()`, what the command line writes): wrapped at 120 columns.
    let p = printed();
    let s = &p[..p.find("== full detail ==").unwrap()];
    let after = &s[s.find("what no run reached").unwrap()..];
    for l in after.lines() {
        assert!(l.chars().count() <= 120, "a line of {} characters: {l}", l.chars().count());
    }
    let flat_after = after.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(flat_after.contains("by footprint only, 38 claims (an over-approximation)"), "{after}");
    assert!(report().contains("worth monitoring, in full: each assumption with every claim it reaches"));
}
