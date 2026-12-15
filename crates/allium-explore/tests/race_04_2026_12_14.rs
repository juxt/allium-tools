//! Race-gallery specimen 04 as rewritten on 2026-12-14 (the reference spec), read and checked
//! exactly as allium-rnd wrote it (`fixtures/as-written-2026-12-14`), against the libraries of
//! that day (`allium-pkg/tests/fixtures/library-2026-12-14`: queue 3, a tool fixture adding what
//! the 2026-12-14 decisions name; time 4, store 4, log 4, kafka-3-7-1 4, network 3 as published).
//!
//! `LEDGER_04=fast|thorough cargo test -p allium-explore --test race_04_2026_12_14 print -- --nocapture`
//! prints the ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/as-written-2026-12-14/04-timeout-late-reply.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-14");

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

/// `LEDGER_04_SECONDS` raises the time cap of each search (the default is the tool's).
fn options() -> Options {
    let mut scope = Scope { state_cap: 50_000_000, ..Scope::default() };
    if let Some(n) = std::env::var("LEDGER_04_SECONDS").ok().and_then(|v| v.parse().ok()) {
        scope.time_cap = std::time::Duration::from_secs(n);
    }
    // How the search runs, never what it finds: `LEDGER_04_MEMO=off|check` (`--no-memo`,
    // `--memo-check`), `LEDGER_04_JOBS=n` (`--jobs n`), `LEDGER_04_MERGE=off` (every instance
    // explored). What remains of the speed spike, all off unless asked for: `LEDGER_04_FAULT_BUDGET=1`
    // with `LEDGER_04_FAULT_KINDS=crashes,tears`, `LEDGER_04_STATS=1`.
    let var = |k: &str| std::env::var(k).ok();
    match var("LEDGER_04_MEMO").as_deref() {
        Some("off") => scope.memo = allium_explore::memo::MemoMode::Off,
        Some("check") => scope.memo = allium_explore::memo::MemoMode::Check,
        _ => {}
    }
    scope.jobs = var("LEDGER_04_JOBS").and_then(|v| v.parse().ok());
    scope.merge_unread = var("LEDGER_04_MERGE").as_deref() != Some("off");
    let sp = &mut scope.spike;
    sp.fault_budget = var("LEDGER_04_FAULT_BUDGET").and_then(|v| v.parse().ok());
    sp.fault_kinds = var("LEDGER_04_FAULT_KINDS").map(|v| v.split(',').map(String::from).collect()).unwrap_or_default();
    sp.stats = var("LEDGER_04_STATS").is_some();
    Options { scope, imports: Some(loaded()), ..Options::default() }
}

/// `LEDGER_04_SIZES=Account=1,Payment=1` and `LEDGER_04_STEPS=8` narrow the named run, as
/// `--size` and `--steps` do (the ledger's scope line says so).
fn ledger(scope: &str) -> Result<Ledger, Vec<String>> {
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Ok(v) = std::env::var("LEDGER_04_SIZES") {
        for part in v.split(',') {
            if let Some((t, n)) = part.split_once('=') {
                req.overrides.sizes.push((t.to_string(), n.parse().unwrap()));
                req.asked.push(format!("--size {t}={n}"));
            }
        }
    }
    if let Some(n) = std::env::var("LEDGER_04_STEPS").ok().and_then(|v| v.parse().ok()) {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    if !req.asked.is_empty() {
        req.asked.insert(0, format!("--scope {scope}"));
    }
    run_with(SPEC, &options(), &req)
}

#[test]
fn print() {
    let Ok(scope) = std::env::var("LEDGER_04") else { return };
    match ledger(&scope) {
        Ok(l) => println!("{}", l.human()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

/// The errors the run stops at, for a variant of the specimen.
fn errors_of(src: &str) -> String {
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    match run_with(src, &options(), &req) {
        Ok(_) => String::new(),
        Err(e) => e.join("\n"),
    }
}

#[test]
fn a_merge_of_views_that_share_no_order_is_an_error_inside_a_contract() {
    // `requests.delivered` is the server's input, not the desk's: merged with the replies the desk
    // heard, the two have no shared order.
    let src = SPEC.replace("    sent     = requests.sent,", "    sent     = requests.delivered,");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("merges sequences that share no order (PRIN-8)"), "{errs}");
    assert!(errs.contains("`sent` is `requests.delivered`, the events of `server`"), "{errs}");
    assert!(errs.contains("`heard` is `replies.delivered`, the events of `desk`"), "{errs}");
}

#[test]
fn emitted_is_an_error_pointing_to_the_published_views() {
    let src = SPEC.replace("debits  = postings.appended,\n    answers = replies.sent)\n\n  desk", "debits  = emitted(postings),\n    answers = replies.sent)\n\n  desk");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`emitted(...)` is withdrawn"), "{errs}");
}

#[test]
fn a_view_a_provider_does_not_publish_is_an_error() {
    let src = SPEC.replace("outcomes = outcomes.appended)", "outcomes = outcomes.kept)");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`outcomes.kept`: `outcomes`") && errs.contains("publishes no view `kept`"), "{errs}");
}

#[test]
fn two_deployments_need_an_attribute_to_say_which_is_checked() {
    let src = SPEC.replace("@[check fast: 12, thorough: 24]\n", "");
    assert_ne!(src, SPEC);
    let twice = format!("{src}\ndef other = PaymentSystem(window: 4)\n");
    let errs = errors_of(&twice);
    assert!(errs.contains("`production`, `other` each apply a composition to providers; one deployment is checked at a time: mark it with `@[check ...]`"), "{errs}");
}

/// Run `fast` cut to `steps` (the full run takes over an hour; the ledger in allium-rnd
/// frontier/race-gallery/results/04-reference-ledger.txt is the full one).
fn short(steps: u32) -> Ledger {
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(steps);
    run_with(SPEC, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn word_and_steps(l: &Ledger, claim: &str) -> (allium_explore::ledger::Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}"));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

#[test]
fn the_desk_breaks_its_bound_in_four_steps_across_a_crash_of_its_host() {
    use allium_explore::ledger::Word;
    let l = short(4);
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (Word::Fails, Some(4)), "{}", l.human());
    let e = l.entries.iter().find(|e| e.name == "answered-or-given-up").unwrap();
    let summary = &e.cells[0].trace.as_ref().unwrap().summary;
    assert!(summary.contains("desk-machine.crashes"), "{summary}");
    // Within 4 steps nothing reaches the server's window.
    for c in ["debited-at-most-once", "same-key-same-answer", "idempotent"] {
        assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{c}");
    }
}

#[test]
fn the_ledger_leads_with_a_summary_naming_the_versions_run() {
    let l = short(3);
    let h = l.human();
    let summary = h.find("== summary ==").unwrap();
    let detail = h.find("== full detail ==").unwrap();
    assert!(summary < detail);
    assert!(h[summary..detail].contains("library versions run: kafka-3-7-1 4, network 3, queue 3, store 4, time 4"), "{h}");
    assert!(h[summary..detail].contains("failure domain `desk-machine`"), "{h}");
    assert!(h[summary..detail].contains("failing alone (placed on no host; METHOD-6): `ledger`, `outcomes`, `postings`, `replies`, `requests`"), "{h}");
    assert!(h[summary..detail].contains("pairs of runs: every reachable state without symmetry"), "{h}");
    // The detail is kept in full.
    assert!(h[detail..].contains("rests on:"), "{h}");
}

#[test]
fn a_two_run_claim_shows_what_its_condition_leaves_out() {
    let l = short(4);
    let h = l.human();
    assert!(h.contains("== not promised (PRIN-11)"), "{h}");
    assert!(h.contains("`idempotent`, where `first-arrivals(r1.arrived) = first-arrivals(r2.arrived)` fails"), "{h}");
    let e = l.entries.iter().find(|e| e.name == "idempotent").unwrap();
    assert!(e.cells[0].rests_on.iter().any(|r| r.contains("checked on pairs of runs")), "{:?}", e.cells[0].rests_on);
    assert!(e.cells[0].exercised.is_some(), "a pair where the whole condition holds");
}

#[test]
fn the_version_printed_is_the_manifest_s_where_a_file_writes_another() {
    use allium_explore::ledger::{run, LibrarySource};
    let dir = std::env::temp_dir().join(format!("allium-version-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("allium.library"), "library shelf\nversion 4\n").unwrap();
    let lib = "library shelf version 2\n\ncomponent Shelf satisfies RecordStore\n  on write(s, v)\n    then ()\nend\n";
    let path = dir.join("shelf.allium");
    std::fs::write(&path, lib).unwrap();
    let opts = Options { scope: Scope { steps: 1, ..Scope::default() }, libraries: vec![LibrarySource { name: path.display().to_string(), text: lib.into() }], ..Options::default() };
    let spec = "contract RecordStore\nend\ncomponent C\n  state n : Natural = 0\n  action tick\n    when n = 0\n    then n := 1\n  guarantee small : n <= 1\nend\n";
    let l = run(spec, &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let _ = std::fs::remove_dir_all(&dir);
    assert!(l.tool.iter().any(|t| t.contains("writes version 2 on its `library` line; its manifest says 4, which is the version run and printed")), "{:?}", l.tool);
}

/// The ledger without how the run was asked for and how it ran: everything it found.
fn findings(l: &Ledger) -> String {
    let h = l.human();
    let at = h.find("== performance ==").unwrap_or(h.len());
    let mut out: Vec<&str> = h[..at].lines().filter(|x| !x.starts_with("  asked for with:")).collect();
    // The counts of the search, without their times.
    let untimed: Vec<String> = l.performance.iter().map(|p| p.rsplit_once([',', ';']).map_or(p.as_str(), |(a, _)| a).to_string()).collect();
    out.extend(untimed.iter().map(String::as_str));
    out.join("\n")
}

fn short_with(steps: u32, how: impl Fn(&mut Scope)) -> Ledger {
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(steps);
    let mut opts = options();
    how(&mut opts.scope);
    run_with(SPEC, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

#[test]
fn how_the_search_runs_changes_nothing_it_finds() {
    use allium_explore::memo::MemoMode;
    let reference = findings(&short_with(5, |s| {
        s.memo = MemoMode::Off;
        s.jobs = Some(1);
        s.merge_unread = false;
        s.walk_graph = false;
    }));
    type How = Box<dyn Fn(&mut Scope)>;
    let runs: [(&str, How); 4] = [
        ("the default", Box::new(|_| {})),
        ("check mode", Box::new(|s| s.memo = MemoMode::Check)),
        ("four threads", Box::new(|s| s.jobs = Some(4))),
        ("one thread, every instance", Box::new(|s| {
            s.jobs = Some(1);
            s.merge_unread = false;
        })),
    ];
    for (name, how) in runs {
        let l = short_with(5, how);
        assert_eq!(findings(&l), reference, "{name}");
    }
}

/// Cut by the state cap, the safety search stops at the same state whether it walks the graph
/// built for loops and pairs or runs the steps itself.
#[test]
fn walking_the_graph_stops_where_the_search_would_at_the_state_cap() {
    let run = |walk: bool| {
        findings(&short_with(6, |s| {
            s.state_cap = 2_500;
            s.walk_graph = walk;
        }))
    };
    let walked = run(true);
    assert!(walked.contains("the state cap (2500) was hit"), "{walked}");
    assert_eq!(walked, run(false));
}

#[test]
fn the_run_details_say_which_givens_were_set_aside_and_how_often_the_memo_answered() {
    let l = short(4);
    let d = l.run_details.join("\n");
    assert!(d.contains("instances merged: 48 of 72"), "{d}");
    assert!(d.contains("`minor-digits`, `desk-site`, `server-site`"), "{d}");
    assert!(d.contains("step lookups and") && d.contains("answered from memory"), "{d}");
    let off = short_with(4, |s| s.memo = allium_explore::memo::MemoMode::Off);
    assert!(off.run_details.join("\n").contains("memo: off"), "{:?}", off.run_details);
}

#[test]
fn a_fault_budget_is_opt_in_and_stated_wherever_it_narrows_the_run() {
    // Off by default: nothing says a budget.
    let plain = short(4);
    assert!(!plain.human().contains("fault budget"), "{}", plain.human());
    // One crash per run, asked for: the scope line, what the whole run rests on, and every
    // verdict that is not a failure found say so.
    let l = short_with(4, |s| {
        s.spike.fault_budget = Some(1);
        s.spike.fault_kinds = vec!["crashes".into()];
    });
    let h = l.human();
    assert!(h.contains("each run takes at most 1 fault step (`crashes`; fault budget, opt-in)"), "{h}");
    let line = "a fault budget (opt-in, a restriction of the scope, not a reduction): runs that take more than 1 of the steps `desk-machine.crashes`";
    assert!(l.run_rests_on.iter().any(|r| r.starts_with(line)), "{:?}", l.run_rests_on);
    for c in ["debited-at-most-once", "same-key-same-answer", "idempotent"] {
        let e = l.entries.iter().find(|e| e.name == c && !e.cells.is_empty()).unwrap();
        assert!(e.cells[0].rests_on.iter().any(|r| r.starts_with(line)), "{c}: {:?}", e.cells[0].rests_on);
    }
    // One crash is enough for the 4-step failure, which rests on no budget: it is a run of the
    // system.
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (allium_explore::ledger::Word::Fails, Some(4)));
    let e = l.entries.iter().find(|e| e.name == "answered-or-given-up" && !e.cells.is_empty()).unwrap();
    assert!(!e.cells[0].rests_on.iter().any(|r| r.starts_with(line)), "{:?}", e.cells[0].rests_on);
    // Fewer steps taken than without it (within 4 steps a second crash adds no new state).
    let taken = |l: &Ledger| l.performance.iter().find_map(|p| p.split(" steps taken").next()?.rsplit(", ").next()?.parse::<u64>().ok());
    assert!(taken(&l) < taken(&plain), "{:?} {:?}", l.performance, plain.performance);
}
