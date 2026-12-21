//! Race-gallery specimen 04 as rewritten on 2026-12-14 (the reference spec), read and checked
//! exactly as allium-rnd wrote it (`fixtures/as-written-2026-12-14`), against the libraries of
//! that day (`allium-pkg/tests/fixtures/library-2026-12-14`: queue 3, a tool fixture adding what
//! the 2026-12-14 decisions name; time 4, store 4, log 4, kafka-3-7-1 4, network 3 as published).
//! Moved on 2026-12-17 off the withdrawn `fails-with :=` (question 2): network 5 and store 5 (as
//! allium-rnd has them; network 6 from 2026-12-18, downtime), time 4 with `AnyTimeTimeout` taking on `Crashable` (its crash changes
//! nothing, as the tool read it before; aligned on 2026-12-18 with time 5 and later: a crash forgets
//! every armed key); placement with `|> fails-with(host)`.
//!
//! One change from the spec as written, in this copy only (2026-12-15): `@[budget thorough := 1]`
//! on the deployment, so that `thorough` runs with each provider's own action at most once per
//! run (allium-rnd `DECISIONS.md` 2026-12-15, the generalised budget). `fast` has no budget.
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
    let mut scope = Scope { ..Scope::default() };
    if let Some(n) = std::env::var("LEDGER_04_SECONDS").ok().and_then(|v| v.parse().ok()) {
        scope.time_cap = std::time::Duration::from_secs(n);
    }
    // How the search runs, never what it finds: `LEDGER_04_MEMO=off|check` (`--no-memo`,
    // `--memo-check`), `LEDGER_04_JOBS=n` (`--jobs n`), `LEDGER_04_MERGE=off` (every instance
    // explored). A budget over the spec's (`--budget`): `LEDGER_04_BUDGET=2` or
    // `LEDGER_04_BUDGET=requests.lose=2,desk-machine.crashes=1`. What remains of the speed spike,
    // off unless asked for: `LEDGER_04_STATS=1`.
    let var = |k: &str| std::env::var(k).ok();
    match var("LEDGER_04_MEMO").as_deref() {
        Some("off") => scope.memo = allium_explore::memo::MemoMode::Off,
        Some("check") => scope.memo = allium_explore::memo::MemoMode::Check,
        _ => {}
    }
    scope.jobs = var("LEDGER_04_JOBS").and_then(|v| v.parse().ok());
    scope.merge_unread = var("LEDGER_04_MERGE").as_deref() != Some("off");
    if let Some(v) = var("LEDGER_04_BUDGET") {
        scope.budget = allium_explore::budget::Asked::parse_flag(&v).unwrap();
    }
    scope.spike.stats = var("LEDGER_04_STATS").is_some();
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
    if let Ok(v) = std::env::var("LEDGER_04_BUDGET") {
        req.asked.push(format!("--budget {v}"));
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
    let src = SPEC.replace("    sent     := requests.sent,", "    sent     := requests.delivered,");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("merges sequences that share no order (PRIN-8)"), "{errs}");
    assert!(errs.contains("`sent` is `requests.delivered`, the events of `server`"), "{errs}");
    assert!(errs.contains("`heard` is `replies.delivered`, the events of `desk`"), "{errs}");
}

#[test]
fn emitted_is_an_error_pointing_to_the_published_views() {
    let src = SPEC.replace("debits  := postings.appended,\n    answers := replies.sent)\n\n  desk", "debits  := emitted(postings),\n    answers := replies.sent)\n\n  desk");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`emitted(...)` is withdrawn"), "{errs}");
}

/// Why: no silent arguments (S-12, scoping stock-take SC-2). A parameter of the contract read
/// bare inside a claim over two runs used to be read silently as the first run's; it must be read
/// through a run, so the reader never has to guess which.
#[test]
fn a_bare_parameter_in_a_claim_over_runs_is_an_error() {
    let src = SPEC.replace("(first-arrivals(r1.arrived) == first-arrivals(r2.arrived)", "(first-arrivals(arrived) == first-arrivals(r2.arrived)");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`arrived` is a parameter of `Bank`; in a claim over runs, read it through a run (`r1.arrived`)"), "{errs}");
}

/// Why: a call uses only the labels its header declares (S-12, scoping stock-take SC-3); a
/// misspelt label is an error, never an argument silently dropped or inferred.
#[test]
fn a_label_the_header_does_not_declare_is_an_error() {
    let src = SPEC.replace("ledger := ledger, window := window,", "ledger := ledger, windw := window,");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`PaymentServer` has no parameter `windw`"), "{errs}");
}

/// Why: constructors resolved by the expected type (S-7; scoping stock-take SC-4). `Retry`
/// declares its own `none`; `retry := none` at the deployment was read as the maybe's `none` and
/// refused, so 04 could only ever pass `fixed(1)`. Now it is `Retry`'s, and the design elaborates
/// and runs (`sends-allowed(none)` is 1).
#[test]
fn a_constructor_given_for_a_parameter_is_resolved_by_its_type() {
    let src = SPEC.replace("  retry :=        fixed(1),", "  retry :=        none,");
    assert_ne!(src, SPEC);
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(3);
    let l = run_with(&src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(!l.human().is_empty());
    // A value of the wrong type is still refused, and the message ends with no empty "(with )"
    // (scoping stock-take SC-11, a defect seen in passing): a design with no choices names none.
    let wrong = SPEC.replace("  retry :=        fixed(1),", "  retry :=        7,");
    let errs = errors_of(&wrong);
    assert!(errs.contains("but `Retry` is needed here"), "{errs}");
    assert!(!errs.contains("(with )"), "{errs}");
}

#[test]
fn a_view_a_provider_does_not_publish_is_an_error() {
    let src = SPEC.replace("outcomes := outcomes.appended)", "outcomes := outcomes.kept)");
    assert_ne!(src, SPEC);
    let errs = errors_of(&src);
    assert!(errs.contains("`outcomes.kept`: `outcomes`") && errs.contains("publishes no view `kept`"), "{errs}");
}

#[test]
fn two_deployments_need_an_attribute_to_say_which_is_checked() {
    let src = SPEC.replace("@[check fast := 12, thorough := 24]\n", "");
    assert_ne!(src, SPEC);
    let twice = format!("{src}\ndef other = PaymentSystem(window := 4)\n");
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

/// The desk breaks its bound in four steps. Before downtime (2026-12-18, R2) the shortest run
/// crossed a crash of its host, after which the desk sent again at once; now a crash of the host
/// stops the desk for the rest of the run (nothing here starts it), and the shortest run crosses
/// its scratch store's own restart instead, which loses the desk's pending writes.
#[test]
fn the_desk_breaks_its_bound_in_four_steps_across_a_restart_of_its_store() {
    use allium_explore::ledger::Word;
    // Five steps since D1 (2026-12-21): a bound of 2 sends includes the desk's response to the second.
    let l = short(5);
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (Word::Fails, Some(5)), "{}", l.human());
    let e = l.entries.iter().find(|e| e.name == "answered-or-given-up").unwrap();
    let summary = &e.cells[0].trace.as_ref().unwrap().summary;
    assert!(summary.contains("desk-scratch.process-restarts"), "{summary}");
    assert!(!summary.contains("desk-machine.crashes"), "{summary}");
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
    assert!(h[summary..detail].contains("library versions run: kafka-3-7-1 4, log 4, network 6, queue 3, store 5, time 4 (store 5's manifest asks for network 4 or later, and this run composes it with network 6"), "{h}");
    assert!(h[summary..detail].contains("failure domain `desk-machine`"), "{h}");
    assert!(h[summary..detail].contains("failing alone (placed on no host; METHOD-6): `outcomes`, `postings`, `replies`, `requests`"), "{h}");
    assert!(h[summary..detail].contains("pairs of runs: every reachable state without symmetry"), "{h}");
    // The detail is kept in full.
    assert!(h[detail..].contains("rests on:"), "{h}");
    // No silent arguments (S-12, scoping stock-take SC-3): every `Order` a call leaves out, which
    // the tool supplies, is reported.
    for x in ["`desk`'s `desk-order` (Order) is inferred", "`server`'s `order` (Order) is inferred"] {
        assert!(l.inferred.iter().any(|i| i.starts_with(x)), "{x}: {:?}", l.inferred);
        assert!(h.contains(&format!("inferred at a call: {x}: the order of the logs it is given")), "{h}");
    }
}

#[test]
fn a_two_run_claim_shows_what_its_condition_leaves_out() {
    let l = short(4);
    let h = l.human();
    assert!(h.contains("== not promised (PRIN-11)"), "{h}");
    assert!(h.contains("`idempotent`, where `first-arrivals(r1.arrived) == first-arrivals(r2.arrived)` fails"), "{h}");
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
    let lib = "library shelf version 2\n\ncomponent Shelf satisfies RecordStore\n  on write\n    (_, _) -> ()\n  end\nend\n";
    let path = dir.join("shelf.allium");
    std::fs::write(&path, lib).unwrap();
    let opts = Options { scope: Scope { steps: 1, ..Scope::default() }, libraries: vec![LibrarySource { name: path.display().to_string(), text: lib.into() }], ..Options::default() };
    let spec = "contract RecordStore\nend\ncomponent C\n  state n : Natural := 0\n  action tick\n    () -> when n == 0\n          then n := 1\n          end\n  end\n  guarantee small : n <= 1\nend\n";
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
    // These runs compare how the search runs; the re-check without each assumption (R1) has a
    // time limit of its own, so it is left out of them.
    opts.no_recheck = true;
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

/// Cut by the memory budget, the safety search stops at the same state whether it walks the graph
/// built for loops and pairs or runs the steps itself.
#[test]
fn walking_the_graph_stops_where_the_search_would_at_the_memory_budget() {
    let run = |walk: bool| {
        findings(&short_with(6, |s| {
            s.memory_budget = 500_000;
            s.walk_graph = walk;
        }))
    };
    let walked = run(true);
    assert!(walked.contains("the memory budget (500000 bytes an exploration) stopped an exploration"), "{walked}");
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

const BUDGET_LINE: &str = "a budget (part of the scope; a restriction, not a reduction): no search explores a run that takes a provider's own action more times than its budget, so a verdict other than a failure holds only within it; at most, per run: ";

fn rests_on_budget(l: &Ledger, claim: &str) -> bool {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap();
    e.cells[0].rests_on.iter().any(|r| r.starts_with(BUDGET_LINE))
}

#[test]
fn a_budget_is_stated_wherever_it_narrows_the_run_and_never_on_a_failure() {
    // `fast` has no budget: nothing says one.
    let plain = short(4);
    // (The search's own memory and time budgets, O1 2026-12-21, are another sense: a run's budget is per provider action.)
    assert!(!plain.human().contains("a budget (part of the scope") && !plain.human().contains("at most, per run"), "{}", plain.human());
    // One crash of the desk's host per run, asked for by name: the scope line, what the whole
    // run rests on and every verdict of the search that is not a failure say so.
    // Five steps since D1 (2026-12-21), for the failure below.
    let l = short_with(5, |s| s.budget = allium_explore::budget::Asked::parse_flag("desk-machine.crashes=1").unwrap());
    let h = l.human();
    assert!(h.contains("; budget: `desk-machine.crashes` at most 1 time per run"), "{h}");
    let line = format!("{BUDGET_LINE}`desk-machine.crashes` 1; inputs and the spec's own components' actions are not budgeted; state symmetry and partial-order reduction are off under a budget");
    assert!(l.run_rests_on.contains(&line), "{:?}", l.run_rests_on);
    for c in ["debited-at-most-once", "same-key-same-answer", "idempotent"] {
        assert!(rests_on_budget(&l, c), "{c}");
    }
    // One crash is enough for the failure (5 steps since D1), which rests on no budget: it is a
    // run of the system.
    assert_eq!(word_and_steps(&l, "answered-or-given-up"), (allium_explore::ledger::Word::Fails, Some(5)));
    assert!(!rests_on_budget(&l, "answered-or-given-up"));
    // With no provider's own action allowed (no delivery, no timer, no crash or restart), every
    // failure is out of reach: what is left holds only within the budget, and says so.
    let none = short_with(5, |s| s.budget = allium_explore::budget::Asked::parse_flag("0").unwrap());
    assert_ne!(word_and_steps(&none, "answered-or-given-up").0, allium_explore::ledger::Word::Fails, "{}", none.human());
    assert!(rests_on_budget(&none, "answered-or-given-up"));
}

/// `thorough` cut to `steps`, as the spec's `@[budget thorough := 1]` asks.
fn thorough_short(steps: u32, how: impl Fn(&mut Scope)) -> Result<Ledger, Vec<String>> {
    let mut req = Request { scope: Some("thorough".into()), ..Request::default() };
    req.overrides.steps = Some(steps);
    req.asked = vec!["--scope thorough".into(), format!("--steps {steps}")];
    let mut opts = options();
    how(&mut opts.scope);
    run_with(SPEC, &opts, &req)
}

#[test]
fn the_spec_s_budget_bounds_every_provider_s_own_action_and_never_an_input() {
    let l = thorough_short(3, |_| {}).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    assert!(h.contains("runs up to 3 steps; budget: each provider's own action at most 1 time per run"), "{h}");
    assert!(h.contains("the same as `--size 1 --size Account=2 --size IdempotencyKey=2 --size Payment=2 --numbers 2 --steps 3 --budget 1"), "{h}");
    let line = l.run_rests_on.iter().find(|r| r.starts_with(BUDGET_LINE)).unwrap_or_else(|| panic!("{:?}", l.run_rests_on));
    for a in ["`desk-machine.crashes` 1", "`requests.deliver` 1", "`timer.fires` 1", "`desk-scratch.tears` 1", "`server-machine.crashes` 1"] {
        assert!(line.contains(a), "{a}: {line}");
    }
    // The desk's `send` is the design's own action; `server.forget` its own component's.
    assert!(!line.contains("desk.send") && !line.contains("server.forget"), "{line}");
}

#[test]
fn a_named_budget_overrides_the_number_and_the_caller_s_overrides_the_spec_s() {
    let l = thorough_short(3, |s| s.budget = allium_explore::budget::Asked::parse_flag("requests.deliver=2").unwrap()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    assert!(h.contains("budget: each provider's own action at most 1 time per run, except `requests.deliver` at most 2"), "{h}");
    assert!(l.run_rests_on.iter().any(|r| r.starts_with(BUDGET_LINE) && r.contains("`requests.deliver` 2") && r.contains("`timer.fires` 1")), "{:?}", l.run_rests_on);
}

#[test]
fn a_budget_naming_no_provider_action_is_an_error_naming_those_it_could() {
    let errs = thorough_short(3, |s| s.budget = allium_explore::budget::Asked::parse_flag("requests.loose=2,desk.send=1").unwrap()).unwrap_err().join("\n");
    assert!(errs.starts_with("budget: `desk.send`, `requests.loose` are not actions of a provider this spec runs; a budget names a provider's own action, qualified: "), "{errs}");
    assert!(errs.contains("`desk-machine.crashes`") && errs.contains("`requests.deliver`"), "{errs}");
}

#[test]
fn a_budget_attribute_is_checked_whichever_run_is_asked_for() {
    let with = |attr: &str| SPEC.replace("@[budget thorough := 1]\n", attr);
    let cases = [
        ("@[budget thorough := 1]\n@[budget thorough := 2]\n", "`@[budget thorough := ...]` gives two numbers; a run has one number for every provider's own action, and a map for those it names"),
        ("@[budget deep := 1]\n", "`@[budget deep := ...]`: no run `deep`; the spec's runs are `fast`, `thorough`"),
        ("@[budget 1]\n", "`@[budget ...]` names the run each budget is for (`@[budget thorough := 1]`); found `1`"),
        ("@[budget thorough := { lose: 1 }]\n", "`@[budget thorough := ...]`: `lose` is not a provider's action; name one qualified, as `requests.lose`"),
        ("@[budget thorough := { requests.lose: 1, requests.lose: 2 }]\n", "`@[budget thorough := ...]` gives `requests.lose` two budgets"),
        ("@[budget thorough := all]\n", "`@[budget thorough := ...]` is a number (each provider's own action at most that many times per run) or a map from actions to numbers (`{ requests.lose: 2 }`); found `all`"),
    ];
    for (attr, want) in cases {
        assert_eq!(errors_of(&with(attr)), want, "{attr}");
    }
    let on_a_type = SPEC.replace("@[check fast := 1, thorough := 2]\nentity Payment", "@[check fast := 1, thorough := 2]\n@[budget thorough := 1]\nentity Payment");
    assert_ne!(on_a_type, SPEC);
    assert_eq!(errors_of(&on_a_type), "`@[budget ...]` on `Payment`: a budget is written on the deployment (a `def`), beside its `@[check ...]`");
}

#[test]
fn a_budget_with_a_number_and_a_map_reads_as_both() {
    let src = SPEC.replace("@[budget thorough := 1]\n", "@[budget thorough := 1, thorough := { requests.deliver: 2 }]\n");
    let mut req = Request { scope: Some("thorough".into()), ..Request::default() };
    req.overrides.steps = Some(2);
    let l = run_with(&src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.human().contains("budget: each provider's own action at most 1 time per run, except `requests.deliver` at most 2"), "{}", l.human());
}
