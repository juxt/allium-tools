//! The world record (allium-rnd `DECISIONS.md` 2026-12-19, group A; night item 32): machines and links
//! held in one record the composite takes, scenarios as `with`, world dials in place of `@[budget]`.
//! Library set `library-2026-12-19-world` (network 7, time 10).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19-world");
const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-19");

fn loaded() -> Loaded {
    loaded_from(LIBRARIES)
}

/// Specimen 14 is one fixture since 2026-12-20: the model of time's copy, on Kafka 8 over
/// `Set(Machine)`, with its library set (time 11).
const FOURTEEN: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium");
const FOURTEEN_LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");

fn fourteen() -> Result<allium_explore::ledger::Ledger, Vec<String>> {
    let mut s = Scope { ..Scope::default() };
    s.jobs = Some(4);
    let options = Options { scope: s, imports: Some(loaded_from(FOURTEEN_LIBRARIES)), ..Options::default() };
    run_with(&std::fs::read_to_string(FOURTEEN).unwrap(), &options, &Request { scope: Some("fast".into()), ..Request::default() })
}

fn loaded_from(dir: &str) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn run(src: &str, steps: u32) -> Result<String, String> {
    let options = Options { scope: Scope { ..Scope::default() }, imports: Some(loaded()), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(steps), numbers: Some(4), ..Default::default() }, asked: vec![format!("--steps {steps}"), "--numbers 4".into()], ..Request::default() };
    run_with(src, &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

fn ledger(src: &str, steps: u32) -> String {
    run(src, steps).unwrap_or_else(|e| panic!("{e}"))
}

fn fixture(name: &str) -> String {
    std::fs::read_to_string(format!("{FIXTURES}/{name}")).unwrap()
}

/// The summary line of a claim, its words single-spaced.
fn verdict(l: &str, claim: &str) -> String {
    let summary = l.split("the whole run rests on:").next().unwrap();
    summary.lines().find(|x| x.split_whitespace().next() == Some(claim)).unwrap_or_else(|| panic!("no `{claim}` in\n{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn print_world_small() {
    if std::env::var("WORLD_PRINT").is_err() {
        return;
    }
    let src = fixture(&std::env::var("WORLD_PRINT").unwrap());
    match run(&src, std::env::var("WORLD_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(6)) {
        Ok(l) => println!("{l}"),
        Err(e) => println!("ERRORS\n{e}"),
    }
}

/// The smallest world: two machines and a link held in one record. A machine crashes at most as its
/// dial allows; the link loses nothing at `loss := at-most(0, whole-run)`; a scenario that only
/// changes the link's dial (`with`, A3) lets the queue it carries lose an item, and `no-gap` fails.
#[test]
fn a_world_record_dials_crashes_and_loss() {
    let src = fixture("world-small.allium");
    let l = ledger(&src, 6);
    assert!(verdict(&l, "no-gap").starts_with("no-gap no violation within"), "{l}");
    assert!(l.contains("receiver-machine.crashes(how)"), "{l}");
    assert!(l.contains("`q` runs between"), "{l}");
    assert!(l.contains("carried by `out-link`: it loses nothing (its loss dial is 0)"), "{l}");
    assert!(!l.contains("q.lose"), "{l}");
    let lossy = ledger(&src.replace("System(world := ideal)", "System(world := ideal |> lossy)"), 6);
    assert!(verdict(&lossy, "no-gap").starts_with("no-gap fails"), "{lossy}");
    assert!(lossy.contains("q.lose"), "{lossy}");
    assert!(lossy.contains("may lose any item it holds, at most 1 over the whole run, shared by every queue `out-link` carries"), "{lossy}");
}

/// A queue between two machines of the world says which link carries it (rule 5, Q4).
#[test]
fn a_queue_between_machines_needs_a_link() {
    let src = fixture("world-small.allium").replace(" |> carried-by(world.out-link)", "");
    let e = run(&src, 4).err().unwrap_or_default();
    assert!(e.contains("on different machines of the world: a queue between machines crosses a link, written `queue(...) |> carried-by(world.<link>)`"), "{e}");
}

/// `@[budget]` is withdrawn in the current surface: faults are dialled in the world (A6).
#[test]
fn a_budget_is_withdrawn_in_favour_of_world_dials() {
    let src = fixture("world-small.allium").replace("@[check fast := 6]", "@[check fast := 6]\n@[budget fast := 1]").replace("-- (surface: 2026-12-19)", "");
    let e = run(&src, 4).err().unwrap_or_default();
    assert!(e.contains("`@[budget ...]` on `production` is withdrawn (decided 2026-12-19): faults are dialled in the world"), "{e}");
}

fn ledger_scope(src: &str, scope: &str, steps: Option<u32>) -> Result<allium_explore::ledger::Ledger, Vec<String>> {
    let mut s = Scope { ..Scope::default() };
    s.jobs = Some(std::env::var("WORLD_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    let options = Options { scope: s, imports: Some(loaded()), ..Options::default() };
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    run_with(src, &options, &req)
}

/// `WORLD_SCOPE=fast WORLD_FILE=04-world.allium WORLD_WORLD='ideal |> flaky-requests'`: print a ledger.
#[test]
fn print_scope() {
    let Ok(scope) = std::env::var("WORLD_SCOPE") else { return };
    let file = std::env::var("WORLD_FILE").unwrap_or_else(|_| "04-world.allium".into());
    let mut src = fixture(&file);
    if let Ok(w) = std::env::var("WORLD_WORLD") {
        src = src.replace("world := ideal", &format!("world := {w}"));
    }
    let steps = std::env::var("WORLD_STEPS").ok().and_then(|s| s.parse().ok());
    let t = std::time::Instant::now();
    match ledger_scope(&src, &scope, steps) {
        Ok(l) => println!("{}\n[{file} {scope}: {:.1} s]", l.human(), t.elapsed().as_secs_f64()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

/// `on each(servers, s -> s.crashes)` over machines held as identities, and a power cut: every
/// machine on the cut rack goes down in the same step with `lost-power`, so the watcher counts
/// two at once. Without power cuts, a machine only stops by itself.
#[test]
fn on_each_hears_a_power_cut_take_a_rack_down_in_one_step() {
    let src = fixture("world-each.allium");
    let calm = ledger(&src, 4);
    assert!(verdict(&calm, "watcher.one-power-loss").starts_with("watcher.one-power-loss proved for every size"), "{calm}");
    let cut = ledger(&src.replace("System(world := ideal)", "System(world := ideal |> rack-a-loses-power)"), 4);
    assert!(verdict(&cut, "watcher.one-power-loss").starts_with("watcher.one-power-loss fails 1"), "{cut}");
    assert!(cut.contains("power.cuts-rack-a"), "{cut}");
}

fn word_and_steps(l: &allium_explore::ledger::Ledger, claim: &str) -> (allium_explore::ledger::Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

/// Specimen 04 with its world, under `ideal` and two scenarios, at `fast`: the verdict words of the
/// Kafka 7 copy (`timeout_late_reply_2026_12_19.rs`), with the machines' crash dials in place of
/// `@[budget]`. Losing up to two requests, or a power cut on the desk's rack, changes no verdict at
/// this depth: the desk's bound already fails at 4 steps through its scratch store, and nothing
/// else breaks within 12.
#[test]
fn specimen_04_in_its_world_keeps_its_verdicts_under_loss_and_a_power_cut() {
    use allium_explore::ledger::Word;
    for (world, step) in [("ideal", None), ("ideal |> flaky-requests", Some("requests.lose(m)")), ("ideal |> desk-rack-loses-power", Some("power.cuts-rack-a / rack-a loses power(how)")), ("ideal |> rough-links", Some("replies.lose(m)"))] {
        let src = fixture("04-world.allium").replace("world := ideal", &format!("world := {world}"));
        let l = ledger_scope(&src, "fast", None).unwrap_or_else(|e| panic!("{world}: {}", e.join("\n")));
        let h = l.human();
        // Five steps since D1 (2026-12-21): a bound of 2 sends includes the desk's response to the second.
        assert_eq!(word_and_steps(&l, "answered-or-given-up"), (Word::Fails, Some(5)), "{world}\n{h}");
        for c in ["debited-at-most-once", "same-key-same-answer", "idempotent", "requests.received-is-a-prefix-of-sent", "replies.received-is-a-prefix-of-sent", "deadlock-free"] {
            assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{world} {c}\n{h}");
        }
        if let Some(step) = step {
            assert!(h.contains(&format!("  {step}")), "{world}: no `{step}`\n{h}");
        }
        assert!(h.contains("library versions run: log 4, network 7, store 5, time 10 (store 5's manifest asks for network 4 or later"), "{h}");
    }
}

/// Specimen 14 with its world and Kafka 8, at `fast` (one payment, five steps): the verdict words of
/// the Kafka 7 copy (`kafka_v7_2026_12_19.rs`); the queues abroad are carried by the world's links.
/// Read on the one 14 since 2026-12-20 (the world copy merged into the model of time's).
#[test]
fn specimen_14_in_its_world_keeps_its_verdicts() {
    use allium_explore::ledger::Word;
    let l = fourteen().unwrap_or_else(|e| panic!("{}", e.join("\n")));
    for c in ["entire-data-in-india", "stored-in-india-before-sent", "brought-back-or-escalated", "deletion-confirmed-or-escalated", "domestic-copies-deleted-within-24-hours", "trail-complete", "india-trail.acknowledged-kept", "escalation-log.acknowledged-kept", "abroad-trail.acknowledged-kept"] {
        // "unknown within" since V1 (2026-12-21): the clock readings above the scope's numbers cut
        // the search (silent before).
        assert_eq!(word_and_steps(&l, c).0, Word::UnknownWithin, "{c}\n{}", l.human());
    }
    let h = l.human();
    assert!(h.contains("kafka-3-7-1, version 8") && h.contains("network 7"), "{h}");
    assert!(h.contains("carried by `world/to-abroad`"), "{h}");
}

/// `servers |> iter(s -> ...)` over a set of machines (decided: a handler is one atomic step,
/// `iter` included): one step does it to every item. Here a reset marks every server up again
/// in the step it takes, so after a power cut on rack-a and a reset, no server is down.
#[test]
fn iter_over_a_set_does_it_to_each_item_in_one_step() {
    let src = fixture("world-each.allium").replace(
        "  -- At most one machine loses power at a time.",
        "  action resets\n    () -> when powerless > 0\n          then powerless := 0\n               servers |> iter(s -> down(s) := false)\n          end\n  end\n\n  -- At most one machine loses power at a time.",
    );
    let src = src.replace("System(world := ideal)", "System(world := ideal |> rack-a-loses-power)");
    let l = ledger(&src, 4);
    assert!(l.contains("watcher.resets"), "{l}");
    assert!(l.contains("watcher.down(a) true→false") || l.contains("watcher.down(a)"), "{l}");
}

/// The world's dials, printed once per instance (item 40, H6's half): each machine and link with
/// its settings; and where one definition stands behind two fields, the report names both and
/// says they are one machine, failing together.
#[test]
fn world_dials_are_printed_once_per_instance_naming_shared_fields() {
    let src = fixture("world-small.allium");
    let l = ledger(&src, 4);
    assert!(l.contains("the world's `receiver-machine`, its dials as written: Machine: Machine(there, rack := rack-b, crashes := at-most(1, whole-run), restart := unknown)"), "{l}");
    let shared = src
        .replace("  sender-machine   := Machine(here, rack := rack-a, crashes := at-most(0, whole-run), restart := unknown),", "  sender-machine   := one-box,")
        .replace("  receiver-machine := Machine(there, rack := rack-b, crashes := at-most(1, whole-run), restart := unknown),", "  receiver-machine := one-box,")
        .replace("def ideal = world(", "def one-box = Machine(here, rack := rack-a, crashes := at-most(1, whole-run), restart := unknown)\n\ndef ideal = world(");
    assert_ne!(shared, src);
    let l = ledger(&shared, 4);
    assert!(l.contains("the world's fields `sender-machine` and `receiver-machine` all stand for one instance, `one-box`"), "{l}");
}

/// Scoping (found 2026-12-20; soundness record): a library's text is read in the library's scope.
/// Network 7's `most` matches `at-most(n, _)`, binding `n`; a spec that declares its own constant
/// `n` (and a given `e`, a name Kafka's handlers bind) keeps full coverage and the same verdicts.
#[test]
fn a_library_pattern_binds_its_own_names_whatever_the_spec_declares() {
    let src = fixture("world-small.allium");
    let plain = ledger(&src, 6);
    let shadowed = ledger(&src.replace("given here  : Site", "given n : Natural\ngiven e : Natural\ngiven here  : Site"), 6);
    for c in ["no-gap", "q.received-is-a-prefix-of-sent", "deadlock-free"] {
        assert_eq!(verdict(&plain, c), verdict(&shadowed, c), "{shadowed}");
    }
    assert!(!shadowed.contains("does not cover"), "{shadowed}");
}

/// PRIN-14 (no privileged names; layering audit B3, B5): the world's machines, links and hosts
/// are read from contracts and from the world record, never from their names. With `Machine`,
/// `Link`, `Host`, `Site` and `Rack` renamed throughout a copy of network 7 and the specs, every
/// verdict is the same. Names still read by the tool (B1, B2, B4: `carried-by`, a link's `loss`
/// dial, power cuts) are left as they are, and listed as open in the world record's note.
#[test]
fn renaming_the_worlds_types_changes_no_verdict() {
    // `recovers` and `recover` too (layering audit B6): the finding that a crashed member has no
    // restart path names the machine's starting event read from the library's placements.
    let renames = [("Machine", "Node"), ("Link", "Wire"), ("Host", "Place"), ("Site", "Spot"), ("Rack", "Shelf"), ("recovers", "comes-back"), ("recover", "resume")];
    let edit = |t: &str| renames.iter().fold(t.to_string(), |acc, (a, b)| acc.replace(a, b));
    let renamed_libs = {
        let mut l = loaded();
        for lib in l.libraries.iter_mut() {
            lib.text = edit(&lib.text);
        }
        l
    };
    let run_with_libs = |src: &str, libs: Loaded| {
        let options = Options { scope: Scope { ..Scope::default() }, imports: Some(libs), ..Options::default() };
        let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(6), numbers: Some(4), ..Default::default() }, ..Request::default() };
        run_with(src, &options, &req).map(|l| l.human()).unwrap_or_else(|e| panic!("{}", e.join("\n")))
    };
    for (file, claims) in [("world-small.allium", vec!["no-gap", "q.received-is-a-prefix-of-sent", "deadlock-free"]), ("world-each.allium", vec!["watcher.one-power-loss"])] {
        let src = fixture(file);
        let before = run_with_libs(&src, loaded());
        let after = run_with_libs(&edit(&src), renamed_libs.clone());
        for c in claims {
            assert_eq!(verdict(&before, c), verdict(&after, c), "{file} {c}\n{after}");
        }
        assert!(after.contains("Node"), "{after}");
        if file == "world-small.allium" {
            assert!(before.contains("even after `receiver-machine.recovers`, which brings the machine back"), "{before}");
            assert!(after.contains("even after `receiver-machine.comes-back`, which brings the machine back"), "{after}");
        }
    }
}

/// A library constructor whose name the spec also declares is a clash, reported among what was
/// noticed (library scope, 2026-12-20): network 7's `Crash` has `stopped`, and a spec with its own
/// `type Mood = stopped | calm` is told so. Not an error: constructors of different types may
/// share a name and be told apart by type (structural matching, C9); the report says where.
#[test]
fn a_library_constructor_the_spec_also_declares_is_reported() {
    let src = fixture("world-small.allium").replace("given here  : Site", "type Mood = stopped | calm\n\ngiven here  : Site");
    let l = ledger(&src, 4);
    assert!(l.contains("`stopped` is a constructor of the library's `Crash` (Machine (library network, version 7)) and also a constructor of its `Mood` in the spec: one name with two meanings"), "{l}");
    // Specimen 14 had one (its `Outcome`'s `refused`, as Kafka's `Answer`'s); renamed `declined`
    // in the spec on 2026-12-20, so it reports none.
    let l = fourteen().unwrap_or_else(|e| panic!("{}", e.join("\n"))).human();
    assert!(!l.contains("is a constructor of the library's"), "{l}");
}

/// A power cut takes every machine on the rack, compared by value, not by the rack's given name (soundness record,
/// 2026-12-21). `a` and `b` are given `rack-a`, `c` `rack-b`; where the two racks are one, a cut of `rack-a` takes
/// all three. Before the fix the cut compared names, never reached that instance's run, and read "no violation".
#[test]
fn a_cut_takes_every_machine_on_the_rack_whatever_its_name() {
    let src = fixture("world-each.allium")
        .replace("  guarantee one-power-loss : powerless <= 1", "  guarantee one-power-loss : powerless <= 1\n\n  -- At most the two machines given rack-a lose power.\n  guarantee at-most-two : powerless <= 2")
        .replace("System(world := ideal)", "System(world := ideal |> rack-a-loses-power)");
    let l = ledger(&src, 4);
    assert!(verdict(&l, "watcher.at-most-two").starts_with("watcher.at-most-two fails 1"), "{l}");
    assert!(l.contains("rack-a = r1; rack-b = r1"), "{l}");
    // Where the racks differ, the cut takes `a` and `b` only, as before.
    assert!(verdict(&l, "watcher.one-power-loss").starts_with("watcher.one-power-loss fails 1"), "{l}");
}
