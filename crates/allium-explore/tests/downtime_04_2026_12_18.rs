//! Specimen 04 with downtime (allium-rnd `DECISIONS.md` 2026-12-18, R2) and its assumptions shown
//! with what breaks them (R1), on the libraries of `race_04_2026_12_14.rs` (network 6).
//!
//! As written, the desk, its scratch store and its timer take on `Crashable` only: a crash of
//! `desk-machine` stops them for the rest of the run. A variant here makes each of them
//! `Recoverable` and places it to recover with its host (`|> recovers-with(host)`), as an author
//! wanting restarts would write it; restarting then takes an unknown time, possibly never.
//!
//! `LEDGER_04_DOWN=fast|thorough` prints the variant's ledger (`print_recoverable`), and
//! `LEDGER_04_DOWN_AS_WRITTEN=fast|thorough` the specimen's as written.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/as-written-2026-12-14/04-timeout-late-reply.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-14");

fn loaded(edit: &dyn Fn(&str, String) -> String) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = edit(&name, std::fs::read_to_string(&file).unwrap());
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn edit_or_fail(t: String, from: &str, to: &str) -> String {
    assert!(t.contains(from), "`{from}` is not there");
    t.replace(from, to)
}

/// The libraries with the timer and the durable store recoverable (each says it comes back holding
/// what it held after its crash).
fn recoverable_libraries(lib: &str, t: String) -> String {
    match lib {
        "time" => {
            let t = edit_or_fail(t, "import network refer [Crashable]", "import network refer [Crashable, Recoverable]");
            let t = edit_or_fail(t, "component AnyTimeTimeout(Key : Type) satisfies Timeout(Key), Crashable", "component AnyTimeTimeout(Key : Type) satisfies Timeout(Key), Recoverable");
            edit_or_fail(t, "  -- A crash forgets every armed key, as time 5 and later write it (tool fixture, aligned 2026-12-18).\n  on crash\n    () -> Key |> all(k -> armed(k) := false),\n          Key |> all(k -> escaped(k) := false)\n  end\n", "  -- A crash forgets every armed key, as time 5 and later write it (tool fixture, aligned 2026-12-18).\n  on crash\n    () -> Key |> all(k -> armed(k) := false),\n          Key |> all(k -> escaped(k) := false)\n  end\n\n  on recover\n    () -> ()\n  end\n")
        }
        "store" => {
            let t = edit_or_fail(t, "import network refer [Crashable]", "import network refer [Crashable, Recoverable]");
            let t = edit_or_fail(t, "component DurableStore satisfies RecordStore, Durable, Crashable", "component DurableStore satisfies RecordStore, Durable, Recoverable");
            edit_or_fail(t, "  on crash\n    () -> Slot |> all(s -> pending(s) := none)\n  end\n\n  action write-lands", "  on crash\n    () -> Slot |> all(s -> pending(s) := none)\n  end\n\n  on recover\n    () -> ()\n  end\n\n  action write-lands")
        }
        _ => t,
    }
}

/// The specimen with the desk, the server, the timer and the scratch store recoverable, each
/// placed to recover with its host.
fn recoverable_spec() -> String {
    let s = edit_or_fail(SPEC.to_string(), "import network refer [Site, Host, CrashingHost, Crashable, fails-with]", "import network refer [Site, Host, CrashingHost, Crashable, Recoverable, fails-with, recovers-with]");
    let s = edit_or_fail(s, "    outcomes := outcomes.appended),\n    Crashable\n", "    outcomes := outcomes.appended),\n    Recoverable\n");
    let s = edit_or_fail(s, "    answers := replies.sent),\n    Crashable\n", "    answers := replies.sent),\n    Recoverable\n");
    let s = edit_or_fail(s, "  -- A crash loses nothing here: the desk's state is placed in `scratch`, which says what a crash does to it.\n  on crash\n    () -> ()\n  end\n", "  -- A crash loses nothing here: the desk's state is placed in `scratch`, which says what a crash does to it.\n  on crash\n    () -> ()\n  end\n\n  on recover\n    () -> ()\n  end\n");
    let s = edit_or_fail(s, "  -- A crash loses nothing here: the server's state is placed in `ledger`.\n  on crash\n    () -> ()\n  end\n", "  -- A crash loses nothing here: the server's state is placed in `ledger`.\n  on crash\n    () -> ()\n  end\n\n  on recover\n    () -> ()\n  end\n");
    let s = edit_or_fail(s, "outcomes := outcomes) |> fails-with(desk-host)", "outcomes := outcomes) |> fails-with(desk-host) |> recovers-with(desk-host)");
    let s = edit_or_fail(s, "postings := postings) |> fails-with(server-host)", "postings := postings) |> fails-with(server-host) |> recovers-with(server-host)");
    let s = edit_or_fail(s, "AnyTimeTimeout(Payment) |> fails-with(desk-machine)", "AnyTimeTimeout(Payment) |> fails-with(desk-machine) |> recovers-with(desk-machine)");
    edit_or_fail(s, "DurableStore |> fails-with(desk-machine)", "DurableStore |> fails-with(desk-machine) |> recovers-with(desk-machine)")
}

fn same(_: &str, t: String) -> String {
    t
}

fn ledger(src: &str, edit: &dyn Fn(&str, String) -> String, scope: &str, steps: Option<u32>) -> Ledger {
    let options = Options { scope: Scope { state_cap: 50_000_000, ..Scope::default() }, imports: Some(loaded(edit)), ..Options::default() };
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked = vec![format!("--scope {scope}"), format!("--steps {n}")];
    }
    run_with(src, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

#[test]
fn print_recoverable() {
    let Ok(scope) = std::env::var("LEDGER_04_DOWN") else { return };
    println!("{}", ledger(&recoverable_spec(), &recoverable_libraries, &scope, None).human());
}

#[test]
fn print_as_written() {
    let Ok(scope) = std::env::var("LEDGER_04_DOWN_AS_WRITTEN") else { return };
    println!("{}", ledger(SPEC, &same, &scope, None).human());
}

/// As written, nothing starts the desk again after its host crashes: no run has the desk send
/// after `desk-machine.crashes`, and the ledger says the desk stays down.
#[test]
fn as_written_the_desk_stays_down_after_its_host_crashes() {
    let l = ledger(SPEC, &same, "fast", Some(6));
    let h = l.human();
    assert!(h.contains("`desk` is never started again (nothing wired gives it an input that starts it): after its `crash` it stays down for the rest of the run"), "{h}");
    for e in &l.entries {
        for c in &e.cells {
            for t in [&c.trace, &c.exercised].into_iter().flatten() {
                if let Some(i) = t.summary.find("desk-machine.crashes") {
                    assert!(!t.summary[i..].contains("desk.send"), "the desk sent after its host crashed: {}", t.summary);
                }
            }
        }
    }
}

/// With the desk recoverable, it restarts by itself once its host runs again, and only then.
#[test]
fn recoverable_the_desk_sends_again_only_after_its_host_recovers() {
    let l = ledger(&recoverable_spec(), &recoverable_libraries, "fast", Some(6));
    let h = l.human();
    assert!(h.contains("`desk` restarts by itself with its `recover` once `desk-machine` runs again (`desk-machine.recovers`): eventually while `desk-machine` runs"), "{h}");
    let e = l.entries.iter().find(|e| e.name == "answered-or-given-up" && !e.cells.is_empty()).unwrap();
    assert_eq!(e.cells[0].word, Word::Fails, "{h}");
}

/// R1: each claim that does not fail rests on the default failure model; re-checked with members
/// stopping on their own as well, and each verdict says what breaks without it, or that it holds
/// without it (and then does not list it).
#[test]
fn every_search_verdict_shows_what_breaks_without_the_failure_model() {
    let l = ledger(SPEC, &same, "fast", Some(6));
    let h = l.human();
    assert!(h.contains("assumptions re-checked without each (decided 2026-12-18, R1)"), "{h}");
    for name in ["debited-at-most-once", "same-key-same-answer", "idempotent"] {
        let e = l.entries.iter().find(|e| e.name == name && !e.cells.is_empty()).unwrap();
        for c in &e.cells {
            assert!(!c.breaking.is_empty(), "{name}: no re-check shown\n{h}");
            for b in &c.breaking {
                assert!(b.assumption.contains("\"together\" on `"), "{name}: {}", b.assumption);
                match &b.run {
                    // A run that breaks the claim: it takes a member's stop on its own.
                    Some(t) => assert!(t.summary.contains(" (alone)"), "{name}: {}", t.summary),
                    // No breaking run. Whether the re-check settled depends on the time it was
                    // given (capped by the search's own time, so by machine load): settled, the
                    // assumption is not listed among what the verdict rests on; not settled, it
                    // stays listed. The test asserts the report does what it says, under any load.
                    None => {
                        let listed = c.rests_on.iter().any(|r| r.starts_with("failure model") && b.assumption.contains(r.split('`').nth(1).unwrap_or("-")));
                        // Settled and unused: not listed. Otherwise (not settled, or the re-check
                        // not made as too costly): kept, as nothing showed it unneeded.
                        if b.without.contains("not listed") {
                            assert!(!listed, "{name}: {:?}", c.rests_on);
                        } else {
                            assert!(listed, "{name}: {} but not listed: {:?}", b.without, c.rests_on);
                        }
                    }
                }
            }
        }
    }
}
