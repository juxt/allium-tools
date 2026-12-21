//! Downtime (allium-rnd `DECISIONS.md` 2026-12-18, R2, and "how long restarting takes"): a crash
//! is not an instant restart. Between its crash and its recovery a component is on but not ready:
//! it takes no steps, while the rest of the system carries on. Messages for it wait in its queues;
//! another component's event it would take part in still happens, and it misses it. Restart time
//! is unknown by default, possibly for ever; a bound is an opt-in assumption.
//!
//! The library says what stops and what starts a component (`on crash stops`, `on recover
//! starts`, network 6; spelling provisional), and the tool reads it by no name (PRIN-14). On
//! race-gallery network 6 and time 9 (tool fixture `allium-pkg/tests/fixtures/library-2026-12-18`);
//! its queue test on the core queue (2026-12-19).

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

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18");

fn loaded(dir: &str, edit: &dyn Fn(&str, String) -> String) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = edit(&name, std::fs::read_to_string(&file).unwrap());
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn same(_: &str, t: String) -> String {
    t
}

fn ledger_in(dir: &str, src: &str, edit: &dyn Fn(&str, String) -> String, steps: u32) -> String {
    let options = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, imports: Some(loaded(dir, edit)), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(steps), numbers: Some(4), ..Default::default() }, asked: vec![format!("--steps {steps}"), "--numbers 4".into()], ..Request::default() };
    match run_with(&dated(src), &options, &req) {
        Ok(l) => l.human(),
        Err(e) => panic!("{}", e.join("\n")),
    }
}

fn ledger(src: &str, steps: u32) -> String {
    ledger_in(LIBRARIES, src, &same, steps)
}

/// The summary line of a claim, its words single-spaced.
fn verdict(l: &str, claim: &str) -> String {
    let summary = l.split("the whole run rests on:").next().unwrap();
    summary.lines().find(|x| x.split_whitespace().next() == Some(claim)).unwrap_or_else(|| panic!("no `{claim}` in\n{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A worker placed on a machine, noting whether it ever works after it crashed.
const WORKER: &str = "import network refer [Site, Host, CrashingHost, Crashable, Recoverable, fails-with, recovers-with]

component Worker(limit : Natural) satisfies CONTRACT
  state crashed : Boolean := false
  state after-crash : Boolean := false
  state worked : Natural := 0

  action work
    () -> when worked < limit
          then worked := worked + 1,
               after-crash := after-crash or crashed
          end
  end

  on crash
    () -> crashed := true
  end
RECOVER
  guarantee never-after-crash : after-crash == false
end

component System(host : Host)
  worker = Worker(limit := 2) |> PLACEMENT
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine)
";

fn worker(recoverable: bool) -> String {
    if recoverable {
        WORKER.replace("CONTRACT", "Recoverable").replace("RECOVER", "\n  on recover\n    () -> ()\n  end\n").replace("PLACEMENT", "fails-with(host) |> recovers-with(host)")
    } else {
        WORKER.replace("CONTRACT", "Crashable").replace("RECOVER", "").replace("PLACEMENT", "fails-with(host)")
    }
}

/// A component that only takes on `Crashable` stops at its crash and is never started again: it
/// never works after a crash (before downtime, it restarted at once and did).
#[test]
fn a_crash_stops_a_component_until_something_starts_it() {
    let l = ledger(&worker(false), 6);
    assert!(verdict(&l, "worker.never-after-crash").starts_with("worker.never-after-crash no violation within"), "{l}");
    assert!(l.contains("`worker` is never started again (nothing wired gives it an input that starts it): after its `crash` it stays down for the rest of the run"), "{l}");
    assert!(l.contains("from its crash until something starts it, `worker` is on but not ready: it takes no steps"), "{l}");
}

/// A recoverable component placed to recover with its host restarts by itself, and only once its
/// host runs again (decided 2026-12-18: the component promises, the world interferes): the run
/// that breaks the claim passes through the host's recovery, then the worker's own restart.
#[test]
fn a_recoverable_component_starts_again_when_its_host_recovers() {
    let l = ledger(&worker(true), 6);
    assert!(verdict(&l, "worker.never-after-crash").starts_with("worker.never-after-crash fails"), "{l}");
    let run = l.split("shortest counterexample:").nth(1).unwrap_or_else(|| panic!("{l}"));
    let run = run.split("in short:").nth(1).unwrap().lines().next().unwrap();
    let crash = run.find("machine.crashes").unwrap_or_else(|| panic!("{run}"));
    let recover = run.find("machine.recovers").unwrap_or_else(|| panic!("a run working again without a recovery: {run}"));
    let restart = run.find("worker.recover (restarts)").unwrap_or_else(|| panic!("a run working again without restarting: {run}"));
    let work = run.rfind("worker.work").unwrap();
    assert!(crash < recover && recover < restart && restart < work, "{run}");
    assert!(l.contains("`worker` restarts by itself with its `recover` once `machine` runs again (`machine.recovers`): eventually while `machine` runs, its promise read as fairness (a liveness check assumes it; a run within a scope may end before it); while `machine` is down it cannot (decided 2026-12-19)"), "{l}");
}

/// PRIN-14: the tool knows no name of the stopping and starting inputs. With every name renamed
/// in the library and the spec, the verdicts are the same.
#[test]
fn no_name_of_stopping_or_starting_is_known_to_the_tool() {
    let rename = |t: &str| {
        t.replace("  on crash\n", "  on halt\n")
            .replace("  on crash stops", "  on halt stops")
            .replace("member.crash", "member.halt")
            .replace("  on recover\n", "  on resume\n")
            .replace("  on recover starts", "  on resume starts")
            .replace("member.recover", "member.resume")
    };
    let libs = |_: &str, t: String| rename(&t);
    for recoverable in [false, true] {
        let src = worker(recoverable);
        assert_ne!(rename(&src), src);
        let renamed = ledger_in(LIBRARIES, &rename(&src), &libs, 6);
        assert!(renamed.contains("each takes its own `halt`"), "{renamed}");
        let written = ledger(&src, 6);
        assert_eq!(verdict(&renamed, "worker.never-after-crash"), verdict(&written, "worker.never-after-crash"));
    }
    // And with the markers taken away, a crash is the instant restart it was before downtime.
    let unmarked = |_: &str, t: String| t.replace("on crash stops", "on crash").replace("on recover starts", "on recover");
    let l = ledger_in(LIBRARIES, &worker(false), &unmarked, 6);
    assert!(verdict(&l, "worker.never-after-crash").starts_with("worker.never-after-crash fails"), "{l}");
}

/// Messages for a stopped component wait in its queue, and the rest of the system carries on: a
/// sender keeps sending to a receiver that crashed, and nothing sent after the crash is received
/// (the receiver is never started again); a bounded queue fills and refuses more.
#[test]
fn messages_for_a_stopped_component_wait_in_its_queue() {
    // Migrated 2026-12-19 to the core queue (the library queue withdrawn 2026-12-18). A full core
    // queue takes nothing more: the send waits, so with the receiver down for good the sender is
    // stuck, which the deadlock check reports (decided 2026-12-18: "a bounded queue with no
    // reader fills and its sender waits"). Under the library queue (drop-newest) the full queue
    // refused the note instead.
    let src = "import network refer [Site, Host, CrashingHost, Crashable, fails-with]

type Note = note(n : Natural)

component Sender(out : Outgoing(Note))
  state sent : Natural := 0

  action send
    () -> when sent < 3
          then out.send(note(sent)),
               sent := sent + 1
          end
  end
end

component Receiver(inbox : Incoming(Note)) satisfies Crashable
  state crashed : Boolean := false
  state after-crash : Boolean := false

  on inbox.receive
    note(_) -> after-crash := after-crash or crashed
  end

  on crash
    () -> crashed := true
  end

  guarantee nothing-after-crash : after-crash == false
end

component System(notes : Queue(Note), host : Host)
  sender = Sender(out := notes)
  receiver = Receiver(inbox := notes) |> fails-with(host)
end

given site : Site

def machine = CrashingHost(site)

def production = System(notes := queue(Note, capacity := bounded(1)), host := machine)
";
    let l = ledger(src, 6);
    // "unknown within" since V1 (2026-12-21): `note(2)` is beyond the scope's numbers (up to 1) and
    // stuck in the queue, so the search is cut there (silent before).
    assert!(verdict(&l, "receiver.nothing-after-crash").starts_with("receiver.nothing-after-crash unknown within"), "{l}");
    assert!(l.contains("`notes` holds a message with a number beyond the scope's numbers"), "{l}");
    // The sender carried on until the queue was full, then waits for a receiver that never
    // comes back.
    assert!(verdict(&l, "deadlock-free").starts_with("deadlock-free fails 2"), "{l}");
}

/// A clock a stopped component listens to keeps ticking: the stopped component misses its ticks
/// (it does not hold the clock back), and starts again hearing them.
#[test]
fn a_stopped_component_misses_events_and_holds_back_nobody() {
    let src = "import network refer [Site, Host, CrashingHost, Recoverable, fails-with, recovers-with]
import time refer [Clock, ReferenceClock]

component Worker(clock : Clock) satisfies Recoverable
  state heard : Natural := 0

  on clock.ticks
    () -> heard := heard + 1
  end

  on clock.reads
    _ -> ()
  end

  on crash
    () -> ()
  end

  on recover
    () -> ()
  end
end

component Counter(host : Host, clock : Clock)
  state down : Boolean := false
  state ticked-while-down : Natural := 0

  on host.crashes
    () -> down := true
  end

  on host.recovers
    () -> down := false
  end

  on clock.ticks
    () -> match down
            true  -> ticked-while-down := ticked-while-down + 1
            false -> ()
          end
  end

  on clock.reads
    _ -> ()
  end

  guarantee no-tick-while-down : ticked-while-down == 0
end

component System(host : Host, clock : Clock)
  worker = Worker(clock := clock) |> fails-with(host) |> recovers-with(host)
  counter = Counter(host := host, clock := clock)
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine, clock := ReferenceClock)
";
    let l = ledger(src, 6);
    // The clock ticks with the worker down: the counter hears it, the worker misses it.
    let v = verdict(&l, "counter.no-tick-while-down");
    assert!(v.starts_with("counter.no-tick-while-down fails 2"), "{l}");
    let run = l.split("shortest counterexample:").nth(1).unwrap().split("in short:").nth(1).unwrap().lines().next().unwrap().to_string();
    // The arm of a `match` on a condition reads as the condition (cold review of 14, round 2).
    assert!(run.contains("machine.crashes / counter, clock.ticks / counter [down] / worker is down: misses it"), "{run}");
}

/// The restart bound (time 9's `RestartsWithin`, decided 2026-12-18) is withdrawn on 2026-12-19:
/// a spec makes no wall-clock promise, and a component restarts eventually while its machine runs.
/// A monitor counts the clock's ticks since the machine came back (`since-back`) and while it is
/// down (`while-down`).
#[test]
fn a_restart_bound_is_withdrawn_and_a_restart_comes_eventually() {
    let src = "import network refer [Site, Host, CrashingHost, Recoverable, fails-with, recovers-with]
import time refer [Clock, ReferenceClock, RestartsWithin]

component Worker(clock : Clock, restart : Natural) satisfies RESTART
  on clock.ticks
    () -> ()
  end

  on clock.reads
    _ -> ()
  end

  on crash
    () -> ()
  end

  on recover
    () -> ()
  end
end

component Monitor(host : Host, clock : Clock)
  state down : Boolean := false
  state back : Boolean := false
  state since-back : Natural := 0
  state while-down : Natural := 0

  on host.crashes
    () -> down := true,
          back := false,
          while-down := 0
  end

  on host.recovers
    () -> down := false,
          back := true,
          since-back := 0
  end

  on clock.ticks
    () -> match down
            true  -> while-down := while-down + 1
            false -> match back
                       true  -> since-back := since-back + 1
                       false -> ()
                     end
          end
  end

  on clock.reads
    _ -> ()
  end

  guarantee few-since-back : since-back <= 2
  guarantee few-while-down : while-down <= 2
end

component System(host : Host, clock : Clock)
  worker = Worker(clock := clock, restart := 2) |> fails-with(host) |> recovers-with(host)
  monitor = Monitor(host := host, clock := clock)
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine, clock := ReferenceClock)
";
    // Withdrawn (decided 2026-12-19, A4: no wall-clock promise in a spec): a restart bound is an
    // error naming what replaces it. Before, it read as the component's promise and moved the
    // failing run of `few-since-back` from 5 steps to 6.
    let opts = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, imports: Some(loaded(LIBRARIES, &same)), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(7), numbers: Some(4), ..Default::default() }, ..Request::default() };
    let err = run_with(&dated(&src.replace("RESTART", "RestartsWithin(clock, restart)")), &opts, &req).err().unwrap_or_default().join("\n");
    assert!(err.contains("a restart bound is withdrawn (decided 2026-12-19: a spec makes no wall-clock promise)"), "{err}");
    // Without one, as before: after the machine comes back, ticks pass with the worker still down,
    // and the report says it restarts eventually while its machine runs.
    let unbounded = ledger(&src.replace("RESTART", "Recoverable"), 7);
    let v = verdict(&unbounded, "monitor.few-since-back");
    assert!(v.starts_with("monitor.few-since-back fails 5"), "{unbounded}");
    assert!(unbounded.contains("`worker` restarts by itself with its `recover` once `machine` runs again (`machine.recovers`): eventually while `machine` runs"), "{unbounded}");
    assert!(verdict(&unbounded, "monitor.few-while-down").starts_with("monitor.few-while-down fails"), "{unbounded}");
}
