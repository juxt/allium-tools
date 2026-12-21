//! Crashing as a library contract (allium-rnd `DECISIONS.md` 2026-12-16, "failure behaviour lives
//! in libraries", and 2026-12-17, question 2, "the default is fail-stop, and stated"), on
//! specimen 04 as rewritten on 2026-12-14 and moved to the decided form on 2026-12-17.
//!
//! A component takes on `Crashable` and so must say what a crash does to it (`on crash`); the
//! deployment places it with an ordinary library function, `DurableStore |> fails-with(desk-machine)`;
//! the tool reads the function's body and the wiring component it applies, and knows none of the
//! names (PRIN-14). Every verdict resting on the default lists its simplification.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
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

/// The ledger's text, or the errors, for a variant of the specimen and its libraries, at a
/// scope cut to `steps` (the whole `fast` run when `None`).
fn run(src: &str, edit: &dyn Fn(&str, String) -> String, steps: Option<u32>) -> Result<String, String> {
    let scope = Scope { ..Scope::default() };
    let options = Options { scope, imports: Some(loaded(edit)), ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked = vec!["--scope fast".into(), format!("--steps {n}")];
    }
    run_with(src, &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

fn same(_: &str, t: String) -> String {
    t
}

fn variant(from: &str, to: &str) -> String {
    let s = SPEC.replace(from, to);
    assert_ne!(s, SPEC, "`{from}` is not in the specimen");
    s
}

/// The summary's verdict lines and the state count: what must not change.
fn outcome(ledger: &str) -> Vec<String> {
    let summary = ledger.split("the whole run rests on:").next().unwrap();
    let mut out: Vec<String> = summary.lines().filter(|l| l.contains("fails") || l.contains("no violation") || l.contains("proved")).map(|l| l.split_whitespace().collect::<Vec<_>>().join(" ")).collect();
    let states = ledger.lines().find(|l| l.contains("pairs of runs:")).map(|l| l.split('(').nth(1).unwrap_or("").split(')').next().unwrap_or("").to_string());
    out.extend(states);
    out
}

#[test]
fn the_withdrawn_label_is_refused_with_the_library_function_shown() {
    let src = variant("DurableStore |> fails-with(desk-machine)", "DurableStore(fails-with := desk-machine)");
    let e = run(&src, &same, Some(2)).unwrap_err();
    assert!(e.contains("`fails-with :=` is withdrawn (decided 2026-12-16 and 2026-12-17, question 2)"), "{e}");
    assert!(e.contains("`DurableStore |> fails-with(host)`"), "{e}");
    // Inside the composition too.
    let src = variant("outcomes := outcomes) |> fails-with(desk-host)", "outcomes := outcomes, fails-with := desk-host)");
    let e = run(&src, &same, Some(2)).unwrap_err();
    assert!(e.contains("`fails-with :=` is withdrawn"), "{e}");
}

#[test]
fn a_component_that_takes_on_crashable_must_handle_crash() {
    let src = variant("  -- A crash loses nothing here: the desk's state is placed in `scratch`, which says what a crash does to it.\n  on crash\n    () -> ()\n  end\n", "");
    let e = run(&src, &same, Some(2)).unwrap_err();
    assert!(
        e.contains("`PaymentDesk` satisfies `Crashable`, whose input `crash` it does not handle: every input a component accepts must be handled"),
        "{e}"
    );
}

#[test]
fn placing_a_component_that_is_not_crashable_is_refused() {
    let src = variant("    answers := replies.sent),\n    Crashable\n", "    answers := replies.sent)\n")
        .replace("  -- A crash loses nothing here: the server's state is placed in `ledger`.\n  on crash\n    () -> ()\n  end\n", "");
    let e = run(&src, &same, Some(2)).unwrap_err();
    assert!(e.contains("`PaymentServer` does not satisfy `Crashable`, which `fails-with` asks of what it places"), "{e}");
}

/// Every claim's verdict lists the default's simplification among what it rests on, or shows it
/// re-checked without it and holding there (decided 2026-12-18, R1: then it is not an assumption
/// of that claim), and the run says what each member's crash does, read from the member's own
/// `on crash`.
#[test]
fn every_verdict_lists_the_fail_stop_simplification_or_holds_without_it() {
    let l = run(SPEC, &same, Some(4)).unwrap();
    let stated = "failure model (the default, stated): components on `desk-machine` (`desk`, `desk-scratch` and `timer`) stop cleanly and together; no gray failure, no fail-slow, no pauses (the fail-stop default, decided 2026-12-17)";
    let without = "without the failure model's \"together\" on `desk-machine` (each member may also stop on its own): no violation within (the same scope): unused by this claim, so it is not listed";
    let lines: Vec<&str> = l.lines().collect();
    let mut seen = 0;
    for (i, r) in lines.iter().enumerate() {
        if !r.trim_start().starts_with("rests on:") {
            continue;
        }
        seen += 1;
        let next: Vec<&str> = lines[i + 1..].iter().take_while(|x| x.trim_start().starts_with("without ")).copied().collect();
        assert!(r.contains(stated) || next.iter().any(|x| x.trim_start() == without), "a verdict that neither lists the default nor holds without it: {r}\n{next:?}");
    }
    assert!(seen > 0, "{l}");
    assert!(l.contains("In the step `desk-machine.crashes` happens, each takes its own `crash`: `timer` (AnyTimeTimeout) changes `timer.armed` and `timer.escaped`, `desk-scratch` (DurableStore) keeps only the landed writes of `desk.step` and `desk.sends` and `desk` (PaymentDesk) changes nothing"), "{l}");
}

/// The tool reads the member's own handler: a store whose crash changes nothing gives other runs.
/// The outcome of the specimen as written was the one it had under the withdrawn label (27,906,840
/// states, the same verdicts) until the fixture's `AnyTimeTimeout` forgot its armed keys on a crash,
/// as time 5 and later do (2026-12-18): the same verdicts over 28,319,832 states; and, with
/// downtime (2026-12-18, R2: a crashed member takes no steps until something starts it, and
/// nothing here does), over 20,231,712.
#[test]
fn the_crash_is_the_members_own_handler() {
    let written = run(SPEC, &same, None).unwrap();
    assert_eq!(
        outcome(&written),
        [
            // One step later since D1 (2026-12-21): the desk's response to its second send is within the bound.
            "answered-or-given-up fails 5",
            "idempotent no violation within -",
            "debited-at-most-once no violation within -",
            "same-key-same-answer no violation within -",
            // Its frame is the desk's own sends: that the frame advances is an assumption of the
            // claim, no longer a line of its own (decided 2026-12-18, cold review Q3).
            "20231712 states over 72 explorations",
        ]
    );
    let forgets_nothing = |lib: &str, t: String| if lib == "store" { t.replace("  on crash\n    () -> Slot |> all(s -> pending(s) := none)\n  end\n", "  on crash\n    () -> ()\n  end\n") } else { t };
    let changed = run(SPEC, &forgets_nothing, None).unwrap();
    assert!(changed.contains("`desk-scratch` (DurableStore) changes nothing"), "{changed}");
    assert_ne!(outcome(&changed).last(), outcome(&written).last(), "a crash that keeps pending writes must give other states");
}

/// PRIN-14: nothing is known by name. With every name of the placement renamed in the library
/// and the specimen, the outcome is the same.
#[test]
fn no_name_of_the_placement_is_known_to_the_tool() {
    let rename = |t: &str| {
        t.replace("fails-with", "goes-down-with")
            .replace("FailsWith", "GoesDownWith")
            .replace("Crashable", "Haltable")
            .replace("on crash\n", "on halt\n")
            .replace("on crash stops", "on halt stops")
            .replace("member.crash", "member.halt")
            .replace("action crashes", "action goes-down")
            .replace("on host.crashes", "on host.goes-down")
            .replace("never(h.crashes)", "never(h.goes-down)")
    };
    let src = rename(SPEC);
    let libs = |_: &str, t: String| rename(&t);
    let renamed = run(&src, &libs, Some(6)).unwrap();
    let written = run(SPEC, &same, Some(6)).unwrap();
    assert_eq!(outcome(&renamed), outcome(&written));
    assert!(renamed.contains("In the step `desk-machine.goes-down` happens, each takes its own `halt`"), "{renamed}");
}

/// A component satisfies `Crashable` through a contract that extends it (`Timeout extends
/// Crashable`, as time 5 and later write it): placing it is accepted, and the run is the same.
#[test]
fn crashable_through_an_extended_contract_counts() {
    let through = |lib: &str, t: String| {
        if lib != "time" {
            return t;
        }
        t.replace("contract Timeout(Key : Type)\n", "contract Timeout(Key : Type)\n  extends Crashable as c\n")
            .replace("component AnyTimeTimeout(Key : Type) satisfies Timeout(Key), Crashable", "component AnyTimeTimeout(Key : Type) satisfies Timeout(Key)")
    };
    let l = run(SPEC, &through, Some(6)).unwrap();
    assert_eq!(outcome(&l), outcome(&run(SPEC, &same, Some(6)).unwrap()));
    assert!(l.contains("`timer` (AnyTimeTimeout) changes `timer.armed` and `timer.escaped`"), "{l}");
}
