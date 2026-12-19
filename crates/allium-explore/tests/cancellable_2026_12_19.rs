//! Night plan item 35 (decided 2026-12-19): `Cancellable` is over `Timer` (C5), and a contract
//! that states no guarantee draws a warning (C2). Specimen 04 on `library-2026-12-19` (time 10).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-19/04-timeout-late-reply.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19");

fn loaded(edit: &dyn Fn(&str, String) -> String) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(dir.join("allium.library")).unwrap()).unwrap();
        let file = dir.join(format!("{name}.allium"));
        let text = edit(&name, std::fs::read_to_string(&file).unwrap());
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn same(_: &str, t: String) -> String {
    t
}

fn run(src: &str, edit: &dyn Fn(&str, String) -> String) -> Result<Ledger, Vec<String>> {
    let mut s = Scope { state_cap: 50_000_000, ..Scope::default() };
    s.jobs = Some(4);
    let options = Options { scope: s, imports: Some(loaded(edit)), no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(3);
    run_with(src, &options, &req)
}

/// `Cancellable` reads `set-for`, so it extends `Timer`; the timers that satisfy it name their
/// clock, and the library loads and runs.
#[test]
fn cancellable_is_over_timer() {
    let l = run(SPEC, &same).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let time = std::fs::read_to_string(format!("{LIBRARIES}/time/time.allium")).unwrap();
    assert!(time.contains("contract Cancellable(Key : Type, clock : Clock)\n  extends Timer(Key, clock) as o"), "{time}");
    assert!(!time.contains("satisfies Cancellable(a.Key)"), "{time}");
    assert!(l.human().contains("time 10"), "{}", l.human());
}

/// A contract with no guarantee draws a warning, among what was noticed. `Incoming` and
/// `Outgoing` are the core queue's slot types, not contracts written in a library, so they draw
/// none.
#[test]
fn a_contract_with_no_guarantee_draws_a_warning_and_slot_types_do_not() {
    let src = SPEC.replacen("\ncontract Desk(", "\ncontract Shaped\nend\n\ncontract Desk(", 1);
    let src = src.replacen("  satisfies Desk(", "  satisfies Shaped, Desk(", 1);
    assert_ne!(src, SPEC);
    let l = run(&src, &same).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.findings.iter().any(|f| f.contains("warning: contract `Shaped` states no guarantee: a shape")), "{:?}", l.findings);
    assert!(!l.assumed.iter().any(|f| f.contains("`Shaped` states no guarantee")), "{:?}", l.assumed);
    for slot in ["Incoming", "Outgoing"] {
        assert!(!l.human().contains(&format!("contract `{slot}`")), "{}", l.human());
    }
}

/// The old form, `Cancellable` over `Timeout` reading `o.set-for`, is now an error where the
/// library is loaded: `Timeout` has no `set-for` (the library check now reads `extends K as k`
/// in library files too, as it always did in specs).
#[test]
fn cancellable_over_timeout_reading_set_for_is_an_error() {
    let old = |name: &str, t: String| {
        if name != "time" {
            return t;
        }
        t.replace("contract Cancellable(Key : Type, clock : Clock)\n  extends Timer(Key, clock) as o", "contract Cancellable(Key : Type)\n  extends Timeout(Key) as o")
            .replace("Cancellable(t.Key, t.clock)", "Cancellable(t.Key)")
            .replace("Cancellable(Key, clock)", "Cancellable(Key)")
    };
    let e = run(SPEC, &old).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`o.set-for`: `Timeout`, which `Cancellable` extends as `o`, has no `set-for`"), "{e}");
}
