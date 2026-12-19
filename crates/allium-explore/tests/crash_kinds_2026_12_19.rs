//! Crash kinds, racks and power (allium-rnd `DECISIONS.md` 2026-12-18, "names for tonight's work"
//! and the evening tail; night plan 2026-12-18, build item 5). On race-gallery network 6 with
//! `Crash` (tool fixture `allium-pkg/tests/fixtures/library-2026-12-18`).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18");

fn loaded(edit: &dyn Fn(&str, String) -> String) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = edit(&name, std::fs::read_to_string(&file).unwrap());
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn same(_: &str, t: String) -> String {
    t
}

fn run_in(src: &str, edit: &dyn Fn(&str, String) -> String, steps: u32) -> Result<String, String> {
    let options = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, imports: Some(loaded(edit)), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(steps), numbers: Some(4), ..Default::default() }, asked: vec![format!("--steps {steps}"), "--numbers 4".into()], ..Request::default() };
    run_with(src, &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

fn ledger(src: &str, steps: u32) -> String {
    run_in(src, &same, steps).unwrap_or_else(|e| panic!("{e}"))
}

fn errors(src: &str, edit: &dyn Fn(&str, String) -> String) -> String {
    match run_in(src, edit, 4) {
        Ok(l) => panic!("expected errors, got a ledger:\n{l}"),
        Err(e) => e,
    }
}

/// The summary line of a claim, its words single-spaced.
fn verdict(l: &str, claim: &str) -> String {
    let summary = l.split("the whole run rests on:").next().unwrap();
    summary.lines().find(|x| x.split_whitespace().next() == Some(claim)).unwrap_or_else(|| panic!("no `{claim}` in\n{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A worker placed on a machine, its crash handler matching on the kind.
const WORKER: &str = "import network refer [Site, Host, CrashingHost, Crashable, Crash, fails-with]

component Worker(limit : Natural) satisfies Crashable
  state worked : Natural := 0
  state stopped-once : Boolean := false
  state lost : Boolean := false

  action work
    () -> when worked < limit
          then worked := worked + 1
          end
  end

  on crash
HANDLER
  end

  guarantee never-stopped : stopped-once == false
  guarantee never-lost : lost == false
end

component System(host : Host)
  worker = Worker(limit := 1) |> fails-with(host)
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine)
";

const BY_KIND: &str = "    stopped    -> stopped-once := true
    lost-power -> lost := true
    restarted  -> ()";

/// `on crash` receives the kind of crash and may match on it (2026-12-18, evening tail). With no
/// power model every crash is a clean stop: the `stopped` arm is taken, the `lost-power` arm never.
#[test]
fn on_crash_matches_the_kind_and_without_power_cuts_every_crash_is_a_stop() {
    let l = ledger(&WORKER.replace("HANDLER", BY_KIND), 4);
    assert!(verdict(&l, "worker.never-stopped").starts_with("worker.never-stopped fails"), "{l}");
    let v = verdict(&l, "worker.never-lost");
    assert!(!v.contains("fails"), "{l}");
}

/// A handler written `() -> ...` takes any kind and ignores it.
#[test]
fn a_handler_that_ignores_the_kind_still_reads() {
    let l = ledger(&WORKER.replace("HANDLER", "    () -> stopped-once := true"), 4);
    assert!(verdict(&l, "worker.never-stopped").starts_with("worker.never-stopped fails"), "{l}");
}

/// A handler with no arm for the kind it is given is an error: every input is handled.
#[test]
fn a_handler_with_no_arm_for_the_kind_is_an_error() {
    let e = errors(&WORKER.replace("HANDLER", "    lost-power -> lost := true"), &same);
    assert!(e.contains("has no arm for `stopped`"), "{e}");
}
