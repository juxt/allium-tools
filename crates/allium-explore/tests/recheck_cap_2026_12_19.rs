//! The re-checks of assumptions keep to their cap (2026-12-19): together they take about what the
//! search took (decided 2026-12-18). At depth 6 of specimen 14 they overran it by a whole helper
//! thread's rebuild of the model (12.8 s against a cap of 10.3 s).

use allium_explore::ledger::{run_with, Options, Request};

fn ledger_14(steps: u32) -> allium_explore::ledger::Ledger {
    use allium_pkg::formats::LibraryManifest;
    use allium_pkg::{Loaded, LoadedLibrary};
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19");
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(d.join("allium.library")).unwrap()).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    let imports = Loaded { project: std::path::PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries };
    let mut scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..Default::default() };
    scope.jobs = Some(4);
    let options = Options { scope, imports: Some(imports), ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(steps);
    req.asked.push(format!("--steps {steps}"));
    run_with(include_str!("fixtures/2026-12-19/data-sovereignty.allium"), &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

#[test]
fn the_rechecks_keep_to_their_cap() {
    let l = ledger_14(6);
    let phase = |p: &str| l.timing.iter().find(|(n, _)| n.starts_with(p)).map(|(_, t)| t.as_secs_f64()).unwrap_or_else(|| panic!("no phase {p}: {:?}", l.timing));
    let (search, recheck) = (phase("searching"), phase("re-checking"));
    // The cap is the search's own time; a little slack for the work between steps of the check.
    assert!(recheck <= search + 1.0, "re-checks {recheck:.1} s against a search of {search:.1} s");
}
