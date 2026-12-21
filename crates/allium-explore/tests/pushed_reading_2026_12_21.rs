//! D6 (decided 2026-12-20; plan item 59): a deadline claim whose end comes from a reading the acting component did not
//! request is warned about. Built from 14's original bug: India recorded a confirmed deletion with its latest pushed IST
//! reading as the end of the 24 hours, which may be older than the deletion, so the interval read short. The fix asks
//! IST for its count on hearing of the deletion. Fixture `2026-12-20/data-sovereignty.allium`, the fixed copy.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");
const FIXED: &str = include_str!("fixtures/2026-12-20/data-sovereignty.allium");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let Ok(manifest) = std::fs::read_to_string(d.join("allium.library")) else { continue };
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

/// The ledger at one step: the warning is the composition's, so no deeper search is needed.
fn ledger(src: &str) -> Ledger {
    let options = Options { scope: Scope { jobs: Some(2), ..Scope::default() }, imports: Some(loaded()), no_recheck: true, ..Options::default() };
    let req = Request { scope: Some("fast".into()), overrides: allium_explore::ledger::Overrides { steps: Some(1), ..Default::default() }, asked: vec!["--steps 1".into()], ..Request::default() };
    run_with(src, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

const WARNING: &str = "warning: `deleted-within-24-ist-hours` takes the end of its interval";

#[test]
fn a_deadline_ended_by_a_pushed_reading_is_warned_about() {
    // 14's original bug: the end of the 24 hours is India's latest reading of IST, pushed by IST at each tick.
    let pushed = FIXED.replace("confirmations.send(confirmed(p, b, v))", "confirmations.send(confirmed(p, b, now))").replace("count-was(p, v) ->", "count-was(p, _) ->");
    assert_ne!(pushed, FIXED);
    let h = ledger(&pushed).human();
    let line = h.lines().find(|l| l.contains(WARNING)).unwrap_or_else(|| panic!("{h}"));
    assert!(line.contains("(`h`, of `confirmed` sent on `confirmations`) from `now` (set from `v`, heard on `ist`), a reading `ist` pushes on `ist-readings` in its own step `ticks`, not one `india` requested"), "{line}");
    assert!(line.contains("D6: to overstate an interval, read before its start and request after its end"), "{line}");
}

#[test]
fn a_deadline_ended_by_a_requested_reading_is_not() {
    let h = ledger(FIXED).human();
    assert!(!h.contains("takes the end of its interval"), "{}", h.lines().filter(|l| l.contains("warning")).collect::<Vec<_>>().join("\n"));
}
