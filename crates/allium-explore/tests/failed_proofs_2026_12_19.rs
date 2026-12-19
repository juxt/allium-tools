//! Proof searches that found nothing are not run again on exactly the same inputs (2026-12-19).
//! A hit can only stand for the same search: the key covers the spec, the libraries, the proof
//! files, the engine and the program, and the obligation's statement.

use allium_explore::ledger::{run_with, Ledger, Options, Request};

const SPEC: &str = include_str!("fixtures/2026-12-19/data-sovereignty.allium");

fn ledger(src: &str, failed: Option<String>) -> Ledger {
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
    let options = Options { scope, imports: Some(imports), failed_proofs: failed, no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(3);
    run_with(src, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The report without its timings and performance lines, which say how the run went, not what
/// it found.
fn findings(l: &Ledger) -> String {
    let h = l.human();
    h[..h.find("== performance ==").unwrap_or(h.len())].to_string()
}

#[test]
fn a_rerun_skips_the_failed_searches_and_reports_the_same() {
    let first = ledger(SPEC, Some(String::new()));
    let kept = first.failed_proofs_text.clone().expect("failed searches kept");
    assert!(kept.lines().count() > 20, "{kept}");
    let second = ledger(SPEC, Some(kept.clone()));
    assert!(second.performance.iter().any(|p| p.contains("proof search(es) not run again")), "{:?}", second.performance);
    // The same verdicts; the second run also lists what it took from the file without searching
    // (decided 2026-12-19, item 22: a stored result is trusted, so the run is not clean).
    let reuse = "- a proof search not run again: the failed-proofs file says it found nothing on exactly these inputs: `";
    assert!(!findings(&first).contains(reuse), "{}", findings(&first));
    assert!(findings(&second).contains(reuse), "{}", findings(&second));
    assert!(!second.clean() && findings(&second).contains("not clean: taken from outside the run:"), "{}", findings(&second));
    // The budgets lines differ by design (H9): the second run lists the searches it took from
    // the file, with the budgets stored with them, in place of searches it ran.
    let without_reuse = |l: &Ledger| {
        findings(l)
            .lines()
            .filter(|x| !x.starts_with(reuse) && !x.starts_with("clean: ") && !x.starts_with("not clean: ") && !x.starts_with("  within: proof search"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(without_reuse(&first), without_reuse(&second));
    // Every stored failure states the budgets its search ran with, and the second run says so.
    assert!(kept.lines().all(|l| l.split('\t').nth(1).is_some_and(|b| b.starts_with("depth "))), "{kept}");
    assert!(findings(&second).contains("  within: proof search taken from the failed-proofs file, as stored with it: depth 12, "), "{}", findings(&second));
    assert!(findings(&first).contains("  within: proof search: depth 12, "), "{}", findings(&first));
    // Proving takes less the second time.
    let proving = |l: &Ledger| l.timing.iter().find(|(p, _)| p.starts_with("proving")).unwrap().1;
    assert!(proving(&second) < proving(&first), "{:?} then {:?}", proving(&first), proving(&second));
    // Any change to the inputs misses every entry: here a comment added to the spec.
    let changed = ledger(&format!("-- a comment\n{SPEC}"), Some(kept));
    assert!(!changed.performance.iter().any(|p| p.contains("not run again")), "{:?}", changed.performance);
}
