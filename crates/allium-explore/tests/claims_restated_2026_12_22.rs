//! Bounded claims restated in their requirements' own terms (2026-12-22; DECISIONS 2026-12-21, P3 and B2 to B6, after
//! `within-audit-2026-12-21.md`). Each restated spec is a new copy in `fixtures/2026-12-22/`; the old copy stays, dated.
//! Each test compares the two claim by claim. Notes: allium-rnd `frontier/increments/claims-restated-2026-12-22.md`.
//!
//! `CR_PAIR=04 cargo test -p allium-explore --test claims_restated_2026_12_22 print -- --nocapture` prints a pair.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, LibrarySource, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const TESTS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
const PKG: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");

fn loaded(set: &str) -> Loaded {
    let dir = Path::new(PKG).join(set);
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let Ok(manifest) = std::fs::read_to_string(d.join("allium.library")) else { continue };
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn sources(set: &str, names: &[&str]) -> Vec<LibrarySource> {
    names
        .iter()
        .map(|l| {
            let path = Path::new(PKG).join(set).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

/// How a pair is run: its two files, its libraries and its scope.
struct Pair {
    old: &'static str,
    new: &'static str,
    imports: Option<&'static str>,
    libraries: &'static [&'static str],
    library_set: &'static str,
    scope: Option<&'static str>,
}

fn pair(name: &str) -> Pair {
    match name {
        "04" => Pair { old: "2026-12-19/04-world.allium", new: "2026-12-22/04-world.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: Some("fast") },
        "14" => Pair { old: "2026-12-20/data-sovereignty.allium", new: "2026-12-22/data-sovereignty.allium", imports: Some("library-2026-12-20"), libraries: &[], library_set: "", scope: Some("fast") },
        "01" => Pair { old: "race-gallery/01-lost-update.allium", new: "2026-12-22/01-lost-update.allium", imports: None, libraries: &["log", "store", "kafka-3-7-1", "queue"], library_set: "library-2026-12-12-evening", scope: None },
        "fan-out" => Pair { old: "2026-12-19/fan-out-world.allium", new: "2026-12-22/fan-out-world.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: Some("small") },
        "fan-out-acks" => Pair { old: "2026-12-19/fan-out-acks.allium", new: "2026-12-22/fan-out-acks.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: Some("small") },
        "12-bug" => Pair { old: "gallery-2026-12-19/12-fan-out/bug.allium", new: "2026-12-22/gallery-12-fan-out/bug.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: None },
        "12-fixed" => Pair { old: "gallery-2026-12-19/12-fan-out/fixed.allium", new: "2026-12-22/gallery-12-fan-out/fixed.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: None },
        _ => panic!("no pair {name}"),
    }
}

fn run(p: &Pair, file: &str) -> Result<Ledger, Vec<String>> {
    let src = std::fs::read_to_string(format!("{TESTS}/{file}")).unwrap();
    let scope = Scope { jobs: Some(4), ..Scope::default() };
    let options = match p.imports {
        Some(set) => Options { scope, imports: Some(loaded(set)), ..Options::default() },
        None => Options { scope, libraries: sources(p.library_set, p.libraries), ..Options::default() },
    };
    run_with(&src, &options, &Request { scope: p.scope.map(String::from), ..Request::default() })
}

/// Each claim's verdict word and shortest failing run.
fn verdicts(l: &Ledger) -> BTreeMap<String, (Word, Option<usize>)> {
    l.entries.iter().filter(|e| !e.cells.is_empty()).map(|e| (e.name.clone(), (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len)))).collect()
}

/// The claims whose verdicts differ, and the claims only one side has.
fn diff(a: &Ledger, b: &Ledger) -> Vec<String> {
    let (va, vb) = (verdicts(a), verdicts(b));
    let mut out = Vec::new();
    for (k, x) in &va {
        match vb.get(k) {
            Some(y) if y == x => {}
            Some(y) => out.push(format!("{k}: {x:?} -> {y:?}")),
            None => out.push(format!("{k}: only before ({x:?})")),
        }
    }
    for (k, y) in vb.iter().filter(|(k, _)| !va.contains_key(*k)) {
        out.push(format!("{k}: only after ({y:?})"));
    }
    out
}

fn ledgers(name: &str) -> (Ledger, Ledger) {
    let p = pair(name);
    let a = run(&p, p.old).unwrap_or_else(|e| panic!("{}: {}", p.old, e.join("\n")));
    let b = run(&p, p.new).unwrap_or_else(|e| panic!("{}: {}", p.new, e.join("\n")));
    (a, b)
}

#[test]
fn print() {
    let Ok(name) = std::env::var("CR_PAIR") else { return };
    let p = pair(&name);
    match (run(&p, p.old), run(&p, p.new)) {
        (Ok(a), Ok(b)) => {
            println!("== {name}: {} claims before, {} after", verdicts(&a).len(), verdicts(&b).len());
            for d in diff(&a, &b) {
                println!("  {d}");
            }
            if std::env::var("CR_REPORT").is_ok() {
                println!("{}", b.human());
            }
        }
        (a, b) => {
            if let Err(e) = a {
                println!("BEFORE ERRORS: {}", e.join("\n"));
            }
            if let Err(e) = b {
                println!("AFTER ERRORS: {}", e.join("\n"));
            }
        }
    }
}

/// `CR_BITE=1`: the restated deadline bites. With the 24 hours scaled to 1 and India escalating one hour late, the
/// restated `brought-back-or-escalated` fails; escalating on time, it holds within the same scope.
#[test]
fn a_deadline_on_the_clock_s_value_bites() {
    if std::env::var("CR_BITE").is_err() {
        return;
    }
    let src = std::fs::read_to_string(format!("{TESTS}/2026-12-22/data-sovereignty.allium")).unwrap();
    let scaled = src.replace("now <= s + 24", "now <= s + 1").replace("now >= t + 24", "now >= t + 1");
    let late = scaled.replace("now >= t + 1) and not resolved(p)", "now >= t + 2) and not resolved(p)");
    assert_ne!(late, scaled);
    let steps: u32 = std::env::var("CR_STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(9);
    for (what, s) in [("on time", &scaled), ("late", &late)] {
        let scope = Scope { jobs: Some(4), only: Some(vec!["india.brought-back-or-escalated".into()]), ..Scope::default() };
        let options = Options { scope, imports: Some(loaded("library-2026-12-20")), no_recheck: true, ..Options::default() };
        let mut req = Request { scope: Some("fast".into()), ..Request::default() };
        req.overrides.steps = Some(steps);
        req.overrides.numbers = Some(3);
        let t = std::time::Instant::now();
        let l = run_with(s, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
        println!("{what}: {:?} ({:.1} s)", verdicts(&l).get("india.brought-back-or-escalated"), t.elapsed().as_secs_f64());
    }
}
