//! Search reach on 14 (2026-12-21): where the states go at 6 to 8 steps, why partial-order reduction grows the space,
//! and what symmetry would save. Measurements are gated by `R14_STEPS` (a list, `6,7`), `R14_POR=1` and `R14_ONLY`.
//! Notes: allium-rnd `frontier/increments/reach-14-2026-12-21.md`.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::collections::BTreeMap;
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");
const FOURTEEN: &str = include_str!("fixtures/2026-12-20/data-sovereignty.allium");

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

fn ledger(src: &str, steps: u32, por: bool, only: Option<Vec<String>>) -> Ledger {
    let scope = Scope { jobs: Some(4), por, only, ..Scope::default() };
    let options = Options { scope, imports: Some(loaded()), no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.steps = Some(steps);
    req.asked.push(format!("--steps {steps}"));
    run_with(src, &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn explored(l: &Ledger) -> String {
    l.human().lines().find(|x| x.contains("explorations,") && x.contains("steps taken")).unwrap_or("").trim().trim_start_matches(": ").to_string()
}

/// Transitions by the instance that takes the step (the part before the first `.` or ` /`).
fn by_owner(l: &Ledger) -> Vec<(String, u64)> {
    let mut m: BTreeMap<String, u64> = BTreeMap::new();
    for s in &l.steps {
        let n: u64 = s.fired.iter().filter_map(|(_, n)| *n).sum();
        let owner = s.step.split(['.', ' ']).next().unwrap_or("").to_string();
        *m.entry(owner).or_default() += n;
    }
    let mut v: Vec<(String, u64)> = m.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    v
}

#[test]
fn measure() {
    let Ok(list) = std::env::var("R14_STEPS") else { return };
    let por = std::env::var("R14_POR").is_ok();
    let only = std::env::var("R14_ONLY").ok().map(|s| s.split(',').map(String::from).collect());
    let src = std::env::var("R14_FILE").map(|f| std::fs::read_to_string(f).unwrap()).unwrap_or_else(|_| FOURTEEN.to_string());
    for n in list.split(',').filter_map(|x| x.parse().ok()) {
        let t = std::time::Instant::now();
        let l = ledger(&src, n, por, only.clone());
        println!("steps {n}{} | {} | {:.1} s", if por { " por" } else { "" }, explored(&l), t.elapsed().as_secs_f64());
        let owners = by_owner(&l);
        let total: u64 = owners.iter().map(|(_, n)| n).sum();
        println!("  transitions by owner (of {total}): {}", owners.iter().take(12).map(|(o, k)| format!("{o} {:.1}%", *k as f64 * 100.0 / total.max(1) as f64)).collect::<Vec<_>>().join(", "));
        let mut steps: Vec<(String, u64)> = l.steps.iter().map(|s| (s.step.clone(), s.fired.iter().filter_map(|(_, n)| *n).sum())).collect();
        steps.sort_by(|a, b| b.1.cmp(&a.1));
        println!("  top steps: {}", steps.iter().take(10).map(|(s, k)| format!("{} {k}", s.chars().take(60).collect::<String>())).collect::<Vec<_>>().join(" | "));
        if std::env::var("R14_DETAILS").is_ok() {
            println!("{}", l.run_details.join("\n"));
        }
    }
}
