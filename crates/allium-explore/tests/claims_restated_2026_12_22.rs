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

/// A library set: a folder of the package fixtures, `@gallery` (the teaching gallery's own), or a list of single
/// libraries `set:name+set:name`.
fn loaded(set: &str) -> Loaded {
    let (dir, only): (PathBuf, Option<Vec<(String, String)>>) = if set == "@gallery" {
        (Path::new(TESTS).join("gallery-2026-12-19/libraries"), None)
    } else if set.contains(':') {
        (PathBuf::from(PKG), Some(set.split('+').map(|x| { let (a, b) = x.split_once(':').unwrap(); (a.to_string(), b.to_string()) }).collect()))
    } else {
        (Path::new(PKG).join(set), None)
    };
    let mut libraries = Vec::new();
    let entries: Vec<PathBuf> = match &only {
        Some(list) => list.iter().map(|(a, b)| dir.join(a).join(b)).collect(),
        None => std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).collect(),
    };
    for d in entries {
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
    /// Read as before the rule that a library model with a `todo` is an error (race 01, 2026-12-13), in one cell.
    before_todo: Option<(&'static str, &'static str)>,
}

fn pair(name: &str) -> Pair {
    match name {
        "04" => Pair { old: "2026-12-19/04-world.allium", new: "2026-12-22/04-world.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: Some("fast"), before_todo: None },
        "14" => Pair { old: "2026-12-20/data-sovereignty.allium", new: "2026-12-22/data-sovereignty.allium", imports: Some("library-2026-12-20"), libraries: &[], library_set: "", scope: Some("fast"), before_todo: None },
        "01" => Pair { old: "race-gallery/01-lost-update.allium", new: "2026-12-22/01-lost-update.allium", imports: None, libraries: &["log", "store", "kafka-3-7-1", "queue"], library_set: "library-2026-12-12-evening", scope: Some("two-tellers"), before_todo: Some(("db", "ReadCommittedStore(requests := requests, replies := replies, changes := postings)")) },
        "fan-out" => Pair { old: "2026-12-19/fan-out-world.allium", new: "2026-12-22/fan-out-world.allium", imports: Some("library-2026-12-19-world"), libraries: &[], library_set: "", scope: Some("small"), before_todo: None },
        "fan-out-acks" => Pair { old: "2026-12-19/fan-out-acks.allium", new: "2026-12-22/fan-out-acks.allium", imports: Some("library-2026-12-18-queues:connection+library-2026-12-18:network"), libraries: &[], library_set: "", scope: Some("small"), before_todo: None },
        "12-bug" => Pair { old: "gallery-2026-12-19/12-fan-out/bug.allium", new: "2026-12-22/gallery-12-fan-out/bug.allium", imports: Some("@gallery"), libraries: &[], library_set: "", scope: Some("small"), before_todo: None },
        "12-fixed" => Pair { old: "gallery-2026-12-19/12-fan-out/fixed.allium", new: "2026-12-22/gallery-12-fan-out/fixed.allium", imports: Some("@gallery"), libraries: &[], library_set: "", scope: Some("small"), before_todo: None },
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
    let mut req = Request { scope: p.scope.map(String::from), ..Request::default() };
    if let Some((b, alt)) = p.before_todo {
        allium_elab::compose::system::models_before_the_todo_rule();
        req.cell = vec![(b.to_string(), alt.to_string())];
    }
    run_with(&src, &options, &req)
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

/// 04 with `DEDUP-WINDOW` and `RETRY-POLICY` named once (B5): every verdict as before.
#[test]
fn o4_with_its_numbers_named_once_keeps_every_verdict() {
    let (a, b) = ledgers("04");
    assert_eq!(diff(&a, &b), Vec::<String>::new());
}

/// 14's response claims as deadlines on the processors' own readings (B6): the old three claims go, the processors'
/// own three come, each "unknown within" at `fast` as before (the readings past the scope's numbers cut the search,
/// V1), and every other verdict as before. The foreign site's reading queue's law goes with the contract that read it.
#[test]
fn fourteen_s_deadlines_on_the_clock_s_value_keep_every_other_verdict() {
    let (a, b) = ledgers("14");
    let unknown = format!("{:?}", (Word::UnknownWithin, None::<usize>));
    let want: Vec<String> = [
        ("brought-back-or-escalated", "only before"),
        ("deletion-confirmed-or-escalated", "only before"),
        ("domestic-copies-deleted-within-24-hours", "only before"),
        ("foreign-readings.received-is-a-prefix-of-sent", "only before"),
        ("foreign.domestic-copies-deleted-within-24-hours", "only after"),
        ("india.brought-back-or-escalated", "only after"),
        ("india.deletion-confirmed-or-escalated", "only after"),
    ]
    .iter()
    .map(|(c, side)| format!("{c}: {side} ({unknown})"))
    .collect();
    assert_eq!(diff(&a, &b), want, "{}", b.human());
}

/// Race 01's store promises progress only (B2): its two bounded claims, and their frame checks, become placeholders.
/// Under B1 (2026-12-21) the bounded claims as they were fail again, as before D1: the frame is the store's replies,
/// the answer is one of them, so two other replies first leave no room (4 and 5 steps).
#[test]
fn race_01_s_store_promises_progress_only() {
    let (a, b) = ledgers("01");
    let none = format!("{:?}", (Word::NoViolationWithin, None::<usize>));
    let want: Vec<String> = vec![
        format!("answers-every-commit: only before ({:?})", (Word::Fails, Some(5usize))),
        format!("answers-every-commit: frame advances: only before ({none})"),
        format!("answers-every-read: only before ({:?})", (Word::Fails, Some(4usize))),
        format!("answers-every-read: frame advances: only before ({none})"),
    ];
    assert_eq!(diff(&a, &b), want, "{}", b.human());
}

/// The fan-out, its acknowledged form and gallery 12: `reaches-every-link` becomes a placeholder for its progress
/// half; the bug still fails `heard-by-one-sent-to-all`; fan-out-acks's counts of the message's own sends give the
/// same verdicts as before.
#[test]
fn the_fan_outs_restated() {
    for name in ["fan-out", "12-fixed", "12-bug"] {
        let (a, b) = ledgers(name);
        let d = diff(&a, &b);
        assert_eq!(d.len(), 2, "{name}: {d:?}");
        assert!(d.iter().all(|x| x.starts_with("reaches-every-link")), "{name}: {d:?}");
        if name == "12-bug" {
            assert_eq!(verdicts(&b).get("heard-by-one-sent-to-all").map(|v| v.0), Some(Word::Fails), "{}", b.human());
        }
    }
    let (a, b) = ledgers("fan-out-acks");
    assert_eq!(diff(&a, &b), Vec::<String>::new());
}
