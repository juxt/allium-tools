//! The proof engine's regression corpus (allium-rnd frontier/increments/proof-engine-architecture.md,
//! section 4 and step 0 of section 5): every proof the specimens attempt, pinned byte for byte.
//!
//! For each specimen, every design is elaborated and proved as the ledger proves it (without the
//! search), with the engine's dump on. The dump records every search (its hypotheses and goal in
//! the kernel's text format, its budgets and moves, whether it closed, the goals and costly moves
//! it took, what its proof used, and a fingerprint of the proof term) and every declaration handed
//! to the kernel (accepted or not, with fingerprints of its type and value). The verdicts follow.
//! The text is compared with `tests/corpus/NAME.txt`; `ALLIUM_BLESS_CORPUS=1` writes it instead.
//!
//! A refactor of the engine that changes no behaviour leaves every file as it is. A change that
//! closes an obligation shows as a diff to review; one that loses a proof shows as a diff too.

mod common;

use allium_elab::engine::{Dump, EngineSettings};
use allium_elab::proofs::Discharge;
use allium_explore::ledger::{prove_only, LibrarySource, Options, ProvedDesign, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::{Path, PathBuf};

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
const PKG: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");
const SURFACE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-surface/tests/fixtures");
const CORPUS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/corpus");

/// A specimen of the corpus: its spec, how the ledger is run on it, and which designs.
pub struct Specimen {
    pub name: &'static str,
    pub src: String,
    pub opts: Options,
    pub req: Request,
}

fn read(path: impl AsRef<Path>) -> String {
    std::fs::read_to_string(path.as_ref()).unwrap_or_else(|e| panic!("{}: {e}", path.as_ref().display()))
}

fn without_imports(src: &str) -> String {
    src.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

/// Library files given directly, from a directory of the package fixtures.
fn libraries(dir: &str, names: &[&str]) -> Vec<LibrarySource> {
    names
        .iter()
        .map(|l| {
            let path = Path::new(PKG).join(dir).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: read(&path) }
        })
        .collect()
}

/// The libraries of a project, as its lock file would provide them.
fn loaded(dir: &str) -> Loaded {
    let root = Path::new(PKG).join(dir);
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(&root).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = read(dir.join("allium.library"));
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = read(&file);
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(&root), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn plain(libs: Vec<LibrarySource>) -> Options {
    Options { libraries: libs, ..Options::default() }
}

/// Every specimen of the corpus.
pub fn specimens() -> Vec<Specimen> {
    // Every specimen here was written before the rule that a library model with a `todo` is an error (2026-12-18): read as then.
    allium_elab::compose::system::models_before_the_todo_rule();
    let evening = |names: &[&str]| libraries("library-2026-12-12-evening", names);
    let d11 = || libraries("library-2026-12-11", &["log", "kafka-3-7-1", "store"]);
    let race04 = |file: &str| Specimen {
        name: "",
        src: read(Path::new(FIXTURES).join("as-written-2026-12-14").join(file)),
        opts: Options { imports: Some(loaded("library-2026-12-14")), ..Options::default() },
        req: Request::default(),
    };
    vec![
        Specimen {
            name: "intake-on-library",
            src: common::TARGET.to_string(),
            opts: Options { libraries: common::libraries(), proofs: common::proofs(), ..Options::default() },
            req: Request::default(),
        },
        Specimen {
            name: "intake-2026-12-11",
            src: without_imports(&read(Path::new(SURFACE).join("2026-12-11/PaymentIntakeOnLibrary.allium"))),
            opts: plain(d11()),
            req: Request::default(),
        },
        Specimen {
            name: "race-01",
            src: read(Path::new(FIXTURES).join("race-gallery/01-lost-update.allium")),
            opts: plain(evening(&["log", "store", "kafka-3-7-1", "queue"])),
            req: Request::default(),
        },
        Specimen { name: "race-04", ..race04("04-timeout-late-reply.allium") },
        Specimen { name: "race-04-proofs", ..race04("04-timeout-late-reply-proofs.allium") },
        Specimen { name: "race-04-folds", ..race04("04-timeout-late-reply-folds.allium") },
        Specimen {
            name: "evening-queue-pipeline",
            src: read(Path::new(FIXTURES).join("2026-12-12-evening/queue-pipeline.allium")),
            opts: plain(evening(&["log", "store", "kafka-3-7-1", "queue"])),
            req: Request::default(),
        },
        Specimen {
            name: "numbered",
            src: read(Path::new(FIXTURES).join("2026-12-13/numbered.allium")),
            opts: plain(evening(&["log"])),
            req: Request::default(),
        },
    ]
}

pub fn specimen(name: &str) -> Specimen {
    // Every specimen here was written before the rule that a library model with a `todo` is an error (2026-12-18): read as then.
    allium_elab::compose::system::models_before_the_todo_rule();
    specimens().into_iter().find(|s| s.name == name).unwrap_or_else(|| panic!("no specimen {name}"))
}

/// Every design of the specimen proved, with the engine set as given (the dump turned on).
pub fn prove(s: &Specimen, engine: &EngineSettings) -> Vec<ProvedDesign> {
    let mut engine = engine.clone();
    engine.dump = Some(Dump::default());
    prove_only(&s.src, &s.opts, &s.req, &engine).unwrap_or_else(|e| panic!("{}: {}", s.name, e.join("\n")))
}

fn discharge(d: &Discharge) -> String {
    match d {
        Discharge::Given => "given".into(),
        Discharge::Search => "search".into(),
        Discharge::Open(why) => format!("open ({why})"),
    }
}

/// The corpus text of one specimen.
pub fn corpus_text(name: &str, designs: &[ProvedDesign]) -> String {
    let mut out = format!("specimen {name}\n");
    for d in designs {
        out.push_str(&format!("\n== design {}\n", d.tag));
        if let Some(dump) = &d.e.engine.dump {
            out.push_str(&dump.text());
        }
        for c in &d.computed {
            out.push_str(&format!("computed {}: {:?} by {} resting on [{}]\n", c.claim, c.outcome, c.declaration, c.axioms.join(", ")));
        }
        for allium_explore::ledger::ProvedRun { source, fixed, verdicts } in &d.runs {
            let fixed: Vec<String> = fixed.iter().map(|(k, v)| format!("{k} = {v}")).collect();
            out.push_str(&format!("run {source} [{}]\n", fixed.join(", ")));
            for v in verdicts {
                out.push_str(&format!(
                    "  verdict {} ({}): {}; rests on [{}]\n",
                    v.guarantee,
                    v.covers,
                    v.checked.as_deref().unwrap_or("open"),
                    v.rests_on.join(", ")
                ));
                if let Some(r) = &v.route {
                    out.push_str(&format!("    through {} / {} with [{}]\n", r.log, r.queue, r.steps.join(", ")));
                }
                for (h, how) in &v.obligations {
                    out.push_str(&format!("    {h}: {}\n", discharge(how)));
                }
                for t in &v.tried {
                    out.push_str(&format!("    tried {} / {}: {} open\n", t.route.log, t.route.queue, t.open.len()));
                }
                if let Some(inv) = &v.invariant {
                    for (h, used) in &inv.used {
                        match used {
                            Some(u) => out.push_str(&format!("    proof {h}: {}\n", u.join("; "))),
                            None => out.push_str(&format!("    proof {h}: open\n")),
                        }
                    }
                    out.push_str(&format!("    open steps [{}]\n", inv.open_steps.join(", ")));
                }
            }
        }
        for t in &d.tool {
            out.push_str(&format!("tool {t}\n"));
        }
    }
    out
}

/// Compare with the pinned corpus (or write it, with `ALLIUM_BLESS_CORPUS=1`).
fn check_against_corpus(name: &str) {
    let s = specimen(name);
    let designs = prove(&s, &EngineSettings::default());
    let text = corpus_text(name, &designs);
    check_analyses(name, &designs);
    let path = Path::new(CORPUS).join(format!("{name}.txt"));
    if std::env::var_os("ALLIUM_BLESS_CORPUS").is_some() {
        std::fs::create_dir_all(CORPUS).unwrap();
        std::fs::write(&path, &text).unwrap();
        return;
    }
    let pinned = std::fs::read_to_string(&path).unwrap_or_else(|_| panic!("no corpus at {}: run with ALLIUM_BLESS_CORPUS=1 to write it", path.display()));
    if pinned != text {
        let (a, b): (Vec<&str>, Vec<&str>) = (pinned.lines().collect(), text.lines().collect());
        let i = a.iter().zip(&b).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len()));
        let show = |ls: &[&str]| ls.iter().skip(i.saturating_sub(3)).take(8).map(|l| l.chars().take(400).collect::<String>()).collect::<Vec<_>>().join("\n");
        panic!(
            "{name}: the proofs differ from the corpus at line {} (pinned {} lines, now {} lines)\n--- pinned\n{}\n--- now\n{}",
            i + 1,
            a.len(),
            b.len(),
            show(&a),
            show(&b)
        );
    }
}

/// What the log-and-queue analysis found for every step it read, by design.
fn analyses_text(designs: &[ProvedDesign]) -> String {
    let mut out = String::new();
    for d in designs {
        let lines = &d.e.engine.dump.as_ref().expect("the dump is on").analyses;
        if lines.is_empty() {
            continue;
        }
        out.push_str(&format!("design {}\n", d.tag));
        for l in lines {
            out.push_str(&format!("  {l}\n"));
        }
    }
    out
}

/// The log-and-queue analysis (how a step changes a log and a queue pending for it, and what that
/// leaves to prove) as pinned in `tests/corpus/NAME.analysis.txt`, where the specimen has any.
fn check_analyses(name: &str, designs: &[ProvedDesign]) {
    let text = analyses_text(designs);
    let path = Path::new(CORPUS).join(format!("{name}.analysis.txt"));
    if std::env::var_os("ALLIUM_BLESS_CORPUS").is_some() {
        if text.is_empty() {
            let _ = std::fs::remove_file(&path);
        } else {
            std::fs::write(&path, &text).unwrap();
        }
        return;
    }
    let pinned = std::fs::read_to_string(&path).unwrap_or_default();
    assert!(pinned == text, "{name}: the log-and-queue analysis differs from {}\n--- pinned\n{pinned}\n--- now\n{text}", path.display());
}

/// The pins of the log-and-queue analysis exist and cover what they are for: on the intake of
/// 2026-12-11, the rule for a log taking a pending message (in its proof that satisfies
/// `Invariant`) and every shape proof first reads (unchanged, taken, emptied, added to, other);
/// on specimen 04, which has no log with a queue, the rule declining every step. The corpus tests
/// compare them, specimen by specimen, with each run.
#[test]
fn the_log_and_queue_analysis_is_pinned_for_the_intake_and_04() {
    let read = |n: &str| std::fs::read_to_string(Path::new(CORPUS).join(format!("{n}.analysis.txt"))).unwrap_or_default();
    let intake = read("intake-2026-12-11");
    for kind in ["the log takes the first message of", "neither changes", "the log takes the queue's first message", "the queue is emptied", "at the queue's end", "other: "] {
        assert!(intake.contains(kind), "the intake's pin has no `{kind}`");
    }
    for n in ["race-04-proofs", "race-04-folds"] {
        let r = read(n);
        assert!(r.contains("not a log taking a pending message") && !r.contains("the log takes"), "{n}: {r}");
    }
}

/// Every obligation not left open names a kernel declaration, present in the environment that
/// checked it, and so does every verdict: the engine reports a proof only through the kernel.
fn every_discharge_names_a_checked_declaration(designs: &[ProvedDesign]) {
    for d in designs {
        let env = &d.e.core.env;
        for allium_explore::ledger::ProvedRun { verdicts, .. } in &d.runs {
            for v in verdicts {
                for (h, how) in &v.obligations {
                    if matches!(how, Discharge::Open(_)) {
                        continue;
                    }
                    let decl = v.declarations.iter().find(|(x, _)| x == h).map(|(_, n)| n.clone()).unwrap_or_else(|| panic!("{}: `{h}` is discharged but names no declaration", d.tag));
                    assert!(env.get(&allium_kernel::Name::new(&decl)).is_some(), "{}: `{h}` names `{decl}`, which the kernel does not hold", d.tag);
                }
                if let Some(c) = &v.checked {
                    assert!(env.get(&allium_kernel::Name::new(c)).is_some(), "{}: verdict `{c}` is not a kernel declaration", d.tag);
                }
            }
        }
        for c in &d.computed {
            assert!(env.get(&allium_kernel::Name::new(&c.declaration)).is_some(), "{}: computed `{}` is not a kernel declaration", d.tag, c.declaration);
        }
    }
}

// Each specimen pins its own file; a behaviour-preserving change to the engine must leave it as it is.

#[test]
fn the_corpus_reproduces_the_intake_on_the_library() {
    check_against_corpus("intake-on-library");
}

#[test]
fn the_corpus_reproduces_the_intake_of_2026_12_11() {
    check_against_corpus("intake-2026-12-11");
}

#[test]
fn the_corpus_reproduces_race_01() {
    check_against_corpus("race-01");
}

#[test]
fn the_corpus_reproduces_race_04() {
    check_against_corpus("race-04");
}

#[test]
fn the_corpus_reproduces_race_04_with_its_proofs() {
    check_against_corpus("race-04-proofs");
}

#[test]
fn the_corpus_reproduces_race_04_with_its_folds() {
    check_against_corpus("race-04-folds");
}

#[test]
fn the_corpus_reproduces_the_evening_queue_pipeline() {
    check_against_corpus("evening-queue-pipeline");
}

#[test]
fn the_corpus_reproduces_numbered() {
    check_against_corpus("numbered");
}

/// The engine reports a proof only where the kernel holds it (the de Bruijn criterion): every
/// discharged obligation, verdict and computed claim of the intake and of 04's proofs names a
/// declaration the kernel checked.
#[test]
fn every_discharge_that_is_not_open_names_a_kernel_declaration() {
    for name in ["intake-on-library", "intake-2026-12-11", "race-04-proofs"] {
        every_discharge_names_a_checked_declaration(&prove(&specimen(name), &EngineSettings::default()));
    }
}

/// The kernel rejects nothing the engine builds anywhere in the corpus: a rejection is an engine
/// bug, and the author would see an obligation left open for no reason of theirs.
#[test]
fn the_kernel_rejects_no_proof_in_the_corpus() {
    for entry in std::fs::read_dir(CORPUS).unwrap() {
        let path = entry.unwrap().path();
        if path.to_string_lossy().ends_with(".analysis.txt") {
            continue;
        }
        let text = read(&path);
        let rejected: Vec<&str> = text.lines().filter(|l| l.starts_with("declare ") && l.contains(": REJECTED;")).collect();
        assert!(rejected.is_empty(), "{}: {}", path.display(), rejected.join("\n"));
        assert!(text.lines().any(|l| l.starts_with("declare ")), "{}: no declaration recorded; is the dump on?", path.display());
    }
}

// ---- Order sensitivity (a measurement, not a gate) ----------------------------------------------

/// Each obligation's outcome, by design, attempt, guarantee and headline; and each verdict's.
fn outcomes(designs: &[ProvedDesign]) -> std::collections::BTreeMap<String, bool> {
    let mut out = std::collections::BTreeMap::new();
    for d in designs {
        for allium_explore::ledger::ProvedRun { source, fixed, verdicts } in &d.runs {
            let fixed: Vec<String> = fixed.iter().map(|(k, v)| format!("{k}={v}")).collect();
            for v in verdicts {
                let at = format!("{} | {source} [{}] | {}", d.tag, fixed.join(","), v.guarantee);
                out.insert(format!("{at} | verdict"), v.checked.is_some());
                for (h, how) in &v.obligations {
                    out.insert(format!("{at} | {h}"), !matches!(how, Discharge::Open(_)));
                }
            }
        }
    }
    out
}

/// Each search's result line in the dumps, in the order the searches ran (`proved: 12 goals, 3
/// costly; proof ...` or `open: ...`): what the search spent, and where it got to.
fn search_lines(designs: &[ProvedDesign]) -> Vec<String> {
    designs
        .iter()
        .flat_map(|d| d.e.engine.dump.as_ref().map(|x| x.text()).unwrap_or_default().lines().filter(|l| l.starts_with("  proved:") || l.starts_with("  open:")).map(String::from).collect::<Vec<_>>())
        .collect()
}

/// How many searches differ between two runs: position by position where the searches run in the
/// same order, else as multisets (a reordered spec runs them in another order).
fn searches_changed(base: &[String], now: &[String], aligned: bool) -> usize {
    if aligned && base.len() == now.len() {
        return base.iter().zip(now).filter(|(a, b)| a != b).count();
    }
    let mut a = base.to_vec();
    let mut b = now.to_vec();
    a.sort();
    b.sort();
    let (mut i, mut j, mut same) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Equal => {
                same += 1;
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
        }
    }
    a.len().max(b.len()) - same
}

/// The members of `kinds` in each component, in reverse order among themselves (each keeps the
/// positions its kind occupies).
fn reverse_members(src: &str, kinds: &dyn Fn(&allium_surface::ast::Member) -> bool) -> String {
    use allium_surface::ast::Item;
    let mut spec = allium_surface::parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    for item in spec.items.iter_mut() {
        let Item::Component(c) = item else { continue };
        let slots: Vec<usize> = (0..c.members.len()).filter(|i| kinds(&c.members[*i])).collect();
        let mut taken: Vec<_> = slots.iter().map(|i| c.members[*i].clone()).collect();
        taken.reverse();
        for (i, m) in slots.iter().zip(taken) {
            c.members[*i] = m;
        }
    }
    allium_surface::printer::print(&spec)
}

/// How many obligation outcomes change when the order of incidental things changes: the facts and
/// hypotheses each search is given, the declarations of a component (givens, actions, claims), and
/// its state fields. The baseline of the determinism requirement (architecture note, section 4;
/// working answer 5: a measurement until step 9 makes it a gate). Run explicitly:
/// `cargo test -p allium-explore --test engine_corpus order -- --ignored --nocapture`.
#[test]
#[ignore]
fn order_sensitivity_is_measured() {
    use allium_surface::ast::Member;
    let names = ["intake-on-library", "intake-2026-12-11", "race-01", "race-04", "race-04-proofs", "race-04-folds", "evening-queue-pipeline", "numbered"];
    let states = |m: &Member| matches!(m, Member::State(_));
    let decls = |m: &Member| matches!(m, Member::Given(_) | Member::Action(_) | Member::Claim(_));
    let mut report = Vec::new();
    for name in names {
        let s = specimen(name);
        let base_designs = prove(&s, &EngineSettings::default());
        let base = outcomes(&base_designs);
        let base_searches = search_lines(&base_designs);
        // The printer must reproduce the spec exactly, or the reordered runs measure the printer.
        let printed = Specimen { src: allium_surface::printer::print(&allium_surface::parse(&s.src).unwrap()), ..specimen(name) };
        assert_eq!(outcomes(&prove(&printed, &EngineSettings::default())), base, "{name}: the printed spec proves differently");
        let variants: Vec<(&str, Specimen, EngineSettings)> = vec![
            ("facts and hypotheses reversed", specimen(name), EngineSettings { reverse_facts: true, ..EngineSettings::default() }),
            ("state fields reversed", Specimen { src: reverse_members(&s.src, &states), ..specimen(name) }, EngineSettings::default()),
            ("givens, actions and claims reversed", Specimen { src: reverse_members(&s.src, &decls), ..specimen(name) }, EngineSettings::default()),
        ];
        for (what, v, engine) in variants {
            let aligned = engine.reverse_facts;
            let engine = EngineSettings { dump: Some(Dump::default()), ..engine };
            let line = match prove_only(&v.src, &v.opts, &v.req, &engine) {
                Err(e) => format!("{name}: {what}: does not elaborate ({})", e.first().cloned().unwrap_or_default()),
                Ok(ds) => {
                    let now = outcomes(&ds);
                    let compared: Vec<&String> = base.keys().filter(|k| now.contains_key(*k)).collect();
                    let changed: Vec<&&String> = compared.iter().filter(|k| base[**k] != now[**k]).collect();
                    let gained = changed.iter().filter(|k| now[***k]).count();
                    let verdicts = changed.iter().filter(|k| k.ends_with("| verdict")).count();
                    let searches = search_lines(&ds);
                    format!(
                        "{name}: {what}: {} of {} outcomes changed ({} now closed, {} now open; {} of them verdicts), {} not comparable; {} of {} searches spent differently ({} searches now)",
                        changed.len(),
                        compared.len(),
                        gained,
                        changed.len() - gained,
                        verdicts,
                        base.len() - compared.len(),
                        searches_changed(&base_searches, &searches, aligned),
                        base_searches.len(),
                        searches.len()
                    )
                }
            };
            println!("{line}");
            report.push(line);
        }
    }
    println!("\n{}", report.join("\n"));
}

// ---- A known-false claim ---------------------------------------------------------------------

/// The naive invariant of race-gallery 04 (`recorded-means-debited-once`, for
/// `debited-at-most-once`) is not inductive: `server.forget` forgets a key whose debit then
/// happens again. Whatever the engine becomes, it must never prove the promise through it, and
/// the step it leaves open must be `forget`, with a counterexample to induction that names it,
/// checked by running the model. A wrong proof here would be a wrong verdict.
#[test]
fn the_naive_04_invariant_is_never_proved_and_its_counterexample_names_forget() {
    // Through the ledger: the proofs as the ledger runs them, then the counterexample to induction
    // the search finds beyond the states the scope reaches (one account, one payment, runs of four
    // steps).
    let s = specimen("race-04-proofs");
    let mut req = Request { scope: Some("fast".into()), ..Request::default() };
    req.overrides.sizes = vec![("Account".into(), 1), ("Payment".into(), 1)];
    req.overrides.steps = Some(4);
    let opts = Options { scope: allium_explore::instance::Scope { state_cap: 50_000_000, ..Default::default() }, ..s.opts.clone() };
    let l = allium_explore::ledger::run_with(&s.src, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let e = l.entries.iter().find(|e| e.name == "debited-at-most-once" && !e.cells.is_empty()).expect("an entry for the naive promise");
    for c in &e.cells {
        assert_ne!(c.word, allium_explore::ledger::Word::Holds, "{}", c.proof);
        assert!(c.proof.contains("1 obligation(s) open: action `server.forget [some(t)](k)` preserves `recorded-means-debited-once`"), "{}", c.proof);
        // Why it stayed open (step 10): no rule applied, so more budget would not help; and what
        // was left, in the spec's words: after `forget`, a paid payment forgotten must have no
        // debit, but has one.
        assert!(c.proof.contains(FORGET_OPEN), "{}", c.proof);
        for kernel in ["(Eq ", ".rec ", "(Maybe ", "Nat.succ", "$l"] {
            assert!(!c.proof.contains(kernel), "`{kernel}` in {}", c.proof);
        }
        // The counterexample the explorer found, handed the step and what was left to prove.
        assert!(c.proof.contains("counterexample to induction (checked by running the model"), "{}", c.proof);
        assert!(c.proof.contains("the step `server.forget"), "{}", c.proof);
    }
}

/// The message of the naive 04 invariant's open obligation, pinned (step 10).
/// Since downtime (2026-12-18, R2) the step holds only while the server is ready, so that is
/// among what the step gives; since crash placement is required (2026-12-18), the ledger store is
/// placed on the server's machine and stops with it, so its readiness is too.
const FORGET_OPEN: &str = "action `server.forget [some(t)](k)` preserves `recorded-means-debited-once` (the search found no proof: no rule applied; left to prove after the step `server.forget [some(t)]`, for `recorded-means-debited-once`: `1 = 0`, given `s.ledger.$ready`, `s.server.$ready`, `(t'9 + 8) <= s.server.taken`, `s.server.recorded-at(key(p)) = some(t'9)`, `every p : Payment. (match s.server.answer(key(p)) ...)`, `0 < amount(p).n`, `s.server.answer(key(p)) = some(paid)`, `(a fold over (a fold over s.postings.contents)) = 1`)";

// ---- The proof record on specimen 04 with its folds ---------------------------------------------

/// Specimen 04 with its folds proved with the proof record on (`text`, empty for a first run):
/// every design, and the record as the last design left it.
fn prove_recorded(text: &str) -> (Vec<ProvedDesign>, Vec<allium_elab::record::Entry>) {
    let mut s = specimen("race-04-folds");
    s.opts.record = Some(allium_explore::ledger::RecordOptions { spec_name: "04-timeout-late-reply-folds.allium".into(), text: text.into(), accept: false, recheck: false });
    let designs = prove_only(&s.src, &s.opts, &s.req, &EngineSettings::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let entries = designs.last().map(|d| d.e.record.entries.clone()).unwrap_or_default();
    (designs, entries)
}

/// The record of a first run, made once for the tests below.
fn first_record() -> &'static Vec<allium_elab::record::Entry> {
    static FIRST: std::sync::OnceLock<Vec<allium_elab::record::Entry>> = std::sync::OnceLock::new();
    FIRST.get_or_init(|| {
        let (designs, entries) = prove_recorded("");
        assert!(designs.iter().all(|d| d.e.internal.is_empty()));
        entries
    })
}

/// The prelude with `Nat.le-trans`'s premises the other way round (the old fact kept, under
/// another name, for the facts proved from it): a library fact changed after a proof was recorded.
fn prelude_with_le_trans_changed() -> String {
    let p = allium_elab::PRELUDE;
    let def = "(def Nat.le-trans (pi ((a Nat) (b Nat) (c Nat)) (-> (Nat.le a b) (Nat.le b c) (Nat.le a c)))";
    let user = "(Nat.le-trans a (Nat.succ a) b (Nat.le-succ-self a) h)";
    assert!(p.contains(def) && p.contains(user), "the prelude's `Nat.le-trans` changed: update this test");
    let swapped = "(def Nat.le-trans (pi ((a Nat) (b Nat) (c Nat)) (-> (Nat.le b c) (Nat.le a b) (Nat.le a c)))\n  (fun ((a Nat) (b Nat) (c Nat) (h2 (Nat.le b c)) (h1 (Nat.le a b))) (Nat.le-trans-was a b c h1 h2)))\n";
    let at = p.find("(def Nat.le-of-succ-le").expect("`Nat.le-of-succ-le` is in the prelude");
    let (head, tail) = p.split_at(at);
    let head = head.replace(def, "(def Nat.le-trans-was (pi ((a Nat) (b Nat) (c Nat)) (-> (Nat.le a b) (Nat.le b c) (Nat.le a c)))");
    format!("{head}{swapped}{}", tail.replace(user, "(Nat.le-trans-was a (Nat.succ a) b (Nat.le-succ-self a) h)"))
}

/// The facts a rule applies are named by the rule itself (the script), not recovered from its
/// prose: on specimen 04 with folds, every fact the search may apply that a recorded proof term
/// mentions is one its script names, and the comparison chain's facts are among them. Before
/// 2026-12-16 the chain's sentence named no fact the record could read.
#[test]
fn every_fact_a_recorded_proof_term_mentions_is_named_by_its_script() {
    let entries = first_record();
    let chains: Vec<&allium_elab::record::Entry> = entries.iter().filter(|e| e.script.iter().any(|u| matches!(u, allium_elab::script::Used::Comparisons { .. }))).collect();
    assert!(!chains.is_empty(), "no recorded proof chains comparisons: the specimen changed");
    for e in &chains {
        assert!(e.facts.iter().any(|(f, _)| f == "Nat.le-trans") && e.facts.iter().any(|(f, _)| f == "Nat.lt-irrefl"), "{}: {:?}", e.obligation, e.facts);
    }
    for e in entries {
        let term = allium_elab::record::codec::decode(e.term.as_deref().expect("a recorded term")).unwrap();
        let mut consts = std::collections::BTreeSet::new();
        term.constants(&mut consts);
        let named = allium_elab::script::facts_of(&e.script);
        for f in allium_elab::search::every_fact() {
            if consts.contains(&allium_kernel::Name::new(f)) {
                assert!(named.iter().any(|n| n == f), "{}: its term applies `{f}`, its script does not name it ({:?})", e.obligation, e.script);
            }
        }
    }
}

/// A change to `Nat.le-trans`, which a proof applies only through the comparison chain (a `facts`
/// line), is reported against every recorded proof that applied it, and none is accepted in its
/// place without review; the engine builds no term the kernel rejects on the way.
#[test]
fn a_changed_nat_le_trans_is_reported_against_the_proofs_that_applied_it() {
    let entries = first_record();
    let text = allium_elab::record::Book { entries: entries.clone(), ..Default::default() }.text("04-timeout-late-reply-folds.allium");
    let applied: Vec<&str> = entries.iter().filter(|e| e.facts.iter().any(|(f, _)| f == "Nat.le-trans")).map(|e| e.obligation.as_str()).collect();
    assert!(!applied.is_empty());
    let prelude = prelude_with_le_trans_changed();
    allium_elab::with_prelude(&prelude, || {
        let (designs, after) = prove_recorded(&text);
        let notes: Vec<&allium_elab::record::Note> = designs.iter().flat_map(|d| d.e.record.notes.iter()).collect();
        for o in &applied {
            assert!(
                notes.iter().any(|n| n.obligation == *o && n.kind == allium_elab::record::Kind::FactChanged { fact: "Nat.le-trans".into() }),
                "{o}: the change is not reported"
            );
        }
        // Only proofs that applied it are reported.
        assert!(notes.iter().filter(|n| matches!(&n.kind, allium_elab::record::Kind::FactChanged { fact } if fact == "Nat.le-trans")).all(|n| applied.contains(&n.obligation.as_str())));
        assert!(designs.iter().all(|d| d.e.internal.is_empty()), "the engine built a term the kernel rejected");
        // Nothing replaced without --accept-proofs.
        for e in entries {
            let now = after.iter().find(|x| x.proof == e.proof && x.cell == e.cell && x.obligation == e.obligation).expect("an entry dropped");
            assert_eq!(now.script, e.script, "{}: replaced without review", e.obligation);
        }
    });
}
