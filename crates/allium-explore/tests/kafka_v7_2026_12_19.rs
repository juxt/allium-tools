//! Kafka-3-7-1 version 7 (night item 7b, 2026-12-19): the contract's guarantees on its own
//! description, and the author's model `Kafka-3-7-1-replicas` checked against them, with one
//! producer, one reader and three brokers that may crash and recover.
//!
//! `LEDGER_K7=fast|thorough LEDGER_K7_SPEC=contract|replicas LEDGER_K7_DEF=clean|... cargo test -p
//! allium-explore --test kafka_v7_2026_12_19 print -- --nocapture` prints a ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const CONTRACT: &str = include_str!("fixtures/2026-12-19/kafka-contract-check.allium");
const REPLICAS: &str = include_str!("fixtures/2026-12-19/kafka-replicas-check.allium");
const SOVEREIGNTY: &str = include_str!("fixtures/2026-12-19/data-sovereignty.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19");

fn loaded(dir: &str) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn ledger(src: &str, scope: &str, steps: Option<u32>) -> Result<Ledger, Vec<String>> {
    let mut s = Scope { state_cap: 50_000_000, ..Scope::default() };
    s.jobs = Some(std::env::var("LEDGER_K7_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    // `LEDGER_K7_NORECHECK=1`: no re-checks of assumptions (for timing by hand).
    // `LEDGER_K7_FAILED=path`: keep failed proof searches there, as the command does beside a spec.
    let failed = std::env::var("LEDGER_K7_FAILED").ok().map(|p| std::fs::read_to_string(p).unwrap_or_default());
    let options = Options { scope: s, imports: Some(loaded(LIBRARIES)), no_recheck: std::env::var("LEDGER_K7_NORECHECK").is_ok(), failed_proofs: failed, ..Options::default() };
    let mut req = Request { scope: Some(scope.into()), ..Request::default() };
    if let Some(n) = steps {
        req.overrides.steps = Some(n);
        req.asked.push(format!("--steps {n}"));
    }
    run_with(src, &options, &req)
}

/// The spec `name`, checking the deployment `def` only (`contract/unclean`): every other
/// deployment (`@[check ...]`, its `def` and the lines up to the next blank one) is left out, as
/// one deployment is checked at a time.
fn spec(name: &str) -> String {
    let (name, def) = name.split_once('/').unwrap_or((name, ""));
    let src = whole(name);
    if def.is_empty() {
        return src;
    }
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut skipping = false;
    for (i, l) in lines.iter().enumerate() {
        let next = lines.get(i + 1).copied().unwrap_or("");
        if l.starts_with("@[check") && next.starts_with("def ") && !next.starts_with(&format!("def {def} ")) {
            skipping = true;
        }
        if skipping && l.trim().is_empty() {
            skipping = false;
        }
        if !skipping {
            out.push(*l);
        }
    }
    assert!(out.iter().any(|l| l.starts_with(&format!("def {def} "))), "no deployment {def} in {name}");
    out.join("\n") + "\n"
}

fn whole(name: &str) -> String {
    match name {
        "contract" => CONTRACT.to_string(),
        "replicas" => REPLICAS.to_string(),
        "sovereignty" => SOVEREIGNTY.to_string(),
        other => panic!("no spec {other}"),
    }
}

#[test]
fn print() {
    let Ok(scope) = std::env::var("LEDGER_K7") else { return };
    let name = std::env::var("LEDGER_K7_SPEC").unwrap_or_else(|_| "contract".into());
    let steps = std::env::var("LEDGER_K7_STEPS").ok().and_then(|v| v.parse().ok());
    let t = std::time::Instant::now();
    // `LEDGER_K7_FILE=path`: a spec read from a file (for timing scopes by hand).
    let src = std::env::var("LEDGER_K7_FILE").map(|f| std::fs::read_to_string(f).unwrap()).unwrap_or_else(|_| spec(&name));
    match ledger(&src, &scope, steps) {
        Ok(l) => {
            if let (Ok(p), Some(text)) = (std::env::var("LEDGER_K7_FAILED"), &l.failed_proofs_text) {
                std::fs::write(p, text).unwrap();
            }
            println!("{}\n[{name} {scope}: {:.1} s]", l.human(), t.elapsed().as_secs_f64())
        }
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}

#[allow(dead_code)]
fn word_and_steps(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

fn check(spec_def: &str) -> Ledger {
    ledger(&spec(spec_def), "fast", None).unwrap_or_else(|e| panic!("{spec_def}: {}", e.join("\n")))
}

const ALWAYS: [&str; 4] = ["nothing-invented", "answers-only-writes", "once-per-write", "acknowledged-kept"];

/// The contract's guarantees on its own description, and on the author's model, with acks=all,
/// two in sync and unclean election off: every guarantee holds within the scope, and the
/// documented refusals and time-outs are reached (not promised).
#[test]
fn the_guarantees_hold_on_the_description_and_the_model() {
    for s in ["contract/clean", "replicas/clean"] {
        let l = check(s);
        for c in ALWAYS {
            assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{s} {c}\n{}", l.human());
        }
        assert_eq!(word_and_steps(&l, "acknowledged-never-skipped").0, Word::NoViolationWithin, "{s}\n{}", l.human());
        for c in ["never-refused", "never-times-out", "refused-never-read"] {
            assert_eq!(word_and_steps(&l, c).0, Word::Fails, "{s} {c}\n{}", l.human());
        }
    }
}

/// With acks=1 the leader alone answers, so `acknowledged-kept` promises nothing (its condition
/// is unmet) and both machines lose an acknowledged record when the leader changes.
#[test]
fn with_acks_from_the_leader_alone_an_acknowledged_record_is_lost() {
    for (s, steps) in [("contract/leader-only-acks", 7), ("replicas/leader-only-acks", 9)] {
        let l = check(s);
        assert_eq!(word_and_steps(&l, "acknowledged-never-skipped"), (Word::Fails, Some(steps)), "{s}\n{}", l.human());
        assert_eq!(word_and_steps(&l, "acknowledged-kept").0, Word::Holds, "{s}\n{}", l.human());
    }
}

/// Unclean election on: with no broker in sync, one that is behind leads and a committed record
/// is gone. The promise is not broken, because its condition (some broker stays in sync) is unmet
/// in that run; the counter-claim without the condition fails in both machines.
#[test]
fn unclean_election_loses_a_record_outside_the_promise() {
    for s in ["contract/unclean-one-in-sync", "replicas/unclean-one-in-sync"] {
        let l = check(s);
        assert_eq!(word_and_steps(&l, "acknowledged-never-skipped"), (Word::Fails, Some(12)), "{s}\n{}", l.human());
        assert_eq!(word_and_steps(&l, "acknowledged-kept").0, Word::NoViolationWithin, "{s}\n{}", l.human());
    }
}

/// Found writing version 7: `filter(is-left)`, with `is-left` a definition, read the name as a
/// pattern binding every message, so the filter kept everything and a condition over the in-sync
/// set held where it should not. A definition's name there is now an error.
#[test]
fn a_definition_named_as_a_filter_pattern_is_an_error() {
    let src = "type Change = left | rejoined\n\ndef is-left(c : Change) : Boolean =\n  match c\n    left     -> true\n    rejoined -> false\n  end\n\ncontract Watch(h : Sequence(Event(Change)))\n  guarantee few-left : h |> filter(is-left) |> count <= 1\nend\n\ncomponent Source(out : Outgoing(Change))\n  action emits\n    c -> then out.send(c)\n         end\n  end\nend\n\ncomponent Pair\n  satisfies Watch(h := q.sent)\n  q = queue(Change, capacity := bounded(1))\n  s = Source(out := q)\nend\n\n@[check fast := 4]\ndef production = Pair\n";
    let options = Options::default();
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    let e = run_with(src, &options, &req).err().unwrap_or_default().join("\n");
    assert!(e.contains("`is-left` names a definition, and a bare name here is a pattern that would match every message"), "{e}");
}

/// Specimen 14 on the Kafka contract reads and runs. Within its quick scope (one payment, five steps) no claim fails, every Kafka
/// instance's guarantees are checked in the user's run, and the three-run claim, which the tool
/// does not read, is listed as not elaborated rather than dropped.
#[test]
fn specimen_14_runs_on_the_kafka_contract() {
    let l = ledger(&spec("sovereignty"), "fast", None).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    for c in ["entire-data-in-india", "stored-in-india-before-sent", "brought-back-or-escalated", "deletion-confirmed-or-escalated", "domestic-copies-deleted-within-24-hours", "trail-complete", "india-trail.acknowledged-kept", "escalation-log.acknowledged-kept", "abroad-trail.acknowledged-kept"] {
        assert_eq!(word_and_steps(&l, c).0, Word::NoViolationWithin, "{c}\n{}", l.human());
    }
    let h = l.human();
    assert!(h.contains("guarantee `foreign-view-independent-of-domestic`"), "{h}");
}
