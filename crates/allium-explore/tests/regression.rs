//! Regression: what the search finds, at a small scope, against a record made by the explorer as
//! it was before its evaluator and state store were reworked for speed (2026-12-11).
//!
//! The record holds what any change to how the search runs must leave alone: every verdict,
//! every counterexample and exercising run (instance, settings, steps, note), how often each step
//! fired, and how many states and steps each exploration took. It leaves out the ledger's wording
//! elsewhere and every timing.
//!
//! A deliberate change to what the search finds moves the record. Regenerate it with
//! `ALLIUM_UPDATE_RECORD=1 cargo test -p allium-explore --test regression`, and review the diff.

mod common;
use allium_explore::explore::Trace;
use allium_explore::ledger::Ledger;
use common::*;
use std::fmt::Write;

const RECORD: &str = "tests/fixtures/regression-small.txt";

fn trace(out: &mut String, what: &str, t: &Option<Trace>) {
    let Some(t) = t else { return };
    let _ = writeln!(out, "    {what} ({} steps) {} | {}", t.len, t.settings, t.instance);
    for s in &t.steps {
        let _ = writeln!(out, "      {s}");
    }
    if !t.note.is_empty() {
        let _ = writeln!(out, "      note: {}", t.note);
    }
}

/// A performance line without its time (`..., 45.17 s` or `...; 79.7 s`).
fn untimed(line: &str) -> &str {
    match line.rfind([',', ';']) {
        Some(i) if line.ends_with(" s") => &line[..i],
        _ => line,
    }
}

fn record(l: &Ledger) -> String {
    let mut out = String::new();
    for e in &l.entries {
        for v in &e.cells {
            let cell = [v.cell.bindings.clone(), v.cell.alts.clone()].concat().join(", ");
            let _ = writeln!(out, "{} [{cell}]: {} {} | {}", e.name, v.word.text(), v.bound, v.search);
            trace(&mut out, "violation", &v.trace);
            trace(&mut out, "exercised", &v.exercised);
            for w in &v.warnings {
                let _ = writeln!(out, "    warning: {w}");
            }
        }
    }
    for s in &l.steps {
        let fired: Vec<String> = s.fired.iter().map(|(_, n)| n.map_or("-".into(), |n| n.to_string())).collect();
        let _ = writeln!(out, "step {}: {}", s.step, fired.join(" "));
    }
    for p in &l.performance {
        let _ = writeln!(out, "{}", untimed(p).trim());
    }
    out
}

/// The gate's scope, and one with two transfers and two keys (so renaming and keyed updates
/// matter) over shorter runs.
///
/// Both without the reductions within an instance (2026-12-11): the record is the unreduced
/// search, which counts every state; `tests/reductions.rs` checks the reductions against it.
fn scopes() -> Vec<(&'static str, allium_explore::instance::Scope)> {
    let unreduced = |s: allium_explore::instance::Scope| allium_explore::instance::Scope { state_symmetry: false, por: false, ..s };
    let mut two = small(4);
    two.sizes.insert("Transfer".into(), 2);
    two.sizes.insert("IdempotencyKey".into(), 2);
    vec![("one transfer, runs up to 6 steps", unreduced(small(6))), ("two transfers, runs up to 4 steps", unreduced(two))]
}

#[test]
fn the_search_finds_what_it_found_before() {
    check_against_record(|s| s);
}

/// The same record with every step and claim the memo answers run again by the machine and
/// compared (`--memo-check`): a disagreement is an error, so the record would move.
#[test]
fn every_remembered_step_and_claim_agrees_with_the_machine() {
    check_against_record(|s| allium_explore::instance::Scope { memo: allium_explore::memo::MemoMode::Check, ..s });
}

/// The same record with no memo, on one thread, every instance explored: the search as it was
/// before 2026-12-14.
#[test]
fn without_the_memo_threads_or_merging_the_search_finds_the_same() {
    check_against_record(|s| allium_explore::instance::Scope { memo: allium_explore::memo::MemoMode::Off, jobs: Some(1), merge_unread: false, ..s });
}

fn check_against_record(how: impl Fn(allium_explore::instance::Scope) -> allium_explore::instance::Scope) {
    let mut got = String::new();
    for (name, scope) in scopes() {
        let scope = how(scope);
        let _ = writeln!(got, "== {name}");
        got.push_str(&record(&ledger(TARGET, scope, true)));
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(RECORD);
    if std::env::var_os("ALLIUM_UPDATE_RECORD").is_some() && how(allium_explore::instance::Scope::default()).memo == allium_explore::memo::MemoMode::On {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, &got).unwrap();
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    if got != want {
        let first = got.lines().zip(want.lines()).position(|(a, b)| a != b);
        panic!(
            "the search's findings moved (first difference at line {}):\n got: {:?}\nwant: {:?}",
            first.map_or(got.lines().count().min(want.lines().count()) + 1, |i| i + 1),
            first.and_then(|i| got.lines().nth(i)),
            first.and_then(|i| want.lines().nth(i)),
        );
    }
}
