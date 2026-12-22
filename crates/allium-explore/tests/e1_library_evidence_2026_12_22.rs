//! E1 (decided 2026-12-20, library evidence): when a library's own check fails at use (a shipped
//! component not satisfying its contract), the verdict words do not change, but the run leads
//! with the failure, names the library, shows the run, and exits as failed (3).

use std::path::Path;
use std::process::Command;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-22/e1");

fn run(spec: &str, libraries: Option<&str>) -> (i32, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_allium-explore"));
    c.current_dir(Path::new(DIR)).arg(spec).args(["--scope", "small", "--no-recheck", "--no-cache"]);
    if let Some(l) = libraries {
        c.args(["--libraries", l]);
    }
    let out = c.output().unwrap();
    (out.status.code().unwrap(), String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The summary's claim table: the lines from its header to the first blank line.
fn table(out: &str) -> Vec<String> {
    let s = &out[out.find("\nclaim ").expect("a claim table")..];
    s.trim_start().lines().take_while(|l| !l.is_empty()).map(str::to_string).collect()
}

#[test]
fn a_library_component_breaking_its_contract_leads_the_run_and_exits_three() {
    let (code, out) = run("spec.allium", Some("libraries"));
    assert_eq!(code, 3, "{out}");
    let summary = &out[out.find("== summary ==").unwrap()..];
    let first = summary.lines().nth(2).unwrap();
    assert!(first.starts_with("a library's own check fails: library `ledger` version 3's component `Book` (here `book`)"), "{summary}");
    let lead: String = summary.lines().skip(2).take_while(|l| !l.is_empty()).map(str::trim).collect::<Vec<_>>().join(" ");
    assert!(lead.contains("does not satisfy its contract `Ledger`: `at-most-two-credits` fails in 3 steps: book.post"), "{lead}");
}

#[test]
fn the_verdict_words_are_those_of_the_same_component_written_in_the_spec() {
    let (lib_code, lib) = run("spec.allium", Some("libraries"));
    let (own_code, own) = run("own.allium", None);
    assert_eq!(table(&lib), table(&own), "{lib}\n{own}");
    assert_eq!((lib_code, own_code), (3, 3));
    assert!(!own.contains("a library's own check fails"), "the spec's own component is no library's: {own}");
}

#[test]
fn a_library_component_keeping_its_contract_leads_with_nothing() {
    let (code, out) = run("spec.allium", Some("libraries-fixed"));
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("a library's own check fails"), "{out}");
}

/// The claim names the component that satisfies the contract, not the composition holding it
/// (2026-12-22).
#[test]
fn the_claim_names_the_component_that_satisfies_the_contract() {
    let (_, out) = run("spec.allium", Some("libraries"));
    assert!(out.contains("by: contract `Ledger`, which `Book` (here `book`) satisfies (public)"), "{out}");
    assert!(out.contains("== guarantees of `Ledger`, a contract `Book` (here `book`) satisfies"), "{out}");
    assert!(!out.contains("which `Bank` satisfies"), "{out}");
}
