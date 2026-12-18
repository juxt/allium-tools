//! `allium model --format mermaid`: run the real binary and assert the
//! output, the diagnostics channel and the exit codes.

use std::fs;
use std::process::{Command, Output};

/// A throwaway file under the OS temp dir, removed on drop.
struct TempFile(std::path::PathBuf);
impl TempFile {
    fn new(name: &str, content: &str) -> Self {
        let path = std::env::temp_dir().join(format!("allium-model-mermaid-{}-{name}", std::process::id()));
        fs::write(&path, content).unwrap();
        Self(path)
    }
    fn arg(&self) -> String {
        self.0.to_string_lossy().into_owned()
    }
}
impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_allium")).args(args).output().expect("spawn allium")
}

const SPEC: &str = "-- allium: 3\n\
    entity Customer { email: String }\n\
    entity Order { customer: Customer, total: Integer }\n";

#[test]
fn mermaid_prints_a_class_diagram_and_nothing_else() {
    let s = TempFile::new("ok.allium", SPEC);
    let out = run(&["model", "--format", "mermaid", &s.arg()]);
    assert!(out.status.success());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.starts_with("classDiagram\n"), "{text}");
    assert!(text.contains("Order --> \"1\" Customer : customer"), "{text}");
    assert!(out.stderr.is_empty());
}

#[test]
fn mermaid_of_a_spec_with_nothing_to_draw_is_a_diagram_with_a_note() {
    let s = TempFile::new("empty.allium", "-- allium: 3\nrule Ping {\n    when: Pinged()\n    ensures: Ponged()\n}\n");
    let out = run(&["model", "--format", "mermaid", &s.arg()]);
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "classDiagram\n    note \"No entities, value types or enums to draw\"\n"
    );
}

#[test]
fn mermaid_accepts_the_equals_form() {
    let s = TempFile::new("eq.allium", SPEC);
    let out = run(&["model", "--format=mermaid", &s.arg()]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("classDiagram\n"));
}

#[test]
fn json_stays_the_default() {
    let s = TempFile::new("json.allium", SPEC);
    for args in [vec!["model", &s.arg()], vec!["model", "--format", "json", &s.arg()]] {
        let out = run(&args);
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON output");
        assert!(v["diagnostics"].is_array());
    }
}

#[test]
fn mermaid_reports_parse_errors_on_stderr_and_exits_non_zero() {
    let s = TempFile::new("bad.allium", "-- allium: 3\nentity {{{\n");
    let out = run(&["model", "--format", "mermaid", &s.arg()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!out.stderr.is_empty());
}

#[test]
fn unknown_format_is_a_usage_error() {
    let s = TempFile::new("fmt.allium", SPEC);
    let out = run(&["model", "--format", "dot", &s.arg()]);
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn plan_and_diff_do_not_offer_mermaid() {
    let s = TempFile::new("plan.allium", SPEC);
    assert_eq!(run(&["plan", "--format", "mermaid", &s.arg()]).status.code(), Some(2));
    assert_eq!(run(&["diff", "--format", "mermaid", &s.arg(), &s.arg()]).status.code(), Some(2));
}
