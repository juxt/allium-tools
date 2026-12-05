//! `allium model` and `allium plan` are thin wrappers over
//! `allium_parser::extract_domain_model` and `allium_parser::generate_test_plan`.
//! A program reading the library must get what a reader running the binary
//! gets, or the two would describe the same spec differently. Each spec here is
//! run both ways and compared, the binary's `diagnostics` aside: those are the
//! parse diagnostics with a file location, which `allium_parser::parse` returns.

use std::path::{Path, PathBuf};
use std::process::Command;

fn specs() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut found = Vec::new();
    for dir in ["crates/allium-parser/tests/fixtures", "docs/project/specs"] {
        for entry in std::fs::read_dir(root.join(dir)).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|e| e == "allium") {
                found.push(path);
            }
        }
    }
    found.sort();
    assert!(found.len() > 3, "expected the fixtures and the project specs, found {found:?}");
    found
}

fn from_binary(command: &str, path: &Path) -> serde_json::Value {
    let out = Command::new(env!("CARGO_BIN_EXE_allium"))
        .arg(command)
        .arg(path)
        .output()
        .unwrap();
    let mut value: serde_json::Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("`allium {command} {}` printed no JSON: {e}", path.display()));
    value.as_object_mut().unwrap().remove("diagnostics");
    value
}

#[test]
fn the_library_model_is_what_allium_model_prints() {
    for path in specs() {
        let source = std::fs::read_to_string(&path).unwrap();
        let parsed = allium_parser::parse(&source);
        let library =
            serde_json::to_value(allium_parser::extract_domain_model(&parsed.module, &source)).unwrap();
        assert_eq!(library, from_binary("model", &path), "{}", path.display());
    }
}

#[test]
fn the_library_plan_is_what_allium_plan_prints() {
    for path in specs() {
        let source = std::fs::read_to_string(&path).unwrap();
        let parsed = allium_parser::parse(&source);
        let library =
            serde_json::to_value(allium_parser::generate_test_plan(&parsed.module, &source)).unwrap();
        assert_eq!(library, from_binary("plan", &path), "{}", path.display());
    }
}
