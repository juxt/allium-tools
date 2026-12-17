//! The scoping rules hold for a library file as for any file (scoping stock-take SC-6): a library
//! is checked against S-1 to S-9 where it is loaded, each error naming the library's file.

use allium_elab::compose::LibraryFile;

fn lib(path: &str, text: &str) -> LibraryFile {
    LibraryFile { path: path.into(), spec: allium_surface::parse(text).unwrap_or_else(|e| panic!("{path}: {e:?}")) }
}

/// Why: a library declaring a core name without excluding it (S-9) loaded silently; it is an
/// error naming the library's file and line, and excluding the name first is accepted.
#[test]
fn a_library_breaking_a_scoping_rule_is_an_error_naming_its_file() {
    let bad = lib("counter/counter.allium", "library counter\n\ncomponent Counter\n  state count : Natural := 0\nend\n");
    let es: Vec<String> = allium_elab::check_libraries(&[bad]).iter().map(|e| e.to_string()).collect();
    assert!(es.iter().any(|e| e.starts_with("4:") && e.contains("in library file `counter/counter.allium`") && e.contains("`count` is a core name")), "{es:?}");
    let good = lib("counter/counter.allium", "library counter\n\nimport core exclude [count]\n\ncomponent Counter\n  state count : Natural := 0\nend\n");
    assert_eq!(allium_elab::check_libraries(&[good]).len(), 0);
}

/// Every library the allium-rnd race gallery publishes reads and passes the scoping checks
/// (scoping stock-take SC-6 (b)), but the one waiting on a decision.
#[test]
fn every_race_gallery_library_passes_the_scoping_checks() {
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../allium-rnd/frontier/race-gallery/library"));
    if !dir.exists() {
        return;
    }
    let mut libs = Vec::new();
    let mut parse_errors = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let file = d.join(format!("{name}.allium"));
        let Ok(text) = std::fs::read_to_string(&file) else { continue };
        match allium_surface::parse(&text) {
            Ok(spec) => libs.push(LibraryFile { path: format!("{name}/{name}.allium"), spec }),
            Err(es) => parse_errors.push(format!("{name}: {}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; "))),
        }
    }
    let es: Vec<String> = allium_elab::check_libraries(&libs).iter().map(|e| e.to_string()).collect();
    assert!(es.is_empty(), "scoping:\n{}", es.join("\n"));
    // One library waits on a decision: `isolation`'s `reads-own-writes` uses placeholders as
    // operands (`|> <placeholder: last> == ...`, scoping stock-take SC-15, D-10). Every other one
    // reads; when `isolation` does, this list empties and the test says so.
    let waiting: Vec<&String> = parse_errors.iter().filter(|e| !e.starts_with("isolation: ")).collect();
    assert!(waiting.is_empty(), "parse:\n{}", parse_errors.join("\n"));
    assert_eq!(parse_errors.len(), 1, "`isolation` reads now: drop it from the waiting list");
}
