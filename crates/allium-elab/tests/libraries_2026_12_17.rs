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
        // Libraries of the race gallery, written in the surface of 2026-12-18 (commas between effects,
        // `asserts`): read in it until they are migrated.
        match allium_surface::parser::reading_surface_of(allium_surface::parser::COMMA_SURFACE, || allium_surface::parse(&text)) {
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

/// Every library among the tool's fixtures (`allium-pkg/tests/fixtures/library*`) that reads
/// passes the scoping checks, each directory checked as one set of libraries (SC-6: the checks
/// run where libraries are loaded, so a fixture that broke them would stop every spec run on it).
/// A file that does not parse cannot be loaded at all, and is left to the tests that read it.
#[test]
fn every_tool_fixture_library_passes_the_scoping_checks() {
    let root = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures"));
    let mut failures = Vec::new();
    let mut dirs: Vec<_> = std::fs::read_dir(root).unwrap().map(|e| e.unwrap().path()).filter(|d| d.file_name().unwrap().to_string_lossy().starts_with("library")).collect();
    dirs.sort();
    for set in dirs {
        let mut libs = Vec::new();
        for entry in std::fs::read_dir(&set).unwrap() {
            let d = entry.unwrap().path();
            let name = d.file_name().unwrap().to_string_lossy().to_string();
            let Ok(text) = std::fs::read_to_string(d.join(format!("{name}.allium"))) else { continue };
            if let Ok(spec) = allium_surface::parse(&text) {
                libs.push(LibraryFile { path: format!("{}/{name}/{name}.allium", set.file_name().unwrap().to_string_lossy()), spec });
            }
        }
        failures.extend(allium_elab::check_libraries(&libs).iter().map(|e| e.to_string()));
    }
    assert!(failures.is_empty(), "{} problem(s):\n{}", failures.len(), failures.join("\n"));
}

/// Why: the checks run where a spec's libraries are loaded (SC-6 wiring), not only when asked:
/// a library breaking S-9 stops the composition, naming its file; excluding the name first
/// composes as before.
#[test]
fn a_library_breaking_a_scoping_rule_stops_the_spec_that_loads_it() {
    let spec = allium_surface::parse("component C\n  state n : Natural := 0\nend\n").unwrap();
    let bad = lib("counter/counter.allium", "library counter\n\ncomponent Counter\n  state count : Natural := 0\nend\n");
    let es: Vec<String> = allium_elab::compose::compose(&spec, &[bad]).err().unwrap_or_default().iter().map(|e| e.to_string()).collect();
    assert!(es.iter().any(|e| e.contains("in library file `counter/counter.allium`") && e.contains("`count` is a core name")), "{es:?}");
    let good = lib("counter/counter.allium", "library counter\n\nimport core exclude [count]\n\ncomponent Counter\n  state count : Natural := 0\nend\n");
    let es: Vec<String> = allium_elab::compose::compose(&spec, &[good]).err().unwrap_or_default().iter().map(|e| e.to_string()).collect();
    assert!(!es.iter().any(|e| e.contains("in library file")), "{es:?}");
}

/// Why: a `match` inside a guard binds in its arms (`some(k) -> o == k`); the guard check read the
/// arm's pattern as a comparison with an unknown `k` (Kafka's `assigned`, library 2026-12-14).
#[test]
fn a_match_in_a_guard_binds_in_its_arms() {
    let ok = lib("m/m.allium", "library m\n\ncomponent M\n  state last : Natural? := none\n  state n : Natural := 0\n  action step\n    () -> when match last\n                 some(k) -> n == k\n                 none -> true\n               end\n          then n := n + 1\n          end\n  end\nend\n");
    let es: Vec<String> = allium_elab::check_libraries(&[ok]).iter().map(|e| e.to_string()).collect();
    assert!(es.is_empty(), "{es:?}");
}
