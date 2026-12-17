//! `library NAME` and `import LIBRARY refer NAME [as LOCAL], ...` (provisional, 2026-12-11):
//! versions never appear in a spec; they live in the manifest and the lock file.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, print};

const HEADER: &str = "library kafka-3-7-1
import log refer [DurableLog]
import store refer [VolatileStore as Volatile, DurableStore]

component Kafka-3-7-1 satisfies DurableLog
end
";

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

#[test]
fn a_library_line_without_a_version_and_imports_parse() {
    let spec = parse(HEADER).unwrap();
    let Item::Library(l) = &spec.items[0] else { panic!("library first") };
    assert_eq!((l.name.text.as_str(), l.version), ("kafka-3-7-1", None));
    let Item::Import(i) = &spec.items[1] else { panic!("an import") };
    assert_eq!(i.library.text, "log");
    assert_eq!(i.names.len(), 1);
    assert_eq!(i.names[0].name.text, "DurableLog");
    assert!(i.names[0].local.is_none());
    let Item::Import(i) = &spec.items[2] else { panic!("an import") };
    let names: Vec<(&str, &str)> = i.names.iter().map(|r| (r.name.text.as_str(), r.local_name().text.as_str())).collect();
    assert_eq!(names, [("VolatileStore", "Volatile"), ("DurableStore", "DurableStore")]);
}

#[test]
fn imports_print_together_and_round_trip() {
    let spec = parse(HEADER).unwrap();
    let printed = print(&spec);
    assert!(
        printed.starts_with("library kafka-3-7-1\nimport log refer [DurableLog]\nimport store refer [VolatileStore as Volatile, DurableStore]\n\ncomponent"),
        "{printed}"
    );
    assert_eq!(parse(&printed).unwrap(), spec);
}

#[test]
fn the_earlier_library_line_with_a_version_still_reads() {
    let spec = parse("library log version 1\n").unwrap();
    let Item::Library(l) = &spec.items[0] else { panic!() };
    assert_eq!(l.version, Some(1));
}

#[test]
fn an_import_without_refer_says_what_is_missing() {
    assert_eq!(
        errors("import log DurableLog\ncontract C\nend\n"),
        ["1:12: expected `refer` and the names to take from library `log`, found `DurableLog`"]
    );
}

#[test]
fn an_import_with_a_dangling_comma_or_as() {
    assert_eq!(
        errors("import log refer [DurableLog,\ncontract C\nend\n"),
        ["2:1: expected a name to take from library `log`, found `contract`"]
    );
    assert_eq!(
        errors("import log refer [DurableLog as\ncontract C\nend\n"),
        ["2:1: expected a local name after `DurableLog as`, found `contract`"]
    );
}

#[test]
fn import_and_library_stay_usable_as_ordinary_names() {
    // Contextual words: only at the top level, followed by a name, do they start a declaration.
    let spec = parse("component C\n  state import(x : X)\n  state library\nend\n").unwrap();
    assert_eq!(spec.items.len(), 1);
}
