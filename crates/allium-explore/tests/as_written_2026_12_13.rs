//! The race-gallery specimens, the showcase ledger, the knowledge demo and the version-4 libraries
//! exactly as allium-rnd wrote them (copied 2026-12-13, no edits: `fixtures/as-written-2026-12-13`,
//! `allium-pkg/tests/fixtures/library-2026-12-13`), read through the parser, the package imports,
//! composition and elaboration. Each file's furthest stage is pinned, so a regression shows, and so
//! does progress (a file that gets further fails its pin until the pin is raised).
//!
//! `cargo test -p allium-explore --test as_written_2026_12_13 -- --nocapture` prints, per file, the
//! furthest stage and the first error stopping it.

use allium_elab::compose::{compose, LibraryFile};
use allium_explore::imports;
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use allium_surface::parse_with_recovery;
use std::path::{Path, PathBuf};

const SPECIMENS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/as-written-2026-12-13");

/// The specimens' directory: the fixtures, or `AS_WRITTEN_DIR` (a scratch copy, to see what a
/// specimen meets past its first stop; the pins are checked only against the fixtures).
fn specimens_dir() -> String {
    std::env::var("AS_WRITTEN_DIR").unwrap_or_else(|_| SPECIMENS.to_string())
}
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-13");

/// How far a file gets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Stage {
    /// The parser refuses it.
    Unparsed,
    /// It parses; its imports do not resolve, or composing it fails.
    Parsed,
    /// It parses and its imports resolve (a library: as the only stage after parsing).
    Resolved,
    /// Every point of its design space is composed and elaborated.
    Elaborated,
}

/// Every library, read from its directory as a package would provide it (no lock, no cache: the
/// fixture directory is the one version of each).
fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

/// The furthest stage `src` reaches as a spec, and the first error stopping it.
fn spec_stage(src: &str, loaded: &Loaded) -> (Stage, Option<String>) {
    let parsed = parse_with_recovery(src);
    if let Some(e) = parsed.errors.first() {
        if std::env::var("ALL_ERRORS").is_ok() {
            for e in &parsed.errors {
                println!("      | {e}");
            }
        }
        return (Stage::Unparsed, Some(e.to_string()));
    }
    let mut spec = parsed.spec;
    // A spec with no imports is run as with `--library`, given the libraries declaring a component
    // or contract it names and does not declare itself, with the libraries they use
    // (as the specimens written before imports were run); a spec with imports, through them.
    let has_imports = spec.items.iter().any(|i| matches!(i, allium_surface::ast::Item::Import(_)));
    let libs: Vec<LibraryFile> = if has_imports {
        match imports::resolve(&mut spec, Some(loaded)) {
            Ok(l) => l,
            Err(e) => return (Stage::Parsed, e.into_iter().next()),
        }
    } else {
        match given_libraries(&spec, src, loaded) {
            Ok(l) => l,
            Err(e) => return (Stage::Parsed, Some(e)),
        }
    };
    let comps = match compose(&spec, &libs) {
        Ok(c) => c,
        Err(e) => return (Stage::Resolved, e.first().map(|e| e.to_string())),
    };
    for c in &comps {
        if let Err(e) = allium_elab::elaborate_composition(c) {
            return (Stage::Resolved, e.first().map(|e| format!("{e} (with {})", c.choice_text())));
        }
    }
    (Stage::Elaborated, None)
}

/// The libraries a spec without imports is given (see [`spec_stage`]).
fn given_libraries(spec: &allium_surface::ast::Spec, src: &str, loaded: &Loaded) -> Result<Vec<LibraryFile>, String> {
    let own: Vec<String> = spec.items.iter().flat_map(declared_names).collect();
    let code: String = src.lines().map(|l| l.split_once("--").map_or(l, |(c, _)| c)).collect::<Vec<_>>().join("\n");
    let words: std::collections::HashSet<&str> = code.split(|c: char| !(c.is_alphanumeric() || c == '-')).collect();
    let mut wanted: Vec<String> = Vec::new();
    let mut parsed = Vec::new();
    for l in &loaded.libraries {
        let s = allium_surface::parse(&l.text).map_err(|e| format!("library `{}` does not read: {}", l.name, e[0]))?;
        let named = s.items.iter().any(|i| {
            matches!(i, allium_surface::ast::Item::Component(c) if words.contains(c.name.text.as_str()) && !own.contains(&c.name.text))
        });
        if named {
            wanted.push(l.name.clone());
        }
        parsed.push((l.name.clone(), s));
    }
    let mut i = 0;
    while i < wanted.len() {
        for u in &loaded.get(&wanted[i]).unwrap().uses {
            if !wanted.contains(u) {
                wanted.push(u.clone());
            }
        }
        i += 1;
    }
    // The version comes from the manifest, as `--library` reads it.
    Ok(parsed
        .into_iter()
        .filter(|(n, _)| wanted.contains(n))
        .map(|(n, mut spec)| {
            let version = loaded.get(&n).unwrap().version;
            for item in spec.items.iter_mut() {
                if let allium_surface::ast::Item::Library(l) = item {
                    l.version = Some(version);
                }
            }
            LibraryFile { path: format!("{n}.allium (library {n}, version {version})"), spec }
        })
        .collect())
}

/// A library parses, and its own imports resolve when a spec imports it.
fn library_stage(name: &str, loaded: &Loaded) -> (Stage, Option<String>) {
    let lib = loaded.get(name).unwrap();
    let parsed = parse_with_recovery(&lib.text);
    if let Some(e) = parsed.errors.first() {
        return (Stage::Unparsed, Some(e.to_string()));
    }
    // A spec importing the library's first declared name reaches the library and, through it,
    // every library it imports.
    let first = parsed.spec.items.iter().find_map(declared_name);
    let Some(first) = first else { return (Stage::Parsed, Some("declares nothing to import".into())) };
    let mut importer = allium_surface::parse(&format!("import {name} refer [{first}]\n")).unwrap();
    match imports::resolve(&mut importer, Some(loaded)) {
        Ok(_) => (Stage::Resolved, None),
        Err(e) => (Stage::Parsed, e.into_iter().next()),
    }
}

fn declared_name(i: &allium_surface::ast::Item) -> Option<String> {
    declared_names(i).into_iter().next()
}

/// The names a top-level item declares (a sum's constructors left out).
fn declared_names(i: &allium_surface::ast::Item) -> Vec<String> {
    use allium_surface::ast::{Item, Member};
    match i {
        Item::Component(c) => vec![c.name.text.clone()],
        Item::Member(Member::Type(t)) => vec![t.name.text.clone()],
        Item::Member(Member::Dimension(d)) => vec![d.name.text.clone()],
        Item::Member(Member::Given(g)) => vec![g.name.text.clone()],
        Item::Member(Member::Definition(d)) => vec![d.name.text.clone()],
        _ => vec![],
    }
}

fn specimen_files() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(specimens_dir()).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|x| x == "allium")).collect();
    v.sort();
    v
}

fn file_name(p: &Path) -> String {
    p.file_name().unwrap().to_string_lossy().to_string()
}

/// Every file with the stage it reaches.
fn survey() -> Vec<(String, Stage, Option<String>)> {
    let loaded = loaded();
    let mut out = Vec::new();
    for p in specimen_files() {
        if std::env::var("ALL_ERRORS").is_ok() {
            println!("## {}", file_name(&p));
        }
        let (s, e) = spec_stage(&std::fs::read_to_string(&p).unwrap(), &loaded);
        out.push((file_name(&p), s, e));
    }
    for l in &loaded.libraries {
        let (s, e) = library_stage(&l.name, &loaded);
        out.push((format!("library {}", l.name), s, e));
    }
    for (name, stage, err) in &out {
        println!("{name}: {stage:?}{}", err.as_ref().map(|e| format!("\n    {e}")).unwrap_or_default());
    }
    out
}

/// The furthest stage each file reaches today, as written. Raise a pin when a file gets further.
/// Every stop is a language question or a specimen written before a later decision or library
/// version (listed in allium-rnd frontier/increments/provisional-names.md, 2026-12-13).
const PINS: &[(&str, Stage)] = &[
    // `Kafka-3-7-1 needs offset-reset`: written for kafka-3-7-1 version 3; version 4 adds two settings.
    ("01-lost-update.allium", Stage::Resolved),
    // `import <placeholder: ...>`: no form imports a sibling file that is not a library (F2-01).
    ("02-write-skew.allium", Stage::Unparsed),
    ("03-phantom.allium", Stage::Unparsed),
    ("04-timeout-late-reply.allium", Stage::Resolved),
    ("05-partial-failure-saga.allium", Stage::Resolved),
    // A placeholder in place of a header parameter.
    ("06-reordering.allium", Stage::Unparsed),
    // `Queue` used without `import queue refer Queue`.
    ("07-stale-reads.allium", Stage::Parsed),
    ("08-clock-skew-lww.allium", Stage::Parsed),
    ("09-lease-fencing.allium", Stage::Parsed),
    ("10-split-brain.allium", Stage::Parsed),
    // A placeholder in place of an action's name.
    ("11-back-pressure.allium", Stage::Unparsed),
    ("12-stall.allium", Stage::Parsed),
    ("13-retry-storm.allium", Stage::Parsed),
    ("Ledger.allium", Stage::Resolved),
    // A parameter typed by a component (`source : OurKafka`), not a contract (PRIN-1).
    ("knowledge-demo.allium", Stage::Resolved),
    // A deployment with no composition: read in the call form, whose header types are contracts and sums.
    ("p1-otp-alphabet.allium", Stage::Resolved),
    // A parameter typed by the queue component (`Queue(DeskName, capacity: _, full: _)`), not an end.
    ("p2-fair-choice.allium", Stage::Resolved),
    ("library buffer", Stage::Resolved),
    ("library channel", Stage::Resolved),
    ("library endpoint", Stage::Resolved),
    ("library failure-detector", Stage::Resolved),
    ("library isolation", Stage::Resolved),
    ("library kafka-3-7-1", Stage::Resolved),
    ("library kafka-producer-0-10-2", Stage::Resolved),
    ("library kafka-producer-0-11-0", Stage::Resolved),
    ("library lease", Stage::Resolved),
    ("library log", Stage::Resolved),
    ("library network", Stage::Resolved),
    ("library postgres-9-0", Stage::Resolved),
    ("library postgres-9-1", Stage::Resolved),
    ("library queue", Stage::Resolved),
    ("library store", Stage::Resolved),
    ("library time", Stage::Resolved),
];

/// The files the parser reads since 2026-12-13 (each refused before): they parse, whatever
/// stops them later.
const NEWLY_PARSING: &[&str] = &[
    "05-partial-failure-saga.allium",
    "07-stale-reads.allium",
    "08-clock-skew-lww.allium",
    "09-lease-fencing.allium",
    "10-split-brain.allium",
    "12-stall.allium",
    "13-retry-storm.allium",
    "Ledger.allium",
    "knowledge-demo.allium",
    "p1-otp-alphabet.allium",
    "p2-fair-choice.allium",
];

/// These files were written on 2026-12-13 and are read in that day's surface (`deploy` and
/// `emitted(...)` were withdrawn on 2026-12-14).
fn as_of_their_date<R>(f: impl FnOnce() -> R) -> R {
    allium_surface::parser::reading_surface_of(20261213, f)
}

#[test]
fn each_newly_parsing_file_parses() {
    as_of_their_date(each_newly_parsing_file_parses_now)
}

fn each_newly_parsing_file_parses_now() {
    for name in NEWLY_PARSING {
        let src = std::fs::read_to_string(Path::new(SPECIMENS).join(name)).unwrap();
        let errors: Vec<String> = parse_with_recovery(&src).errors.iter().map(|e| e.to_string()).collect();
        assert!(errors.is_empty(), "{name}: {errors:?}");
    }
    // And every library, version 4.
    for l in &loaded().libraries {
        let errors: Vec<String> = parse_with_recovery(&l.text).errors.iter().map(|e| e.to_string()).collect();
        assert!(errors.is_empty(), "library {}: {errors:?}", l.name);
    }
}

#[test]
fn each_file_reaches_its_pinned_stage() {
    let got = as_of_their_date(survey);
    if std::env::var("AS_WRITTEN_DIR").is_ok() {
        return; // a scratch copy: printed, not pinned
    }
    let mut wrong = Vec::new();
    assert_eq!(got.len(), PINS.len(), "a file without a pin");
    for (name, want) in PINS {
        let (_, stage, err) = got.iter().find(|(n, _, _)| n == name).unwrap_or_else(|| panic!("no file {name}"));
        if stage != want {
            wrong.push(format!("{name}: pinned {want:?}, reached {stage:?} ({})", err.as_deref().unwrap_or("no error")));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

// ---- What the newly read forms do in a run -----------------------------------------------------

fn ledger(src: &str) -> allium_explore::ledger::Ledger {
    use allium_explore::instance::Scope;
    use allium_explore::ledger::{run, Options};
    let opts = Options { scope: Scope { steps: 3, numbers: 1, ..Scope::default() }, ..Options::default() };
    as_of_their_date(|| run(src, &opts)).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &allium_explore::ledger::Ledger, claim: &str) -> allium_explore::ledger::CellVerdict {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}"));
    e.cells[0].clone()
}

#[test]
fn a_balance_carried_by_integer_goes_below_zero_in_a_run() {
    let src = "component C
  type Currency
  dimension Balance(ccy : Currency) of Integer
  given home : Currency
  state bal : Balance(home) := 0
  state n : Natural := 0
  action spend
    () -> when n < 2
          then bal := bal - 1, n := n + 1
          end
  end
  guarantee at-most-one-below : bal + 1 >= 0
end
";
    let l = ledger(src);
    let v = verdict(&l, "at-most-one-below");
    assert_eq!(v.word, allium_explore::ledger::Word::Fails, "{}", l.human());
    assert_eq!(v.trace.as_ref().map(|t| t.len), Some(2), "{}", l.human());
}

#[test]
fn a_definition_matching_on_a_truth_value_runs() {
    let src = "component C
  type Colour = red | green
  flip(b : Boolean) : Colour =
    match b
      true  -> red
      false -> green
    end
  state n : Natural := 0
  state c : Colour := green
  action step
    () -> when n < 2
          then c := flip(n == 0), n := n + 1
          end
  end
  guarantee red-only-after-the-first : c == red implies n == 1
end
";
    let l = ledger(src);
    assert_ne!(verdict(&l, "red-only-after-the-first").word, allium_explore::ledger::Word::Fails, "{}", l.human());
}

#[test]
fn a_given_fact_narrows_the_instances() {
    let src = "component C
  type Colour = red | green
  given paint : Colour
  given painted-red : Colour |> all(c -> c == paint implies c == red)
  state n : Natural := 0
  action step
    () -> when n < 1
          then n := n + 1
          end
  end
  guarantee red : paint == red
end
";
    let l = ledger(src);
    // Of the two paints, only red is explored: the fact holds in every instance.
    assert_ne!(verdict(&l, "red").word, allium_explore::ledger::Word::Fails, "{}", l.human());
    assert!(l.human().contains("as written: 1 instances"), "{}", l.human());
}

/// A library provider whose model runs is written over its library's world (`Paint`) and the
/// types of the contract it satisfies (`Slot`), as Kafka 3.7.1 version 4 is over `Acks`, `Group`
/// and `OrderedLog`'s `Partition`, `Record` and `Consumer`.
const SHELF: &str = "library shelf
import core exclude [count]

type Paint = matt | gloss

contract Shelf
  type Slot
  on put : Natural
end

component PaintedShelf(paint : Paint) satisfies Shelf
  state used(s : Slot) : Boolean := false
  state count : Natural := 0
  on put
    _ -> count := count + 1
  end
  guarantee counted : count <= 5
  action wears
    s -> when used(s) == false, paint == matt
         then used(s) := true
         end
  end
end
";

const ROOM: &str = "component Filler(shelf : Shelf)
  state done : Boolean := false
  action fill
    () -> when done == false
          then done := true, shelf.put(1)
          end
  end
  guarantee once : done == true or done == false
end

component Room(shelf : Shelf)
  f = Filler(shelf := shelf)
end

deploy
  room = Room(shelf := PaintedShelf(paint := matt | gloss))
end
";

#[test]
fn a_running_provider_sees_its_library_and_contract_types() {
    use allium_explore::instance::Scope;
    use allium_explore::ledger::{run, LibrarySource, Options};
    let opts = Options {
        scope: Scope { steps: 3, numbers: 1, ..Scope::default() },
        libraries: vec![LibrarySource { name: "shelf.allium".into(), text: SHELF.into() }],
        ..Options::default()
    };
    let l = as_of_their_date(|| run(ROOM, &opts)).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    assert!(h.contains("declared by the providers whose models run, one each however many instances run: `Paint`"), "{h}");
    assert!(h.contains("shelf.wears(s)"), "{h}");
}
