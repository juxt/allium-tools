//! The fan-out with acknowledgements (DECISIONS 2026-12-19, B6): subscribers acknowledge, the
//! publisher sends again once while an acknowledgement is missing, then records the message as
//! missing there, so "every subscriber hears it, or the publisher knows it did not" is a bounded
//! response in the publisher's own order. Four designs: one atomic send to both or one send per
//! step, over perfect core queues or the lossy connection `RoughQueue` (the lossy form on
//! `v4-open`; probability odds are not readable in today's surface). The publisher can crash, and
//! nothing restarts it.
//!
//! `FAN_OUT_ACKS=atomic|stepped FAN_OUT_ACKS_LINKS=perfect|rough cargo test -p allium-explore
//! --test fan_out_acks_2026_12_19 print -- --nocapture` prints a design's ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-19/fan-out-acks.allium");
const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for (dir, name) in [("library-2026-12-18-queues", "connection"), ("library-2026-12-18", "network")] {
        let d = PathBuf::from(FIXTURES).join(dir).join(name);
        let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(d.join("allium.library")).unwrap()).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    Loaded { project: PathBuf::from(FIXTURES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

const ATOMIC: &str = "  action publish
    m -> when stage(m) == 0
         then to-a.send(for-a(m))
              to-b.send(for-b(m))
              tries-a(m) := 1
              tries-b(m) := 1
              stage(m) := 2
         end
  end
";

const STEPPED: &str = "  action publish
    m -> when stage(m) == 0
         then to-a.send(for-a(m))
              tries-a(m) := 1
              stage(m) := 1
         end
  end

  action publish-b
    m -> when stage(m) == 1
         then to-b.send(for-b(m))
              tries-b(m) := 1
              stage(m) := 2
         end
  end
";

fn design(handler: &str, links: &str) -> String {
    let mut s = SPEC.to_string();
    if handler == "stepped" {
        assert!(s.contains(ATOMIC));
        s = s.replace(ATOMIC, STEPPED);
    }
    if links == "rough" {
        for (q, t) in [("link-a", "ForA"), ("link-b", "ForB"), ("back-a", "AckA"), ("back-b", "AckB")] {
            let from = format!("{q} := queue({t}, capacity := bounded(2))");
            assert!(s.contains(&from), "{from}");
            s = s.replace(&from, &format!("{q} := RoughQueue({t}, capacity := 1)"));
        }
    }
    s
}

fn ledger(handler: &str, links: &str) -> Ledger {
    let mut scope = Scope { state_cap: 5_000_000, ..Scope::default() };
    scope.jobs = Some(4);
    let opts = Options { scope, imports: Some(loaded()), ..Options::default() };
    run_with(&design(handler, links), &opts, &Request { scope: Some("small".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn word(l: &Ledger, claim: &str) -> (Word, Option<usize>) {
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human()));
    (e.cells[0].word, e.cells[0].trace.as_ref().map(|t| t.len))
}

#[test]
fn print() {
    let Ok(h) = std::env::var("FAN_OUT_ACKS") else { return };
    let links = std::env::var("FAN_OUT_ACKS_LINKS").unwrap_or_else(|_| "perfect".into());
    println!("{}", ledger(&h, &links).human());
}

/// Without a crash: the publisher keeps its events coming until every message is acknowledged or
/// recorded as missing, so nothing waits for ever.
fn without_crash(src: &str) -> String {
    let s = src
        .replace("  satisfies Crashable\n", "")
        .replace("\n  on crash\n    () -> ()\n  end\n", "\n")
        .replace("\n                |> fails-with(host)", "")
        .replace("import network refer [Site, Host, CrashingHost, Crashable, fails-with]\n", "")
        .replace("  report : Queue(Missing),\n  host   : Host)", "  report : Queue(Missing))")
        .replace("given site : Site\n\ndef machine = CrashingHost(site)\n\n", "")
        .replace("  report := queue(Missing, capacity := unbounded),\n  host   := machine)", "  report := queue(Missing, capacity := unbounded))");
    assert!(!s.contains("Crashable") && !s.contains("host") && !s.contains("machine"), "{s}");
    s
}

/// Over perfect links, atomic or stepped: each subscriber hears the message, or the publisher
/// records it as missing, within six of its own events about that subscriber. What the bound
/// leans on is that the publisher's events keep coming; the only run where they stop is a crash
/// of its machine, and the tool shows it.
#[test]
fn every_subscriber_hears_it_or_the_publisher_knows_over_perfect_links() {
    for h in ["atomic", "stepped"] {
        let l = ledger(h, "perfect");
        for c in ["a-heard-or-known", "b-heard-or-known"] {
            assert_eq!(word(&l, c).0, Word::NoViolationWithin, "{h} {c}\n{}", l.human());
            let e = l.entries.iter().find(|e| e.name == format!("{c}: frame advances")).unwrap();
            assert_eq!(e.cells[0].word, Word::FailsLoop, "{h} {c}\n{}", l.human());
            assert!(e.cells[0].fails_under.iter().any(|f| f.contains("machine.crashes")), "{h} {c}: {:?}", e.cells[0].fails_under);
        }
    }
}

/// With nothing to stop the publisher, no run is found in which the promise waits for ever.
#[test]
fn without_a_crash_nothing_waits_for_ever() {
    let mut scope = Scope { state_cap: 5_000_000, ..Scope::default() };
    scope.jobs = Some(4);
    let opts = Options { scope, imports: Some(loaded()), ..Options::default() };
    for h in ["atomic", "stepped"] {
        let src = without_crash(&design(h, "perfect"));
        let l = run_with(&src, &opts, &Request { scope: Some("small".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")));
        for c in ["a-heard-or-known", "b-heard-or-known"] {
            assert_eq!(word(&l, c).0, Word::NoViolationWithin, "{h} {c}\n{}", l.human());
        }
        // No run ending in a loop: within ten steps none is found, and the search cannot close one
        // (the subscribers' counters keep changing), so it says inconclusive, never fails.
        for c in ["a-heard-or-known: frame advances", "b-heard-or-known: frame advances"] {
            assert_eq!(word(&l, c).0, Word::Inconclusive, "{h} {c}\n{}", l.human());
        }
    }
}
