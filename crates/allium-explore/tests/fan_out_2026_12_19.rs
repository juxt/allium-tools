//! A fan-out from one publisher to three subscribers over separate links (night plan
//! 2026-12-18, item 8; to judge "a handler is one atomic step", decided 2026-12-18). Four
//! designs: the publisher's handler sends to all three in one step (`atomic`) or one per step
//! (`stepped`), over perfect core queues or the lossy connection `RoughQueue` (working name).
//! The publisher is placed on a machine that can crash, and nothing restarts it (network 6).
//!
//! `FAN_OUT=atomic|stepped FAN_OUT_LINKS=perfect|rough cargo test -p allium-explore --test
//! fan_out_2026_12_19 print -- --nocapture` prints a design's ledger.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const SPEC: &str = include_str!("fixtures/2026-12-19/fan-out.allium");
const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");

/// `connection` from the queues fixture; `network` 6 (a crash stops a component).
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

const STEPPED: &str = "  action publish
    m -> when stage(m) == 0
         then to-a.send(for-a(m))
              stage(m) := 1
         end
  end

  action forward-b
    m -> when stage(m) == 1
         then to-b.send(for-b(m))
              stage(m) := 2
         end
  end

  action forward-c
    m -> when stage(m) == 2
         then to-c.send(for-c(m))
              stage(m) := 3
         end
  end
";

const ATOMIC: &str = "  action publish
    m -> when stage(m) == 0
         then to-a.send(for-a(m))
              to-b.send(for-b(m))
              to-c.send(for-c(m))
              stage(m) := 3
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
        for t in ["ForA", "ForB", "ForC"] {
            let from = format!("queue({t}, capacity := bounded(2))");
            assert!(s.contains(&from));
            s = s.replace(&from, &format!("RoughQueue({t}, capacity := 1)"));
        }
    }
    s
}

fn ledger(handler: &str, links: &str) -> String {
    let mut scope = Scope { state_cap: 20_000_000, ..Scope::default() };
    scope.jobs = Some(6);
    let options = Options { scope, imports: Some(loaded()), ..Options::default() };
    let req = Request { scope: Some("small".into()), ..Request::default() };
    run_with(&design(handler, links), &options, &req).map(|l| l.human()).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The summary line of a claim, its words single-spaced.
fn verdict(l: &str, claim: &str) -> String {
    let summary = l.split("== full detail ==").next().unwrap();
    summary.lines().find(|x| x.starts_with(&format!("{claim} "))).unwrap_or_else(|| panic!("no `{claim}` in\n{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn print() {
    let Ok(handler) = std::env::var("FAN_OUT") else { return };
    let links = std::env::var("FAN_OUT_LINKS").unwrap_or_else(|_| "perfect".into());
    println!("{}", ledger(&handler, &links));
}

/// One atomic step: the publisher never leaves a message sent to some links and not others.
/// What the first subscriber hears was sent to the other two, whatever the links do.
#[test]
fn atomic_fan_out_sends_to_every_link_or_none() {
    for links in ["perfect", "rough"] {
        let l = ledger("atomic", links);
        assert!(verdict(&l, "heard-by-one-sent-to-all").contains("no violation within"), "{links}\n{l}");
    }
}

/// One send per step: a crash part-way leaves a message on one link only, for ever; and even
/// without a crash, a subscriber hears a message before it is sent to the others.
#[test]
fn stepped_fan_out_can_stop_part_way() {
    let l = ledger("stepped", "perfect");
    assert!(verdict(&l, "heard-by-one-sent-to-all").starts_with("heard-by-one-sent-to-all fails"), "{l}");
    // The crash part-way: the message waits on two links for ever (a run ending in a loop).
    assert!(verdict(&l, "reaches-every-link: frame advances").starts_with("reaches-every-link: frame advances fails (model): a run ending in a loop 2"), "{l}");
    // One atomic step never stops part-way.
    let a = ledger("atomic", "perfect");
    assert!(verdict(&a, "reaches-every-link: frame advances").contains("no violation within"), "{a}");
}
