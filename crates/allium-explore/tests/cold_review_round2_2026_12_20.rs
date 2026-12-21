//! The report fixes from the second cold reading of specimen 14 (allium-rnd
//! `frontier/cold-review-14-2026-12-20/`: reviewer.md, auditor.md, sre.md), each on 14 under the
//! model of time at `fast`: (a) a triggered claim whose bound no run reached says so; (b) a claim
//! written `Q or R` reads as `not Q implies R`, so it gets the same assumptions; (c) every library
//! reached is listed with its version, with a manifest that asks for another; (d) "by its proof"
//! only where a proof uses it; (e) a link reads as taking part through its queues; (f) a re-check
//! not made says nothing was searched for; (g) a trace step reads as what happened; (h) the
//! monitoring list is ranked and says what a breach voids.

use allium_explore::ledger::{run_with, Options, Request};
use std::sync::OnceLock;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");

fn loaded() -> allium_pkg::Loaded {
    use allium_pkg::formats::LibraryManifest;
    use allium_pkg::{Loaded, LoadedLibrary};
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: std::path::PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

/// 14's report at `fast`, once for every test here.
fn report() -> &'static str {
    static R: OnceLock<String> = OnceLock::new();
    R.get_or_init(|| {
        let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium")).unwrap();
        let mut scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..allium_explore::instance::Scope::default() };
        scope.jobs = Some(4);
        let options = Options { scope, imports: Some(loaded()), ..Options::default() };
        run_with(&src, &options, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n"))).human()
    })
}

fn summary_line(claim: &str) -> String {
    let h = report();
    h.lines().find(|l| l.split_whitespace().next() == Some(claim)).unwrap_or_else(|| panic!("no {claim}\n{h}")).split_whitespace().collect::<Vec<_>>().join(" ")
}

fn watch() -> &'static str {
    let h = report();
    let a = h.find("worth monitoring in production").expect("no monitoring list");
    let b = h[a..].find("\n\n").map(|b| a + b).unwrap_or(h.len());
    &h[a..b]
}

#[test]
fn a_triggered_claim_whose_bound_no_run_reached_says_so() {
    // "unknown within" since V1 (2026-12-21): at the quick scope a reading above the numbers (up to
    // 1) is stuck in its queue, so the search is cut, and says so.
    assert_eq!(summary_line("brought-back-or-escalated"), "brought-back-or-escalated unknown within, triggered, but no run reached its bound of 24 (count reached 0) -");
}

#[test]
fn a_claim_written_with_or_gets_the_assumptions_one_written_with_implies_gets() {
    let w = watch();
    assert!(w.contains("the frame of `brought-back-or-escalated` advances"), "{w}");
    assert!(w.contains("the frame of `deletion-confirmed-or-escalated` advances"), "{w}");
    assert!(w.contains("the frame of `domestic-copies-deleted-within-24-hours` advances"), "{w}");
}

#[test]
fn every_library_reached_is_listed_with_its_version() {
    let h = report();
    assert!(h.contains("- library versions run: kafka-3-7-1 8, log 4, network 7, store 5 (store 5's manifest asks for network 4 or later, and this run composes it with network 7"), "{h}");
}

#[test]
fn by_its_proof_only_where_a_proof_uses_it() {
    let w = watch();
    assert!(!w.contains("for `brought-back-or-escalated`, by its proof"), "{w}");
    assert!(w.contains("a breach voids the verdict of `brought-back-or-escalated`, stated under it (no proof was found)"), "{w}");
}

#[test]
fn a_link_takes_part_through_the_queues_it_carries() {
    let h = report();
    assert!(!h.contains("`world/to-abroad` (Link (library network, version 7)) is not run"), "{h}");
    assert!(h.contains("`world/to-abroad` (Link (library network, version 7)) takes no steps of its own: what it does is read on the queues it carries, `to-abroad` (its loss dial is 0 here, so it loses none of them)"), "{h}");
}

#[test]
fn a_re_check_not_made_does_not_read_as_reassurance() {
    let h = report();
    assert!(!h.contains("shown with no breaking run"), "{h}");
    if h.contains("re-check(s) not made") {
        assert!(h.contains("no run without those assumptions was searched for") && h.contains("`--recheck-time SECS`"), "{h}");
    }
}

#[test]
fn a_trace_step_reads_as_what_happened() {
    let h = report();
    assert!(!h.contains("instructions.receive / india ignores it"), "{h}");
    assert!(!h.contains("[false, false, true]"), "{h}");
    assert!(h.contains("custody.receive / india-trail [not (in-sync-count == 0)"), "{h}");
}

#[test]
fn the_monitoring_list_is_ranked_and_says_what_a_breach_voids() {
    let w = watch();
    assert!(w.contains("most telling first"), "{w}");
    let first_footprint_only = w.lines().position(|l| l.starts_with("- ") && l.contains("(by footprint only")).expect("no footprint-only entry");
    let last_stronger = w.lines().enumerate().filter(|(_, l)| l.starts_with("- ") && l.contains("a breach voids")).map(|(i, _)| i).max().expect("no stronger entry");
    assert!(last_stronger < first_footprint_only, "{w}");
    assert!(w.contains("an over-approximation"), "{w}");
}
