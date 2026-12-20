//! Report fixes after the cold reviews of specimen 14 (allium-rnd
//! `frontier/cold-review-14-2026-12-19/`): what the report says must not hide a gap.

use allium_explore::ledger::{run_with, Ledger, Options, Request};

const VACUITY: &str = include_str!("fixtures/2026-12-19/vacuity.allium");

fn ledger(src: &str) -> Ledger {
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(src, &Options::default(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// The lines of the report about one claim: its summary row and its non-vacuity line.
fn row<'a>(h: &'a str, claim: &str) -> &'a str {
    h.lines().find(|l| l.starts_with(&format!("{claim} "))).unwrap_or_else(|| panic!("no row {claim}\n{h}"))
}

fn non_vacuity(h: &str, claim: &str) -> String {
    let at = h.find(&format!("guarantee {claim} :")).unwrap_or_else(|| panic!("no claim {claim}\n{h}"));
    h[at..].lines().find(|l| l.trim_start().starts_with("non-vacuity:")).unwrap_or_else(|| panic!("no line\n{h}")).to_string()
}

/// Finding 1: a claim over a history nothing was ever sent on read "exercised in the start
/// state"; a constant check and a queue's law that ran at every receive read "vacuous".
#[test]
fn vacuity_is_said_the_right_way_round() {
    let h = ledger(VACUITY).human();
    assert!(non_vacuity(&h, "pings-are-pings").contains("exercised in 1 steps"), "{h}");
    assert!(non_vacuity(&h, "pongs-are-pongs").contains("VACUOUS: it held only because nothing it speaks of happened"), "{h}");
    assert!(row(&h, "pongs-are-pongs").contains("vacuous: never triggered"), "{h}");
    assert!(!row(&h, "pings-are-pings").contains("vacuous"), "{h}");
    assert!(non_vacuity(&h, "small-limit").contains("nothing to exercise"), "{h}");
    assert!(h.contains("a queue's law, checked at each of the"), "{h}");
}

/// Specimen 14 at its quick scope, as the cold reviews read it, once for every test below.
fn report_14() -> &'static str {
    use allium_pkg::formats::LibraryManifest;
    use allium_pkg::{Loaded, LoadedLibrary};
    static R: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    R.get_or_init(|| {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-19");
        let mut libraries = Vec::new();
        for entry in std::fs::read_dir(dir).unwrap() {
            let d = entry.unwrap().path();
            let name = d.file_name().unwrap().to_string_lossy().to_string();
            let m = LibraryManifest::parse("allium.library", &std::fs::read_to_string(d.join("allium.library")).unwrap()).unwrap();
            let file = d.join(format!("{name}.allium"));
            let text = std::fs::read_to_string(&file).unwrap();
            libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
        }
        libraries.sort_by(|a, b| a.name.cmp(&b.name));
        let imports = Loaded { project: std::path::PathBuf::from(dir), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries };
        let mut scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..Default::default() };
        scope.jobs = Some(4);
        let options = Options { scope, imports: Some(imports), ..Options::default() };
        let req = Request { scope: Some("fast".into()), ..Request::default() };
        run_with(include_str!("fixtures/2026-12-19/data-sovereignty.allium"), &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n"))).human()
    })
}

fn section<'a>(h: &'a str, head: &str) -> &'a str {
    let at = h.find(head).unwrap_or_else(|| panic!("no {head}\n{h}"));
    let rest = &h[at + head.len()..];
    &rest[..rest.find("\n== ").or_else(|| rest.find("\n\n== ")).unwrap_or(rest.len())]
}

/// Finding 2: "worth monitoring" listed every perfect queue only for `enough-brokers`, a check
/// on one setting, and none for the regulatory claims.
#[test]
fn monitoring_lists_assumptions_for_the_claims_that_rest_on_them() {
    let h = report_14();
    let watch = &h[h.find("worth monitoring in production").expect("no list")..h.find("== full detail ==").unwrap()];
    // Not listed as resting on anything: a footprint list given as "every claim but ..." names it
    // only as left out (second cold reading, 2026-12-20).
    let listed: String = watch.lines().map(|l| l.split("every claim but").next().unwrap()).collect::<Vec<_>>().join("\n");
    assert!(!listed.contains("enough-brokers`"), "{watch}");
    // Since the third cold reading (2026-12-20) the summary gives a long list as its count; every
    // claim is named in the detail's "worth monitoring, in full".
    let full = &h[h.find("worth monitoring, in full: each assumption").expect("no full list")..];
    let queue = full.lines().find(|l| l.contains("`custody-answers` is a perfect queue")).unwrap_or_else(|| panic!("{full}"));
    // Since the second cold reading (2026-12-20), a long footprint list is shown as the claims it
    // leaves out: `stored-in-india-before-sent` is in it either way.
    let named = queue.contains("`stored-in-india-before-sent`");
    let all_but = queue.contains("every claim but") && !queue.split("every claim but").nth(1).unwrap().contains("`stored-in-india-before-sent`");
    assert!((named || all_but) && queue.contains("by footprint only"), "{queue}");
    assert!(row(h, "abroad-trail.enough-brokers").contains("proved by computation"), "{h}");
}

/// Finding 3: "limits: none" while every proof search ran out of budget.
#[test]
fn the_limits_hit_are_reported() {
    let lim = section(report_14(), "== the tool's own limits and failures ==");
    assert!(!lim.contains("none: every exploration"), "{lim}");
    assert!(lim.contains("the proof search ran out of budget on"), "{lim}");
    assert!(lim.contains("hold only because nothing they speak of happened"), "{lim}");
}

/// Finding 4: the re-check summary said "0 broken" while each claim's line said "not settled".
#[test]
fn a_recheck_cut_short_settles_nothing_in_the_summary_too() {
    let h = report_14();
    assert!(h.contains("re-checked but not settled: cut short for"), "{h}");
    assert!(!h.contains("`foreign-clock`: re-checked; 0 verdict(s) broken by a run"), "{h}");
}

/// Finding 5: an assumption about givens nothing reads was shown as something the run rests on.
#[test]
fn an_assumption_read_by_nothing_is_said_to_carry_no_verdict() {
    let h = report_14();
    assert!(h.contains("`mumbai-is-in-india` and `overseas-is-abroad` constrain only givens nothing run reads, so no verdict rests on them"), "{h}");
    assert!(!h.contains("rests on: model") || !h.lines().any(|l| l.contains("rests on:") && l.contains("assumption `mumbai-is-in-india`")), "{h}");
}

/// Finding 6: "no restart path" beside the host recovering thousands of times.
#[test]
fn a_member_that_never_restarts_says_its_machine_does() {
    assert!(report_14().contains("even after `india-machine.recovers`, which brings the machine back but not `india`"), "{}", report_14());
}

/// Addition 7: a contract several instances take on names every instance's claims.
#[test]
fn each_kafka_instances_claims_name_the_instance() {
    let h = report_14();
    assert!(row(h, "abroad-trail.acknowledged-kept").contains("no violation within"), "{h}");
    assert!(!h.lines().any(|l| l.starts_with("acknowledged-kept ")), "{h}");
}

/// Addition 8: a proof not found printed the prover's terms (`s.`, `$ready`, `p'21`) as if they
/// were a finding.
#[test]
fn an_unfound_proof_is_said_plainly() {
    let h = report_14();
    assert!(h.contains("This is not a counterexample"), "{h}");
    for l in h.lines().filter(|l| l.trim_start().starts_with("proof residue")) {
        assert!(!l.contains("`s.") && !l.contains('$') && !l.contains("p'"), "{l}");
    }
}
