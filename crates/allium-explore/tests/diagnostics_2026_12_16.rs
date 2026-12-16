//! Why an obligation stayed open (allium-rnd frontier/increments/proof-engine-architecture.md,
//! step 10; working answer 6): the message says whether the budget ran out (which budget) or no
//! rule applied, and what was left to prove, in the spec's words, after which step and for which
//! claim. The specimen is the evening queue pipeline (small and quick); specimen 04's naive
//! invariant, with its counterexample to induction, is in `engine_corpus.rs`.

use allium_elab::engine::EngineSettings;
use allium_elab::proofs::Discharge;
use allium_explore::ledger::{prove_only, LibrarySource, Options, Request};
use std::path::Path;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
const PKG: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures");

/// Every obligation of every design of the evening queue pipeline, proved with the budgets at
/// `percent` of their usual amounts: (design, headline, how).
fn obligations(percent: u32) -> Vec<(String, String, Discharge)> {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(PKG).join("library-2026-12-12-evening").join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let src = std::fs::read_to_string(Path::new(FIXTURES).join("2026-12-12-evening/queue-pipeline.allium")).unwrap();
    let opts = Options { libraries, ..Options::default() };
    let engine = EngineSettings { budget_percent: percent, ..EngineSettings::default() };
    let designs = prove_only(&src, &opts, &Request::default(), &engine).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let mut out = Vec::new();
    for d in &designs {
        for r in &d.runs {
            for v in &r.verdicts {
                for (h, how) in &v.obligations {
                    out.push((d.tag.clone(), h.clone(), how.clone()));
                }
            }
        }
    }
    out
}

fn how<'a>(obs: &'a [(String, String, Discharge)], design: &str, headline: &str) -> &'a Discharge {
    obs.iter().find(|(d, h, _)| d == design && h == headline).map(|(_, _, w)| w).unwrap_or_else(|| panic!("no obligation `{headline}` in `{design}`"))
}

const INITIALLY: &str = "`q.sends-only-with-room` holds initially";
const DELIVER: &str = "environment step `q.deliver / consumer(m')` preserves `each-at-most-once`";

/// An obligation the budget closes, given too little of it: the message says the budget ran
/// out, and which (here cut short before anything was left to show); with the usual budget the same obligation closes. A tool
/// that said "no rule applied" here would send the author to strengthen a claim that is fine.
#[test]
fn an_obligation_left_open_by_the_budget_says_which_ran_out_and_closes_with_more() {
    let small = obligations(10);
    let Discharge::Open(why) = how(&small, "q.capacity = 1", INITIALLY) else { panic!("closed with a tenth of the budget") };
    assert_eq!(
        why,
        "no proof given, and the search found none: the budget ran out (depth of argument (1))"
    );
    let usual = obligations(100);
    assert_eq!(how(&usual, "q.capacity = 1", INITIALLY), &Discharge::Search);
}

/// An obligation no rule can touch: the search tried every move it has without reaching any of
/// its budgets, so it says "no rule applied", and four times the budget leaves it open with the
/// same message. What was left names the step and the claim: delivering `order(o)` while the log
/// may already hold it, which the claim as stated does not rule out.
#[test]
fn an_obligation_no_rule_applies_to_says_so_and_more_budget_does_not_close_it() {
    let golden = "no proof given, and the search found none: no rule applied; left to prove after the step `q.deliver / consumer`, for `each-at-most-once`: `(match (a fold over (a fold over s.done.contents)) ...)`, given `(a fold over s.q.held) = some(order(o))`, `every o : Order. reduce(0, (n -> (m -> n + 1)), filter((m -> (match m ...)), s.done.contents)) <= 1`";
    for percent in [100, 400] {
        let obs = obligations(percent);
        assert_eq!(how(&obs, "q.capacity = 1", DELIVER), &Discharge::Open(golden.into()), "with {percent}% of the budget");
    }
}

/// No open obligation's message shows the kernel's print form (METHOD-1a): no s-expressions,
/// no recursors, no type arguments, no locals or unknowns by their ids, whatever the budget.
#[test]
fn no_open_message_shows_the_kernels_print_form() {
    let kernel = ["(Eq ", ".rec ", "(Maybe ", "Type 0", "Sort", "(fun ((", "(pi ((", "$l", "?m", "Bool.true", "Nat.succ"];
    let mut seen = 0;
    for percent in [10, 20, 100] {
        for (d, h, w) in obligations(percent) {
            if let Discharge::Open(why) = w {
                seen += 1;
                assert!(why.contains(": the budget ran out (") || why.contains(": no rule applied"), "{d}: {h}: {why}");
                for k in kernel {
                    assert!(!why.contains(k), "{d}: {h}: `{k}` in {why}");
                }
            }
        }
    }
    assert!(seen >= 10, "only {seen} open obligations seen");
}
