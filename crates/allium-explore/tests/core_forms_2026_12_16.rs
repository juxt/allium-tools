//! The core forms of 2026-12-16 (allium-rnd DECISIONS.md, core forms Q6 to Q10), end to end: a
//! named assumption of the world acts as the axiom the withdrawn `where` was, and every verdict
//! resting on it says so (PRIN-11); `count` only over a finite collection. Each test states
//! something the tool must do and fails if it does otherwise.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

/// A world with a partner for each account, the partners mutual by a named assumption, and a
/// component whose guarantee is that very relation: it holds only because the world says so.
const PARTNERS: &str = "@[check fast := 3]
entity Account
given partner(a : Account) : Account
asserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)

component Pairs(limit : Natural)
  state n : Natural := 0

  action tick
    () -> when n < limit
          then n := n + 1
          end
  end

  guarantee mutual : Account |> all(a -> partner(partner(a)) == a)
end

component System(limit : Natural)
  pairs = Pairs(limit := limit)
end

@[check fast := 2]
def production = System(limit := 1)
";

fn run(src: &str) -> Result<Ledger, Vec<String>> {
    let libraries = ["log"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let opts = Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(&dated(src), &opts, &req)
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let want = Cell { bindings: vec![], alts: vec![] };
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}:\n{}", l.human()));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell:\n{}", l.human())).clone()
}

#[test]
fn a_named_assumption_is_the_axiom_a_where_was_and_every_verdict_names_it() {
    let l = run(PARTNERS).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = verdict(&l, "mutual");
    // Proved for every size, from the assumption, which the verdict names: proved assuming it
    // (PRIN-11 as amended 2026-12-16: weakness is contagious), never plainly proved.
    assert_eq!(v.word, Word::HoldsAssuming, "{}", l.human());
    assert_eq!(v.assuming, vec!["the assumption `partners-are-mutual` (asserted, not proved)".to_string()], "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.contains("partners-are-mutual") && r.contains("asserted, not proved")), "{:?}", v.rests_on);
    let h = l.human();
    assert!(h.contains("proved, assuming  every size, every run length, assuming the assumption `partners-are-mutual` (asserted, not proved)"), "{h}");
    assert!(!h.contains("proved for every size  every size"), "{h}");
    // Without it, the claim is not proved, and the explorer builds partners that are not mutual.
    let without = PARTNERS.replace("asserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)\n", "");
    assert_ne!(without, PARTNERS);
    let l = run(&without).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = verdict(&l, "mutual");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert!(v.rests_on.iter().all(|r| !r.contains("partners-are-mutual")), "{:?}", v.rests_on);
}

/// Why: PRIN-11 as amended 2026-12-16 (weakness is contagious). The same claim, proved where the
/// world makes it true by definition rather than by assumption, reads as plainly proved: the
/// qualification comes from the assumption the proof used, not from the claim.
#[test]
fn the_same_claim_proved_without_an_assumption_reads_as_plainly_proved() {
    let defined = PARTNERS
        .replace("given partner(a : Account) : Account\n", "def partner(a : Account) : Account = a\n")
        .replace("asserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)\n", "");
    assert_ne!(defined, PARTNERS);
    let l = run(&defined).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = verdict(&l, "mutual");
    assert!(matches!(v.word, Word::Holds | Word::ProvedComputed), "{}", l.human());
    assert!(v.assuming.is_empty(), "{:?}", v.assuming);
    // And a claim that does not use the assumption, beside one that does, is plainly proved.
    let both = PARTNERS.replace("  guarantee mutual :", "  guarantee bounded : n <= limit\n\n  guarantee mutual :");
    let l = run(&both).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(verdict(&l, "mutual").word, Word::HoldsAssuming, "{}", l.human());
    let b = verdict(&l, "bounded");
    assert!(matches!(b.word, Word::Holds | Word::NoViolationWithin), "{}", l.human());
    assert!(b.assuming.is_empty(), "{:?}", b.assuming);
}

const PIPELINE: &str = include_str!("fixtures/2026-12-12-evening/queue-pipeline.allium");

fn pipeline(src: &str) -> Result<Ledger, Vec<String>> {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let opts = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
    run_with(&dated(src), &opts, &Request { scope: Some("small".into()), ..Request::default() })
}

/// Why: a guard only reads (decided 2026-12-16, core forms Q5). A send written in a guard was
/// read as a condition, so the step's footprint and its meaning were wrong.
#[test]
fn a_guard_that_sends_is_rejected() {
    let guard = "    o -> when holding == true, sent(o) == false\n";
    assert_eq!(PIPELINE.matches(guard).count(), 1);
    // As written, the pipeline runs.
    pipeline(PIPELINE).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let src = PIPELINE.replace(guard, "    o -> when holding == true, sent(o) == false, out.send(order(o))\n");
    let e = pipeline(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`out.send(order(o))` in the guard of") && e.contains("a guard only reads (decided 2026-12-16, core forms Q5: no sending, setting or calling)"), "{e}");
}

/// Q9: a maybe is a collection of at most one, also outside a guard: `all` over an empty one
/// holds and `any` does not, so of two claims over maybes that are all `none` one holds and the
/// other fails at the start.
#[test]
fn all_and_any_over_a_maybe_read_as_a_collection_of_at_most_one() {
    let src = "@[check fast := 2]
entity Account

component Marks(limit : Natural)
  state n : Natural := 0
  state last(a : Account) : Natural? := none

  action mark
    a -> when n < limit
         then last(a) := some(n),
              n := n + 1
         end
  end

  guarantee none-is-all : Account |> all(a -> last(a) |> all(t -> t > 100))
  guarantee none-is-not-any : Account |> all(a -> last(a) |> any(t -> t <= 100))
  guarantee marks-are-small : Account |> all(a -> last(a) |> all(t -> t < limit))
end

component System(limit : Natural)
  marks = Marks(limit := limit)
end

@[check fast := 2]
def production = System(limit := 1)
";
    let l = run(src).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    // Every mark is below 100, so `all(t -> t > 100)` holds only while nothing is marked.
    assert_eq!(verdict(&l, "none-is-all").word, Word::Fails, "{}", l.human());
    assert_eq!(verdict(&l, "none-is-not-any").word, Word::Fails, "{}", l.human());
    assert_eq!(verdict(&l, "none-is-not-any").trace.as_ref().map(|t| t.len), Some(0), "{}", l.human());
    assert!(matches!(verdict(&l, "marks-are-small").word, Word::Holds | Word::NoViolationWithin), "{}", l.human());
    // `none-is-all` holds at the start (nothing is marked) and fails only after a mark.
    assert_eq!(verdict(&l, "none-is-all").trace.as_ref().map(|t| t.len), Some(1), "{}", l.human());
}
