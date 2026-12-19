//! Effects in one step happen in order (allium-rnd DECISIONS 2026-12-16, core forms Q1): each
//! effect sees what the effects before it in the same step set; the step stays atomic. Before,
//! every effect read the state before the step (Event-B).
//!
//! Each test states a claim that holds only under one of the two readings, and checks that the
//! search and the proof both give the in-order verdict: a claim the proof establishes for every
//! size and the search does not refute, and its old-reading twin refuted by the search with no
//! proof.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, CellVerdict, Ledger, Options, Word};

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

fn ledger(src: &str) -> Ledger {
    let opts = Options { scope: Scope { steps: 4, numbers: 3, ..Scope::default() }, ..Options::default() };
    run(&dated(src), &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {}", l.human()));
    e.cells[0].clone()
}

/// A component on its own: `x := x + 1` then `y := x` sets `y` to the new `x`.
const ALONE: &str = "component C
  state x : Natural := 0
  state y : Natural := 0
  action step
    () -> when x < 2
          then x := x + 1,
               y := x
          end
  end
  guarantee y-is-the-new-x : y == x
  guarantee y-is-the-old-x : y + 1 == x or x == 0
end
";

/// The same step inside a composition, which flattens each step before it is run or proved.
const COMPOSED: &str = "import core exclude [Event]
type Event = seen(n : Natural)

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

component Counter(out : AppendLog(Event))
  state x : Natural := 0
  state y : Natural := 0
  action step
    () -> when x < 2
          then x := x + 1,
               y := x
          end
  end
  guarantee y-is-the-new-x : y == x
  guarantee y-is-the-old-x : y + 1 == x or x == 0
end

component Sys(out : AppendLog(Event))
  counter = Counter(out := out)
end

def production = Sys(out := Ledger(Event))
";

fn check(src: &str) {
    let l = ledger(src);
    // In order: proved for every size, and the search finds no run against it.
    let v = verdict(&l, "y-is-the-new-x");
    assert_eq!(v.word, Word::Holds, "{}", l.human());
    assert!(v.trace.is_none(), "{}", l.human());
    // The old reading's claim: the search finds the first step against it, and nothing proves it.
    let v = verdict(&l, "y-is-the-old-x");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert_eq!(v.trace.as_ref().map(|t| t.len), Some(1), "{}", l.human());
    assert!(!l.human().to_lowercase().contains("soundness"), "{}", l.human());
}

#[test]
fn a_later_effect_reads_what_an_earlier_one_set_in_a_component_alone() {
    check(ALONE);
}

#[test]
fn a_later_effect_reads_what_an_earlier_one_set_in_a_composition() {
    check(COMPOSED);
}

/// A `match` after a change reads the changed value.
#[test]
fn a_match_after_a_change_reads_the_changed_value() {
    let src = "import core exclude [Event]
type Event = seen(n : Natural)

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

contract Counts(out : AppendLog(Event))
  guarantee never-zero : Natural |> all(n -> out.appended |> filter(seen(k) -> k == n) |> count >= 0)
end

component Counter(out : AppendLog(Event))
  state x : Natural := 0
  state big : Boolean := false
  action step
    () -> when x < 2
          then x := x + 1,
               match x == 2
                 true  -> big := true
                 false -> ()
               end,
               out.append(seen(x))
          end
  end
  guarantee big-once-x-is-two : big == true implies x == 2
  guarantee big-when-x-is-two : x == 2 implies big == true
end

component Sys(out : AppendLog(Event))
  counter = Counter(out := out)
end

def production = Sys(out := Ledger(Event))
";
    let l = ledger(src);
    // Read before the step, `x = 2` is never true when `x` becomes 2, so `big` would stay false
    // and the search would find the run of two steps against it.
    for claim in ["big-when-x-is-two", "big-once-x-is-two"] {
        let v = verdict(&l, claim);
        assert!(v.trace.is_none() && v.word != Word::Fails, "{claim}: {}", l.human());
    }
}
