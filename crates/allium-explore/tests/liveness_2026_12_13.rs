//! Liveness as a run ending in a loop (SCOPE-2 as amended; decided 2026-12-13), now the check of
//! the one unbounded part of a bounded response (`eventually` withdrawn the same day): that its
//! frame advances. It fails in the model on a run that reaches a waiting obligation and then loops
//! for ever without its outcome (so the frame never advances), fair to the promising component's
//! own actions (weak fairness, provisional) and keeping every promise relied on; a search that
//! cannot close a loop because states never repeat says "inconclusive", never "no violation";
//! promises may rely only on promises checked before them, so a cycle of reliance is an error.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;

const LIVE: &str = include_str!("fixtures/2026-12-13/liveness.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None }
}

fn run(src: &str) -> Result<Ledger, Vec<String>> {
    let req = Request { scope: Some("small".into()), ..Request::default() };
    run_with(src, &options(), &req)
}

fn ledger(src: &str) -> Ledger {
    run(src).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let want = Cell { bindings: vec![], alts: vec![] };
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {:?}", l.entries.iter().map(|e| &e.name).collect::<Vec<_>>()));
    e.cells.iter().find(|v| v.cell == want).unwrap().clone()
}

/// The worker that only finishes: no pause, no resume.
fn steady() -> String {
    let src = LIVE.replace("  action pause\n    () -> when ready == true\n          then ready := false\n          end\n  end\n\n  action resume\n    () -> when ready == false\n          then ready := true\n          end\n  end\n", "");
    assert_ne!(src, LIVE);
    src
}

#[test]
fn a_worker_that_keeps_finishing_has_no_loop_without_its_promise() {
    let l = ledger(&steady());
    let v = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.starts_with("fairness: weak fairness on the actions of `worker` only")), "{:?}", v.rests_on);
    assert!(v.search.contains("every state reachable within the bound"), "{}", v.search);
}

#[test]
fn weak_fairness_lets_a_worker_dither_for_ever() {
    // `finish` is enabled only while ready, so it is not continuously enabled on the loop
    // pause, resume: weak fairness does not force it, and the loop is a run that never finishes.
    let l = ledger(LIVE);
    let v = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(v.word, Word::FailsLoop, "{}", l.human());
    assert_eq!(v.bound, "1 steps, then a loop of 2", "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 3);
    assert!(t.steps[0].starts_with("worker.start(j1)"), "{:?}", t.steps);
    assert!(t.steps[1].starts_with("(the loop begins) worker.pause"), "{:?}", t.steps);
    assert!(t.note.contains("the loop: steps 2 to 3 repeat for ever") && t.note.contains("fails for j = j1"), "{}", t.note);
    assert!(l.human().contains("fails (model): a run ending in a loop"));
}

#[test]
fn a_worker_that_stops_for_good_fails_by_staying_put() {
    // Paused for good: nothing the worker can do, so the run may stay there for ever.
    let src = LIVE.replace("  action resume\n    () -> when ready == false\n          then ready := true\n          end\n  end\n", "");
    let l = ledger(&src);
    let v = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(v.word, Word::FailsLoop);
    assert_eq!(v.bound, "2 steps, then the last state for ever");
    assert!(v.trace.unwrap().note.contains("the run then stays in this state for ever"));
}

#[test]
fn a_rising_counter_makes_the_search_inconclusive_not_green() {
    // Every turn counts: no state repeats, the loop pause/resume never closes, and the search
    // says so rather than "no violation".
    let src = LIVE.replace("          then ready := false\n", "          then ready := false,\n               turns := turns + 1\n");
    assert_ne!(src, LIVE);
    let l = ledger(&src);
    let v = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(v.word, Word::Inconclusive, "{}", l.human());
    assert!(v.search.contains("the search could not close one") && v.search.contains("`worker.turns` keep changing"), "{}", v.search);
}

#[test]
fn the_composition_s_promise_is_fair_to_the_components_it_holds() {
    let l = ledger(&steady());
    // The composition `Shop` satisfies `Finishes` through the worker it holds.
    let e = l.entries.iter().find(|e| e.name.ends_with("finishes-every-job: frame advances") && e.contract.is_some()).unwrap();
    let v = &e.cells[0];
    assert_eq!(v.word, Word::NoViolationWithin);
    assert!(v.rests_on[0].contains("the actions of `worker` only"), "{:?}", v.rests_on);
}

#[test]
fn a_cycle_of_reliance_is_an_error_naming_the_components() {
    let src = r#"
entity Job
type X = want-x(j : Job) | x(j : Job)
type Y = want-y(j : Job) | y(j : Job)

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

contract SendsX(xs : AppendLog(X))
  guarantee sends-x : Job |> all(j -> emitted(xs) |> responds(want-x(i) -> i == j, x(i) -> i == j, within(_, 2)))
end

contract SendsY(ys : AppendLog(Y))
  guarantee sends-y : Job |> all(j -> emitted(ys) |> responds(want-y(i) -> i == j, y(i) -> i == j, within(_, 2)))
end

component P(peer : SendsY, xs : AppendLog(X)) satisfies SendsX(xs)
  state sent(j : Job) : Boolean := false
  action send
    j -> when sent(j) == false
         then xs.append(x(j)), sent(j) := true
         end
  end
end

component Q(peer : SendsX, ys : AppendLog(Y)) satisfies SendsY(ys)
  state sent(j : Job) : Boolean := false
  action send
    j -> when sent(j) == false
         then ys.append(y(j)), sent(j) := true
         end
  end
end

component Pair(xs : AppendLog(X), ys : AppendLog(Y))
  p = P(peer := q, xs := xs)
  q = Q(peer := p, ys := ys)
end

deploy
  system = Pair(xs := Ledger(X), ys := Ledger(Y))
end

def small = scope(sizes := { Job: 1 }, depth := 6)
-- (surface: 2026-12-13)
"#;
    let errs = run(src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("liveness promises rely on each other in a cycle: `p` (P) relies on `q` (Q), and `q` (Q) relies on `p` (P)"), "{errs}");
    assert!(errs.contains("Abadi and Lamport 1995"), "{errs}");
}

const RELIANCE: &str = include_str!("fixtures/2026-12-13/reliance.allium");

#[test]
fn a_promise_relies_on_one_checked_before_it_and_lists_it() {
    let l = ledger(RELIANCE);
    // The server's promise, checked first with fairness on the server's actions alone.
    let s = verdict(&l, "answers-every-ask: frame advances");
    assert_eq!(s.word, Word::NoViolationWithin, "{}", l.human());
    assert!(s.rests_on[0].contains("the actions of `srv` only"), "{:?}", s.rests_on);
    // The office's, fair to the client it holds, relying on the server's.
    let o = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(o.word, Word::NoViolationWithin, "{}", l.human());
    assert!(o.rests_on.iter().any(|r| r.contains("promises relied on, each checked before this one with no violation here (decided 2026-12-13): `answers-every-ask: frame advances`")), "{:?}", o.rests_on);
}

#[test]
fn a_promise_that_fails_is_not_relied_on() {
    // A server that may sit on a request for ever: its own promise fails (it can stop), so the
    // office cannot rely on it, and fails too, waiting for an answer that never comes.
    let src = RELIANCE.replace("    j -> when pending(j) == true\n         then answers.send", "    j -> when pending(j) == true, false == true\n         then answers.send");
    assert_ne!(src, RELIANCE);
    let l = ledger(&src);
    assert_eq!(verdict(&l, "answers-every-ask: frame advances").word, Word::FailsLoop, "{}", l.human());
    let o = verdict(&l, "finishes-every-job: frame advances");
    assert_eq!(o.word, Word::FailsLoop, "{}", l.human());
    assert!(o.rests_on.iter().any(|r| r == "not relied on: `answers-every-ask: frame advances`, which fails here"), "{:?}", o.rests_on);
    assert_eq!(o.bound, "1 steps, then the last state for ever");
}

// ---- Bounded response (decided 2026-12-13) ------------------------------------------------------

const RESPONDS: &str = include_str!("fixtures/2026-12-13/responds.allium");
const CONDITION: &str = include_str!("fixtures/2026-12-13/responds-condition.allium");

fn safety(l: &Ledger, claim: &str) -> CellVerdict {
    verdict(l, claim)
}

#[test]
fn eventually_is_an_error_pointing_to_responds() {
    let src = RESPONDS.replace(
        "Job |> all(j -> emitted(out) |> responds(started(x) -> x == j, (done(x) | gave-up(x)) -> x == j, within(_, 3)))",
        "Job |> all(j -> emitted(out) |> contains(started(x) -> x == j) implies eventually(emitted(out) |> contains(done(x) -> x == j)))",
    );
    assert_ne!(src, RESPONDS);
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("`eventually` is withdrawn (decided 2026-12-13)"), "{errs}");
    assert!(errs.contains("`view |> responds(trigger, outcome | failed(...) | escalated(...), within(frame, n))`"), "{errs}");
}

#[test]
fn a_bound_in_the_view_s_own_postings_holds_where_it_is_wide_enough() {
    // Since B1 (2026-12-21) the frame's events are counted from the trigger, which is one of them:
    // two jobs started and one finished are three, so the other's finish is the fourth and a
    // bound of 3 breaks (it held before, counting after the trigger). A bound of 4 holds.
    let l = ledger(RESPONDS);
    assert_eq!(safety(&l, "finishes-every-job").word, Word::Fails, "{}", l.human());
    let l = ledger(&RESPONDS.replace("within(_, 3)", "within(_, 4)"));
    let v = safety(&l, "finishes-every-job");
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    let e = l.entries.iter().find(|e| e.name == "finishes-every-job" && !e.cells.is_empty()).unwrap();
    assert!(e.lines.iter().any(|x| x.contains("frame: every message of `emitted(out)` advances it; bound: 4 advances")), "{:?}", e.lines);
    assert_eq!(verdict(&l, "finishes-every-job: frame advances").word, Word::NoViolationWithin, "{}", l.human());
}

#[test]
fn the_shortest_run_in_which_the_bound_passes_with_no_outcome() {
    let src = RESPONDS.replace("within(_, 3)", "within(_, 2)");
    let l = ledger(&src);
    let v = safety(&l, "finishes-every-job");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 3);
    assert_eq!(t.steps.iter().map(|s| s.split_whitespace().next().unwrap().to_string()).collect::<Vec<_>>(), ["worker.start(j1)", "worker.start(j2)", "worker.finish(j2)"]);
    assert!(t.note.contains("fails for j = j1"), "{}", t.note);
}

#[test]
fn a_frame_given_as_a_pattern_counts_only_its_messages() {
    // Counting only `started(_)`, finishing another job does not advance the frame.
    let src = RESPONDS.replace("within(_, 3)", "within(emitted(out) |> filter(started(_)), 1)");
    let l = ledger(&src);
    let v = safety(&l, "finishes-every-job");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert_eq!(v.trace.unwrap().len, 2);
}

#[test]
fn a_frame_outside_the_view_needs_the_trigger_as_a_condition() {
    let src = RESPONDS.replace("within(_, 3)", "within(turns, 3)");
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("the frame `turns` is not the view"), "{errs}");
}

#[test]
fn an_obligation_started_by_a_condition_keeps_how_far_its_frame_advanced() {
    let l = ledger(CONDITION);
    // Answered within one answer: two asks, the second answered first, breaks it. Since B1
    // (2026-12-21) the answer counts if it is one of the frame's events, so the run breaks at the
    // first job's answer, the second answer since its ask (step 4), not at the other's (step 3).
    let v = safety(&l, "answers-every-ask");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 4);
    assert!(t.steps[2].starts_with("desk.answer(j2)") && t.steps[3].starts_with("desk.answer(j1)"), "{:?}", t.steps);
    let e = l.entries.iter().find(|e| e.name == "answers-every-ask" && !e.cells.is_empty()).unwrap();
    assert!(e.lines.iter().any(|x| x.contains("frame: the length of `emitted(answers)`") && x.contains("starts when `emitted(asks) |> contains(ask(x) -> x == j)` becomes true")), "{:?}", e.lines);
    // The desk's own count of turns, a frame in state: two turns are always enough for two jobs.
    assert_eq!(safety(&l, "desk.within-two-turns").word, Word::NoViolationWithin, "{}", l.human());
    let s2 = CONDITION.replace("within(turns, 2)", "within(turns, 1)");
    let l2 = ledger(&s2);
    assert_eq!(safety(&l2, "desk.within-two-turns").word, Word::Fails, "{}", l2.human());
}

#[test]
fn a_bound_with_a_unit_is_refused() {
    let src = RESPONDS.replace("within(_, 3)", "within(_, 3 h)");
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("a bound counts the frame's own advances, a number with no unit"), "{errs}");
}
