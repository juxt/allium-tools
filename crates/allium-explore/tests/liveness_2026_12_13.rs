//! Liveness as a run ending in a loop (SCOPE-2 as amended; decided 2026-12-13): a promise
//! `every x. P implies eventually(Q)` fails in the model on a run that reaches `P` and then loops
//! for ever without `Q`, fair to the promising component's own actions (weak fairness,
//! provisional) and keeping every promise relied on; a search that cannot close a loop because
//! states never repeat says "inconclusive", never "no violation"; promises may rely only on
//! promises checked before them, so a cycle of reliance is an error.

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
    Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None }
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
    let src = LIVE.replace("  action pause\n    when ready = true\n    then ready := false\n\n  action resume\n    when ready = false\n    then ready := true\n", "");
    assert_ne!(src, LIVE);
    src
}

#[test]
fn a_worker_that_keeps_finishing_has_no_loop_without_its_promise() {
    let l = ledger(&steady());
    let v = verdict(&l, "finishes-every-job");
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.starts_with("fairness: weak fairness on the actions of `worker` only")), "{:?}", v.rests_on);
    assert!(v.search.contains("every state reachable within the bound"), "{}", v.search);
}

#[test]
fn weak_fairness_lets_a_worker_dither_for_ever() {
    // `finish` is enabled only while ready, so it is not continuously enabled on the loop
    // pause, resume: weak fairness does not force it, and the loop is a run that never finishes.
    let l = ledger(LIVE);
    let v = verdict(&l, "finishes-every-job");
    assert_eq!(v.word, Word::FailsLoop, "{}", l.human());
    assert_eq!(v.bound, "0 steps, then a loop of 2", "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 2);
    assert!(t.steps[0].starts_with("(the loop begins) worker.pause"), "{:?}", t.steps);
    assert!(t.note.contains("the loop: steps 1 to 2 repeat for ever") && t.note.contains("fails for j = j1"), "{}", t.note);
    assert!(l.human().contains("fails (model): a run ending in a loop"));
}

#[test]
fn a_worker_that_stops_for_good_fails_by_staying_put() {
    // Paused for good: nothing the worker can do, so the run may stay there for ever.
    let src = LIVE.replace("  action resume\n    when ready = false\n    then ready := true\n", "");
    let l = ledger(&src);
    let v = verdict(&l, "finishes-every-job");
    assert_eq!(v.word, Word::FailsLoop);
    assert_eq!(v.bound, "1 steps, then the last state for ever");
    assert!(v.trace.unwrap().note.contains("the run then stays in this state for ever"));
}

#[test]
fn a_rising_counter_makes_the_search_inconclusive_not_green() {
    // Every turn counts: no state repeats, the loop pause/resume never closes, and the search
    // says so rather than "no violation".
    let src = LIVE.replace("    then ready := false\n", "    then ready := false,\n         turns := turns + 1\n");
    assert_ne!(src, LIVE);
    let l = ledger(&src);
    let v = verdict(&l, "finishes-every-job");
    assert_eq!(v.word, Word::Inconclusive, "{}", l.human());
    assert!(v.search.contains("the search could not close one") && v.search.contains("`worker.turns` keep changing"), "{}", v.search);
}

#[test]
fn the_composition_s_promise_is_fair_to_the_components_it_holds() {
    let l = ledger(&steady());
    // The composition `Shop` satisfies `Finishes` through the worker it holds.
    let e = l.entries.iter().find(|e| e.name.ends_with("finishes-every-job") && e.contract.is_some()).unwrap();
    let v = &e.cells[0];
    assert_eq!(v.word, Word::NoViolationWithin);
    assert!(v.rests_on[0].contains("the actions of `worker` only"), "{:?}", v.rests_on);
}

#[test]
fn a_cycle_of_reliance_is_an_error_naming_the_components() {
    let src = r#"
entity Job
type X = x(j : Job)
type Y = y(j : Job)

component Ledger(T : Type) satisfies AppendLog(T)
  on append(m)
    then ()
end

contract SendsX(xs : AppendLog(X))
  guarantee sends-x : every j. eventually(emitted(xs) |> contains(x(j)))
end

contract SendsY(ys : AppendLog(Y))
  guarantee sends-y : every j. eventually(emitted(ys) |> contains(y(j)))
end

component P(peer : SendsY, xs : AppendLog(X)) satisfies SendsX(xs)
  state sent(j : Job) : Boolean = false
  action send(j)
    when sent(j) = false
    then xs.append(x(j)), sent(j) := true
end

component Q(peer : SendsX, ys : AppendLog(Y)) satisfies SendsY(ys)
  state sent(j : Job) : Boolean = false
  action send(j)
    when sent(j) = false
    then ys.append(y(j)), sent(j) := true
end

component Pair(xs : AppendLog(X), ys : AppendLog(Y))
  p = P(peer: q, xs: xs)
  q = Q(peer: p, ys: ys)
end

deploy
  system = Pair(xs: Ledger(X), ys: Ledger(Y))
end

def small = scope(sizes: { Job: 1 }, depth: 6)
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
    let s = verdict(&l, "answers-every-ask");
    assert_eq!(s.word, Word::NoViolationWithin, "{}", l.human());
    assert!(s.rests_on[0].contains("the actions of `srv` only"), "{:?}", s.rests_on);
    // The office's, fair to the client it holds, relying on the server's.
    let o = verdict(&l, "finishes-every-job");
    assert_eq!(o.word, Word::NoViolationWithin, "{}", l.human());
    assert!(o.rests_on.iter().any(|r| r.contains("promises relied on, each checked before this one with no violation here (decided 2026-12-13): `answers-every-ask`")), "{:?}", o.rests_on);
}

#[test]
fn a_promise_that_fails_is_not_relied_on() {
    // A server that may sit on a request for ever: its own promise fails (it can stop), so the
    // office cannot rely on it, and fails too, waiting for an answer that never comes.
    let src = RELIANCE.replace("    when pending(j) = true\n    then answers.send", "    when pending(j) = true, false = true\n    then answers.send");
    assert_ne!(src, RELIANCE);
    let l = ledger(&src);
    assert_eq!(verdict(&l, "answers-every-ask").word, Word::FailsLoop, "{}", l.human());
    let o = verdict(&l, "finishes-every-job");
    assert_eq!(o.word, Word::FailsLoop, "{}", l.human());
    assert!(o.rests_on.iter().any(|r| r == "not relied on: `answers-every-ask`, which fails here"), "{:?}", o.rests_on);
    assert_eq!(o.bound, "1 steps, then the last state for ever");
}
