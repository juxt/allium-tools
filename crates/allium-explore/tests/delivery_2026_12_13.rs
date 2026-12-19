//! Push and pull delivery (decided 2026-12-13; PRIN-12 amended): each connection states its
//! delivery. Under push, delivery is the queue's own output and the receiver cannot refuse it; under
//! pull, taking the next message is the consumer's own event, and capacity 0 is a rendezvous: a send
//! happens only together with a take, so a send nobody ever takes is a deadlock, found and reported.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word, DEADLOCK};
use std::path::Path;

const PULL: &str = include_str!("fixtures/2026-12-13/pull-rendezvous.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None }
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

#[test]
fn a_consumer_that_takes_completes_every_rendezvous() {
    let l = ledger(PULL);
    assert_eq!(verdict(&l, DEADLOCK).word, Word::NoViolationWithin, "{}", l.human());
    assert_eq!(verdict(&l, "each-at-most-once").word, Word::NoViolationWithin);
    // A send happens with the consumer's take: two orders, two takes, two sends.
    let fired: Vec<&str> = l.steps.iter().filter(|s| s.fired.iter().any(|(_, n)| n.unwrap_or(0) > 0)).map(|s| s.step.as_str()).collect();
    assert!(fired.iter().any(|s| s.contains("producer.send") && s.contains("hands it over to the consumer's take")), "{fired:?}");
}

#[test]
fn a_send_nobody_takes_is_a_deadlock() {
    // The consumer never asks: the producer's send waits for ever (CSP's deadlock).
    let src = PULL.replace("    () -> when asking == false\n          then inbox.take,", "    () -> when asking == true\n          then inbox.take,");
    assert_ne!(src, PULL);
    let l = ledger(&src);
    let v = verdict(&l, DEADLOCK);
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 0, "{}", t.summary);
    assert!(t.note.contains("`producer.send` waits for a take on `q`"), "{}", t.note);
    let text = l.human();
    assert!(text.contains("check deadlock-free"), "{text}");
}

#[test]
fn one_take_then_none_deadlocks_after_the_first_order() {
    // The consumer asks once only: the first send completes, the second waits for ever.
    let src = PULL.replace("    order(o) -> done.append(order(o)),\n                asking := false", "    order(o) -> done.append(order(o))");
    assert_ne!(src, PULL);
    let l = ledger(&src);
    let v = verdict(&l, DEADLOCK);
    assert_eq!(v.word, Word::Fails);
    assert_eq!(v.trace.as_ref().map(|t| t.len), Some(2), "{:?}", v.trace);
}

#[test]
fn under_push_the_receiver_cannot_refuse_and_nothing_waits() {
    // The same consumer, pushed to: no take is needed (its `take` would have nothing to ask), so
    // the queue is bound with the push end and the consumer only handles deliveries.
    let src = PULL
        .replace("full := block, delivery := pull", "full := drop-newest, delivery := push")
        .replace("component Consumer(inbox : PullQueueOut(Msg)", "component Consumer(inbox : QueueOut(Msg)")
        .replace("component Pipeline(q : PullQueueOut(Msg)", "component Pipeline(q : QueueOut(Msg)")
        .replace("  action asks\n    () -> when asking == false\n          then inbox.take,\n               asking := true\n          end\n  end\n", "");
    let l = ledger(&src);
    assert!(l.entries.iter().all(|e| e.name != DEADLOCK), "no pull rendezvous, so no deadlock check");
    assert_eq!(verdict(&l, "each-at-most-once").word, Word::NoViolationWithin);
}

#[test]
fn taking_from_a_push_queue_is_an_error() {
    let src = PULL.replace("full := block, delivery := pull", "full := drop-newest, delivery := push");
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("`inbox.take`: `q` delivers by push (its own output, which the receiver cannot refuse), so there is nothing to take"), "{errs}");
}

#[test]
fn a_queue_states_its_delivery() {
    let src = PULL.replace(", delivery := pull", "");
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("a queue states its delivery: `delivery := push`"), "{errs}");
}
