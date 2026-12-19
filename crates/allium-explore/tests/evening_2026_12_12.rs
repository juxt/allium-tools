//! The evening forms of 2026-12-12 run end to end: queues between components (PRIN-12), the
//! check that every input a component accepts is handled, claims that name a view of a log, a
//! durability promise listed in a verdict, `=` on events, and declared simplifications
//! (METHOD-6) listed in every verdict resting on the provider that declares them.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;

const PIPELINE: &str = include_str!("fixtures/2026-12-12-evening/queue-pipeline.allium");

/// `src` with `from` replaced by `to`, which must occur exactly once.
fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}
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

fn refused(src: &str) -> String {
    match run(src) {
        Ok(_) => panic!("expected an error"),
        Err(e) => e.join("\n"),
    }
}

fn verdict(l: &Ledger, claim: &str, cell: &[&str]) -> CellVerdict {
    let want = Cell { bindings: cell.iter().map(|x| x.to_string()).collect(), alts: vec![] };
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {:?}", l.entries.iter().map(|e| &e.name).collect::<Vec<_>>()));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?} in {:?}", e.cells.iter().map(|c| &c.cell).collect::<Vec<_>>())).clone()
}

// ── Queues ─────────────────────────────────────────────────────────────────────────────────────

#[test]
fn a_producer_that_waits_for_room_keeps_the_queue_s_protocol() {
    let l = ledger(PIPELINE);
    assert_eq!(l.bindings.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>(), ["q.capacity"]);
    for cap in ["1", "0"] {
        for claim in ["each-at-most-once", "q.sends-only-with-room"] {
            assert_eq!(verdict(&l, claim, &[cap]).word, Word::NoViolationWithin, "{claim} at capacity {cap}");
        }
    }
    // The queue's declared simplification was a placeholder `asserts`; since 2026-12-13 one must
    // assert, so the fixture library keeps it as a comment and no verdict lists it.
    let v = verdict(&l, "each-at-most-once", &["1"]);
    assert!(v.rests_on.iter().all(|r| !r.contains("Queue.in-order-exactly-once")), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().any(|r| r.contains("model: Queue (library queue, version 1)")), "{:?}", v.rests_on);
}

#[test]
fn a_producer_that_sends_without_room_breaks_it() {
    let rude = PIPELINE.replace("    o -> when holding == true, sent(o) == false", "    o -> when sent(o) == false");
    let l = ledger(&rude);
    for cap in ["1", "0"] {
        let v = verdict(&l, "q.sends-only-with-room", &[cap]);
        assert_eq!(v.word, Word::Fails, "capacity {cap}");
        // One send, before any room is granted.
        assert_eq!(v.trace.as_ref().map(|t| t.len), Some(1), "capacity {cap}");
    }
}

#[test]
fn a_blocking_queue_needs_a_producer_that_can_hear_room() {
    let e = refused(&PIPELINE.replace("component Producer(out : BlockingQueueIn(Msg))", "component Producer(out : QueueIn(Msg))"));
    assert!(e.contains("`Producer` sends into `q` (a queue with full: block), which answers a producer with `room`; `Producer` takes `out` as QueueIn(Msg), which has no `room`"), "{e}");
}

#[test]
fn a_rejecting_queue_s_rejections_must_be_handled() {
    let src = PIPELINE
        .replace("component Producer(out : BlockingQueueIn(Msg))", "component Producer(out : RejectingQueueIn(Msg))")
        .replace("full := block", "full := reject");
    let e = refused(&src);
    assert!(e.contains("`Producer` has no handler for its input `out.rejected` (`out` : RejectingQueueIn"), "{e}");
    assert!(!e.contains("`Producer` has no handler for its input `out.room`"), "{e}");
}

#[test]
fn a_queue_that_drops_when_full_drops_and_unbounded_is_a_declared_simplification() {
    let src = PIPELINE
        .replace("component Producer(out : BlockingQueueIn(Msg))", "component Producer(out : QueueIn(Msg))")
        .replace("  on out.room\n    () -> holding := true\n  end\n", "")
        .replace("    o -> when holding == true, sent(o) == false", "    o -> when sent(o) == false")
        .replace("capacity := 1 | 0, full := block", "capacity := 1 | unbounded, full := drop-newest");
    let l = ledger(&src);
    let drops = l.steps.iter().find(|s| s.step.contains("is full: it drops it")).unwrap_or_else(|| panic!("{:?}", l.steps.iter().map(|s| &s.step).collect::<Vec<_>>()));
    // Two sends into room for one: the second is dropped, in some run.
    assert!(drops.fired.iter().any(|(c, n)| c.bindings == ["1"] && n.unwrap_or(0) > 0), "{:?}", drops.fired);
    let v = verdict(&l, "each-at-most-once", &["unbounded"]);
    assert!(v.rests_on.iter().any(|r| r.contains("`q` is an unbounded queue")), "{:?}", v.rests_on);
    let v = verdict(&l, "each-at-most-once", &["1"]);
    assert!(v.rests_on.iter().all(|r| !r.contains("unbounded")), "{:?}", v.rests_on);
}

// ── Every input a component accepts is handled ────────────────────────────────────────────────

#[test]
fn an_input_with_no_handler_is_a_compile_time_error() {
    let e = refused(&PIPELINE.replace("  on inbox.deliver\n    order(o) -> done.append(order(o))\n  end\n", ""));
    assert!(e.contains("`Consumer` has no handler for its input `inbox.deliver` (`inbox` : QueueOut, whose events `Consumer` does not emit are inputs it accepts): every input a component accepts must be handled (decided 2026-12-12). Write `on inbox.deliver` and its arms (`m -> ...`), with `()` where it is ignored"), "{e}");
}

#[test]
fn handlers_must_cover_every_message_an_input_carries() {
    let e = refused(&PIPELINE.replace("type Msg = order(o : Order)", "type Msg = order(o : Order) | cancel(o : Order)").replace("filter(order(x) -> x == o)", "filter(m -> match m order(x) -> x == o _ -> false end)"));
    // The arms of one handler cover every message, as a `match` must (2026-12-16).
    assert!(e.contains("in `on inbox.deliver` of `consumer`: its arms do not cover `cancel`: a handler's arms must cover every case of its event, as a match must"), "{e}");
    // A second arm covers it; `()` ignores it.
    let src = PIPELINE
        .replace("type Msg = order(o : Order)", "type Msg = order(o : Order) | cancel(o : Order)")
        // With a second alternative the claim's arm is partial: written out (decided 2026-12-17).
        .replace("filter(order(x) -> x == o)", "filter(m -> match m order(x) -> x == o _ -> false end)")
        .replace("    order(o) -> done.append(order(o))\n", "    order(o) -> done.append(order(o))\n    cancel(_) -> ()\n");
    let l = ledger(&src);
    assert!(l.steps.iter().any(|s| s.step.contains("q.deliver / consumer ignores it")), "{:?}", l.steps.iter().map(|s| &s.step).collect::<Vec<_>>());
}

#[test]
fn an_event_a_component_emits_is_not_an_input_it_may_handle() {
    let src = PIPELINE.replace("  on out.room\n", "  on out.send\n    _ -> ()\n  end\n\n  on out.room\n");
    let e = refused(&src);
    assert!(e.contains("`send` is not an event `Producer` receives through `out`"), "{e}");
}

// ── Views of a log, durability, events ────────────────────────────────────────────────────────

#[test]
fn a_claim_over_what_readers_get_needs_a_durability_promise() {
    let plain = variant(PIPELINE, "Order |> all(o -> emitted(done) |>", "Order |> all(o -> done |>");
    let l = ledger(&plain);
    let text = l.human();
    assert!(text.contains("is not checked: `done` names what readers of `done` (Ledger (written in this spec)) get, and `Ledger` states no durability promise"), "{text}");
    // With the promise stated by the log, the claim is computed from what was emitted and the
    // verdict lists the promise.
    let promised = plain.replace("component Ledger(T : Type) satisfies AppendLog(T)\n", "component Ledger(T : Type) satisfies AppendLog(T)\n  asserts keeps-every-append : Ledger == emitted(Ledger)\n");
    let l = ledger(&promised);
    let v = verdict(&l, "each-at-most-once", &["1"]);
    assert_eq!(v.word, Word::NoViolationWithin);
    assert!(v.rests_on.iter().any(|r| r.starts_with("durability promise: `Ledger.keeps-every-append`")), "{:?}", v.rests_on);
}

#[test]
fn an_event_is_not_compared_with_a_value() {
    let src = variant(PIPELINE, "Order |> all(o -> emitted(done) |> filter(order(x) -> x == o)", "Order |> all(o -> emitted(done) |> filter(e -> e == order(o))");
    let e = refused(&src);
    assert!(e.contains("compares the event `e` with the value `order(o)`: `==` on events is identity"), "{e}");
}
