//! Queues as core, carrying two histories (allium-rnd `DECISIONS.md` 2026-12-17, the authority's
//! answers and the evening's names; `frontier/increments/queues-as-core.md`). Each test states an
//! intent and can fail if the tool were wrong.
//!
//! Step 1: a composition inside a composition. A composite's members are held under its name
//! (`stage/producer`), and the promises of the composite are checked against them.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, Options, Request, Word};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::{Path, PathBuf};

const NESTED: &str = include_str!("fixtures/2026-12-17/nested.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-14");

fn loaded() -> Loaded {
    let mut libraries = Vec::new();
    for name in ["queue"] {
        let dir = Path::new(LIBRARIES).join(name);
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap();
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn options() -> Options {
    let mut scope = Scope { state_cap: 2_000_000, ..Scope::default() };
    scope.sizes.insert("Item".into(), 2);
    Options { scope, imports: Some(loaded()), ..Options::default() }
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
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {:?}\n{}", l.entries.iter().map(|e| &e.name).collect::<Vec<_>>(), l.human()));
    e.cells.iter().find(|v| v.cell == want).unwrap().clone()
}

fn fired(l: &Ledger) -> Vec<String> {
    l.steps.iter().filter(|s| s.fired.iter().any(|(_, n)| n.unwrap_or(0) > 0)).map(|s| s.step.clone()).collect()
}

#[test]
fn a_composite_inside_a_composite_runs_its_members_under_its_name() {
    let l = ledger(NESTED);
    assert_eq!(verdict(&l, "each-at-most-once").word, Word::NoViolationWithin, "{}", l.human());
    let f = fired(&l);
    assert!(f.iter().any(|s| s.starts_with("stage/producer.send")), "{f:?}");
    assert!(f.iter().any(|s| s.contains("/ stage/consumer")), "{f:?}");
}

#[test]
fn the_promise_of_a_composite_inside_a_composite_is_checked_and_can_fail() {
    // The producer forgets what it sent: an order is sent, so delivered, twice.
    let src = NESTED.replace("              sent(o) := true\n", "").replace("out.send(order(o)),", "out.send(order(o))");
    assert_ne!(src, NESTED);
    let l = ledger(&src);
    let v = verdict(&l, "each-at-most-once");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    let t = v.trace.unwrap();
    assert!(t.summary.contains("stage/producer.send"), "{}", t.summary);
}

#[test]
fn an_argument_naming_no_parameter_of_a_nested_composite_is_an_error() {
    let src = NESTED.replace("stage = Stage(q := q)", "stage = Stage(q := q, extra := q)");
    let errs = run(&src).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("`Stage` has no parameter `extra`"), "{errs}");
}

// ---- Step 2: the core queue ------------------------------------------------------------------

const CORE: &str = include_str!("fixtures/2026-12-17/core-queue.allium");

/// The core queue needs no library.
fn core_run(src: &str) -> Result<Ledger, Vec<String>> {
    let mut scope = Scope { state_cap: 2_000_000, ..Scope::default() };
    scope.sizes.insert("Item".into(), 2);
    let req = Request { scope: Some("small".into()), ..Request::default() };
    run_with(src, &Options { scope, ..Options::default() }, &req)
}

fn core_ledger(src: &str) -> Ledger {
    core_run(src).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn core_errors(src: &str) -> String {
    core_run(src).map(|_| ()).unwrap_err().join("\n")
}

const LAW: &str = "q.received-is-a-prefix-of-sent";

#[test]
fn a_perfect_queue_keeps_its_law_and_its_promises() {
    let l = core_ledger(CORE);
    for c in [LAW, "nothing-invented", "in-order-without-loss"] {
        assert_eq!(verdict(&l, c).word, Word::NoViolationWithin, "{c}\n{}", l.human());
    }
    // Both histories were exercised: a receive happened.
    let f = fired(&l);
    assert!(f.iter().any(|s| s.starts_with("q.receive / consumer")), "{f:?}");
    assert!(l.human().contains("perfect: it never loses, duplicates, reorders, corrupts or invents"), "{}", l.human());
}

#[test]
fn a_rendezvous_never_holds_an_item() {
    let src = CORE.replace("q := queue(Msg, capacity := bounded(1)", "q := queue(Msg, capacity := bounded(0)");
    assert_ne!(src, CORE);
    let l = core_ledger(&src);
    assert_eq!(verdict(&l, LAW).word, Word::NoViolationWithin, "{}", l.human());
    // The send is the receive: one step, the consumer taking part; the queue has no receive of
    // its own and keeps nothing held.
    let names: Vec<&str> = l.steps.iter().map(|s| s.step.as_str()).collect();
    assert!(names.iter().any(|s| s.starts_with("producer.send / q hands it over / consumer")), "{names:?}");
    assert!(!names.iter().any(|s| s.starts_with("q.receive")), "{names:?}");
    assert!(!l.human().contains("q.held"), "{}", l.human());
}

#[test]
fn a_full_bounded_queue_blocks_its_sender() {
    // Nobody reads `q`: the first item fills it, and the second send waits for ever.
    let src = CORE.replace("  consumer = Consumer(inbox := q)\n", "");
    assert_ne!(src, CORE);
    let l = core_ledger(&src);
    let v = verdict(&l, allium_explore::ledger::DEADLOCK);
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    let t = v.trace.unwrap();
    assert_eq!(t.len, 1, "{}", t.summary);
    assert!(t.note.contains("`producer.send` waits for a take on `q`"), "{}", t.note);
    // Unbounded, nothing waits.
    let src = src.replace("capacity := bounded(1)", "capacity := unbounded");
    let l = core_ledger(&src);
    assert!(l.entries.iter().all(|e| e.name != allium_explore::ledger::DEADLOCK), "{}", l.human());
    assert!(l.human().contains("`q` is an unbounded queue"), "{}", l.human());
}

#[test]
fn many_readers_each_receive_a_distinct_item() {
    // Two readers of one queue compete: each item is received by one of them. Each tells `done`
    // which item it took; no item is told twice.
    let src = CORE
        .replace(
            "component Consumer(inbox : Incoming(Msg))\n  state got : Natural := 0\n\n  on inbox.receive\n    item(_) -> got := 1\n  end\nend",
            "type Reader = first | second\ntype Took = took(by : Reader, i : Item)\n\ncomponent Consumer(me : Reader, inbox : Incoming(Msg), done : Outgoing(Took))\n  on inbox.receive\n    item(i) -> done.send(took(me, i))\n  end\nend\n\ncontract Once(told : Sequence(Event(Took)))\n  guarantee each-item-taken-once :\n    Item |> all(i -> told |> filter(t -> t.i == i) |> count <= 1)\nend",
        )
        .replace(
            "component Pipeline(q : Queue(Msg))\n  satisfies Delivery(sent := q.sent, got := q.received)\n\n  producer = Producer(out := q)\n  consumer = Consumer(inbox := q)\nend",
            "component Pipeline(q : Queue(Msg))\n  satisfies Delivery(sent := q.sent, got := q.received), Once(told := done.sent)\n\n  done = queue(Took, capacity := unbounded)\n  producer = Producer(out := q)\n  reader-1 = Consumer(me := first, inbox := q, done := done)\n  reader-2 = Consumer(me := second, inbox := q, done := done)\nend",
        );
    assert_ne!(src, CORE);
    let l = core_ledger(&src);
    assert_eq!(verdict(&l, "each-item-taken-once").word, Word::NoViolationWithin, "{}", l.human());
    assert_eq!(verdict(&l, LAW).word, Word::NoViolationWithin, "{}", l.human());
    let f = fired(&l);
    assert!(f.iter().any(|s| s.starts_with("q.receive / reader-1")), "{f:?}");
    assert!(f.iter().any(|s| s.starts_with("q.receive / reader-2")), "{f:?}");
}

#[test]
fn a_lossy_process_between_perfect_queues_loses_with_a_run() {
    let src = CORE.replace("def production = Pipeline(q := queue(Msg, capacity := bounded(1)))", "def production = Pipeline(q := LossyLink)");
    assert_ne!(src, CORE);
    let l = core_ledger(&src);
    let v = verdict(&l, "in-order-without-loss");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    // The shortest run: the medium, holding one item, receives the next over it (a loss by
    // overwriting), and forwards only the second.
    let t = v.trace.unwrap();
    assert!(t.summary.contains("/ q/medium") && t.summary.contains("q/medium.forward"), "{}", t.summary);
    // What the connection's ends read are its queues' histories; the queues themselves stay perfect.
    assert_eq!(verdict(&l, "nothing-invented").word, Word::NoViolationWithin, "{}", l.human());
    assert_eq!(verdict(&l, "q/a.received-is-a-prefix-of-sent").word, Word::NoViolationWithin, "{}", l.human());
    assert_eq!(verdict(&l, "q/b.received-is-a-prefix-of-sent").word, Word::NoViolationWithin, "{}", l.human());
    // The same pipeline on a perfect queue keeps the promise (`a_perfect_queue_keeps_...`): the
    // loss is the process's, not the queues'.
}

#[test]
fn a_corrupting_process_breaks_content_equality() {
    // The process may put out an item it holds with other content.
    let src = CORE
        .replace("def production = Pipeline(q := queue(Msg, capacity := bounded(1)))", "def production = Pipeline(q := LossyLink)")
        .replace(
            "  action lose\n    m -> when holding == some(m)\n         then holding := none\n         end\n  end\n",
            "  action corrupts\n    (m, i) -> when holding == some(m), m != item(i)\n              then output.send(item(i)),\n                   holding := none\n              end\n  end\n",
        );
    assert_ne!(src, CORE);
    let l = core_ledger(&src);
    let v = verdict(&l, "nothing-invented");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert!(v.trace.unwrap().summary.contains("q/medium.corrupts"));
}

#[test]
fn a_component_sends_only_on_an_outgoing_slot() {
    let src = CORE.replace("component Producer(out : Outgoing(Msg))", "component Producer(out : Incoming(Msg))");
    let errs = core_errors(&src);
    assert!(errs.contains("`out.send`: `out` is incoming"), "{errs}");
}

#[test]
fn the_end_types_are_withdrawn() {
    let src = CORE.replace("component Producer(out : Outgoing(Msg))", "component Producer(out : SendingEnd(Msg))");
    let errs = core_errors(&src);
    assert!(errs.contains("`SendingEnd` is withdrawn (decided 2026-12-18): a slot's direction is its type, `out : Outgoing(...)`"), "{errs}");
}

#[test]
fn a_full_queue_takes_nothing_more_so_there_is_no_full_policy() {
    let src = CORE.replace("capacity := bounded(1)", "capacity := bounded(1), full := drop-newest");
    let errs = core_errors(&src);
    assert!(errs.contains("a full queue takes nothing more (decided 2026-12-17)"), "{errs}");
}

#[test]
fn delivery_is_withdrawn() {
    let src = CORE.replace("capacity := bounded(1)", "capacity := bounded(1), delivery := push");
    let errs = core_errors(&src);
    assert!(errs.contains("`delivery :=` is withdrawn (decided 2026-12-18)"), "{errs}");
}

// ---- Step 3: the look (decided 2026-12-18; `try-receive` a working name) ------------------------

/// The consumer as a job that wakes and drains its queue with the look until it is empty
/// (`sketch-queue-reading.md` 2b, without the timer): no `on inbox.receive`.
fn drainer(arms: &str) -> String {
    let src = CORE.replace(
        "component Consumer(inbox : Incoming(Msg))\n  state got : Natural := 0\n\n  on inbox.receive\n    item(_) -> got := 1\n  end\nend",
        &format!("type Mode = asleep | draining\n\ncomponent Consumer(inbox : Incoming(Msg))\n  state mode : Mode := asleep\n  state got  : Natural := 0\n\n  action wakes\n    () -> when mode == asleep\n          then mode := draining\n          end\n  end\n\n  action drains\n    () -> when mode == draining\n          then\n            match inbox.try-receive\n{arms}\n            end\n          end\n  end\nend"),
    );
    assert_ne!(src, CORE);
    src
}

const DRAIN: &str = "              some(_) -> got := 1\n              none    -> mode := asleep";

#[test]
fn a_look_takes_the_next_item_or_finds_the_queue_empty() {
    let l = core_ledger(&drainer(DRAIN));
    for c in [LAW, "nothing-invented", "in-order-without-loss"] {
        assert_eq!(verdict(&l, c).word, Word::NoViolationWithin, "{c}\n{}", l.human());
    }
    let f = fired(&l);
    assert!(f.iter().any(|s| s.contains("q looked at: some")), "{f:?}");
    assert!(f.iter().any(|s| s.contains("q looked at: none")), "{f:?}");
    // The look is the only read: the queue has no receive step of its own.
    assert!(!l.steps.iter().any(|s| s.step.starts_with("q.receive")), "{:?}", l.steps.iter().map(|s| &s.step).collect::<Vec<_>>());
}

#[test]
fn what_a_look_takes_is_received_and_can_break_a_promise() {
    // The drainer sends back what it takes, into a queue whose promise says nothing comes back.
    let src = drainer("              some(m) -> echo.send(m)\n              none    -> mode := asleep")
        .replace("component Consumer(inbox : Incoming(Msg))", "component Consumer(inbox : Incoming(Msg), echo : Outgoing(Msg))")
        .replace("  consumer = Consumer(inbox := q)", "  back = queue(Msg, capacity := unbounded)\n  consumer = Consumer(inbox := q, echo := back)")
        .replace("  satisfies Delivery(sent := q.sent, got := q.received)", "  satisfies Delivery(sent := q.sent, got := q.received), Silent(back := back.sent)")
        .replace("component Pipeline", "contract Silent(back : Sequence(Event(Msg)))\n  guarantee says-nothing :\n    back |> all(_ -> false)\nend\n\ncomponent Pipeline");
    let l = core_ledger(&src);
    let v = verdict(&l, "says-nothing");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert!(v.trace.unwrap().summary.contains("q looked at: some"), "{}", l.human());
    assert_eq!(verdict(&l, "in-order-without-loss").word, Word::NoViolationWithin, "{}", l.human());
}

#[test]
fn a_look_takes_both_some_and_none() {
    let errs = core_errors(&drainer("              some(_) -> got := 1"));
    assert!(errs.contains("a match on `inbox.try-receive` takes both"), "{errs}");
}

#[test]
fn a_component_looks_only_at_an_incoming_slot() {
    let src = drainer(DRAIN).replace("component Consumer(inbox : Incoming(Msg))", "component Consumer(inbox : Outgoing(Msg))");
    let errs = core_errors(&src);
    assert!(errs.contains("`inbox.try-receive`: `inbox` is outgoing"), "{errs}");
}

#[test]
fn the_library_queue_is_withdrawn_in_a_current_file() {
    // `nested.allium` binds the library queue (`SteadyQueue`), read as of its surface line; the
    // same spec without that line is of the current surface, where the library queue is withdrawn.
    // Read as of 2026-12-18 (commas between effects still read), after the library queue's withdrawal.
    let current: String = NESTED.lines().map(|l| if l.contains("(surface: 2026-12-17)") { "-- (surface: 2026-12-18)" } else { l }).collect::<Vec<_>>().join("\n");
    assert_ne!(current.trim_end(), NESTED.trim_end());
    let errs = run(&current).map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("the library queue (`Queue`, `FifoQueue`, `delivery := push | pull`, `take`) is withdrawn (decided 2026-12-18)"), "{errs}");
}
