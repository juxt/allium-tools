//! The model of time, built (night plan item 44; decided 2026-12-19, T1 to T7 and Q1 to Q8; see
//! allium-rnd `frontier/increments/model-of-time-2026-12-19.md`). A file dated before the build,
//! `(surface: 2026-12-19)` or earlier, keeps the reading it was written in.

use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};

const CLOCKED: &str = "contract Clock
  action ticks
end

component Wall satisfies Clock
  state ticked : Natural := 0

  action ticks
    () -> when ticked < 3
          then ticked := ticked + 1
          end
  end
end

component Reader(clock : Clock)
  state seen : Natural := 0

  on clock.ticks
    () -> seen := seen + 1
  end
end

component Site
  wall = Wall
  reader = Reader(clock := wall)
end

@[check small := 4]
def production = Site
";

fn run(src: &str) -> Result<Ledger, Vec<String>> {
    run_with(src, &Options::default(), &Request { scope: Some("small".into()), ..Request::default() })
}

/// T1: a clock's ticks reach another component only by message.
#[test]
fn hearing_a_clock_tick_in_the_clock_s_own_step_is_an_error() {
    let e = run(CLOCKED).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`on clock.ticks`: `clock` is a clock, and a clock's ticks and readings reach another component only by message (decided 2026-12-19, T1"), "{e}");
    // A file written before the model of time keeps its reading.
    run(&format!("{CLOCKED}-- (surface: 2026-12-19)\n")).unwrap_or_else(|e| panic!("{}", e.join("\n")));
}

/// T1, the other side: a component given a clock has no input from it to handle.
#[test]
fn a_component_given_a_clock_need_not_handle_its_ticks() {
    let quiet = CLOCKED.replace("  on clock.ticks\n    () -> seen := seen + 1\n  end\n", "");
    assert_ne!(quiet, CLOCKED);
    run(&quiet).unwrap_or_else(|e| panic!("{}", e.join("\n")));
}

const RESPONSE: &str = "entity Ticket\n\ntype Note = ask(n : Ticket) | answer(n : Ticket) | other(n : Ticket)

contract Answers(out : Sequence(Event(Note)), heard : Sequence(Event(Note)), echoed : Sequence(Event(Note)))
  guarantee answered :
    Ticket |> all(k -> merge([out, heard])
      |> responds(ask(x) -> x == k, answer(x) -> x == k, within(_, 2)))
end

component Echo(inbox : Incoming(Note), back : Outgoing(Note))
  on inbox.receive
    _ -> ()
  end
end

component Desk(out : Outgoing(Note), back : Incoming(Note))
  on back.receive
    _ -> ()
  end

  state step : Natural := 0

  action go
    t -> when step < 4
          then out.send(PLAN)
               step := step + 1
          end
  end
end

component Site satisfies Answers(out := out.sent, heard := back.received, echoed := back.sent)
  out = queue(Note, capacity := unbounded)
  back = queue(Note, capacity := unbounded)
  desk = Desk(out := out, back := back)
  echo = Echo(inbox := out, back := back)
end

@[check small := 5]
def production = Site
";

/// The desk sends the notes of `plan` in order, one a step.
fn desk(plan: &[&str]) -> String {
    let actions: Vec<String> = plan
        .iter()
        .enumerate()
        .map(|(i, p)| format!("  action go-{i}\n    t -> when step == {i}\n         then out.send({p})\n              step := step + 1\n         end\n  end\n"))
        .collect();
    let old = "  action go\n    t -> when step < 4\n          then out.send(PLAN)\n               step := step + 1\n          end\n  end\n";
    assert!(RESPONSE.contains(old));
    RESPONSE.replace(old, &actions.join("\n"))
}

/// Q1 and B1 (2026-12-21): counts are inclusive, and counted from the trigger, the trigger
/// included where it is one of the frame's events, the answer too. Within two of the desk's own
/// events, the ask and the answer are the two: the answer may come right after the ask, and
/// with another event between them it is the third, too late.
#[test]
fn a_count_is_inclusive() {
    let first = run(&desk(&["ask(t)", "answer(t)", "other(t)", "other(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &first.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::NoViolationWithin, "{}", first.human());
    let second = run(&desk(&["ask(t)", "other(t)", "answer(t)", "other(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &second.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::Fails, "{}", second.human());
    let third = run(&desk(&["ask(t)", "other(t)", "other(t)", "answer(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &third.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::Fails, "{}", third.human());
}

/// Q8: a report states how far each count got in the deepest run explored, so an unreached
/// deadline reads as unreached, not met. One event between the ask and the answer uses one of a
/// bound's advances; a failing claim needs no count, as its run shows it.
#[test]
fn a_report_states_how_far_each_count_got() {
    let roomy = desk(&["ask(t)", "other(t)", "answer(t)", "other(t)"]).replace("within(_, 2)", "within(_, 5)");
    let l = run(&roomy).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &l.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    // The ask and one other event: two (B1, 2026-12-21: counted from the trigger, which is one).
    assert_eq!(v.reach, Some((2, 5)), "{}", l.human());
    let h = l.human();
    assert!(h.contains("no violation within, triggered, but no run reached its bound of 5 (count reached 2)"), "{h}");
    assert!(h.contains("its count (`within(_, 5)`) reached at most 2 of 5 in any run explored"), "{h}");
    let at_once = desk(&["ask(t)", "answer(t)", "other(t)", "other(t)"]).replace("within(_, 2)", "within(_, 5)");
    let l = run(&at_once).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.human().contains("(count reached 1)"), "{}", l.human());
    let third = run(&desk(&["ask(t)", "other(t)", "other(t)", "answer(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(!third.human().contains("count reached"), "{}", third.human());
}

/// Q5: a bound counting another order's history is an error: there is no global time.
#[test]
fn a_bound_over_another_order_is_an_error() {
    let other = desk(&["ask(t)", "answer(t)", "other(t)", "other(t)"]).replace("within(_, 2)", "within(echoed, 2)");
    let e = run(&other).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("counts `back.sent`") && e.contains("a count across two orders has no meaning, as there is no global time (decided 2026-12-19, Q5)"), "{e}");
}

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-20");

fn loaded() -> allium_pkg::Loaded {
    use allium_pkg::{Loaded, LoadedLibrary};
    use allium_pkg::formats::LibraryManifest;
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

/// Specimen 14 under the model of time (`fixtures/2026-12-20/data-sovereignty.allium`, time 11): its
/// clocks are read by message, and India acts on its own readings of IST. At `fast` every claim the
/// world copy of 2026-12-19 has keeps its verdict word; the two new claims over IST readings are
/// never exercised at this depth (a 24-hour bound needs more than 24 readings).
#[test]
fn specimen_14_under_the_model_of_time_keeps_its_verdicts() {
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium")).unwrap();
    let mut scope = allium_explore::instance::Scope { ..allium_explore::instance::Scope::default() };
    scope.jobs = Some(std::env::var("WORLD_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4));
    let options = Options { scope, imports: Some(loaded()), ..Options::default() };
    let l = run_with(&src, &options, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let word = |c: &str| l.entries.iter().find(|e| e.name == c && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {c}\n{}", l.human())).cells[0].word;
    for c in ["entire-data-in-india", "stored-in-india-before-sent", "brought-back-or-escalated", "deletion-confirmed-or-escalated", "domestic-copies-deleted-within-24-hours", "trail-complete", "india-trail.acknowledged-kept", "escalation-log.acknowledged-kept", "abroad-trail.acknowledged-kept", "escalated-only-when-overdue", "deleted-within-24-ist-hours"] {
        // "unknown within" since V1 (2026-12-21): a reading above the scope's numbers is stuck in
        // its queue, which cuts the search; before, this was silent and read "no violation within".
        assert_eq!(word(c), Word::UnknownWithin, "{c}\n{}", l.human());
    }
    let h = l.human();
    assert!(!h.contains("AgreeingClock") && !h.contains("Hours"), "{h}");
    assert!(h.contains("holds a message with a number beyond the scope's numbers (up to 1)"), "{h}");
}

/// A merge over a history of a library's sum over types (`Answer(Custody)`) knows its type (it
/// was refused as "unknown type `Answer`"), and a merge inside a claim over the same views is the
/// claim's own merged view (it was refused, F-9). 14's `stored-in-india-before-sent`, read in
/// India's order (B1), holds at `fast`; India sending a part abroad before its trail acknowledges
/// it fails it at two steps.
#[test]
fn stored_before_sent_is_read_in_india_s_order() {
    let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/2026-12-20/data-sovereignty.allium")).unwrap();
    assert!(src.contains("merge([sent-abroad, kept]) |> take-before(e)"));
    let old = "    pay(p) ->\n      kept(p, domestic-part) := some(record(p, domestic-part))\n      custody.send(holds(p, domestic-part, india))\n";
    let early = src.replace(old, &format!("{old}      to-abroad.send(process(record(p, domestic-part)))\n"));
    assert_ne!(early, src);
    let mut scope = allium_explore::instance::Scope { ..allium_explore::instance::Scope::default() };
    scope.jobs = Some(4);
    let options = Options { scope, imports: Some(loaded()), ..Options::default() };
    let l = run_with(&early, &options, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let e = l.entries.iter().find(|e| e.name == "stored-in-india-before-sent" && !e.cells.is_empty()).unwrap();
    assert_eq!(e.cells[0].word, Word::Fails, "{}", l.human());
    assert_eq!(e.cells[0].trace.as_ref().map(|t| t.len), Some(2), "{}", l.human());
}

const ESCALATION: &str = "entity Job

type Out = process(j : Job) | overdue(j : Job)
type Reading = reading(at : Natural)

contract Escalates(out : Sequence(Event(Out)), readings : Sequence(Event(Reading)))
  guarantee escalated-in-time :
    Job |> all(j -> merge([out, readings])
      |> responds(process(x) -> x == j, overdue(x) -> x == j, within(readings, 2)))
end

component Clock(readings : Outgoing(Reading))
  state count-now : Natural := 0

  action ticks
    () -> when count-now < TICKS
          then count-now := count-now + 1
               readings.send(reading(count-now))
          end
  end
end

component India(out : Outgoing(Out), readings : Incoming(Reading))
  satisfies Escalates(out := out.sent, readings := readings.received)
  state current : Job? := none
  state heard : Natural := 0
  state done : Boolean := false

  action sends
    j -> when current == none
         then out.send(process(j))
              current := some(j)
         end
  end

  on readings.receive
    reading(_) -> match current != none and not done
                    true  -> heard := heard + 1
                    false -> ()
                  end
  end

  action escalates
    j -> when current == some(j) and not done and heard >= HEARD
         then out.send(overdue(j))
              done := true
         end
  end
end

component Site
  out = queue(Out, capacity := unbounded)
  readings = queue(Reading, capacity := unbounded)
  clock = Clock(readings := readings)
  india = India(out := out, readings := readings)
end

@[check small := 8]
def production = Site
";

/// B1 (2026-12-21): India escalates on its own step after its second reading since it sent the
/// payment. With a bound of 2 readings that is in time where no third reading comes first (before
/// D1 the second reading itself broke the bound). Where the clock may tick a third time, the third
/// reading can reach India before its escalation, a step it only may take, and the bound breaks:
/// B1 does not make an enabled step prompt.
#[test]
fn an_escalation_after_the_n_th_reading_is_in_time() {
    let mut scope = allium_explore::instance::Scope::default();
    scope.numbers = 4;
    let options = Options { scope, no_recheck: true, ..Options::default() };
    let mut req = Request { scope: Some("small".into()), ..Request::default() };
    req.overrides.numbers = Some(4);
    for (ticks, heard, word) in [("2", "2", Word::NoViolationWithin), ("3", "2", Word::Fails), ("3", "3", Word::Fails)] {
        let l = run_with(&ESCALATION.replace("TICKS", ticks).replace("HEARD", heard), &options, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
        let v = &l.entries.iter().find(|e| e.name == "escalated-in-time").unwrap_or_else(|| panic!("{}", l.human())).cells[0];
        assert_eq!(v.word, word, "{ticks} ticks, escalates after {heard}\n{}", l.human());
    }
}
