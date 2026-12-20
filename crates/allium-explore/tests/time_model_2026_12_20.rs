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

/// Q1: counts are inclusive. Within two of the desk's own events, the answer may be the second
/// event after the ask, and not the third.
#[test]
fn a_count_is_inclusive() {
    let second = run(&desk(&["ask(t)", "other(t)", "answer(t)", "other(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &second.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::NoViolationWithin, "{}", second.human());
    let third = run(&desk(&["ask(t)", "other(t)", "other(t)", "answer(t)"])).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = &third.entries.iter().find(|e| e.name == "answered").unwrap().cells[0];
    assert_eq!(v.word, Word::Fails, "{}", third.human());
}

/// Q5: a bound counting another order's history is an error: there is no global time.
#[test]
fn a_bound_over_another_order_is_an_error() {
    let other = desk(&["ask(t)", "answer(t)", "other(t)", "other(t)"]).replace("within(_, 2)", "within(echoed, 2)");
    let e = run(&other).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("counts `back.sent`") && e.contains("a count across two orders has no meaning, as there is no global time (decided 2026-12-19, Q5)"), "{e}");
}
