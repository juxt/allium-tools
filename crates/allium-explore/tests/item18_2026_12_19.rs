//! Day lane item 18 (2026-12-19): `Settings` is no longer reserved; a constructor's fields may be
//! given by name; a queue may carry a generic sum (`Answer(E)`).

use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};

fn ledger(src: &str) -> Result<Ledger, Vec<String>> {
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(src, &Options::default(), &req)
}

fn word(l: &Ledger, claim: &str) -> Word {
    l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}\n{}", l.human())).cells[0].word
}

const SETTINGS: &str = "type Mode = strict | loose
type Settings = settings(mode : Mode, limit : Natural)

contract Small(sent : Sequence(Event(Natural)), s : Settings)
  guarantee few : s.limit <= 2
end

component Source(out : Outgoing(Natural), s : Settings)
  state n : Natural := 0

  action emits
    () -> when n < s.limit
          then out.send(n)
               n := n + 1
          end
  end
end

component Sink(inp : Incoming(Natural))
  on inp.receive
    _ -> ()
  end
end

component Pair(s : Settings)
  satisfies Small(sent := q.sent, s := s)

  q = queue(Natural, capacity := bounded(1))
  a = Source(out := q, s := s)
  b = Sink(inp := q)
end

@[check fast := 4]
def production = Pair(s := settings(limit := 2, mode := strict))

-- (surface: 2026-12-19)
";

/// A spec's own type named `Settings`, built with its fields given by name (in another order
/// than declared), reads and checks; before, the name was reserved and the labels refused.
#[test]
fn a_type_named_settings_built_by_field_names() {
    let l = ledger(SETTINGS).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "few"), Word::ProvedComputed, "{}", l.human());
}

/// A field named wrongly, twice, or left out is an error naming it.
#[test]
fn a_constructor_s_fields_by_name_are_checked() {
    for (bad, says) in [
        ("settings(limit := 2, mood := strict)", "`settings` has no field `mood`"),
        ("settings(limit := 2)", "`settings` needs its field `mode`"),
        ("settings(limit := 2, limit := 1)", "the field `limit` is given twice"),
    ] {
        let src = SETTINGS.replace("settings(limit := 2, mode := strict)", bad);
        let e = ledger(&src).err().unwrap_or_default().join("\n");
        assert!(e.contains(says), "{bad}: {e}");
    }
}

const GENERIC: &str = "type Reply(E : Type) = ok(e : E) | failed(e : E)

contract Answers(answers : Sequence(Event(Reply(Natural))))
  guarantee answers-are-small :
    answers |> all(a -> match a
                          ok(n) -> n <= 2
                          failed(n) -> n <= 2
                        end)
end

component Server(out : Outgoing(Reply(Natural)))
  state n : Natural := 0

  action answers
    () -> when n < 2
          then out.send(ok(n))
               n := n + 1
          end
  end
end

component Client(inp : Incoming(Reply(Natural)))
  on inp.receive
    ok(_) -> ()
    failed(_) -> ()
  end
end

component Pair
  satisfies Answers(answers := q.sent)

  q = queue(Reply(Natural), capacity := bounded(1))
  s = Server(out := q)
  c = Client(inp := q)
end

@[check fast := 4]
def production = Pair

-- (surface: 2026-12-19)
";

/// A queue carries a generic sum (`Reply(Natural)`): before, `queue(Reply(Natural), ...)` was
/// refused ("`T` is a type").
#[test]
fn a_queue_carries_a_generic_sum() {
    let l = ledger(GENERIC).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "answers-are-small"), Word::NoViolationWithin, "{}", l.human());
    assert!(l.human().contains("non-vacuity: exercised in"), "{}", l.human());
}
