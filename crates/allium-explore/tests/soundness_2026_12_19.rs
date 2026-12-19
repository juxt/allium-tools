//! Soundness hardening after the Rattle review (2026-12-19): a name in a pattern position never
//! silently binds a new variable where a constant, a given or a definition was meant (Rattle's
//! `Some LIMIT` pitfall). Every pattern position is tried: handler arms, `match` arms in claims and
//! effects, functions written in place, `map`, `reduce`, and a bare name given as a predicate.

use allium_explore::ledger::{run_with, Options, Request};

const BASE: &str = "given limit : Natural
def one : Natural = 1

contract Seen(got : Sequence(Event(Natural)))
  guarantee CLAIM
end

component Source(out : Outgoing(Natural))
  state n : Natural := 0

  action emits
    () -> when n < 2
          then out.send(n)
               n := n + 1
          end
  end
end

component Sink(inp : Incoming(Natural))
  state hit : Boolean := false

  on inp.receive
    HANDLER
  end
end

component Pair
  satisfies Seen(got := q.received)

  q = queue(Natural, capacity := bounded(1))
  a = Source(out := q)
  b = Sink(inp := q)
end

@[check fast := 3]
def production = Pair

-- (surface: 2026-12-19)
";


fn outcome(claim: &str, handler: &str) -> Result<(), String> {
    let src = BASE.replace("CLAIM", claim).replace("HANDLER", handler);
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(&src, &Options::default(), &req).map(|_| ()).map_err(|e| e.join("\n"))
}

#[test]
fn no_pattern_position_binds_a_name_already_in_scope() {
    let cases = [
        ("few : got |> all(m -> m <= 3)", "limit -> hit := true"),
        ("few : got |> all(m -> m <= 3)", "one -> hit := true"),
        ("few : got |> all(m -> match m\n                         limit -> true\n                       end)", "_ -> ()"),
        ("few : got |> all(m -> match m\n                         one -> true\n                       end)", "_ -> ()"),
        ("few : got |> all(limit -> limit <= 3)", "_ -> ()"),
        ("few : got |> contains(one -> one == 1)", "_ -> ()"),
        ("few : got |> map(limit -> limit) |> all(m -> m <= 3)", "_ -> ()"),
        ("few : got |> all(m -> m <= 3)", "x -> match x\n           limit -> hit := true\n         end"),
        ("few : (got |> reduce(0, (limit, m) -> limit + m)) <= 99", "_ -> ()"),
        // A bare name given as a predicate: before, a given here bound every message.
        ("few : got |> filter(limit) |> count <= 9", "_ -> ()"),
        ("few : not (got |> contains(limit))", "_ -> ()"),
        ("few : got |> take-while(limit) |> count <= 9", "_ -> ()"),
        ("few : got |> filter(one) |> count <= 9", "_ -> ()"),
        ("few : got |> all(one)", "_ -> ()"),
        ("few : got |> responds(limit, one, within(got, 2))", "_ -> ()"),
    ];
    for (claim, handler) in cases {
        let e = outcome(claim, handler).err().unwrap_or_else(|| panic!("accepted: {claim} / {handler}"));
        assert!(e.contains("limit") || e.contains("one"), "{claim}: {e}");
    }
    // A fresh name, and an alternative, still read as before.
    let ok = outcome("few : got |> all(m -> m <= 3)", "x -> hit := x == 1");
    assert!(ok.is_ok(), "{ok:?}");
}
