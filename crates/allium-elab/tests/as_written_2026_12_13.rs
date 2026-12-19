//! What the elaborator reads for the race-gallery specimens as written (2026-12-13): a dimension
//! carried by `Integer` (race gallery 01 and 10's balances), a `match` on a truth-value parameter
//! of a definition (01's `outcome-of`), a product of whole numbers (P1's `power`), and a fact taken
//! as given (the knowledge demo's `decodes-big-endian`).

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

fn elaborate(src: &str) -> Result<allium_elab::Elaborated, String> {
    allium_elab::elaborate_source(&dated(src))
        .map_err(|es| es.iter().map(|e| format!("{e} {}", e.internal.clone().unwrap_or_default())).collect::<Vec<_>>().join("\n"))
}

pub const BALANCE: &str = "component C
  type Currency
  dimension Balance(ccy : Currency) of Integer
  given home : Currency
  state bal : Balance(home) := 0
  state n : Natural := 0
  action spend
    () -> when n < 2
          then bal := bal - 1, n := n + 1
          end
  end
  action earn
    () -> when bal < 0
          then bal := bal + 1
          end
  end
  guarantee above : bal + 1 >= 0
end
";

#[test]
fn a_dimension_carried_by_integer_may_go_negative() {
    let e = elaborate(BALANCE).unwrap_or_else(|m| panic!("{m}"));
    assert!(e.world.iter().any(|w| w.contains("of Integer: a whole number of minor units, which may be negative")), "{:?}", e.world);
    // Mixing it with an amount of another dimension is still refused.
    let src = BALANCE.replace("  given home : Currency\n", "  given home : Currency\n  dimension Money(ccy : Currency) of Natural\n  given fee : Money(home)\n").replace("bal := bal - 1", "bal := bal - fee");
    assert!(elaborate(&src).is_err());
    // `total` over it is not yet read, and says so.
    let src = BALANCE.replace("guarantee above : bal + 1 >= 0", "state per(a : Currency) : Balance(a) := 0\n  guarantee t : total(per, home) >= 0");
    let m = elaborate(&src).err().unwrap();
    assert!(m.contains("carried by `Integer`, is not yet supported"), "{m}");
}

pub const FLIP: &str = "component C
  type Colour = red | green
  flip(b : Boolean) : Colour =
    match b
      true  -> red
      false -> green
    end
  state n : Natural := 0
  state c : Colour := green
  action step
    () -> when n < 2
          then c := flip(n == 0), n := n + 1
          end
  end
  guarantee green-after-two : n == 2 implies c == green
end
";

#[test]
fn a_definition_matches_on_a_truth_value_parameter() {
    elaborate(FLIP).unwrap_or_else(|m| panic!("{m}"));
    // An argument that does not compute is reported at the match, as before.
    let src = FLIP.replace("c := flip(n == 0)", "c := flip(coin)").replace("  state n :", "  given coin : Boolean\n  state n :");
    let m = elaborate(&src).err().unwrap();
    assert!(m.contains("a `match` on a truth value decides it"), "{m}");
}

#[test]
fn whole_numbers_multiply() {
    let src = "component C
  square(k : Natural) : Natural = k * k
  state n : Natural := 0
  action step
    () -> when n < 2
          then n := n + 1
          end
  end
  guarantee small : square(n) <= 4
end
";
    elaborate(src).unwrap_or_else(|m| panic!("{m}"));
    let money = src.replace("  square(k", "  type Currency\n  dimension Money(ccy : Currency) of Natural\n  given home : Currency\n  given fee : Money(home)\n  square(k").replace("square(n) <= 4", "fee * fee <= fee");
    let m = elaborate(&money).err().unwrap();
    assert!(m.contains("which have no product"), "{m}");
}

#[test]
fn a_given_fact_is_an_axiom_of_the_world() {
    let src = "component C
  type Colour = red | green
  given paint : Colour
  given painted-red : Colour |> all(c -> c == paint implies c == red)
  state n : Natural := 0
  guarantee red : paint == red
end
";
    let e = elaborate(src).unwrap_or_else(|m| panic!("{m}"));
    assert!(e.world.iter().any(|w| w == "given painted-red : Colour |> all(c -> c == paint implies c == red) (a fact taken as given)"), "{:?}", e.world);
}
