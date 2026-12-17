//! An entity's identity read as a field (allium-rnd DECISIONS 2026-12-16; scoping stock-take
//! SC-14): `p.key`, not `key(p)`. Before, the identity was a name of the world, so two entities
//! each declaring `key` clashed, and a field was read as a function here but as `x.n` on a sum.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Ledger, Options, Word};

fn ledger(src: &str) -> Result<Ledger, Vec<String>> {
    let opts = Options { scope: Scope { steps: 2, numbers: 2, ..Scope::default() }, ..Options::default() };
    run(src, &opts)
}

fn word(l: &Ledger, claim: &str) -> Word {
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {}", l.human()));
    e.cells[0].word
}

const TWO: &str = "type K
entity Payment(key : K)
entity Invoice(key : K)
import core exclude [Event]
type Event = seen(n : Natural)

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

component Counter(out : AppendLog(Event))
  state n : Natural := 0
  action tick
    () -> when n < 1
          then n := n + 1
          end
  end
  guarantee payments-by-key : Payment |> all(p -> Payment |> all(q -> p.key == q.key implies p == q))
  guarantee invoices-by-key : Invoice |> all(o -> Invoice |> all(r -> o.key == r.key implies o == r))
  guarantee a-payment-and-an-invoice-share-a-key : Payment |> all(p -> Invoice |> all(o -> p.key == o.key))
end

component Sys(out : AppendLog(Event))
  counter = Counter(out := out)
end

def production = Sys(out := Ledger(Event))
";

/// Two entities may each declare `key`, and each `x.key` reads its own entity's: the identities
/// hold of each, and nothing makes a payment's key an invoice's (fails if the two were one name,
/// or if one entity's identity were read for the other's).
#[test]
fn two_entities_each_declaring_key_are_read_separately() {
    let l = ledger(TWO).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_ne!(word(&l, "payments-by-key"), Word::Fails, "{}", l.human());
    assert_ne!(word(&l, "invoices-by-key"), Word::Fails, "{}", l.human());
    assert_eq!(word(&l, "a-payment-and-an-invoice-share-a-key"), Word::Fails, "{}", l.human());
}

/// `key(p)`, the identity read as a function, is refused, naming the decided form.
#[test]
fn the_identity_read_as_a_function_is_refused() {
    let src = TWO.replace("p.key == q.key", "key(p) == key(q)");
    let errs = ledger(&src).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`key` is the identity field of `Payment` and `Invoice`, read as a field of the entity: `p.key`, not `key(p)` (decided 2026-12-16: an entity's identity is read as a field)"), "{errs}");
}
