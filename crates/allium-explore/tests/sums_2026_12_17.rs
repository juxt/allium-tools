//! Constructors resolved by the expected type (allium-rnd DECISIONS 2026-12-16, S-7; scoping
//! stock-take SC-4): two of the spec's sums may declare the same alternative; each use is read as
//! the alternative of the sum its place expects, and a use where nothing decides is an error
//! listing the candidates. Before, the second sum was refused ("the alternative `full` is
//! declared twice").

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Ledger, Options, Word};

fn ledger(src: &str) -> Result<Ledger, Vec<String>> {
    let opts = Options { scope: Scope { steps: 3, numbers: 2, ..Scope::default() }, ..Options::default() };
    run(src, &opts)
}

fn word(l: &Ledger, claim: &str) -> Word {
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {}", l.human()));
    e.cells[0].word
}

const SPEC: &str = "import core exclude [Event]
type Event = seen(n : Natural)
type Tank = empty | full
type Bin = full | spare

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

component Filler(out : AppendLog(Event))
  state tank : Tank := empty
  state bin : Bin := full
  action fill
    () -> when tank == empty
          then tank := full
          end
  end
  action empty-bin
    () -> when bin == full
          then bin := spare
          end
  end
  guarantee tank-filled-or-empty : tank == full or tank == empty
  guarantee bin-starts-full-and-never-returns : bin == full or bin == spare
  guarantee the-tank-is-never-full : tank != full
end

component Sys(out : AppendLog(Event))
  filler = Filler(out := out)
end

def production = Sys(out := Ledger(Event))
";

/// `full` is `Tank`'s where a tank is expected and `Bin`'s where a bin is: the fill makes the tank
/// full (so a claim that it never is fails in one step), and each claim reads the right sum.
#[test]
fn an_alternative_two_sums_declare_is_read_by_the_expected_type() {
    let l = ledger(SPEC).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_ne!(word(&l, "tank-filled-or-empty"), Word::Fails, "{}", l.human());
    assert_ne!(word(&l, "bin-starts-full-and-never-returns"), Word::Fails, "{}", l.human());
    assert_eq!(word(&l, "the-tank-is-never-full"), Word::Fails, "{}", l.human());
}

/// Where nothing says which sum is meant, the use is an error naming both.
#[test]
fn an_alternative_with_no_expected_type_is_an_error_listing_the_candidates() {
    let src = SPEC.replace("guarantee the-tank-is-never-full : tank != full", "guarantee the-tank-is-never-full : full == full");
    let errs = ledger(&src).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`full` is an alternative of `Tank` and `Bin`, and nothing here says which"), "{errs}");
}
