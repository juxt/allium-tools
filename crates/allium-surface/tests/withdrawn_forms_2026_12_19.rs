//! Night plan items 29 and 39: the migration aid rewrites the forms withdrawn on 2026-12-17 and
//! 2026-12-18 (commas between effects and guard conditions, `asserts`) into today's, checked to
//! read the same; and the printer writes today's forms only.

use allium_surface::migrate::withdrawn_forms;
use allium_surface::parser::{reading_surface_of, COMMA_SURFACE, CURRENT_SURFACE};
use allium_surface::{parse, print};

const OLD: &str = "type Account
given partner(a : Account) : Account
asserts mutual : Account |> all(a -> partner(partner(a)) == a)

component Counter(limit : Natural)
  state n : Natural := 0
  state seen : Boolean := false

  action step
    () -> when n < limit, seen == false
          then n := n + 1,
               seen := true
          end
  end

  action both
    () -> when n < limit
          then n := n + 1, seen := true   -- two on one line
          end
  end
end
";

const NEW: &str = "type Account
given partner(a : Account) : Account
assume mutual : Account |> all(a -> partner(partner(a)) == a)

component Counter(limit : Natural)
  state n : Natural := 0
  state seen : Boolean := false

  action step
    () -> when n < limit and seen == false
          then n := n + 1
               seen := true
          end
  end

  action both
    () -> when n < limit
          then n := n + 1; seen := true   -- two on one line
          end
  end
end
";

fn now(src: &str) -> allium_surface::Parsed {
    reading_surface_of(CURRENT_SURFACE, || allium_surface::parse_with_recovery(src))
}

#[test]
fn the_aid_rewrites_each_withdrawn_form_and_reads_the_same() {
    let m = withdrawn_forms(OLD).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(m.text, NEW);
    assert!(m.old_surface);
    assert!(now(&m.text).errors.is_empty(), "{:?}", now(&m.text).errors);
    let old = reading_surface_of(COMMA_SURFACE, || parse(OLD)).unwrap();
    assert_eq!(now(&m.text).spec, old);
    for n in ["`asserts` becomes `assume`", "the comma between guard conditions becomes `and`", "the comma between effects becomes a line break", "the comma between effects becomes `;`"] {
        assert!(m.notes.iter().any(|x| x.contains(n)), "{n}: {:?}", m.notes);
    }
    // A second run changes nothing.
    let again = withdrawn_forms(&m.text).unwrap();
    assert_eq!(again.text, m.text);
    assert!(again.notes.is_empty());
}

#[test]
fn a_file_dated_2026_12_18_is_rewritten_and_dated_on() {
    let dated = format!("{OLD}-- (surface: 2026-12-18)\n");
    let m = withdrawn_forms(&dated).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(m.text, format!("{NEW}-- (surface: 2026-12-19)\n"));
}

/// `and` binds tighter than `or`: a guard `a or b, c` is left for a hand rewrite, never turned
/// into `a or b and c`.
#[test]
fn a_guard_with_or_is_left_to_rewrite_by_hand() {
    let src = OLD.replace("when n < limit, seen == false", "when n < limit or seen, seen == false");
    let e = withdrawn_forms(&src).unwrap_err();
    assert!(e.contains("rewrite it by hand"), "{e}");
}

/// The printer writes today's forms: effects one per line, `and` between conditions (an `or`
/// condition in parentheses), `assume`, `iter`; and what it prints reads back to the same tree.
#[test]
fn the_printer_writes_todays_forms() {
    let src = NEW.replace("when n < limit and seen == false", "when (n < limit or seen) and seen == false")
        .replace("  action both\n", "  action reset\n    () -> when n == limit\n          then Account |> iter(a -> n := 0)\n          end\n  end\n\n  action both\n");
    let spec = reading_surface_of(CURRENT_SURFACE, || parse(&src)).unwrap_or_else(|e| panic!("{e:?}"));
    let printed = print(&spec);
    assert!(!printed.contains("asserts") && printed.contains("assume mutual"), "{printed}");
    assert!(printed.contains("when (n < limit or seen) and seen == false"), "{printed}");
    assert!(printed.contains("then n := n + 1\n"), "{printed}");
    assert!(printed.contains("Account |> iter(a -> n := 0)"), "{printed}");
    assert!(!printed.contains(",\n"), "{printed}");
    let again = reading_surface_of(CURRENT_SURFACE, || parse(&printed)).unwrap_or_else(|e| panic!("{e:?}\n{printed}"));
    assert_eq!(again, spec);
}
