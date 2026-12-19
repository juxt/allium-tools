//! The surface clean-up of night plan item 6 (allium-rnd DECISIONS 2026-12-17 evening and
//! 2026-12-18): effects one per line or after `;`, no commas between them; "and" in a guard
//! one way; `assume`; `iter`; `todo` with an optional note. The withdrawn forms are refused in
//! a file declaring the current surface, `(surface: 2026-12-19)`, and still read elsewhere
//! (staged: every fixture is to be dated or migrated first).

use allium_surface::ast::{ClaimKind, Effect, Item, Member, Spec};
use allium_surface::{parse, print};

const CURRENT: &str = "\n-- (surface: 2026-12-19)\n";

/// The surface the withdrawn forms were last read in.
const OLD: &str = "\n-- (surface: 2026-12-18)\n";

const LINES: &str = "component Counter(limit : Natural)
  state n : Natural := 0
  state seen : Boolean := false

  action step
    () -> when n < limit and seen == false
          then n := n + 1
               seen := true
          end
  end
end
";

const COMMAS: &str = "component Counter(limit : Natural)
  state n : Natural := 0
  state seen : Boolean := false

  action step
    () -> when n < limit, seen == false
          then n := n + 1,
               seen := true
          end
  end
end
";

fn action(spec: &Spec) -> &allium_surface::ast::Action {
    spec.items
        .iter()
        .find_map(|i| match i {
            Item::Component(c) => c.members.iter().find_map(|m| match m {
                Member::Action(a) => Some(a),
                _ => None,
            }),
            _ => None,
        })
        .unwrap()
}

fn errors(src: &str) -> Vec<String> {
    match parse(src) {
        Ok(_) => Vec::new(),
        Err(es) => es.iter().map(|e| e.to_string()).collect(),
    }
}

/// Effects on lines of their own, at the column of the first, read as the list the commas made
/// (decided 2026-12-17, evening); a guard's `and` reads as the conditions the comma joined.
#[test]
fn effects_by_line_and_guards_by_and_read_as_the_commas_did() {
    let lines = parse(LINES).unwrap_or_else(|e| panic!("{e:?}"));
    let commas = parse(&format!("{COMMAS}{OLD}")).unwrap_or_else(|e| panic!("{e:?}"));
    let (a, b) = (action(&lines), action(&commas));
    assert_eq!(a.guard.len(), 2);
    assert_eq!(print_effects(a.effect_list()), print_effects(b.effect_list()));
    assert_eq!(a.guard.iter().map(allium_surface::printer::expr).collect::<Vec<_>>(), b.guard.iter().map(allium_surface::printer::expr).collect::<Vec<_>>());
}

fn print_effects(es: &[Effect]) -> Vec<String> {
    es.iter().map(allium_surface::printer::effect).collect()
}

/// `;` separates effects on one line.
#[test]
fn a_semicolon_separates_effects_on_one_line() {
    let src = LINES.replace("then n := n + 1\n               seen := true", "then n := n + 1; seen := true");
    let s = parse(&src).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(action(&s).effect_list().len(), 2);
}

/// In a file of the current surface, a comma between effects, a comma between guard
/// conditions and `asserts` are errors that say what replaces them.
#[test]
fn the_withdrawn_forms_are_errors_in_the_current_surface() {
    let e = errors(&format!("{}{CURRENT}", COMMAS.replace("when n < limit, seen == false", "when n < limit and seen == false")));
    assert!(e.iter().any(|m| m.contains("a comma between effects is withdrawn (decided 2026-12-17)")), "{e:?}");
    let e = errors(&format!("{}{CURRENT}", COMMAS.replace("then n := n + 1,\n               seen := true", "then n := n + 1\n               seen := true")));
    assert!(e.iter().any(|m| m.contains("a guard says \"and\" one way, `and`")), "{e:?}");
    let e = errors(&format!("type Account\ngiven partner(a : Account) : Account\nasserts mutual : Account |> all(a -> partner(partner(a)) == a)\n{CURRENT}"));
    assert!(e.iter().any(|m| m.contains("`asserts` is withdrawn (decided 2026-12-18, cold review Q10): an assumption is written `assume`")), "{e:?}");
    assert!(errors(&format!("{LINES}{CURRENT}")).is_empty());
}

/// A file of 2026-12-18 still reads them. A file declaring no surface reads them until the
/// withdrawal becomes the default (every fixture and test spec is dated or migrated, so that is
/// one change to `COMMAS_WITHDRAWN_BY_DEFAULT`).
#[test]
fn a_file_of_the_old_surface_still_reads_them() {
    let asserts = "type Account\ngiven partner(a : Account) : Account\nasserts mutual : Account |> all(a -> partner(partner(a)) == a)\n";
    assert!(errors(&format!("{COMMAS}{OLD}")).is_empty(), "{:?}", errors(&format!("{COMMAS}{OLD}")));
    assert!(errors(&format!("{asserts}{OLD}")).is_empty());
    let undated = !errors(COMMAS).is_empty() && !errors(asserts).is_empty();
    assert_eq!(undated, allium_surface::parser::commas_withdrawn_by_default(), "{:?}", errors(COMMAS));
}

/// `assume` names an assumption (decided 2026-12-18, cold review Q10), read as `asserts` was.
#[test]
fn assume_is_an_assumption() {
    let s = parse(&format!("type Account\ngiven partner(a : Account) : Account\nassume mutual : Account |> all(a -> partner(partner(a)) == a)\n{CURRENT}")).unwrap_or_else(|e| panic!("{e:?}"));
    assert!(s.items.iter().any(|i| matches!(i, Item::Member(Member::Claim(k)) if k.kind == ClaimKind::Asserts && k.name.text == "mutual")));
}

/// `todo`, with or without a note, is a placeholder (Lean's `sorry`; decided 2026-12-18) and
/// prints as written.
#[test]
fn todo_reads_with_or_without_a_note() {
    for (written, text) in [("todo", "todo"), ("todo(\"fee schedule from treasury\")", "todo(\"fee schedule from treasury\")")] {
        let src = format!("type Payment\ndimension Money of Natural\ndef fee(p : Payment) : Money = {written}\n");
        let s = parse(&src).unwrap_or_else(|e| panic!("{e:?}"));
        let printed = print(&s);
        assert!(printed.contains(&format!("= {text}")), "{printed}");
        let reread = parse(&printed).unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(print(&reread), printed);
    }
    let e = errors("type Payment\ndimension Money of Natural\ndef fee(p : Payment) : Money = todo(\"never closed)\n");
    assert!(e.iter().any(|m| m.contains("`todo(\"...\")`: the note is a quoted string on one line")), "{e:?}");
}

/// `iter` does something to each value (decided 2026-12-18, cold review Q9), read as the
/// effect on every value `all` was.
#[test]
fn iter_reads_as_the_effect_on_every_value() {
    let with_all = "component Reset\n  state held(k : Natural) : Boolean := false\n\n  action clear\n    () -> then Natural |> all(k -> held(k) := false)\n          end\n  end\nend\n";
    let with_iter = with_all.replace("|> all(", "|> iter(");
    let (a, b) = (parse(with_all).unwrap(), parse(&with_iter).unwrap_or_else(|e| panic!("{e:?}")));
    assert!(matches!(action(&b).effect_list(), [Effect::Every { .. }]));
    assert_eq!(print_effects(action(&a).effect_list()), print_effects(action(&b).effect_list()));
}
