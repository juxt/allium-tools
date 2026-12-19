//! Forms the race-gallery specimens use that the parser now reads (2026-12-13, provisional, for
//! the authority): placeholders where a type goes, a placeholder event head, `before(...)` and
//! `by` as names, `<placeholder>` with no text, arguments after `extends`, and an effect after a
//! `match` that belongs to the list the match is in.

use allium_surface::ast::*;

/// Read in the surface of 2026-12-18, the one these specs are written in: commas between effects
/// and guard conditions, `asserts` (withdrawn since, night plan item 6).
fn dated<R>(f: impl FnOnce() -> R) -> R {
    allium_surface::parser::reading_surface_of(allium_surface::parser::COMMA_SURFACE, f)
}

fn parse(src: &str) -> Result<allium_surface::ast::Spec, Vec<allium_surface::ParseError>> {
    dated(|| allium_surface::parse(src))
}

fn spec(src: &str) -> Spec {
    parse(src).unwrap_or_else(|e| panic!("{e:?}"))
}

#[test]
fn placeholders_where_types_go() {
    let s = spec("type Value(s : Slot) = <placeholder: the type a slot holds>\ntype M = m(x : <placeholder: a log>)\n");
    let Item::Member(Member::Type(t)) = &s.items[0] else { panic!() };
    assert!(matches!(&t.definition, Some(TypeDef::Placeholder(p)) if p.text == "the type a slot holds"));
    assert_eq!(allium_surface::parser::placeholder_types(&s), ["type `Value` = <placeholder: the type a slot holds>", "<placeholder: a log>"]);
}

#[test]
fn before_and_by_as_names_and_a_bare_placeholder() {
    let s = spec("def before(log, y) = log |> take-while(e -> id(e) != id(y))\ntype Posting = interest(d : Day, by : Holder)\ntype Day\ntype Holder\ndef x = f(<placeholder>)\n");
    assert_eq!(s.items.len(), 5);
}

#[test]
fn a_placeholder_event_head_and_extends_with_arguments() {
    let s = spec("component C(r : QueueOut(T)) extends B(T, o)\n  on <placeholder: delivery from r>\n    t -> ()\n  end\nend\n");
    let Item::Component(c) = &s.items[0] else { panic!() };
    assert_eq!(c.extends_args[0].len(), 2);
    let Member::Action(a) = &c.members[0] else { panic!() };
    assert!(matches!(&a.on, Some(Expr { kind: ExprKind::Apply { function, .. }, .. }) if matches!(function.kind, ExprKind::Placeholder(_))));
}

#[test]
fn an_effect_left_of_the_arms_belongs_to_the_enclosing_list() {
    let src = "component C\n  action a\n    () -> then match x\n                 some(y) -> z := y\n                 none    -> ()\n         end,\n               w := 1\n          end\n  end\nend\n";
    let s = spec(src);
    let Item::Component(c) = &s.items[0] else { panic!() };
    let Member::Action(a) = &c.members[0] else { panic!() };
    assert_eq!(a.effect_list().len(), 2, "{:?}", a.effect_list());
}
