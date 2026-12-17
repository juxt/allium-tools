//! Inputs, internal actions and outputs told apart by form (decided 2026-12-12, PRIN-10): `on
//! event(args) then ...` for an input, with no guard; `action name when ... then ...` for the
//! component's own step; `()` for the effect that changes nothing; `with` withdrawn. And
//! `entity T(key : K)`, business identity.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, printer};

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

fn first_action(src: &str) -> Action {
    let s = parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let Item::Component(c) = &s.items[0] else { panic!() };
    let Member::Action(a) = &c.members[0] else { panic!("{:?}", c.members) };
    a.clone()
}

#[test]
fn an_input_names_its_event_and_binds_what_its_patterns_bind() {
    let a = first_action("component C\n  on replies.deliver\n    (p, a) -> n := 1\n  end\nend\n");
    assert!(a.is_input());
    assert_eq!(a.name.text, "replies.deliver");
    assert_eq!(a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>(), ["p", "a"]);
    assert_eq!(printer::expr(a.on.as_ref().unwrap()), "replies.deliver(p, a)");
    // A request sent to the component, and a typed parameter as in a provider.
    let a = first_action("component C\n  on pay\n    p -> n := 1\n  end\nend\n");
    assert_eq!((a.name.text.as_str(), a.params.len()), ("pay", 1));
    // An input a contract declares, by its type (2026-12-16).
    let a = first_action("contract C\n  on append : T\nend\n");
    assert_eq!(a.params[0].ty.as_ref().map(printer::type_expr).as_deref(), Some("T"));
}

#[test]
fn unit_is_the_effect_that_changes_nothing() {
    let a = first_action("component C\n  on timer.fires\n    p -> match step(p)\n      waiting -> n := 1\n      _ -> ()\n         end\n  end\nend\n");
    let Effect::Match(m) = &a.effect_list()[0] else { panic!() };
    assert!(matches!(m.arms[1].effects.as_slice(), [Effect::Nothing(_)]));
    let a = first_action("component C\n  action restarts\n    () -> then () end\n  end\nend\n");
    assert!(matches!(a.effect_list(), [Effect::Nothing(_)]));
    // It prints back as written.
    let s = parse("component C\n  on timer.fires\n    p -> ()\n  end\nend\n").unwrap();
    assert!(printer::print(&s).contains("on timer.fires\n    p ->\n      ()\n  end"), "{}", printer::print(&s));
}

#[test]
fn an_input_takes_no_guard() {
    let e = errors("component C\n  on source.hand\n    when ready\nend\n");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("an input takes no `when` (decided 2026-12-12): an input cannot be refused"), "{e:?}");
    assert!(e[0].contains("Decide inside its arms"), "{e:?}");
}

#[test]
fn with_is_withdrawn_and_points_to_on() {
    let src = "component C\n  action receive\n    r -> with source.hand(r)\n         then n := 1\n         end\n  end\nend\n";
    let e = errors(src);
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].starts_with("3:10: `with` is withdrawn (decided 2026-12-12): an input is handled with `on`; write `on source.hand` with the arm `r -> ...` in place of `action receive ... with source.hand(r)`"), "{e:?}");
    // The older fixtures are read in the older surface only when asked.
    let a = allium_surface::parser::reading_withdrawn_with(|| parse(src)).unwrap();
    assert!(errors(src).len() == 1);
    let Item::Component(c) = &a.items[0] else { panic!() };
    let Member::Action(a) = &c.members[0] else { panic!() };
    assert!(a.with.is_some());
}

#[test]
fn an_entity_may_declare_its_business_identity() {
    let s = parse("entity Transfer(key : IdempotencyKey)\n").unwrap();
    let Item::Member(Member::Entity(e)) = &s.items[0] else { panic!() };
    assert_eq!(e.identity[0].name.text, "key");
    assert_eq!(printer::print(&s).trim(), "entity Transfer(key : IdempotencyKey)");
    let e = errors("entity Transfer(key)\n");
    assert!(e[0].contains("the business identity of entity `Transfer` names its type"), "{e:?}");
}
