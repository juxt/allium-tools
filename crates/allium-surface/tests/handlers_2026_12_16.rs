//! Handlers are functions of their event; one form only (allium-rnd DECISIONS 2026-12-16; sketch
//! `frontier/increments/handlers-as-functions-sketch.md`). A handler's body is a list of arms, as
//! in `match`; a new name is introduced only on the left of `->`; a contract states an event's
//! type, not a name. The old form is rejected with a message showing the new one, and the
//! migration aid rewrites specs.

use allium_surface::ast::*;
use allium_surface::{migrate, parse, parse_with_recovery, printer};

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

fn actions(src: &str) -> Vec<Action> {
    let s = parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let Item::Component(c) = &s.items[0] else { panic!() };
    c.members.iter().filter_map(|m| match m { Member::Action(a) => Some(a.clone()), _ => None }).collect()
}

#[test]
fn the_old_handler_form_is_rejected_with_the_new_form_shown() {
    let e = errors("component C\n  on timer.fires(p) then\n    match step(p)\n      waiting -> n := 1\n      _ -> ()\nend\n");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].starts_with("2:3: `on timer.fires(p) then ...` is withdrawn: handlers are functions of their event (decided 2026-12-16), so a handler is a list of arms, as in `match`, closed by `end`. Write `on timer.fires`, then its arms, `p -> ...`"), "{e:?}");
    // No payload, and several parts.
    let e = errors("component C\n  on crash\n    then n := 0\nend\n");
    assert!(e[0].contains("Write `on crash`, then its arms, `() -> ...`"), "{e:?}");
    let e = errors("component C\n  on write(s, v) then ()\nend\n");
    assert!(e[0].contains("Write `on write`, then its arms, `(s, v) -> ...`"), "{e:?}");
    // A contract's event with typed names: its type.
    let e = errors("contract Q(T : Type)\n  on send(m : T)\nend\n");
    assert!(e[0].contains("a contract states an event's type, not a name (handlers are functions of their event (decided 2026-12-16)). Write `on send : T`"), "{e:?}");
    let e = errors("contract Q(T : Type)\n  action deliver(m : T)\nend\n");
    assert!(e[0].contains("Write `action deliver : T`"), "{e:?}");
    let e = errors("contract S\n  on write(s : Slot, v : Value(s))\nend\n");
    assert!(e[0].contains("Write `on write : (s : Slot, v : Value(s))`"), "{e:?}");
}

#[test]
fn a_single_arm_with_a_plain_name_binds_the_payload() {
    let [a] = actions("component C\n  on timer.fires\n    p -> n := 1\n  end\nend\n").try_into().unwrap();
    assert!(a.is_input());
    assert_eq!(a.name.text, "timer.fires");
    assert_eq!(a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>(), ["p"]);
    assert_eq!(printer::expr(a.on.as_ref().unwrap()), "timer.fires(p)");
    assert!(matches!(a.effect_list(), [Effect::Assign { .. }]));
    // `_`, `()` and the parts of an event are names too: no `match`.
    let [u, n, two] = actions("component C\n  on a.x\n    _ -> ()\n  end\n\n  on b.y\n    () -> n := 0\n  end\n\n  on c.z\n    (s, v) -> n := 1\n  end\nend\n").try_into().unwrap();
    assert_eq!(printer::expr(u.on.as_ref().unwrap()), "a.x(_)");
    assert!(matches!(&n.on.as_ref().unwrap().kind, ExprKind::Apply { args, .. } if args.is_empty()) && n.params.is_empty());
    assert_eq!(printer::expr(two.on.as_ref().unwrap()), "c.z(s, v)");
    assert_eq!(two.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>(), ["s", "v"]);
}

#[test]
fn arms_that_take_the_payload_apart_are_a_match_on_it() {
    let [a] = actions("component C\n  on replies.deliver\n    answered(p, _) -> n := 1\n    declined(p) -> ()\n  end\nend\n").try_into().unwrap();
    // The payload is matched under a name of its own, which the spec never writes.
    assert_eq!(a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>(), ["m"]);
    let [Effect::Match(m)] = a.effect_list() else { panic!("{:?}", a.effects) };
    assert_eq!(printer::expr(&m.scrutinee), "m");
    assert_eq!(m.arms.iter().map(|r| printer::expr(&r.pattern)).collect::<Vec<_>>(), ["answered(p, _)", "declined(p)"]);
    // A component that already uses `m` gets another name.
    let [a] = actions("component C(m : Natural)\n  on r.deliver\n    pay(p) -> ()\n  end\nend\n").try_into().unwrap();
    assert_eq!(a.params[0].name.text, "m1");
    // It prints back as written.
    let s = parse("component C\n  on replies.deliver\n    answered(p, _) ->\n      n := 1\n  end\nend\n").unwrap();
    assert!(printer::print(&s).contains("  on replies.deliver\n    answered(p, _) ->\n      n := 1\n  end"), "{}", printer::print(&s));
}

#[test]
fn a_contract_states_an_events_type() {
    let s = parse("contract Q(T : Type)\n  on send : T\n  on take\n  action deliver : T\n  on write : (s : Slot, v : Value(s))\nend\n").unwrap();
    let Item::Component(c) = &s.items[0] else { panic!() };
    let acts: Vec<&Action> = c.members.iter().filter_map(|m| match m { Member::Action(a) => Some(a), _ => None }).collect();
    let shown = |a: &Action| a.params.iter().map(|p| format!("{} : {}", p.name.text, p.ty.as_ref().map(printer::type_expr).unwrap_or_default())).collect::<Vec<_>>();
    assert_eq!(shown(acts[0]), ["_ : T"]);
    assert!(acts[0].is_input() && acts[0].effects.is_none());
    assert!(acts[1].params.is_empty() && acts[1].effects.is_none());
    assert_eq!(shown(acts[2]), ["_ : T"]);
    assert!(!acts[2].is_input());
    // Several parts keep their names: a later part's type may name an earlier one.
    assert_eq!(shown(acts[3]), ["s : Slot", "v : Value(s)"]);
    // Printed as written.
    let p = printer::print(&s);
    for line in ["on send : T", "action deliver : T", "on write : (s : Slot, v : Value(s))"] {
        assert!(p.contains(line), "{p}");
    }
}

#[test]
fn the_migration_rewrites_each_old_form_and_checks_it_reads_the_same() {
    let old = "contract Q(T : Type)\n  on send(m : T)\n  action deliver(m : T)   -- the consumer's end\nend\n\ncomponent C(r : QueueOut(Request), timer : Timeout(P))\n  state taken : Natural = 0\n\n  on r.deliver(m) then\n    match m\n      pay(p) ->\n        taken := taken + 1\n\n  on timer.fires(p)\n    then taken := 0\n\n  on crash then ()\nend\n";
    let m = migrate::handlers(old).unwrap();
    assert_eq!(
        m.text,
        "contract Q(T : Type)\n  on send : T\n  action deliver : T   -- the consumer's end\nend\n\ncomponent C(r : QueueOut(Request), timer : Timeout(P))\n  state taken : Natural = 0\n\n  on r.deliver\n    pay(p) ->\n      taken := taken + 1\n  end\n\n  on timer.fires\n    p -> taken := 0\n  end\n\n  on crash\n    () -> ()\n  end\nend\n"
    );
    assert_eq!(m.notes.len(), 5, "{:?}", m.notes);
    assert!(m.notes[2].starts_with("line 9: `on r.deliver(m) then` -> `on r.deliver` with the arms of `match m`, and `end`"), "{:?}", m.notes);
    // The new text reads; the old one does not.
    assert!(errors(&m.text).is_empty());
    assert_eq!(errors(old).len(), 5);
    // Run again, it changes nothing.
    let again = migrate::handlers(&m.text).unwrap();
    assert_eq!(again.text, m.text);
    assert!(again.notes.is_empty());
}
