//! What race-gallery specimen 04 (allium-rnd frontier/race-gallery/04-timeout-late-reply.allium,
//! revised 2026-12-12) and the version-2 libraries need from the parser: functions of two
//! arguments, `true`, `false` and `_` as arms, placeholders whose text holds `>`, instances in a
//! composition, `when` before `with` (the withdrawn form, read only for older fixtures), and
//! `end(` as a name. The specimen fixture is in the evening forms (`on`, `()`) since 2026-12-12.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, printer};

const SPECIMEN: &str = include_str!("fixtures/2026-12-12/04-timeout-late-reply.allium");
const LOG: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/log/log.allium");
const STORE: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/store/store.allium");
const KAFKA: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/kafka-3-7-1/kafka-3-7-1.allium");

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

fn component<'a>(s: &'a Spec, name: &str) -> &'a Component {
    s.items
        .iter()
        .find_map(|i| match i {
            Item::Component(c) if c.name.text == name => Some(c),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no component {name}"))
}

#[test]
fn the_specimen_and_its_libraries_parse() {
    for (name, src) in [("04", SPECIMEN), ("log", LOG), ("store", STORE), ("kafka-3-7-1", KAFKA)] {
        assert_eq!(errors(src), Vec::<String>::new(), "{name}");
    }
}

#[test]
fn a_function_of_two_arguments_is_a_tuple_before_an_arrow() {
    let s = parse(SPECIMEN).unwrap();
    let c = component(&s, "PaymentService").clone();
    let Member::Claim(k) = c.members.iter().find(|m| matches!(m, Member::Claim(k) if k.name.text == "debited-at-most-once")).unwrap() else { unreachable!() };
    let text = printer::expr(k.body.as_ref().unwrap());
    assert!(text.contains("reduce(0, (n, _) -> n + 1)"), "{text}");
    // A tuple not followed by `->` is refused, saying what it is for.
    let e = errors("component C\n  guarantee g : f((a, b))\nend\n");
    assert!(e[0].contains("parameters in parentheses start a function"), "{e:?}");
}

#[test]
fn true_false_and_underscore_are_arms_and_a_unit_stays_on_its_line() {
    let s = parse(SPECIMEN).unwrap();
    let desk = component(&s, "PaymentDesk");
    let arms = |input: &str| -> Vec<String> {
        let a = desk.members.iter().find_map(|m| match m {
            Member::Action(a) if a.name.text == input => Some(a),
            _ => None,
        });
        let Effect::Match(m) = a.unwrap().effect_list().last().unwrap() else { panic!() };
        m.arms.iter().map(|a| printer::expr(&a.pattern)).collect()
    };
    assert_eq!(arms("timer.fires"), ["waiting", "_"]);
    // A handler whose arm takes its payload apart is a `match` on the payload (2026-12-16).
    assert_eq!(arms("replies.deliver"), ["answered(p, a)"]);
    // `tries(p) + 1` ends its line: the `false` below starts an arm, not a quantity `1 false`.
    let src = "component C\n  action a\n    p -> then match x\n           true  -> n := n + 1\n           false -> n := 0\n         end\n         end\n  end\nend\n";
    assert_eq!(errors(src), Vec::<String>::new());
}

#[test]
fn a_placeholder_may_hold_comparisons_arrows_and_brackets() {
    for text in ["e > epoch", "a <> b", "t >= n", "a -> b", "x < y", "<x>"] {
        let src = format!("component C\n  action go\n    () -> then <placeholder: {text}>\n          end\n  end\nend\n");
        let s = parse(&src).unwrap_or_else(|e| panic!("{text}: {e:?}"));
        let Member::Action(a) = &component(&s, "C").members[0] else { panic!() };
        let Effect::Bare(Expr { kind: ExprKind::Placeholder(t), .. }) = &a.effect_list()[0] else { panic!() };
        assert_eq!(t, text);
    }
}

/// The composition's `desk = ...` and `server = ...` are read as values named bare; that they
/// are instances is decided by their type once the components are known (decided 2026-12-17).
#[test]
fn a_composition_holds_instances() {
    let s = parse(SPECIMEN).unwrap();
    let sys = component(&s, "PaymentSystem");
    let names: Vec<&str> = sys
        .members
        .iter()
        .filter_map(|m| match m {
            Member::Definition(d) if d.params.is_empty() => Some(d.name.text.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(names, ["desk", "server"]);
}

#[test]
fn when_may_come_before_with_in_the_withdrawn_form() {
    let src = "component C\n  action take\n    r -> when ready\n         with source.hand(r)\n         then n := 1\n         end\n  end\nend\n";
    let s = allium_surface::parser::reading_withdrawn_with(|| parse(src)).unwrap();
    let Member::Action(a) = &component(&s, "C").members[0] else { panic!() };
    assert!(a.with.is_some());
    assert_eq!(a.guard.len(), 1);
}

#[test]
fn end_written_against_a_parenthesis_is_a_name() {
    let s = parse(KAFKA).unwrap();
    let k = component(&s, "Kafka-3-7-1");
    assert!(k.members.iter().any(|m| matches!(m, Member::State(st) if st.name.text == "end")));
}
