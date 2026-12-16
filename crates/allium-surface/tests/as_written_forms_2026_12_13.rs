//! Forms the race-gallery specimens, the showcase ledger and the knowledge demo use as written
//! (allium-rnd, 2026-12-13), now read by the parser (provisional, for the authority): labelled
//! type arguments, a maybe as a type argument, or-patterns in match arms, `by` and `given` as
//! names where their reserved use cannot be meant, a `given` stating a fact, placeholders among a
//! proof's blocks, `satisfies` after `extends`, and imports over several lines.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, printer};

fn spec(src: &str) -> Spec {
    parse(src).unwrap_or_else(|e| panic!("{e:?}"))
}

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

fn action<'a>(c: &'a Component, name: &str) -> &'a Action {
    c.members
        .iter()
        .find_map(|m| match m {
            Member::Action(a) if a.name.text == name => Some(a),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no action {name}"))
}

#[test]
fn labelled_type_arguments_follow_the_positional_ones() {
    let s = spec("component W(to-a : Queue(ToTerminal, capacity := _, full := block, delivery := push))\nend\n");
    let ty = component(&s, "W").header()[0].ty.clone().unwrap();
    assert_eq!(ty.args.len(), 1);
    let labels: Vec<&str> = ty.labelled.iter().map(|(l, _)| l.text.as_str()).collect();
    assert_eq!(labels, ["capacity", "full", "delivery"]);
    assert_eq!(printer::type_expr(&ty), "Queue(ToTerminal, capacity := _, full := block, delivery := push)");
    // A positional argument after a labelled one is refused, saying why.
    let e = errors("component W(q : Queue(capacity := 8, T))\nend\n");
    assert!(e[0].contains("positional arguments come first"), "{e:?}");
}

#[test]
fn a_maybe_is_a_type_argument() {
    let s = spec("def next-holder : Distribution(DeskName?) = uniform([none])\n");
    let Item::Member(Member::Definition(d)) = &s.items[0] else { panic!() };
    let ResultType::Type(t) = &d.result else { panic!() };
    assert_eq!(printer::type_expr(t), "Distribution(DeskName?)");
}

#[test]
fn an_arm_may_list_several_patterns() {
    let src = "component C\n  action a\n    p -> then match step(p)\n           reading | posting(_) -> failed(p) := true\n           done                 -> ()\n         end\n         end\n  end\nend\n";
    let s = spec(src);
    let Effect::Match(m) = &action(component(&s, "C"), "a").effect_list()[0] else { panic!() };
    // One arm per pattern, the body shared.
    let pats: Vec<String> = m.arms.iter().map(|a| printer::expr(&a.pattern)).collect();
    assert_eq!(pats, ["reading", "posting(_)", "done"]);
    assert_eq!(m.arms[0].effects, m.arms[1].effects);
    // As a value too.
    let s = spec("def f(x : Mode) : Natural =\n  match x\n    read-then-post | versioned -> 1\n    conditional -> 2\n  end\n");
    let Item::Member(Member::Definition(d)) = &s.items[0] else { panic!() };
    let ExprKind::Match { arms, .. } = &d.body.kind else { panic!() };
    assert_eq!(arms.len(), 3);
}

#[test]
fn by_is_a_name_before_a_comma_a_parenthesis_or_a_colon_and_after_match() {
    let src = "component R\n  on <placeholder: delivery from inbox>\n    propose(by, tx, d) -> owed(by, tx) := true\n  end\n  action answers\n    (by, tx, d) -> when owed(by, tx) == true\n                   then match by\n                          p1 -> ()\n                          p2 -> ()\n                        end\n                   end\n  end\nend\n";
    let s = spec(src);
    let a = action(component(&s, "R"), "answers");
    assert_eq!(a.params[0].name.text, "by");
    // The `by` of a proof is still the keyword.
    let s = spec("component C\n  guarantee g : true by h\n  guarantee h : true\nend\npromise by proof-name\n");
    let Member::Claim(k) = &component(&s, "C").members[0] else { panic!() };
    assert_eq!(k.by[0].text, "h");
}

#[test]
fn given_is_a_name_against_a_parenthesis_or_a_dot() {
    let src = "component S(scratch : RecordStore)\n  state scratch.given(r : Rec) : Boolean := false\n  action hands\n    r -> when given(r) == false\n         then given(r) := true\n         end\n  end\nend\n";
    let s = spec(src);
    let c = component(&s, "S");
    let Member::State(st) = &c.members[0] else { panic!() };
    assert_eq!((st.store.as_ref().unwrap().text.as_str(), st.name.text.as_str()), ("scratch", "given"));
    assert_eq!(action(c, "hands").guard.len(), 1);
    // `given name ...` still declares.
    let s = spec("component S\n  given limit : Natural\nend\n");
    assert!(matches!(&component(&s, "S").members[0], Member::Given(g) if g.name.text == "limit"));
}

#[test]
fn a_given_may_state_a_fact() {
    let src = "component R\n  given decodes-big-endian :\n    Record |> all(r -> encoding(r) == big-endian implies decoded(r) == sent(r))\nend\n";
    let s = spec(src);
    let Member::Given(g) = &component(&s, "R").members[0] else { panic!() };
    assert!(matches!(g.fact.as_ref().map(|f| &f.kind), Some(ExprKind::Quantified { .. })));
    assert!(printer::print(&s).contains("given decodes-big-endian : Record |> all(r ->"), "{}", printer::print(&s));
}

#[test]
fn a_proof_may_hold_placeholders_among_its_blocks() {
    let src = "proof p satisfies Invariant(C, g)\n  <placeholder: in the cells where check = token-check>\n  holds(s) do\n    true\n  end\nend\n";
    let s = spec(src);
    let Item::Proof(p) = &s.items[0] else { panic!() };
    assert_eq!(p.blocks.len(), 1);
    assert_eq!(p.placeholders[0].text, "in the cells where check = token-check");
}

#[test]
fn satisfies_may_follow_extends() {
    let s = spec("component P extends SnapshotStore\n  satisfies PredicateReads(requests, replies)\n  state n : Natural := 0\nend\n");
    let c = component(&s, "P");
    assert_eq!(c.extends[0].text, "SnapshotStore");
    assert_eq!(c.satisfies[0].name.text, "PredicateReads");
    assert_eq!(c.members.len(), 1);
}

#[test]
fn an_import_may_run_over_several_lines() {
    let s = spec("import store refer [RecordStore,\n  TransactionalStore,\n  Memory]\n");
    let Item::Import(i) = &s.items[0] else { panic!() };
    assert_eq!(i.names.len(), 3);
}
