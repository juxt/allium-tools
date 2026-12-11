//! The payment intake as it stands after the decisions of 2026-12-11 (allium-rnd
//! frontier/showcase/allium/PaymentIntakeOnLibrary.allium, with its history placeholders written in
//! provisional forms; see the fixture's header), and the library files it is composed with.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, print};

const SPEC: &str = include_str!("fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LOG: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium");
const STORE: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium");
const KAFKA: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium");

fn parse_ok(src: &str) -> Spec {
    match parse(src) {
        Ok(spec) => spec,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            panic!("parse failed:\n{}", lines.join("\n"));
        }
    }
}

fn components(spec: &Spec) -> Vec<&Component> {
    spec.items.iter().filter_map(|i| match i { Item::Component(c) => Some(c), _ => None }).collect()
}

fn component<'a>(spec: &'a Spec, name: &str) -> &'a Component {
    components(spec).into_iter().find(|c| c.name.text == name).unwrap_or_else(|| panic!("no component {name}"))
}

fn action<'a>(c: &'a Component, name: &str) -> &'a Action {
    c.members.iter().find_map(|m| match m { Member::Action(a) if a.name.text == name => Some(a), _ => None }).unwrap()
}

fn claim<'a>(c: &'a Component, name: &str) -> &'a Claim {
    c.members.iter().find_map(|m| match m { Member::Claim(x) if x.name.text == name => Some(x), _ => None }).unwrap()
}

#[test]
fn every_file_parses_and_prints_back_to_the_same_tree() {
    for src in [SPEC, LOG, STORE, KAFKA] {
        let spec = parse_ok(src);
        let printed = print(&spec);
        assert_eq!(parse_ok(&printed), spec, "printed:\n{printed}");
        // The printer is a fixed point.
        assert_eq!(print(&parse_ok(&printed)), printed);
    }
}

#[test]
fn the_world_sits_outside_the_component_and_the_header_is_a_telescope() {
    let spec = parse_ok(SPEC);
    let world: Vec<&Member> = spec.items.iter().filter_map(|i| match i { Item::Member(m) => Some(m), _ => None }).collect();
    assert_eq!(world.iter().filter(|m| matches!(m, Member::Given(_))).count(), 6);
    let Some(Member::Dimension(money)) = world.iter().copied().find(|m| matches!(m, Member::Dimension(_))) else { panic!() };
    assert!(money.of);
    assert_eq!(money.carrier.name.text, "Natural");
    let Some(Member::Type(posting)) = world.iter().copied().find(|m| matches!(m, Member::Type(t) if t.name.text == "Posting")) else { panic!() };
    let Some(TypeDef::Sum(alts)) = &posting.definition else { panic!() };
    assert_eq!(alts.iter().map(|a| a.name.text.as_str()).collect::<Vec<_>>(), ["debited", "credited"]);
    assert_eq!(alts[0].payload.len(), 3);
    let intake = component(&spec, "PaymentIntake");
    let header: Vec<&str> = intake.header().iter().map(|p| p.name.text.as_str()).collect();
    assert_eq!(header, ["source", "ack-point", "ledger", "scratch", "replies", "postings", "dead-letters"]);
    assert_eq!(allium_surface::printer::type_expr(intake.header()[6].ty.as_ref().unwrap()), "AppendLog(source.Record)");
    let balance = intake.members.iter().find_map(|m| match m { Member::State(s) if s.name.text == "balance" => Some(s), _ => None }).unwrap();
    assert_eq!(balance.store.as_ref().unwrap().text, "ledger");
    assert_eq!(allium_surface::printer::expr(balance.start.as_ref().unwrap()), "opening-balance(a)");
    let answer = intake.members.iter().find_map(|m| match m { Member::State(s) if s.name.text == "answer" => Some(s), _ => None }).unwrap();
    assert!(answer.result.as_ref().unwrap().maybe);
}

#[test]
fn nested_matches_follow_their_columns() {
    let spec = parse_ok(SPEC);
    let intake = component(&spec, "PaymentIntake");
    let receive = action(intake, "receive");
    let [Effect::Match(m)] = receive.effect_list() else { panic!("{:?}", receive.effects) };
    let arms: Vec<String> = m.arms.iter().map(|a| allium_surface::printer::expr(&a.pattern)).collect();
    assert_eq!(arms, ["some(t)", "none"]);
    let [Effect::Assign { .. }, Effect::Match(inner)] = m.arms[0].effects.as_slice() else { panic!() };
    assert_eq!(inner.arms.len(), 2);
    assert!(matches!(&inner.arms[1].effects[..], [Effect::Bare(Expr { kind: ExprKind::Placeholder(_), .. })]));
    let settle = action(intake, "settle");
    let [Effect::Match(m)] = settle.effect_list() else { panic!() };
    let [Effect::Match(on_balance)] = m.arms[1].effects.as_slice() else { panic!() };
    let arms: Vec<String> = on_balance.arms.iter().map(|a| allium_surface::printer::expr(&a.pattern)).collect();
    assert_eq!(arms, ["true", "false"]);
    assert_eq!(on_balance.arms[0].effects.len(), 7);
    assert!(action(intake, "commit").effects.is_none());
}

#[test]
fn the_provisional_claim_forms_read() {
    let spec = parse_ok(SPEC);
    let intake = component(&spec, "PaymentIntake");
    let p = |name: &str| allium_surface::printer::expr(claim(intake, name).body.as_ref().unwrap());
    assert_eq!(p("lockstep"), "every t. (answer(key(t)) = some(paid)) = (debited(from(t), amount(t), t) in postings)");
    assert_eq!(
        p("paid-means-debited"),
        "every t. answered(t, paid) in replies implies debited(from(t), amount(t), t) in postings before answered(t, paid)"
    );
    let ExprKind::Quantified { body, .. } = &claim(intake, "same-key-same-answer").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { right, .. } = &body.kind else { panic!() };
    assert!(matches!(right.kind, ExprKind::OverLog { quantifier: Quantifier::Every, .. }));
    assert!(p("decisions-match-ledger").contains("sum(m for each distinct credited(from(t), m, u) in postings before answered(t, a) where u <> t)"));
    // The frame bound's `before` is not read as a log's prefix.
    let ExprKind::Binary { right, .. } = &claim(intake, "prompt-answer").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Quantified { body, .. } = &right.kind else { panic!() };
    assert!(matches!(body.kind, ExprKind::Before { .. }), "{body:?}");
    let cache = component(&spec, "TrustedCache");
    assert_eq!(cache.extends.iter().map(|n| n.text.as_str()).collect::<Vec<_>>(), ["VolatileStore"]);
    assert_eq!(claim(cache, "keeps-writes-across-restarts").kind, ClaimKind::Asserts);
}

#[test]
fn the_deployment_is_call_style_with_alternatives_in_arguments() {
    let spec = parse_ok(SPEC);
    let d = spec.items.iter().find_map(|i| match i { Item::Deploy(d) => Some(d), _ => None }).unwrap();
    assert!(d.name.is_none());
    let bindings: Vec<&Binding> = d.members.iter().filter_map(|m| match m { DeployMember::Binding(b) => Some(b), _ => None }).collect();
    let names: Vec<&str> = bindings.iter().map(|b| b.names[0].text.as_str()).collect();
    assert_eq!(names, ["ledger-db", "payments-out", "out", "intake"]);
    assert_eq!(bindings[0].alternatives.len(), 3);
    let ExprKind::Apply { args, .. } = &bindings[3].alternatives[0].kind else { panic!() };
    let ack = args.iter().find(|a| a.label.as_deref() == Some("ack-point")).unwrap();
    assert!(matches!(&ack.value.kind, ExprKind::Choice(alts) if alts.len() == 2));
}

#[test]
fn the_libraries_publish_contracts_with_parameters() {
    let log = parse_ok(LOG);
    let append = component(&log, "AppendLog");
    assert_eq!(append.kind, ComponentKind::Contract);
    assert_eq!(append.header().len(), 1);
    assert!(action(append, "append").effects.is_none());
    let kafka = parse_ok(KAFKA);
    let k = component(&kafka, "Kafka-3-7-1");
    assert_eq!(k.satisfies.iter().map(|t| t.name.text.as_str()).collect::<Vec<_>>(), ["DurableLog", "AppendLog"]);
    let store = parse_ok(STORE);
    let outbox = component(&store, "Outbox");
    assert_eq!(outbox.header().len(), 2);
    let durable = component(&store, "DurableStore");
    let lands = action(durable, "write-lands");
    assert_eq!(lands.guard.len(), 1);
    assert!(matches!(lands.effect_list(), [Effect::Assign { .. }, Effect::Assign { .. }]));
}

#[test]
fn a_misaligned_arm_is_an_error() {
    let src = "component C
  action a(x)
    then match x
      some(y) ->
        b(y) := true
        none ->
          b(x) := false
end
";
    let errs = parse_with_recovery(src).errors;
    assert!(!errs.is_empty(), "accepted a misaligned arm");
    assert!(errs[0].message.contains("a new arm at column 7"), "{}", errs[0]);
}

#[test]
fn some_is_both_a_constructor_and_a_quantifier() {
    let spec = parse_ok("component C
  guarantee g : some x. x = some(y)
  guarantee h : some (n : N). n = n
end
");
    let c = components(&spec)[0];
    let ExprKind::Quantified { body, .. } = &claim(c, "g").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { right, .. } = &body.kind else { panic!() };
    assert!(matches!(right.kind, ExprKind::Apply { .. }));
    assert!(matches!(claim(c, "h").body.as_ref().unwrap().kind, ExprKind::Quantified { .. }));
}
