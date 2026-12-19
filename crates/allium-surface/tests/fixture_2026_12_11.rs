//! The payment intake as it stands after the decisions of 2026-12-11 (allium-rnd
//! frontier/showcase/allium/PaymentIntakeOnLibrary.allium; the fixture's header lists what it
//! changes), and the library files it is composed with.

use allium_surface::ast::*;
use allium_surface::{parse, parse_with_recovery, print};

const SPEC: &str = include_str!("fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
/// The spec as it stands in allium-rnd, read where that checkout sits beside this one.
const RND: &str = "../../../allium-rnd/frontier/showcase/allium/PaymentIntakeOnLibrary.allium";
const LOG: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium");
const STORE: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium");
const KAFKA: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium");

/// The fixtures here are in the surface of 2026-12-11 (`with`); a copy stripped of its comments
/// loses the marker that says so, so they are read in that surface throughout.
fn parse_ok(src: &str) -> Spec {
    match allium_surface::parser::reading_withdrawn_with(|| parse(src)) {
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
    assert_eq!(alts.iter().map(|a| a.name.text.as_str()).collect::<Vec<_>>(), ["entry"]);
    assert_eq!(alts[0].payload.len(), 4);
    let intake = component(&spec, "PaymentIntake");
    let header: Vec<&str> = intake.header().iter().map(|p| p.name.text.as_str()).collect();
    assert_eq!(header, ["source", "ack-point", "ledger", "scratch", "order", "replies", "postings", "dead-letters"]);
    assert_eq!(allium_surface::printer::type_expr(intake.header()[5].ty.as_ref().unwrap()), "AppendLog(Reply, order)");
    assert_eq!(allium_surface::printer::type_expr(intake.header()[7].ty.as_ref().unwrap()), "AppendLog(source.Record)");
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
    assert_eq!(on_balance.arms[0].effects.len(), 6);
    assert!(action(intake, "commit").effects.is_none());
}

#[test]
fn claims_are_sequence_combinators_joined_by_pipes() {
    let spec = parse_ok(SPEC);
    let intake = component(&spec, "PaymentIntake");
    // The public promises are the contract's (2026-12-11); the proof steps stay in the component.
    let service = component(&spec, "PaymentService");
    let p = |name: &str| {
        let c = if name == "lockstep" || name == "prompt-answer" { intake } else { service };
        allium_surface::printer::expr(claim(c, name).body.as_ref().unwrap())
    };
    assert_eq!(p("lockstep"), "Transfer |> all(t -> postings |> contains(entry(x, _, _, _) -> x == t) implies answer(key(t)) == some(paid))");
    assert_eq!(
        p("same-key-same-answer"),
        "Transfer |> all(t -> Transfer |> all(u -> key(t) == key(u) implies replies |> filter(e -> match e\n      answered(x, _) -> x == t or x == u\n      _ -> false\n    end) |> map(answered(_, a) -> a) |> all-equal))"
    );
    assert_eq!(
        p("paid-means-debited"),
        "Transfer |> all(t -> replies |> contains(answered(x, paid) -> x == t) implies merge([postings, replies]) |> take-while(not(answered(x, paid) -> x == t)) |> contains(entry(x, _, _, _) -> x == t))"
    );
    // `not((p1 | p2) -> c)`: the opposite of a predicate over alternatives, which print in
    // parentheses.
    assert!(p("decisions-match-ledger").contains("take-while(not((entry(x, _, _, _) | answered(x, _)) -> x == t))"), "{}", p("decisions-match-ledger"));
    // The pipe is looser than arithmetic and tighter than comparison; it groups to the left.
    let ExprKind::Quantified { body, .. } = &claim(service, "same-entry-for-each-transfer").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Pipe, left, right } = &body.kind else { panic!("{body:?}") };
    assert!(matches!(left.kind, ExprKind::Binary { op: BinaryOp::Pipe, .. }));
    assert!(matches!(right.kind, ExprKind::Name(ref n) if n == "all-equal"));
    // `a = match ...`: a match used as a value, its arms on lines of their own.
    let ExprKind::Quantified { body, .. } = &claim(service, "decisions-match-ledger").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Implies, right, .. } = &body.kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Eq, right, .. } = &right.kind else { panic!() };
    let ExprKind::Match { scrutinee, arms } = &right.kind else { panic!("{right:?}") };
    assert!(matches!(scrutinee.kind, ExprKind::Binary { op: BinaryOp::Ge, .. }));
    assert_eq!(arms.iter().map(|a| allium_surface::printer::expr(&a.pattern)).collect::<Vec<_>>(), ["true", "false"]);
    // The frame bound's `before` is still read; its answer is a placeholder.
    let ExprKind::Binary { right, .. } = &claim(intake, "prompt-answer").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Quantified { body, .. } = &right.kind else { panic!() };
    assert!(matches!(body.kind, ExprKind::Before { .. }), "{body:?}");
    let cache = component(&spec, "TrustedCache");
    assert_eq!(cache.extends.iter().map(|n| n.text.as_str()).collect::<Vec<_>>(), ["VolatileStore"]);
    assert_eq!(claim(cache, "keeps-writes-across-restarts").kind, ClaimKind::Asserts);
}

fn world_defs(spec: &Spec) -> Vec<&Definition> {
    spec.items.iter().filter_map(|i| match i { Item::Member(Member::Definition(d)) => Some(d), _ => None }).collect()
}

#[test]
fn definitions_are_written_with_def() {
    let spec = parse_ok(SPEC);
    // Declared outside the component (2026-12-11), beside the world and the contract.
    let defs = world_defs(&spec);
    assert_eq!(defs.iter().map(|d| d.name.text.as_str()).collect::<Vec<_>>(), ["same-currency-as", "ledger-balance", "ledger-step", "quick", "two-transfers"]);
    assert_eq!(
        allium_surface::printer::definition(defs[1]),
        "def ledger-balance(a : Account, s) : Integer = s |> filter(entry(_, _, _, _)) |> distinct-by(entry(u, _, _, _) -> u) |> reduce(opening-balance(a), ledger-step(a))"
    );
    // Nested matches follow their columns: the inner arms end where `_` returns to the outer column.
    let ExprKind::Match { arms, .. } = &defs[2].body.kind else { panic!() };
    assert_eq!(arms.len(), 2);
    assert!(matches!(arms[0].body.kind, ExprKind::Match { .. }));
    // A definition whose value is a function, written without a result type.
    assert_eq!(allium_surface::printer::definition(defs[0]), "def same-currency-as(b : Account) = a -> ccy(a) == ccy(b)");
    assert!(matches!(defs[0].result, ResultType::Omitted));
    // A scope: no parameters, a map of sizes.
    assert_eq!(allium_surface::printer::definition(defs[3]), "def quick = scope(sizes := { Transfer: 1, Account: 2 }, depth := 12)");
    let ExprKind::Apply { args, .. } = &defs[3].body.kind else { panic!() };
    let ExprKind::Map(sizes) = &args[0].value.kind else { panic!() };
    assert_eq!(sizes.len(), 2);
}

#[test]
fn a_given_s_type_is_narrowed_with_filter() {
    let spec = parse_ok(SPEC);
    let to = spec.items.iter().find_map(|i| match i { Item::Member(Member::Given(g)) if g.name.text == "to" => Some(g), _ => None }).unwrap();
    assert!(to.where_clause.is_none());
    let steps: Vec<String> = to.narrowed.iter().map(allium_surface::printer::expr).collect();
    assert_eq!(steps, ["filter(same-currency-as(from(t)))", "filter(a -> a != from(t))"]);
    // Uniqueness across all transfers keeps its `where`.
    let key = spec.items.iter().find_map(|i| match i { Item::Member(Member::Given(g)) if g.name.text == "key" => Some(g), _ => None }).unwrap();
    assert!(key.where_clause.is_some() && key.narrowed.is_empty());
}

#[test]
fn the_contract_takes_parameters_and_the_component_satisfies_it() {
    let spec = parse_ok(SPEC);
    let service = component(&spec, "PaymentService");
    assert_eq!(service.kind, ComponentKind::Contract);
    assert_eq!(service.header().iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>(), ["source", "order", "replies", "postings"]);
    let intake = component(&spec, "PaymentIntake");
    assert_eq!(intake.satisfies.iter().map(allium_surface::printer::type_expr).collect::<Vec<_>>(), ["PaymentService(source, order, replies, postings)"]);
}

#[test]
fn a_qualified_name_after_by_and_a_claim_at_the_deployment() {
    let src = "component Auditor(intake : PaymentIntake)
  guarantee g : T |> all(t -> true)
    by intake.lockstep
end

deploy
  a = Auditor(intake := i)
  guarantee decided : K |> all(k -> i.answer(k) == none)
end
-- (surface: 2026-12-13)
";
    let spec = parse_ok(src);
    assert_eq!(claim(component(&spec, "Auditor"), "g").by[0].text, "intake.lockstep");
    let d = spec.items.iter().find_map(|i| match i { Item::Deploy(d) => Some(d), _ => None }).unwrap();
    assert!(matches!(&d.members[1], DeployMember::Claim(c) if c.name.text == "decided"));
    assert_eq!(parse_ok(&print(&spec)), spec);
}

#[test]
fn the_spec_in_allium_rnd_parses_with_its_placeholders() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(RND);
    let Ok(src) = std::fs::read_to_string(&path) else { return }; // not checked out beside this one
    let spec = parse_ok(&src);
    let d = world_defs(&spec).into_iter().find(|d| d.name.text == "ledger-balance").unwrap();
    assert!(matches!(d.result, ResultType::Placeholder(_)));
    assert_eq!(parse_ok(&print(&spec)), spec);
}

#[test]
fn the_rejected_forms_say_what_replaces_them() {
    for body in ["T |> all(t -> entry(t, a, b, m) in postings)", "sum(m for each entry(t, a, b, m) in postings) == 0"] {
        let src = format!("component C\n  guarantee g : {body}\nend\n");
        let errs = parse_with_recovery(&src).errors;
        assert!(errs.iter().any(|e| e.message.contains("rejected (2026-12-11)") && e.message.contains("|>")), "{body}: {errs:?}");
    }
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
    // Indexed by its messages and its order (the order index added in the fixture copy).
    assert_eq!(append.header().len(), 2);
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
fn a_misaligned_arm_reads_as_its_ends_say() {
    // Whitespace carries no structure (core forms Q8): the arms are closed by `end`, not by their
    // column, so an arm written further in is still an arm of the same match.
    let src = "component C
  action a
    x -> then match x
           some(y) ->
             b(y) := true
             none ->
               b(x) := false
         end
         end
  end
end
";
    let errs = parse_with_recovery(src).errors;
    assert!(errs.is_empty(), "{errs:?}");
}

#[test]
fn some_is_the_maybe_and_any_the_existential() {
    let spec = parse_ok("component C
  guarantee g : X |> any(x -> x == some(y))
  guarantee h : N |> any(n -> n == n)
end
");
    let c = components(&spec)[0];
    let ExprKind::Quantified { body, .. } = &claim(c, "g").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { right, .. } = &body.kind else { panic!() };
    assert!(matches!(right.kind, ExprKind::Apply { .. }));
    assert!(matches!(claim(c, "h").body.as_ref().unwrap().kind, ExprKind::Quantified { .. }));
}
