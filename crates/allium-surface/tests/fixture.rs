//! The target specimen: `PaymentIntake.allium` (allium-rnd frontier/showcase), copied verbatim.

use allium_surface::ast::*;
use allium_surface::{parse, print};

const FIXTURE: &str = include_str!("fixtures/PaymentIntake.allium");

fn parse_ok(src: &str) -> Spec {
    match parse(src) {
        Ok(spec) => spec,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            panic!("parse failed:\n{}\n--- source ---\n{src}", lines.join("\n"));
        }
    }
}

fn component(spec: &Spec) -> &Component {
    match &spec.items[0] {
        Item::Component(c) => c,
        other => panic!("expected a component first, got {other:?}"),
    }
}

fn claim<'a>(c: &'a Component, name: &str) -> &'a Claim {
    c.members
        .iter()
        .find_map(|m| match m {
            Member::Claim(cl) if cl.name.text == name => Some(cl),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no claim `{name}`"))
}

fn action<'a>(c: &'a Component, name: &str) -> &'a Action {
    c.members
        .iter()
        .find_map(|m| match m {
            Member::Action(a) if a.name.text == name => Some(a),
            _ => None,
        })
        .unwrap_or_else(|| panic!("no action `{name}`"))
}

/// Remove `--` comments (the fixture has none inside placeholders).
fn strip_comments(src: &str) -> String {
    src.lines()
        .map(|l| match l.find("--") {
            Some(i) => &l[..i],
            None => l,
        })
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn fixture_parses() {
    let spec = parse_ok(FIXTURE);
    assert_eq!(spec.items.len(), 2);
    let c = component(&spec);
    assert_eq!(c.name.text, "PaymentIntake");
    let count = |f: fn(&Member) -> bool| c.members.iter().filter(|m| f(m)).count();
    assert_eq!(count(|m| matches!(m, Member::Action(_))), 4);
    assert_eq!(count(|m| matches!(m, Member::Claim(_))), 8);
    assert_eq!(count(|m| matches!(m, Member::Placeholder(_))), 4);
    assert_eq!(count(|m| matches!(m, Member::State(_))), 4);
    assert_eq!(count(|m| matches!(m, Member::Given(_))), 5);

    let Item::Deploy(d) = &spec.items[1] else { panic!("expected deploy") };
    let [DeployMember::Binding(b)] = d.members.as_slice() else { panic!("one binding") };
    assert_eq!(b.boundary.text, "source");
    assert_eq!(printer_expr(&b.provider), "Kafka(retention: 7d)");
}

fn printer_expr(e: &Expr) -> String {
    allium_surface::printer::expr(e)
}

#[test]
fn fixture_shapes() {
    let spec = parse_ok(FIXTURE);
    let c = component(&spec);

    // `apply`: three guard conditions, four effects, the last a bare atom.
    let apply = action(c, "apply");
    assert_eq!(apply.guard.len(), 3);
    assert_eq!(apply.effects.len(), 4);
    assert!(matches!(apply.effects[3], Effect::Bare(_)));
    let forget = action(c, "forget");
    assert!(matches!(&forget.effects[0], Effect::Bare(Expr { kind: ExprKind::Not(_), .. })));

    // `exactly_once` carries `by` and `tolerates`.
    let eo = claim(c, "exactly_once");
    assert_eq!(eo.kind, ClaimKind::Guarantee);
    assert_eq!(eo.by[0].text, "lockstep");
    assert_eq!(eo.tolerates[0].text, "crash");

    // `lockstep`: `every t. seen(key(t)) = (applied(t) >= 1)`, the parentheses respected.
    let ExprKind::Quantified { quantifier: Quantifier::Every, body, .. } = &claim(c, "lockstep").body.kind
    else {
        panic!("lockstep is not `every`")
    };
    let ExprKind::Binary { op: BinaryOp::Eq, right, .. } = &body.kind else { panic!("not `=`") };
    assert!(matches!(right.kind, ExprKind::Binary { op: BinaryOp::Ge, .. }));

    // `conserved`: `@ initial` binds to the application on its left only.
    let ExprKind::Quantified { body, .. } = &claim(c, "conserved").body.kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &body.kind else { panic!() };
    assert!(matches!(left.kind, ExprKind::Apply { .. }));
    assert!(matches!(right.kind, ExprKind::At { .. }));

    // `prompt_ack`: `within 2 steps` binds tighter than `implies`; `assuming` is a clause.
    let pa = claim(c, "prompt_ack");
    assert_eq!(pa.assuming.len(), 1);
    let ExprKind::Quantified { body, .. } = &pa.body.kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Implies, right, .. } = &body.kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Within, right: window, .. } = &right.kind else { panic!() };
    assert_eq!(
        window.kind,
        ExprKind::Quantity { value: "2".into(), unit: "steps".into() }
    );

    // `step_time` is a rely, `ack_latency` a watch; `over` sits inside the aggregate.
    assert_eq!(claim(c, "step_time").kind, ClaimKind::Rely);
    let w = claim(c, "ack_latency");
    assert_eq!(w.kind, ClaimKind::Watch);
    assert_eq!(printer_expr(&w.body), "p99(ack_latency over 1h) < 200ms");

    // The setting's second alternative carries a payload.
    let setting = c
        .members
        .iter()
        .find_map(|m| match m {
            Member::Setting(s) if s.name.text == "dedup_memory" => Some(s),
            _ => None,
        })
        .unwrap();
    assert_eq!(setting.alternatives[1].name.text, "ttl");
    assert_eq!(setting.alternatives[1].payload[0].name.text, "window");

    // The placeholder under `watch ack_latency` is a sibling member, in source order right
    // after the watch: without indentation nothing ties it to the watch.
    let i = c
        .members
        .iter()
        .position(|m| matches!(m, Member::Claim(cl) if cl.name.text == "ack_latency"))
        .unwrap();
    let Member::Placeholder(p) = &c.members[i + 1] else { panic!("placeholder after watch") };
    assert_eq!(p.text, "cite what a watch rests on — `because prompt_ack, step_time`");

    // A placeholder spread over three lines keeps its words, one space apart.
    let Member::Placeholder(p) = &c.members[i + 2] else { panic!() };
    assert!(p.text.contains("dedup_memory, and with and without crash_preserves_lockstep,"));
}

/// Indentation and line breaks carry no meaning: comments removed, every line trimmed, the
/// whole file joined onto one line.
#[test]
fn flat_layout_one_line_without_comments() {
    let original = parse_ok(FIXTURE);
    let flat = strip_comments(FIXTURE)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    assert_eq!(flat.lines().count(), 1);
    assert_eq!(parse_ok(&flat), original);
}

/// The same, keeping comments: lines are joined except where a comment needs its line end.
#[test]
fn flat_layout_keeping_comments() {
    let original = parse_ok(FIXTURE);
    let mut out = String::new();
    let mut current = String::new();
    for line in FIXTURE.lines().map(str::trim).filter(|l| !l.is_empty()) {
        if !current.is_empty() {
            current.push(' ');
        }
        current.push_str(line);
        if line.contains("--") {
            out.push_str(&current);
            out.push('\n');
            current.clear();
        }
    }
    out.push_str(&current);
    assert!(out.lines().count() < FIXTURE.lines().count() / 2);
    assert_eq!(parse_ok(&out), original);
}

/// The opposite extreme: every word on its own line, at a varying indent.
#[test]
fn flat_layout_one_word_per_line() {
    let original = parse_ok(FIXTURE);
    let scattered = strip_comments(FIXTURE)
        .split_whitespace()
        .enumerate()
        .map(|(i, w)| format!("{}{w}", " ".repeat(i % 7)))
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(parse_ok(&scattered), original);
}

#[test]
fn printer_round_trip() {
    let original = parse_ok(FIXTURE);
    let printed = print(&original);
    let reparsed = parse_ok(&printed);
    assert_eq!(reparsed, original);
    // The canonical form is a fixed point.
    assert_eq!(print(&reparsed), printed);
}

#[test]
fn printer_canonical_form() {
    let printed = print(&parse_ok(FIXTURE));
    for expected in [
        "  action apply(t) =\n    when delivered(t),\n         not seen(key(t)),\n         balance(from(t)) >= amount(t)\n    then balance(from(t)) becomes balance(from(t)) - amount(t),",
        "  guarantee exactly_once : every t. applied(t) <= 1\n    by lockstep\n    tolerates crash\n",
        "  guarantee lockstep : every t. seen(key(t)) = (applied(t) >= 1)\n",
        "  guarantee conserved : every c. total(balance, c) = total(balance, c) @ initial\n",
        "  guarantee prompt_ack : every t. delivered(t) implies acked(t) within 2 steps\n    assuming ack_point = on_applied\n",
        "  setting dedup_memory : DedupMemory = forever | ttl(window : Steps)\n",
        "  hazard crash withdraws persistence(seen)\n",
        "deploy PaymentIntake\n  source = Kafka(retention: 7d)\nend\n",
    ] {
        assert!(printed.contains(expected), "missing:\n{expected}\n--- printed ---\n{printed}");
    }
}

/// The printer adds the parentheses that structure needs and no others.
#[test]
fn printer_parenthesises_by_structure() {
    let src = "component C
      guarantee a : (every t. p(t)) implies q
      guarantee b : (x implies y) implies z
      guarantee c : x implies (y implies z)
      guarantee d : not (a and b)
      guarantee e : (a - b) - c = a - (b - c)
      guarantee f : (x + y) @ previous = x
      guarantee g : every (n : Node) r. no v. vote(n, r, v) and some q. member(n, q)
    end";
    let spec = parse_ok(src);
    let printed = print(&spec);
    assert_eq!(parse_ok(&printed), spec);
    for expected in [
        "guarantee a : (every t. p(t)) implies q",
        "guarantee b : (x implies y) implies z",
        "guarantee c : x implies y implies z",
        "guarantee d : not (a and b)",
        "guarantee e : a - b - c = a - (b - c)",
        "guarantee f : (x + y) @ previous = x",
        "guarantee g : every (n : Node) r. no v. vote(n, r, v) and some q. member(n, q)",
    ] {
        assert!(printed.contains(expected), "missing `{expected}` in\n{printed}");
    }
}
