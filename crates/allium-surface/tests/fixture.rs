//! The target specimen, `PaymentIntakeOnLibrary.allium` (allium-rnd frontier/showcase), and
//! the library files it is composed with (allium-rnd frontier/library), copied verbatim.

use allium_surface::ast::*;
use allium_surface::{parse, print};

const FIXTURE: &str = include_str!("fixtures/PaymentIntakeOnLibrary.allium");
const LOG: &str = include_str!("fixtures/library/log.allium");
const STORE: &str = include_str!("fixtures/library/store.allium");
const ALL: [&str; 3] = [FIXTURE, LOG, STORE];
/// The fixtures here are in the surface of 2026-12-11 (`with`); a copy stripped of its comments
/// loses the marker that says so, so they are read in that surface throughout.
fn parse_ok(src: &str) -> Spec {
    match allium_surface::parser::reading_withdrawn_with(|| parse(src)) {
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
    assert_eq!(spec.items.len(), 3);
    let c = component(&spec);
    assert_eq!(c.name.text, "PaymentIntake");
    let count = |f: fn(&Member) -> bool| c.members.iter().filter(|m| f(m)).count();
    assert_eq!(count(|m| matches!(m, Member::Action(_))), 7);
    assert_eq!(count(|m| matches!(m, Member::Claim(_))), 6);
    assert_eq!(count(|m| matches!(m, Member::State(_))), 6);
    assert_eq!(count(|m| matches!(m, Member::Given(_))), 7);
    assert_eq!(count(|m| matches!(m, Member::Requires(_))), 1);

    let Item::Deploy(d) = &spec.items[1] else { panic!("expected deploy") };
    let bindings: Vec<&Binding> = d.members.iter().filter_map(|m| match m { DeployMember::Binding(b) => Some(b), _ => None }).collect();
    assert_eq!(bindings.len(), 5);
    assert_eq!(printer_expr(&bindings[0].alternatives[0]), "Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2)");
    // Alternatives explored as the design space; several names sharing one binding.
    assert_eq!(bindings[1].alternatives.len(), 3);
    let names: Vec<&str> = bindings[2].names.iter().map(|n| n.text.as_str()).collect();
    assert_eq!(names, ["balance", "seen"]);
    assert_eq!(printer_expr(&bindings[4].alternatives[0]), "process(waiting, db, source.consumer(me))");

    let Item::Reopen(r) = &spec.items[2] else { panic!("expected a reopening") };
    assert_eq!((r.provider.text.as_str(), r.version), ("VolatileStore", 1));
}

#[test]
fn the_library_files_parse() {
    let log = parse_ok(LOG);
    let Item::Library(l) = &log.items[0] else { panic!("a library line first") };
    assert_eq!((l.name.text.as_str(), l.version), ("log", Some(1)));
    let Item::Component(contract) = &log.items[1] else { panic!() };
    assert_eq!(contract.kind, ComponentKind::Contract);
    assert!(contract.members.iter().all(|m| !matches!(m, Member::Claim(c) if c.kind != ClaimKind::Guarantees)));
    let Item::Component(kafka) = &log.items[2] else { panic!() };
    assert_eq!(kafka.name.text, "Kafka-3-7-1");
    assert_eq!(kafka.satisfies[0].name.text, "DurableLog");
    // `guarantee in-order` keeps the contract's statement: no body.
    assert!(claim(kafka, "in-order").body.is_none());
    // Actions without `=`, without `when`.
    assert!(action(kafka, "commit").guard.is_empty());
    // The contract's `in-order`: premises separated by commas read as `and`, before `implies`.
    let ExprKind::Quantified { body, .. } = &claim(contract, "in-order").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Implies, left, .. } = &body.kind else { panic!("not `implies`") };
    assert!(matches!(left.kind, ExprKind::Binary { op: BinaryOp::And, .. }));

    let store = parse_ok(STORE);
    let comp = |n: &str| store.items.iter().find_map(|i| match i { Item::Component(c) if c.name.text == n => Some(c), _ => None }).unwrap();
    // `then every k. not held(k)`, `then nothing changes`.
    let v = action(comp("VolatileStore"), "process-restarts");
    assert!(matches!(v.effect_list(), [Effect::Every { .. }]));
    let t = action(comp("TransactionalStore"), "process-restarts");
    assert_eq!(t.effects, Some(vec![]));
    // `@ after process-restarts` binds tightly, to `held(k)` only.
    let g = claim(comp("DurableStore"), "finished-writes-survive");
    let ExprKind::Quantified { body, .. } = &g.body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Implies, right, .. } = &body.kind else { panic!() };
    assert!(matches!(right.kind, ExprKind::At { .. }));
}

fn printer_expr(e: &Expr) -> String {
    allium_surface::printer::expr(e)
}

#[test]
fn fixture_shapes() {
    let spec = parse_ok(FIXTURE);
    let c = component(&spec);

    // `take` happens together with the log's `hand`, and has no guard.
    let take = action(c, "take");
    assert_eq!(printer_expr(take.with.as_ref().unwrap()), "source.hand(me, carried-by(t))");
    assert!(take.guard.is_empty());
    // `commit` has only `with`.
    let commit = action(c, "commit");
    assert!(commit.effects.is_none());

    // `apply`: three guard conditions, five effects, the last a negated bare atom.
    let apply = action(c, "apply");
    assert_eq!(apply.guard.len(), 3);
    assert_eq!(apply.effect_list().len(), 5);
    assert!(matches!(&apply.effect_list()[4], Effect::Bare(Expr { kind: ExprKind::Not(_), .. })));

    // `applied` is ghost (bookkeeping) state.
    let applied = c.members.iter().find_map(|m| match m { Member::State(s) if s.name.text == "applied" => Some(s), _ => None }).unwrap();
    assert!(applied.ghost);

    // A qualified type.
    let me = c.members.iter().find_map(|m| match m { Member::Given(g) if g.name.text == "me" => Some(g), _ => None }).unwrap();
    assert_eq!(me.result.name.text, "source.Consumer");

    // `lockstep`: `every t. seen(key(t)) = (applied(t) >= 1)`, the parentheses respected.
    let ExprKind::Quantified { quantifier: Quantifier::Every, body, .. } = &claim(c, "lockstep").body.as_ref().unwrap().kind
    else {
        panic!("lockstep is not `every`")
    };
    let ExprKind::Binary { op: BinaryOp::Eq, right, .. } = &body.kind else { panic!("not `=`") };
    assert!(matches!(right.kind, ExprKind::Binary { op: BinaryOp::Ge, .. }));

    // `conserved`: `@ initial` binds to the application on its left only.
    let ExprKind::Quantified { body, .. } = &claim(c, "conserved").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = &body.kind else { panic!() };
    assert!(matches!(left.kind, ExprKind::Apply { .. }));
    assert!(matches!(right.kind, ExprKind::At { .. }));

    // `prompt-answer`: a condition on a setting, then a bound in the log's frame.
    let ExprKind::Binary { op: BinaryOp::Implies, right, .. } = &claim(c, "prompt-answer").body.as_ref().unwrap().kind else { panic!() };
    let ExprKind::Quantified { body, .. } = &right.kind else { panic!() };
    let ExprKind::Before { frame, bound, .. } = &body.kind else { panic!("not `before ... passes`") };
    assert_eq!(printer_expr(frame), "source.committed(me)");
    assert_eq!(printer_expr(bound), "source.offset(carried-by(t))");

    let w = claim(c, "ack-latency");
    assert_eq!(w.kind, ClaimKind::Watch);
    assert_eq!(printer_expr(w.body.as_ref().unwrap()), "p99(ack-latency over 1h) < 200ms");

    // The reopening's guarantee: `(...) @ after process-restarts` around the whole statement.
    let Item::Reopen(r) = &spec.items[2] else { panic!() };
    let Member::Claim(g) = &r.members[0] else { panic!() };
    let ExprKind::At { expr, context } = &g.body.as_ref().unwrap().kind else { panic!() };
    assert!(matches!(expr.kind, ExprKind::Quantified { .. }));
    assert_eq!(printer_expr(context), "after(process-restarts)");
}

/// Indentation and line breaks carry no meaning: comments removed, every line trimmed, the
/// whole file joined onto one line.
#[test]
fn flat_layout_one_line_without_comments() {
    for src in ALL {
    let original = parse_ok(src);
    let flat = strip_comments(src)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    assert_eq!(flat.lines().count(), 1);
    assert_eq!(parse_ok(&flat), original);
    }
}

/// The same, keeping comments: lines are joined except where a comment needs its line end.
#[test]
fn flat_layout_keeping_comments() {
    for src in ALL {
    let original = parse_ok(src);
    let mut out = String::new();
    let mut current = String::new();
    for line in src.lines().map(str::trim).filter(|l| !l.is_empty()) {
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
    assert!(out.lines().count() < src.lines().count());
    assert_eq!(parse_ok(&out), original);
    }
}

/// The opposite extreme: every word on its own line, at a varying indent.
#[test]
fn flat_layout_one_word_per_line() {
    for src in ALL {
    let original = parse_ok(src);
    let scattered = strip_comments(src)
        .split_whitespace()
        .enumerate()
        .map(|(i, w)| format!("{}{w}", " ".repeat(i % 7)))
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(parse_ok(&scattered), original);
    }
}

#[test]
fn printer_round_trip() {
    for src in ALL {
        let original = parse_ok(src);
        let printed = print(&original);
        let reparsed = parse_ok(&printed);
        assert_eq!(reparsed, original);
        // The canonical form is a fixed point.
        assert_eq!(print(&reparsed), printed);
    }
}

#[test]
fn printer_canonical_form() {
    let printed = print(&parse_ok(FIXTURE));
    let printed = format!("{printed}{}{}", print(&parse_ok(LOG)), print(&parse_ok(STORE)));
    for expected in [
        // Today's forms (2026-12-19): conditions joined by `and`, effects one per line.
        "  action apply\n    t -> when waiting(t) and not seen(key(t)) and balance(from(t)) >= amount(t)\n         then balance(from(t)) becomes balance(from(t)) - amount(t)\n",
        "  action take\n    t -> with source.hand(me, carried-by(t))\n         then waiting(t)\n",
        "  action commit\n    p -> with source.commit(me, p)\n         end\n  end\n",
        "  ghost state applied(t : Transfer) : Count\n",
        "  guarantee exactly-once : Transfer |> all(t -> applied(t) <= 1)\n    by lockstep\n",
        "  guarantee conserved : Currency |> all(c -> total(balance, c) == total(balance, c) @ initial)\n",
        "  guarantee prompt-answer : ack-point == on-applied implies Transfer |> all(t -> (acked(t) or declined(t)) before source.committed(me) passes source.offset(carried-by(t)))\n",
        "  balance, seen = db\n",
        "  db = VolatileStore | DurableStore | TransactionalStore\n",
        "reopen VolatileStore version 1\n  guarantee crash-preserves-lockstep : (Transfer |> all(t -> seen(key(t)) == (applied(t) >= 1))) @ after process-restarts\nend\n",
        "library log version 1\n",
        "component Kafka-3-7-1 satisfies DurableLog\n",
        "  guarantees kept : Record |> all(r -> acknowledged(r) implies appended(r))\n",
        "  guarantee in-order\n",
        "  action process-restarts\n    () -> then Key |> iter(k -> not held(k))\n",
        "  action process-restarts\n    () -> then nothing changes\n",
    ] {
        assert!(printed.contains(expected), "missing:\n{expected}\n--- printed ---\n{printed}");
    }
}

/// The printer adds the parentheses that structure needs and no others.
#[test]
fn printer_parenthesises_by_structure() {
    let src = "component C
      guarantee a : (T |> all(t -> p(t))) implies q
      guarantee b : (x implies y) implies z
      guarantee c : x implies (y implies z)
      guarantee d : not (a and b)
      guarantee e : (a - b) - c == a - (b - c)
      guarantee f : (x + y) @ previous == x
      guarantee g : Node |> all(n -> R |> all(r -> not (V |> any(v -> vote(n, r, v) and Q |> any(q -> member(n, q))))))
    end";
    let spec = parse_ok(src);
    let printed = print(&spec);
    assert_eq!(parse_ok(&printed), spec);
    for expected in [
        "guarantee a : T |> all(t -> p(t)) implies q",
        "guarantee b : (x implies y) implies z",
        "guarantee c : x implies y implies z",
        "guarantee d : not (a and b)",
        "guarantee e : a - b - c == a - (b - c)",
        "guarantee f : (x + y) @ previous == x",
        "guarantee g : Node |> all(n -> R |> all(r -> not (V |> any(v -> vote(n, r, v) and Q |> any(q -> member(n, q))))))",
    ] {
        assert!(printed.contains(expected), "missing `{expected}` in\n{printed}");
    }
}

/// Names are kebab-case: `a-b` is one name, `a - b` a subtraction, and a `-` next to a bracket,
/// a number's end or another `-` is never part of a name.
#[test]
fn hyphens_join_names_and_spaces_make_subtraction() {
    let spec = parse_ok(
        "component C
          guarantee a : x-y == x - y
          guarantee b : f(x)-y == x-1
          guarantee c : x -y == 2-x -- a comment, not part of `x`
        end",
    );
    let c = component(&spec);
    let body = |n: &str| claim(c, n).body.clone().unwrap();
    let name = |s: &str| Expr { kind: ExprKind::Name(s.into()), span: Span::default() };
    let sub = |l: Expr, r: Expr| Expr {
        kind: ExprKind::Binary { op: BinaryOp::Sub, left: Box::new(l), right: Box::new(r) },
        span: Span::default(),
    };
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = body("a").kind else { panic!() };
    assert_eq!(*left, name("x-y"));
    assert_eq!(*right, sub(name("x"), name("y")));
    // After `)` the `-` cannot continue a name; `x-1` is one name (the elaborator suggests `x - 1`).
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = body("b").kind else { panic!() };
    assert!(matches!(left.kind, ExprKind::Binary { op: BinaryOp::Sub, .. }));
    assert_eq!(*right, name("x-1"));
    // A number cannot start a name, so `2-x` is a subtraction; `--` starts a comment.
    let ExprKind::Binary { op: BinaryOp::Eq, left, right } = body("c").kind else { panic!() };
    assert_eq!(*left, sub(name("x"), name("y")));
    assert!(matches!(right.kind, ExprKind::Binary { op: BinaryOp::Sub, .. }));
    // The printer writes a subtraction with spaces, so it reads back the same.
    let printed = print(&spec);
    assert!(printed.contains("guarantee a : x-y == x - y"), "{printed}");
    assert_eq!(parse_ok(&printed), spec);
}
