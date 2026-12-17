//! Malformed variants of the specimen: every message names the line, column and declaration,
//! says what was expected in Allium words, and the parser recovers to report more than one.

use allium_surface::ast::Item;
use allium_surface::parse_with_recovery;

/// Every error, rendered as `line:col: message`.
fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

fn declarations(src: &str) -> Vec<Option<String>> {
    parse_with_recovery(src).errors.into_iter().map(|e| e.declaration).collect()
}

#[test]
fn missing_then_after_guard() {
    let src = "component C
  action apply
    t -> when delivered(t) seen(key(t))
         then acked(t)
         end
  end
end
";
    assert_eq!(errors(src), ["3:28: expected `then` and the effects of an arm of action `apply`, found `seen`"]);
    assert_eq!(declarations(src), [Some("action `apply`".to_string())]);
}

#[test]
fn missing_colon_in_guarantee() {
    let src = "component C
  guarantee lockstep every t. seen(key(t))
end
";
    assert_eq!(
        errors(src),
        ["2:22: expected `:` after the name of guarantee `lockstep`, found `every`"]
    );
}

#[test]
fn unclosed_parameters_of_state() {
    let src = "component C
  state balance(a : Account : Money
end
";
    assert_eq!(
        errors(src),
        ["2:29: expected `)` to close the parameters of state `balance`, found `:`"]
    );
}

#[test]
fn missing_alternative_in_setting() {
    let src = "component C
  setting ack-point : AckPoint = on-delivery |
  action ack t -> then acked(t) end end
end
";
    assert_eq!(
        errors(src),
        ["3:3: expected an alternative after `|` in setting `ack-point`, found `action`"]
    );
}

#[test]
fn missing_value_after_becomes() {
    let src = "component C
  action apply t -> when delivered(t) then applied(t) becomes , seen(key(t)) end end
end
";
    assert_eq!(
        errors(src),
        ["2:63: expected an expression after `becomes` in action `apply`, found `,`"]
    );
}

#[test]
fn chained_comparison_needs_parentheses() {
    let src = "component C
  guarantee lockstep : T |> all(t -> seen(key(t)) == applied(t) >= 1)
end
";
    assert_eq!(
        errors(src),
        ["2:65: `>=` cannot follow `==` without parentheses in guarantee `lockstep`; add parentheses to show which comes first"]
    );
}

/// The withdrawn words are recognised, so the error can say where their content now lives.
#[test]
fn withdrawn_words_say_where_their_content_belongs() {
    let src = "component C
  hazard crash withdraws persistence(seen)
  rely r : T |> all(t -> p(t))
  guarantee g : T |> all(t -> p(t))
    tolerates crash
  action apply(t) = when p(t) then q(t)
end
";
    let es = errors(src);
    assert_eq!(es.len(), 4, "{es:?}");
    assert!(es[0].starts_with("2:3: hazards are withdrawn (2026-12-08): a failure is an action of the provider that has it"), "{}", es[0]);
    assert!(es[1].starts_with("3:3: `rely` is withdrawn (2026-12-08): what a component may count on is a guarantee of a provider"), "{}", es[1]);
    assert!(es[2].starts_with("5:5: `tolerates` is withdrawn (2026-12-08): what a guarantee survives or fails under is computed"), "{}", es[2]);
    // The old head is answered with the decided form (core forms Q5), and recovery stops at the
    // component's `end`.
    assert!(es[3].starts_with("6:15: an action's parameters are named on the left of `->` (decided 2026-12-16, core forms Q5"), "{}", es[3]);
}

#[test]
fn unknown_declaration_keyword() {
    let src = "component C
  invariant conserved : total(balance) = 0
  entity Account
end
";
    assert_eq!(
        errors(src),
        ["2:3: expected a declaration or `end` in component `C`, found `invariant`"]
    );
}

#[test]
fn trailing_tokens_after_a_declaration() {
    let src = "component C
  entity Account Transfer
end
";
    assert_eq!(
        errors(src),
        ["2:18: expected a new declaration or `end` after entity `Account`, found `Transfer`"]
    );
}

#[test]
fn missing_end_of_component() {
    let src = "component C
  entity Account
deploy C
end
-- (surface: 2026-12-13)
";
    assert_eq!(errors(src), ["3:1: expected `end` to close component `C`, found `deploy`"]);
    // The deploy after it is still read.
    assert_eq!(parse_with_recovery(src).spec.items.len(), 2);
}

#[test]
fn unterminated_placeholder() {
    let src = "component C
  <placeholder: exploration scope, never closed
end
";
    assert_eq!(
        errors(src),
        [
            "2:3: this placeholder is never closed: expected `>` to end `<placeholder: ...` (a `>` written with a space on each side, after `-` or `|`, or before `=` is read as part of the text)",
            "4:1: expected `end` to close component `C`, found the end of the file",
        ]
    );
}

#[test]
fn deploy_binding_without_equals() {
    let src = "deploy PaymentIntake
  source Kafka(retention := 7d)
end
-- (surface: 2026-12-13)
";
    assert_eq!(
        errors(src),
        ["2:10: expected `=` after `source` in deploy `PaymentIntake`, found `Kafka`"]
    );
}

/// One pass reports every broken declaration and still reads the good ones.
#[test]
fn recovery_reports_several_errors() {
    let src = "component C
  given ccy(a : Account) Currency
  guarantee g : T |> all(t -> f(t
  action apply t -> when delivered(t) then acked(t) end end
  guarantee r : T |> all( -> x)
  guarantee h : p(t) by
end
";
    assert_eq!(
        errors(src),
        [
            "2:26: expected `:` before the result type of given `ccy`, found `Currency`",
            "4:3: expected `,` or `)` to close the arguments of `f` opened at 3:32, found `action`",
            "5:27: expected an argument of `all` in guarantee `r`, found `->`",
            "7:1: expected a guarantee name after `by` in guarantee `h`, found `end`",
        ]
    );
    let parsed = parse_with_recovery(src);
    let allium_surface::ast::Item::Component(c) = &parsed.spec.items[0] else { panic!() };
    assert!(c
        .members
        .iter()
        .any(|m| matches!(m, allium_surface::ast::Member::Action(a) if a.name.text == "apply")));
}

/// The target with three independent faults: all three are reported in one pass.
#[test]
fn recovery_on_the_fixture() {
    let fixture = include_str!("fixtures/PaymentIntakeOnLibrary.allium");
    let line = |needle: &str| fixture.lines().position(|l| l.contains(needle)).unwrap() + 1;
    let broken = fixture
        .replace("when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)", "when waiting(t) not seen(key(t)), balance(from(t)) >= amount(t)")
        .replace("guarantee lockstep :", "guarantee lockstep")
        .replace("balance, seen = db", "balance, seen db");
    assert_eq!(
        errors(&broken),
        [
            format!("{}:26: expected `then` and the effects of an arm of action `apply`, found `not`", line("when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)")),
            format!("{}:22: expected `:` after the name of guarantee `lockstep`, found `Transfer`", line("guarantee lockstep :")),
            format!("{}:17: expected `=` after `balance, seen` in deploy `PaymentIntake`, found `db`", line("balance, seen = db")),
        ]
    );
}

/// A number followed by a name on the same line reads as a quantity (`2 steps`, `7d`); a name on
/// the next line starts something else (2026-12-12), so `replicas = 3` and `log = ...` on lines
/// of their own are two bindings, not a quantity `3 log`.
#[test]
fn deploy_number_then_binding_is_not_misread() {
    let src = "deploy C
  replicas = 3
  log = Kafka(retention := 7d)
end
-- (surface: 2026-12-13)
";
    assert_eq!(errors(src), Vec::<String>::new());
    let Item::Deploy(d) = &parse_with_recovery(src).spec.items[0] else { panic!() };
    assert_eq!(d.members.len(), 2);
}
