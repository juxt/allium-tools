//! Malformed variants of the specimen: every message names the line, column and declaration,
//! says what was expected in Allium words, and the parser recovers to report more than one.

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
  action apply(t) =
    when delivered(t) seen(key(t))
    then acked(t)
end
";
    assert_eq!(errors(src), ["3:23: expected `then` after the guard of action `apply`, found `seen`"]);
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
  setting ack_point : AckPoint = on_delivery |
  action ack(t) = then acked(t)
end
";
    assert_eq!(
        errors(src),
        ["3:3: expected an alternative after `|` in setting `ack_point`, found `action`"]
    );
}

#[test]
fn missing_value_after_becomes() {
    let src = "component C
  action apply(t) = when delivered(t) then applied(t) becomes , seen(key(t))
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
  guarantee lockstep : every t. seen(key(t)) = applied(t) >= 1
end
";
    assert_eq!(
        errors(src),
        ["2:59: `>=` cannot follow `=` without parentheses in guarantee `lockstep`; add parentheses to show which comes first"]
    );
}

#[test]
fn hazard_without_withdraws() {
    let src = "component C
  hazard crash persistence(seen)
end
";
    assert_eq!(
        errors(src),
        ["2:16: expected `withdraws` after the name of hazard `crash`, found `persistence`"]
    );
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
            "2:3: this placeholder is never closed: expected `>` to end `<placeholder: ...`",
            "4:1: expected `end` to close component `C`, found the end of the file",
        ]
    );
}

#[test]
fn deploy_binding_without_equals() {
    let src = "deploy PaymentIntake
  source Kafka(retention: 7d)
end
";
    assert_eq!(
        errors(src),
        ["2:10: expected `=` after the boundary `source` in deploy `PaymentIntake`, found `Kafka`"]
    );
}

/// One pass reports every broken declaration and still reads the good ones.
#[test]
fn recovery_reports_several_errors() {
    let src = "component C
  given ccy(a : Account) Currency
  guarantee g : every t. f(t
  action apply(t) = when delivered(t) then acked(t)
  rely r : every . x
  guarantee h : p(t) by
end
";
    assert_eq!(
        errors(src),
        [
            "2:26: expected `:` before the result type of given `ccy`, found `Currency`",
            "4:3: expected `,` or `)` to close the arguments of `f` opened at 3:27, found `action`",
            "5:18: expected a name to bind after `every` in rely `r`, found `.`",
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

/// The fixture with three independent faults: all three are reported in one pass.
#[test]
fn recovery_on_the_fixture() {
    let fixture = include_str!("fixtures/PaymentIntake.allium");
    let broken = fixture
        .replace("when delivered(t), not seen(key(t))", "when delivered(t) not seen(key(t))")
        .replace("guarantee lockstep :", "guarantee lockstep")
        .replace("source = Kafka", "source Kafka");
    assert_eq!(
        errors(&broken),
        [
            "45:23: expected `then` after the guard of action `apply`, found `not`",
            "70:22: expected `:` after the name of guarantee `lockstep`, found `every`",
            "104:10: expected `=` after the boundary `source` in deploy `PaymentIntake`, found `Kafka`",
        ]
    );
}

/// A number followed by a name reads as a quantity (`2 steps`, `7d`), so in a deploy whose
/// bindings are not separated by commas, `replicas = 3 log = ...` cannot be told apart from a
/// quantity `3 log`. It is reported rather than misread.
#[test]
fn deploy_number_then_binding_is_not_misread() {
    let src = "deploy C
  replicas = 3
  log = Kafka(retention: 7d)
end
";
    assert_eq!(
        errors(src),
        ["3:7: expected a new binding or `end` after `replicas` in deploy `C`, found `=`"]
    );
}
