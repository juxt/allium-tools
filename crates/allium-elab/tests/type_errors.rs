//! The value-indexed type errors from the showcase, as Allium errors with positions.

mod common;
use common::*;

const TO: &str = "where ccy(to(t)) = ccy(from(t)) and to(t) <> from(t)";
const TO_ANY: &str = "where to(t) <> from(t)";
const AMOUNT: &str = "given amount(t : Transfer) : Money(ccy(from(t)))";
const GUARD: &str = "when delivered(t), not seen(key(t)), balance(from(t)) >= amount(t)";

#[test]
fn a_transfer_to_an_account_in_another_currency_does_not_type_check() {
    // Without the refinement, `to(t)` may be an account in another currency: the credit adds
    // money in two currencies.
    let src = variant(FIXTURE, TO, TO_ANY);
    assert_eq!(
        errors(&src),
        ["54:35: in action `apply`: cannot add `balance(to(t))` and `amount(t)`: `balance(to(t))` is \
          `Money(ccy(to(t)))` but `amount(t)` is `Money(ccy(from(t)))`, and nothing in the spec says \
          `ccy(to(t)) = ccy(from(t))`"]
    );
}

#[test]
fn an_amount_in_the_wrong_currency_does_not_type_check() {
    let src = variant(&variant(FIXTURE, TO, TO_ANY), AMOUNT, "given amount(t : Transfer) : Money(ccy(to(t)))");
    assert_eq!(
        errors(&src),
        ["52:42: in action `apply`: cannot compare `balance(from(t))` and `amount(t)`: `balance(from(t))` \
          is `Money(ccy(from(t)))` but `amount(t)` is `Money(ccy(to(t)))`, and nothing in the spec says \
          `ccy(from(t)) = ccy(to(t))`"]
    );
}

#[test]
fn with_the_refinement_the_credit_is_cast_along_it() {
    // The fixture as written: `where ccy(to(t)) = ccy(from(t))` makes the credit well typed.
    let e = elaborate(FIXTURE);
    let after = allium_kernel::Name::new("PaymentIntake.apply.after");
    let info = e.core.env.get(&after).unwrap();
    let allium_kernel::env::ConstantKind::Definition { value, .. } = &info.kind else {
        panic!("apply.after is a definition")
    };
    assert!(value.mentions(&allium_kernel::Name::new("PaymentIntake.to.where")));
    assert!(value.mentions(&allium_kernel::Name::new("Eq.cast")));
}

#[test]
fn an_unguarded_debit_does_not_type_check() {
    let src = variant(FIXTURE, GUARD, "when delivered(t), not seen(key(t))");
    assert_eq!(
        errors(&src),
        ["53:35: in action `apply`: `balance(from(t)) - amount(t)` may be negative, and `Money` is never \
          negative: the guard must show `balance(from(t)) >= amount(t)`"]
    );
}

#[test]
fn a_debit_under_the_wrong_guard_does_not_type_check() {
    let src = variant(
        FIXTURE,
        GUARD,
        "when delivered(t), not seen(key(t)), balance(from(t)) <= amount(t)",
    );
    assert_eq!(
        errors(&src),
        ["53:35: in action `apply`: `balance(from(t)) - amount(t)` may be negative, and `Money` is never \
          negative: the guard must show `balance(from(t)) >= amount(t)`"]
    );
}

#[test]
fn the_refinement_is_found_inside_an_and() {
    // Decision 3 puts `to(t) <> from(t)` beside the currency equation, joined by `and`; the
    // equation is still found and cast along, by its side of the `and`.
    let e = elaborate(FIXTURE);
    let after = allium_kernel::Name::new("PaymentIntake.apply.after");
    let info = e.core.env.get(&after).unwrap();
    let allium_kernel::env::ConstantKind::Definition { value, .. } = &info.kind else { panic!() };
    assert!(value.mentions(&allium_kernel::Name::new("And.left")));
    // Without `to(t) <> from(t)` the double write is reported as before.
    let src = variant(FIXTURE, TO, "where ccy(to(t)) = ccy(from(t))");
    let report = elaborate(&src).report();
    assert!(report.contains(
        "action `apply` changes `balance` 2 times (`balance(from(t))`, `balance(to(t))`); the changes apply in \
         the order written, so where they name the same value the later one wins and the earlier is lost"
    ), "{report}");
}

#[test]
fn other_mistakes_read_in_the_spec_s_terms() {
    assert_eq!(
        errors(&variant(FIXTURE, "tolerates crash, redelivery                    -- decision 6:", "tolerates fire, redelivery -- ")),
        ["94:3: in guarantee `exactly-once`: `tolerates fire`: there is no hazard `fire`"]
    );
    assert_eq!(
        errors(&variant(
            FIXTURE,
            "guarantee exactly-once : every t. applied(t) <= 1",
            "guarantee exactly-once : every t. seen(key(t)) <= 1"
        )),
        ["94:37: in guarantee `exactly-once`: cannot compare `seen(key(t))`: it is a truth value"]
    );
    assert_eq!(
        errors(&variant(
            FIXTURE,
            "then acked(t)\n  action ack-on-applied",
            "then ackd(t)\n  action ack-on-applied"
        )),
        ["64:81: in action `ack-on-delivery`: `ackd(t)` is not state, so it cannot change"]
    );
    assert_eq!(
        errors(&variant(FIXTURE, "    by lockstep\n", "    by lockstp\n")),
        ["94:3: in guarantee `exactly-once`: `by lockstp`: `lockstp` is not a guarantee this increment elaborates"]
    );
    // Decision 4: the component may take a delivered message, and nothing more.
    assert_eq!(
        errors(&variant(FIXTURE, "then not delivered(t)\n", "then delivered(t)\n")),
        ["62:57: in action `skip`: `delivered` belongs to `source`; the component can only take a message from it \
          (`not delivered(t)`)"]
    );
}
