//! The value-indexed type errors from the showcase, as Allium errors with positions, on the
//! composed target.

mod common;
use common::*;

const TO: &str = "where ccy(to(t)) == ccy(from(t)) and to(t) != from(t)";
const TO_ANY: &str = "where to(t) != from(t)";
const AMOUNT: &str = "given amount(t : Transfer) : Money(ccy(from(t)))";
const GUARD: &str = "when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)";

/// The one error, checked for its line and its text.
fn one_error(src: &str, line_with: &str, text: &str) {
    let errs = errors(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    let line = line_of(src, line_with);
    assert!(errs[0].starts_with(&format!("{line}:")), "{} (expected line {line})", errs[0]);
    assert!(errs[0].ends_with(text), "{}\n--- expected the end ---\n{text}", errs[0]);
}

#[test]
fn a_transfer_to_an_account_in_another_currency_does_not_type_check() {
    // Without the refinement, `to(t)` may be an account in another currency: the credit adds
    // money in two currencies.
    one_error(
        &variant(TARGET, TO, TO_ANY),
        "balance(to(t))   becomes",
        "in action `apply`: cannot add `balance(to(t))` and `amount(t)`: `balance(to(t))` is `Money(ccy(to(t)))` but \
         `amount(t)` is `Money(ccy(from(t)))`, and nothing in the spec says `ccy(to(t)) == ccy(from(t))`",
    );
}

#[test]
fn an_amount_in_the_wrong_currency_does_not_type_check() {
    // Both actions that compare the balance with the amount are reported, in one pass.
    let src = variant(&variant(TARGET, TO, TO_ANY), AMOUNT, "given amount(t : Transfer) : Money(ccy(to(t)))");
    let errs = errors(&src);
    let text = "cannot compare `balance(from(t))` and `amount(t)`: `balance(from(t))` is `Money(ccy(from(t)))` \
                but `amount(t)` is `Money(ccy(to(t)))`, and nothing in the spec says `ccy(from(t)) == ccy(to(t))`";
    assert_eq!(
        errs,
        [
            format!("{}:45: in action `apply`: {text}", line_of(&src, GUARD)),
            format!("{}:45: in action `decline`: {text}", line_of(&src, "balance(from(t)) < amount(t)")),
        ]
    );
}

#[test]
fn with_the_refinement_the_credit_is_cast_along_it() {
    // The target as written: `where ccy(to(t)) = ccy(from(t))` makes the credit well typed,
    // cast along its side of the `and`.
    let e = elaborate(TARGET, "TransactionalStore");
    let after = allium_kernel::Name::new("PaymentIntake.apply.after");
    let info = e.core.env.get(&after).unwrap();
    let allium_kernel::env::ConstantKind::Definition { value, .. } = &info.kind else { panic!("apply.after is a definition") };
    assert!(value.mentions(&allium_kernel::Name::new("PaymentIntake.to.where")));
    assert!(value.mentions(&allium_kernel::Name::new("Eq.cast")));
    assert!(value.mentions(&allium_kernel::Name::new("And.left")));
    // Without `to(t) <> from(t)` the double write is reported.
    let src = variant(TARGET, TO, "where ccy(to(t)) == ccy(from(t))");
    let report = elaborate(&src, "TransactionalStore").report();
    assert!(report.contains(
        "action `apply` changes `balance` 2 times (`balance(from(t))`, `balance(to(t))`); the changes apply in \
         the order written, so where they name the same value the later one wins and the earlier is lost"
    ), "{report}");
}

#[test]
fn an_unguarded_debit_does_not_type_check() {
    let src = variant(TARGET, GUARD, "when waiting(t), not seen(key(t))");
    one_error(
        &src,
        "then balance(from(t)) becomes",
        "in action `apply`: `balance(from(t)) - amount(t)` may be negative, and `Money` is never negative: the guard \
         must show `balance(from(t)) >= amount(t)`",
    );
    let src = variant(TARGET, GUARD, "when waiting(t), not seen(key(t)), balance(from(t)) <= amount(t)");
    one_error(
        &src,
        "then balance(from(t)) becomes",
        "in action `apply`: `balance(from(t)) - amount(t)` may be negative, and `Money` is never negative: the guard \
         must show `balance(from(t)) >= amount(t)`",
    );
}

#[test]
fn other_mistakes_read_in_the_spec_s_terms() {
    let src = variant(TARGET, "guarantee exactly-once : Transfer |> all(t -> applied(t) <= 1)", "guarantee exactly-once : Transfer |> all(t -> seen(key(t)) <= 1)");
    one_error(&src, "guarantee exactly-once", "in guarantee `exactly-once`: cannot compare `seen(key(t))`: it is a truth value");
    let src = variant(TARGET, "         then declined(t), not waiting(t)", "         then declind(t), not waiting(t)");
    one_error(&src, "then declind(t)", "in action `decline`: `declind(t)` is not state, so it cannot change");
    let src = variant(TARGET, "    by lockstep\n", "    by lockstp\n");
    one_error(&src, "guarantee exactly-once", "in guarantee `exactly-once`: `by lockstp`: `lockstp` is not a guarantee this spec elaborates");
}
