//! Numbers elaborate to the kernel's literals, and the prelude's arithmetic and order on numbers
//! are the kernel's reference definitions, so they reduce natively (accelerated literals,
//! 2026-12-11).

mod common;
use allium_kernel::env::ConstantKind;
use allium_kernel::{print_term, Name, NatOp};
use common::*;

#[test]
fn the_prelude_arithmetic_is_native() {
    // If the prelude's definitions drift from the kernel's reference ones, they stop reducing
    // natively (still correctly, by their definitions, but slowly). This catches that.
    let core = allium_elab::base_core();
    let op = |n: &str| core.env.native_op(&Name::new(n));
    assert!(core.env.has_literals());
    assert_eq!(op("Nat.add"), Some(NatOp::Add));
    assert_eq!(op("Nat.sub"), Some(NatOp::Sub));
    assert_eq!(op("Nat.le"), Some(NatOp::Le));
}

#[test]
fn numbers_in_a_spec_are_literals_of_any_size() {
    let big = "1000000000000000000000"; // 10^21, past a machine word
    let src = variant(
        TARGET,
        "Transfer |> all(t -> applied(t) <= 1)",
        &format!("Transfer |> all(t -> applied(t) <= {big})"),
    );
    let e = elaborate(&src, "TransactionalStore");
    let mentions_big = e
        .core
        .env
        .names()
        .iter()
        .any(|n| match &e.core.env.get(n).unwrap().kind {
            ConstantKind::Definition { value, .. } => {
                print_term(value, &[]).contains(&format!(" {big})"))
            }
            _ => false,
        });
    assert!(mentions_big, "no definition holds the literal {big}");
}
