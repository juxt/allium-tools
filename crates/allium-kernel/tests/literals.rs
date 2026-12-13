//! Number literals and the native operations on them (accelerated literals, 2026-12-11).
//!
//! The native operations are trusted, so these tests hold them to the definitions they replace:
//! each is compared with a copy of its definition under another name, which the kernel does not
//! recognise and so only ever reduces by δ and ι, on unary numerals.

use allium_kernel::format::{parse_term, print_term};
use allium_kernel::{Environment, ErrorKind, Name, NatOp, Term};

const STD: &str = include_str!("std.kf");

/// `Nat.sub` and `Nat.le` as the elaborator's prelude declares them, and copies of the three
/// native definitions under names the kernel does not recognise.
const EXTRA: &str = r#"(kernel-format 1)
(def Nat.pred (-> Nat Nat)
  (fun ((n Nat)) ((const Nat.rec 1) (fun ((_ Nat)) Nat) Nat.zero (fun ((k Nat) (ih Nat)) k) n)))
(def Nat.sub (-> Nat Nat Nat)
  (fun ((m Nat) (n Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) m (fun ((k Nat) (ih Nat)) (Nat.pred ih)) n)))
(def Nat.le (-> Nat Nat Prop)
  (fun ((m Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) (-> Nat Prop))
      (fun ((n Nat)) True)
      (fun ((k Nat) (ih (-> Nat Prop)) (n Nat))
        ((const Nat.rec 1) (fun ((_ Nat)) Prop) False (fun ((j Nat) (_ Prop)) (ih j)) n))
      m)))
(def unary.add (-> Nat Nat Nat)
  (fun ((a Nat) (b Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) a (fun ((k Nat) (ih Nat)) (Nat.succ ih)) b)))
(def unary.mul (-> Nat Nat Nat)
  (fun ((a Nat) (b Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) Nat.zero (fun ((k Nat) (ih Nat)) (unary.add ih a)) b)))
(def unary.sub (-> Nat Nat Nat)
  (fun ((a Nat) (b Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) a (fun ((k Nat) (ih Nat)) (Nat.pred ih)) b)))
(def unary.le (-> Nat Nat Prop)
  (fun ((a Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) (-> Nat Prop))
      (fun ((b Nat)) True)
      (fun ((k Nat) (ih (-> Nat Prop)) (b Nat))
        ((const Nat.rec 1) (fun ((_ Nat)) Prop) False (fun ((j Nat) (_ Prop)) (ih j)) b))
      a)))
"#;

fn env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap_or_else(|e| panic!("std: {e}"));
    env.add_source(EXTRA)
        .unwrap_or_else(|e| panic!("extra: {e}"));
    env
}

fn t(src: &str) -> Term {
    parse_term(src).unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn def_eq(env: &Environment, a: &str, b: &str) -> bool {
    env.is_def_eq(&t(a), &t(b))
        .unwrap_or_else(|e| panic!("{a} / {b}: {e}"))
}

fn normal(env: &Environment, src: &str) -> String {
    print_term(
        &env.normalise(&t(src))
            .unwrap_or_else(|e| panic!("{src}: {e}")),
        &[],
    )
}

/// The unary numeral for `n`.
fn unary(n: u64) -> String {
    (0..n).fold("Nat.zero".to_string(), |acc, _| format!("(Nat.succ {acc})"))
}

fn add(env: &mut Environment, src: &str) -> Result<(), allium_kernel::KernelError> {
    env.add_source(&format!("(kernel-format 1)\n{src}"))
}

#[test]
fn the_reference_definitions_are_recognised_and_copies_are_not() {
    let env = env();
    let op = |n: &str| env.native_op(&Name::new(n));
    assert_eq!(op("Nat.add"), Some(NatOp::Add));
    assert_eq!(op("Nat.sub"), Some(NatOp::Sub));
    assert_eq!(op("Nat.le"), Some(NatOp::Le));
    assert_eq!(op("Nat.mul"), Some(NatOp::Mul));
    assert_eq!(op("unary.mul"), None);
    assert_eq!(op("Nat.pred"), None);
    assert_eq!(op("unary.add"), None);
    assert_eq!(op("unary.le"), None);
    assert!(env.has_literals());
}

#[test]
fn native_operations_agree_with_their_definitions_on_unary_numerals() {
    let env = env();
    // Zero on either side, equal arguments, and each side one larger than the other.
    for a in 0..=9u64 {
        for b in 0..=9u64 {
            let (ua, ub) = (unary(a), unary(b));
            // Addition: the native result, the unary definition on unary numerals, and the sum.
            let native = normal(&env, &format!("(Nat.add {a} {b})"));
            assert_eq!(native, (a + b).to_string(), "{a} + {b}");
            assert!(
                def_eq(&env, &format!("(unary.add {ua} {ub})"), &native),
                "{a} + {b}"
            );
            assert!(!def_eq(
                &env,
                &format!("(unary.add {ua} {ub})"),
                &(a + b + 1).to_string()
            ));
            // Multiplication (native since 2026-12-13).
            let native = normal(&env, &format!("(Nat.mul {a} {b})"));
            assert_eq!(native, (a * b).to_string(), "{a} * {b}");
            assert!(
                def_eq(&env, &format!("(unary.mul {ua} {ub})"), &native),
                "{a} * {b}"
            );
            // Truncated subtraction.
            let native = normal(&env, &format!("(Nat.sub {a} {b})"));
            assert_eq!(native, a.saturating_sub(b).to_string(), "{a} - {b}");
            assert!(
                def_eq(&env, &format!("(unary.sub {ua} {ub})"), &native),
                "{a} - {b}"
            );
            // Comparison: both reduce to the same one of True and False.
            let native = normal(&env, &format!("(Nat.le {a} {b})"));
            assert_eq!(native, if a <= b { "True" } else { "False" }, "{a} <= {b}");
            assert_eq!(
                normal(&env, &format!("(unary.le {ua} {ub})")),
                native,
                "{a} <= {b}"
            );
        }
    }
}

#[test]
fn native_operations_accept_unary_numerals_and_mixtures() {
    let env = env();
    assert_eq!(normal(&env, &format!("(Nat.add {} 3)", unary(2))), "5");
    assert_eq!(
        normal(&env, "(Nat.add (Nat.succ 4) (Nat.succ Nat.zero))"),
        "6"
    );
    assert_eq!(normal(&env, "(Nat.sub (Nat.add 2 3) (Nat.succ 1))"), "3");
    assert_eq!(normal(&env, "(Nat.le (Nat.succ 999) 1000)"), "True");
    assert_eq!(normal(&env, "(Nat.le (Nat.succ 1000) 1000)"), "False");
}

#[test]
fn native_operations_cross_the_machine_word() {
    let env = env();
    let max = u64::MAX;
    assert_eq!(
        normal(&env, &format!("(Nat.add {max} 1)")),
        "18446744073709551616"
    );
    assert_eq!(
        normal(&env, "(Nat.sub 18446744073709551616 1)"),
        max.to_string()
    );
    assert_eq!(
        normal(&env, &format!("(Nat.sub {max} 18446744073709551616)")),
        "0"
    );
    assert_eq!(
        normal(&env, &format!("(Nat.le {max} 18446744073709551616)")),
        "True"
    );
    assert_eq!(
        normal(&env, &format!("(Nat.le 18446744073709551616 {max})")),
        "False"
    );
    let big = "340282366920938463463374607431768211456"; // 2^128
    assert_eq!(
        normal(&env, &format!("(Nat.sub (Nat.add {big} {big}) {big})")),
        big
    );
}

#[test]
fn equations_on_literals_hold_by_reflexivity() {
    let mut env = env();
    add(
        &mut env,
        "(def sum (Eq Nat (Nat.add 1000 2000) 3000) (Eq.refl Nat 3000))",
    )
    .unwrap();
    add(
        &mut env,
        "(def diff (Eq Nat (Nat.sub 3000 1000) 2000) (Eq.refl Nat 2000))",
    )
    .unwrap();
    add(&mut env, "(def below (Nat.le 1000000 1000001) True.intro)").unwrap();
    add(&mut env, "(def big (Eq Nat (Nat.add 18446744073709551615 1) 18446744073709551616) (Eq.refl Nat 18446744073709551616))").unwrap();
    // The literal and the unary numeral are the same number.
    add(
        &mut env,
        "(def four-is-four (Eq Nat four 4) (Eq.refl Nat 4))",
    )
    .unwrap();
    add(
        &mut env,
        "(def two-plus-two (Eq Nat (Nat.add two two) 4) (Eq.refl Nat four))",
    )
    .unwrap();
    // A false equation, and a false comparison, are rejected.
    let e = add(
        &mut env,
        "(def wrong (Eq Nat (Nat.add 1000 2000) 3001) (Eq.refl Nat 3001))",
    )
    .unwrap_err();
    assert!(matches!(e.kind, ErrorKind::TypeMismatch { .. }), "{e}");
    let e = add(
        &mut env,
        "(def not-below (Nat.le 1000001 1000000) True.intro)",
    )
    .unwrap_err();
    assert!(matches!(e.kind, ErrorKind::TypeMismatch { .. }), "{e}");
}

#[test]
fn a_literal_is_its_constructor_form() {
    let env = env();
    assert!(def_eq(&env, "0", "Nat.zero"));
    assert!(def_eq(&env, "3", &unary(3)));
    assert!(def_eq(&env, "(Nat.succ 2)", "3"));
    assert!(def_eq(&env, "three", "3"));
    assert!(!def_eq(&env, "3", &unary(4)));
    assert!(!def_eq(&env, "0", "(Nat.succ Nat.zero)"));
    assert!(!def_eq(&env, "3", "4"));
    assert_eq!(print_term(&env.infer(&t("42")).unwrap(), &[]), "Nat");
}

#[test]
fn a_recursor_applied_to_a_literal_takes_the_matching_rule() {
    let env = env();
    // Doubling by recursion: two successors per step, from the literal 0.
    let double = "((const Nat.rec 1) (fun ((_ Nat)) Nat) 0 (fun ((k Nat) (ih Nat)) (Nat.succ (Nat.succ ih))) 5)";
    assert!(def_eq(&env, double, "10"));
    assert!(!def_eq(&env, double, "9"));
    // The predecessor takes the successor rule; zero takes the zero rule.
    assert_eq!(normal(&env, "(Nat.pred 1000)"), "999");
    assert_eq!(normal(&env, "(Nat.pred 0)"), "Nat.zero");
    assert_eq!(
        normal(&env, "(Nat.pred 18446744073709551616)"),
        u64::MAX.to_string()
    );
    // Multiplication is not native; it computes by its definition, through native additions.
    assert!(def_eq(&env, "(Nat.mul 12 12)", "144"));
    // A recursor into Prop: every number is at least zero.
    assert!(def_eq(&env, "(Nat.le 0 77)", "True"));
}

#[test]
fn malformed_literals_are_rejected() {
    for bad in ["007", "12a", "1.5", "1_000", "00"] {
        let e = parse_term(bad).unwrap_err();
        assert!(e.message.contains("not a number literal"), "{bad}: {e}");
    }
    let e = parse_term("(Nat.add 01 2)").unwrap_err();
    assert_eq!((e.line, e.col), (1, 10));
}

#[test]
fn literals_print_and_parse_back() {
    for src in [
        "0",
        "7",
        "18446744073709551616",
        "(Nat.add 1000 (Nat.succ 99999999999999999999999))",
    ] {
        let term = t(src);
        assert_eq!(print_term(&term, &[]), src);
        assert_eq!(t(&print_term(&term, &[])), term);
    }
    assert_eq!(t("5"), Term::nat_lit(5));
}

#[test]
fn literals_need_the_reference_nat() {
    // No `Nat` at all.
    let env = Environment::new();
    let e = env.infer(&t("5")).unwrap_err();
    assert!(matches!(e.kind, ErrorKind::LiteralWithoutNat(_)), "{e}");

    // A `Nat` with its constructors the other way round: literals would mean something else.
    let mut env = Environment::new();
    add(
        &mut env,
        "(inductive Nat () (Type 0) (Nat.succ (-> Nat Nat)) (Nat.zero Nat))",
    )
    .unwrap();
    assert!(!env.has_literals());
    let e = env.infer(&t("5")).unwrap_err();
    assert!(matches!(e.kind, ErrorKind::LiteralWithoutNat(_)), "{e}");
}

#[test]
fn a_different_definition_under_a_native_name_is_not_native() {
    let mut env = Environment::new();
    env.add_source(
        r#"(kernel-format 1)
(inductive False () Prop)
(inductive True () Prop (True.intro True))
(inductive Nat () (Type 0) (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(def Nat.add (-> Nat Nat Nat) (fun ((m Nat) (n Nat)) m))"#,
    )
    .unwrap();
    assert!(env.has_literals());
    assert_eq!(env.native_op(&Name::new("Nat.add")), None);
    // It computes by its own definition, not as addition.
    assert!(def_eq(&env, "(Nat.add 2 3)", "2"));
    assert!(!def_eq(&env, "(Nat.add 2 3)", "5"));
}

#[test]
fn a_native_definition_over_a_different_true_is_not_native() {
    // `Nat.le` names `True` and `False`; if they are not the reference ones, it is not native.
    let mut env = Environment::new();
    env.add_source(
        r#"(kernel-format 1)
(inductive False () Prop (False.intro False))
(inductive True () Prop (True.intro True))
(inductive Nat () (Type 0) (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(def Nat.le (-> Nat Nat Prop)
  (fun ((m Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) (-> Nat Prop))
      (fun ((n Nat)) True)
      (fun ((k Nat) (ih (-> Nat Prop)) (n Nat))
        ((const Nat.rec 1) (fun ((_ Nat)) Prop) False (fun ((j Nat) (_ Prop)) (ih j)) n))
      m)))"#,
    )
    .unwrap();
    assert_eq!(env.native_op(&Name::new("Nat.le")), None);
    assert!(def_eq(&env, "(Nat.le 3 2)", "False"));
}
