//! Finite probability in the kernel (2026-12-13): the prelude's rationals and distributions
//! compute exactly by the kernel's own reduction, `Nat.mul` natively, and its lemmas refute a
//! closed equation between different numbers with no axiom.

use allium_kernel::{parse_term, Decl, Name, NatOp};

fn check(core: &mut allium_elab::core::Core, name: &str, ty: &str, value: &str) -> Result<(), String> {
    let ty = parse_term(ty).map_err(|e| e.to_string())?;
    let value = parse_term(value).map_err(|e| e.to_string())?;
    core.env.add(Decl::Definition { name: Name::new(name), ty, value }).map_err(|e| e.to_string())
}

#[test]
fn multiplication_is_native_in_the_prelude() {
    let core = allium_elab::base_core();
    assert_eq!(core.env.native_op(&Name::new("Nat.mul")), Some(NatOp::Mul));
}

/// A decision of equality on `Bool` by cases, as the elaborator generates for an enumeration: two
/// different constructors are told apart by a predicate true of one and false of the other.
fn bool_dec() -> String {
    let yes = |c: &str| format!("(yes (Eq Bool {c} {c}) (Eq.refl Bool {c}))");
    let no = |c: &str, d: &str| {
        let (f, t) = if c == "Bool.false" { ("True", "False") } else { ("False", "True") };
        format!("(no (Eq Bool {c} {d}) (fun ((h (Eq Bool {c} {d}))) (Eq.subst Bool (fun ((z Bool)) ((const Bool.rec 1) (fun ((_ Bool)) Prop) {f} {t} z)) {c} {d} h True.intro)))")
    };
    let inner = |c: &str, other: &str, c_first: bool| {
        let (a, b) = if c_first { (yes(c), no(c, other)) } else { (no(c, other), yes(c)) };
        format!("((const Bool.rec 1) (fun ((y Bool)) (Decision (Eq Bool {c} y))) {a} {b} y)")
    };
    format!(
        "(fun ((x Bool) (y Bool)) ((const Bool.rec 1) (fun ((x Bool)) (Decision (Eq Bool x y))) {} {} x))",
        inner("Bool.false", "Bool.true", true),
        inner("Bool.true", "Bool.false", false)
    )
}

/// Two-sided coin over `Bool`, listed as [true, true, false]: true has probability 2/3.
const COIN: &str = "(Distribution.uniform Bool (List.snoc Bool (List.snoc Bool (List.snoc Bool (List.nil Bool) Bool.true) Bool.true) Bool.false))";

#[test]
fn probabilities_compute_and_equal_fractions_are_equal() {
    let mut core = allium_elab::base_core();
    // A decision of equality on `Bool` by cases, as the elaborator generates for an enumeration.
    let dec = bool_dec();
    check(&mut core, "bool-dec", "(Decider Bool)", &dec).unwrap();
    // 2/3, written 4/6: equal as fractions, proved by reflexivity after computing.
    let p = format!("(Distribution.probability Bool bool-dec {COIN} Bool.true)");
    check(&mut core, "two-thirds", &format!("(Rat.eq {p} (Rat.make 4 6))"), "(Eq.refl Nat 12)").unwrap();
    // Not 1/2: refuted by `Rat.ne-of-gt`, the comparison computing to `True`.
    check(&mut core, "not-half", &format!("(Not (Rat.eq {p} (Rat.make 1 2)))"), &format!("(Rat.ne-of-gt {p} (Rat.make 1 2) True.intro)")).unwrap();
    // The weights sum to one.
    check(&mut core, "proper", &format!("(Distribution.proper Bool {COIN})"), "(Eq.refl Nat 3)").unwrap();
    // A wrong refutation is rejected: 2/3 is not below 1/2.
    assert!(check(&mut core, "bogus", &format!("(Not (Rat.eq {p} (Rat.make 1 2)))"), &format!("(Rat.ne-of-lt {p} (Rat.make 1 2) True.intro)")).is_err());
    // Nothing here rests on an axiom.
    for n in ["two-thirds", "not-half", "proper"] {
        assert_eq!(core.env.axioms_of(&Name::new(n)).unwrap(), Vec::<Name>::new(), "{n}");
    }
}

#[test]
fn composition_multiplies_and_bernoulli_complements() {
    let mut core = allium_elab::base_core();
    // Two draws of bernoulli(1/3), both true: 1/9.
    let b = "(Distribution.bernoulli (Rat.make 1 3))";
    let both = format!("(Distribution.bind Bool Bool {b} (fun ((x Bool)) ((const Bool.rec 1) (fun ((_ Bool)) (Distribution Bool)) (Distribution.pure Bool Bool.false) {b} x)))");
    let dec = bool_dec();
    check(&mut core, "bool-dec", "(Decider Bool)", &dec).unwrap();
    let p = format!("(Distribution.probability Bool bool-dec {both} Bool.true)");
    check(&mut core, "one-ninth", &format!("(Rat.eq {p} (Rat.make 1 9))"), "(Eq.refl Nat 9)").unwrap_or_else(|e| panic!("{e}"));
    // 1/9 + 2/9 + 2/3 = 27/27: one.
    check(&mut core, "proper", &format!("(Distribution.proper Bool {both})"), "(Eq.refl Nat 27)").unwrap_or_else(|e| panic!("{e}"));
}
