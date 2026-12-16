//! Implicit arguments and unification, outside the kernel: proofs written without restating
//! arguments elaborate to complete terms, which the kernel then checks.

use allium_elab::preterm::{read_sexps, to_pre, Elaborate, Scope};

fn elab(goal: &str, proof: &str) -> Result<allium_kernel::Term, String> {
    let mut core = allium_elab::base_core();
    let no_alias = |_: &str| None;
    let mut scope = Scope { locals: Vec::new(), alias: &no_alias };
    let g = to_pre(&read_sexps(goal)?[0])?;
    let p = to_pre(&read_sexps(proof)?[0])?;
    let goal = core.elab_type(&mut scope, &g)?;
    let term = core.elab_check(&mut scope, &p, &goal)?;
    if let Some(m) = core.has_unsolved(&term) {
        return Err(format!("cannot work out {}", core.meta_info(m).what));
    }
    // The kernel sees only the complete term.
    let (t, ty) = (core.to_kernel(&term), core.to_kernel(&goal));
    core.env.check(&t, &ty).map_err(|e| e.to_string())?;
    Ok(t)
}

#[test]
fn connectives_without_their_propositions() {
    let t = elab("(And True True)", "(And.intro True.intro True.intro)").unwrap();
    assert_eq!(
        allium_kernel::print_term(&t, &[]),
        "(And.intro True True True.intro True.intro)"
    );
    elab("(-> (And True False) False)", "(fun (h) (And.right h))").unwrap();
    elab("(-> (Or False True) True)", "(fun (o) (Or.elim o (fun (f) (impossible f)) (fun (t) t)))").unwrap();
}

#[test]
fn equality_without_its_type_or_sides() {
    let t = elab("(Eq Nat one one)", "(Eq.congr Nat.succ Eq.refl)").unwrap();
    assert_eq!(
        allium_kernel::print_term(&t, &[]),
        "(Eq.congr Nat Nat Nat.succ Nat.zero Nat.zero (Eq.refl Nat Nat.zero))"
    );
}

#[test]
fn a_motive_is_abstracted_from_the_goal() {
    // Rewriting `n` to `m` in `n + 0 = n`, with the motive worked out from the goal.
    elab(
        "(pi ((m Nat) (n Nat)) (-> (Eq Nat n m) (Eq Nat (Nat.add n Nat.zero) n) (Eq Nat (Nat.add m Nat.zero) m)))",
        "(fun (m n e h) (Eq.subst e h))",
    )
    .unwrap();
}

#[test]
fn a_hole_nothing_fixes_is_reported() {
    let e = elab("True", "((fun ((x Nat)) True.intro) _)").unwrap_err();
    assert_eq!(e, "cannot work out a hole");
}

#[test]
fn a_wrong_proof_is_refused_before_the_kernel() {
    let e = elab("(And True False)", "(And.intro True.intro True.intro)").unwrap_err();
    assert_eq!(e, "`True.intro` proves something other than what is needed here");
}
