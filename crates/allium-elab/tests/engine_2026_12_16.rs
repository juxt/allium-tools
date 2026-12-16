//! The proof engine's term builders and its gate (allium-rnd
//! frontier/increments/proof-engine-architecture.md, step 2 of section 5).
//!
//! Every builder is tried on a small statement built directly over the prelude, with no spec: for a
//! correct input its term is accepted by the kernel; for a mismatched one the builder refuses it
//! (debug builds check each application where it is made). The gate is the only way to a proved
//! result: a term the kernel rejects never becomes one, whether it is handed to the gate directly
//! or injected into the engine's output on a real design.

mod common;

use allium_prover::build::{self, Arg};
use allium_elab::core::{self, Core, Ex};
use allium_prover::gate::gate;
use allium_elab::proofs::{read_proof_file, Discharge};

fn prop() -> Ex {
    core::prop()
}
fn c(n: &str) -> Ex {
    core::cnst(n)
}
fn nat() -> Ex {
    c("Nat")
}

/// `name : (xs...) -> ty := fun xs => value`, through the gate: whether the kernel accepts it.
fn accepted(core: &mut Core, name: &str, xs: &[u32], ty: &Ex, value: &Ex) -> bool {
    let (t, v) = (core.pis(xs, ty.clone()), core.lams(xs, value.clone()));
    let (t, v) = (core.to_kernel(&t), core.to_kernel(&v));
    gate(&mut core.env, name, t, v).is_ok()
}

/// Two propositions and a proof of each.
fn two_props(core: &mut Core) -> (u32, u32, u32, u32) {
    let a = core.fresh_local("a", prop());
    let b = core.fresh_local("b", prop());
    let pa = core.fresh_local("pa", core::local(a));
    let pb = core.fresh_local("pb", core::local(b));
    (a, b, pa, pb)
}

// The builders' checks run in debug builds only; the refusal tests need them.
fn checked() -> bool {
    build::CHECKED
}

/// Logic: `and`, `or` and `False`, each built term accepted; each refused with a proof of the
/// wrong statement (a slip in the search would otherwise surface only as a rejected declaration).
#[test]
fn the_logic_builders_build_what_the_kernel_accepts_and_refuse_a_proof_of_the_wrong_statement() {
    let mut k = allium_elab::base_core();
    let (a, b, pa, pb) = two_props(&mut k);
    let (ea, eb, epa, epb) = (core::local(a), core::local(b), core::local(pa), core::local(pb));
    let and_ab = core::apps(c("And"), [ea.clone(), eb.clone()]);
    let or_ab = core::apps(c("Or"), [ea.clone(), eb.clone()]);

    let t = build::and_intro(&mut k, &ea, &eb, (&epa, &ea), (&epb, &eb)).unwrap();
    assert!(accepted(&mut k, "t.and-intro", &[a, b, pa, pb], &and_ab, &t));
    let h = k.fresh_local("h", and_ab.clone());
    let t = build::and_left(&mut k, &ea, &eb, (&core::local(h), &and_ab)).unwrap();
    assert!(accepted(&mut k, "t.and-left", &[a, b, h], &ea, &t));
    let t = build::and_right(&mut k, &ea, &eb, (&core::local(h), &and_ab)).unwrap();
    assert!(accepted(&mut k, "t.and-right", &[a, b, h], &eb, &t));
    let t = build::or_inl(&mut k, &ea, &eb, (&epa, &ea)).unwrap();
    assert!(accepted(&mut k, "t.or-inl", &[a, b, pa], &or_ab, &t));
    let t = build::or_inr(&mut k, &ea, &eb, (&epb, &eb)).unwrap();
    assert!(accepted(&mut k, "t.or-inr", &[a, b, pb], &or_ab, &t));
    // Cases on `a or b` to prove `b or a`.
    let ho = k.fresh_local("h", or_ab.clone());
    let or_ba = core::apps(c("Or"), [eb.clone(), ea.clone()]);
    let x = k.fresh_local("x", ea.clone());
    let l = build::or_inr(&mut k, &eb, &ea, (&core::local(x), &ea)).unwrap();
    let (l, lt) = (k.lam(x, l), k.pi(x, or_ba.clone()));
    let y = k.fresh_local("y", eb.clone());
    let r = build::or_inl(&mut k, &eb, &ea, (&core::local(y), &eb)).unwrap();
    let (r, rt) = (k.lam(y, r), k.pi(y, or_ba.clone()));
    let t = build::or_elim(&mut k, &ea, &eb, &or_ba, (&core::local(ho), &or_ab), (&l, &lt), (&r, &rt)).unwrap();
    assert!(accepted(&mut k, "t.or-elim", &[a, b, ho], &or_ba, &t));
    let f = k.fresh_local("f", c("False"));
    let t = build::impossible(&mut k, &ea, (&core::local(f), &c("False"))).unwrap();
    assert!(accepted(&mut k, "t.impossible", &[a, f], &ea, &t));

    if checked() {
        // `pb` proves `b`, not `a`.
        assert!(build::and_intro(&mut k, &ea, &eb, (&epb, &eb), (&epa, &ea)).is_err());
        assert!(build::or_inl(&mut k, &ea, &eb, (&epb, &eb)).is_err());
        // `pa` is not a conjunction, nor a disjunction, nor `False`.
        assert!(build::and_left(&mut k, &ea, &eb, (&epa, &ea)).is_err());
        assert!(build::or_elim(&mut k, &ea, &eb, &or_ba, (&epa, &ea), (&l, &lt), (&r, &rt)).is_err());
        // The cases swapped: the left case starts from `b`.
        assert!(build::or_elim(&mut k, &ea, &eb, &or_ba, (&core::local(ho), &or_ab), (&r, &rt), (&l, &lt)).is_err());
        assert!(build::impossible(&mut k, &eb, (&epa, &ea)).is_err());
        // And the kernel refuses the same mismatched term, built without the builder.
        let wrong = core::apps(c("And.intro"), [ea.clone(), eb.clone(), epb.clone(), epa.clone()]);
        assert!(!accepted(&mut k, "t.and-intro-wrong", &[a, b, pa, pb], &and_ab, &wrong));
    }
}

/// Equality: reflexivity, symmetry, transitivity, congruence and rewriting along a motive, each
/// accepted; each refused where an equation does not say what the construction needs.
#[test]
fn the_equality_builders_build_what_the_kernel_accepts_and_refuse_a_mismatched_equation() {
    let mut k = allium_elab::base_core();
    let x = k.fresh_local("x", nat());
    let y = k.fresh_local("y", nat());
    let z = k.fresh_local("z", nat());
    let (ex, ey, ez) = (core::local(x), core::local(y), core::local(z));
    let hxy = k.fresh_local("hxy", build::eq(&nat(), &ex, &ey));
    let hyz = k.fresh_local("hyz", build::eq(&nat(), &ey, &ez));

    let t = build::eq_refl(&mut k, &nat(), &ex).unwrap();
    assert!(accepted(&mut k, "t.refl", &[x], &build::eq(&nat(), &ex, &ex), &t));
    let (hxy_is, hyz_is) = (build::eq(&nat(), &ex, &ey), build::eq(&nat(), &ey, &ez));
    let t = build::eq_symm(&mut k, &nat(), &ex, &ey, (&core::local(hxy), &hxy_is)).unwrap();
    assert!(accepted(&mut k, "t.symm", &[x, y, hxy], &build::eq(&nat(), &ey, &ex), &t));
    let t = build::eq_trans(&mut k, &nat(), &ex, &ey, &ez, (&core::local(hxy), &hxy_is), (&core::local(hyz), &hyz_is)).unwrap();
    assert!(accepted(&mut k, "t.trans", &[x, y, z, hxy, hyz], &build::eq(&nat(), &ex, &ez), &t));
    let succ = c("Nat.succ");
    let t = build::eq_congr(&mut k, &nat(), &nat(), &succ, &ex, &ey, (&core::local(hxy), &hxy_is)).unwrap();
    let want = build::eq(&nat(), &core::app(succ.clone(), ex.clone()), &core::app(succ.clone(), ey.clone()));
    assert!(accepted(&mut k, "t.congr", &[x, y, hxy], &want, &t));
    // From `x = y` and `x <= z`, `y <= z`, along the motive `fun w => w <= z`.
    let le = |a: &Ex, b: &Ex| core::apps(c("Nat.le"), [a.clone(), b.clone()]);
    let hle = k.fresh_local("hle", le(&ex, &ez));
    let body = le(&ex, &ez);
    let motive = build::motive(&mut k, &nat(), &body, &ex, false);
    let t = build::eq_subst(&mut k, &nat(), &motive, &ex, &ey, (&core::local(hxy), &hxy_is), (&core::local(hle), &le(&ex, &ez))).unwrap();
    assert!(accepted(&mut k, "t.subst", &[x, y, z, hxy, hle], &le(&ey, &ez), &t));
    let motive2 = build::motive_of_local(&mut k, &nat(), &body, x);
    let t = build::eq_subst(&mut k, &nat(), &motive2, &ex, &ey, (&core::local(hxy), &hxy_is), (&core::local(hle), &le(&ex, &ez))).unwrap();
    assert!(accepted(&mut k, "t.subst-local", &[x, y, z, hxy, hle], &le(&ey, &ez), &t));
    // `x <= y` and `y <= z` give `x <= z`.
    let p = k.fresh_local("p", le(&ex, &ey));
    let q = k.fresh_local("q", le(&ey, &ez));
    let t = build::le_trans(&mut k, &ex, &ey, &ez, (&core::local(p), &le(&ex, &ey)), (&core::local(q), &le(&ey, &ez))).unwrap();
    assert!(accepted(&mut k, "t.le-trans", &[x, y, z, p, q], &le(&ex, &ez), &t));

    if checked() {
        // `hyz` is not `x = y`.
        assert!(build::eq_symm(&mut k, &nat(), &ex, &ey, (&core::local(hyz), &hyz_is)).is_err());
        assert!(build::eq_trans(&mut k, &nat(), &ex, &ey, &ez, (&core::local(hyz), &hyz_is), (&core::local(hxy), &hxy_is)).is_err());
        assert!(build::eq_congr(&mut k, &nat(), &nat(), &succ, &ex, &ey, (&core::local(hyz), &hyz_is)).is_err());
        // The rewritten proof must prove the motive at the left side: `hle` is about `x`, not `y`.
        let hyx_is = build::eq(&nat(), &ey, &ex);
        assert!(build::eq_subst(&mut k, &nat(), &motive, &ey, &ex, (&core::local(hxy), &hyx_is), (&core::local(hle), &le(&ex, &ez))).is_err());
        // The chain's links must meet.
        assert!(build::le_trans(&mut k, &ex, &ey, &ez, (&core::local(q), &le(&ey, &ez)), (&core::local(p), &le(&ex, &ey))).is_err());
        // A value of the wrong type.
        assert!(build::eq_refl(&mut k, &nat(), &c("True.intro")).is_err());
    }
}

/// An eliminator with a motive and a case per alternative, then the value eliminated: accepted;
/// refused with a motive over another type, or a value of another type.
#[test]
fn the_eliminator_builders_build_what_the_kernel_accepts_and_refuse_a_mismatched_motive() {
    use allium_elab::core::Transparency;
    let mut k = allium_elab::base_core();
    let maybe = core::app(c("Maybe"), nat());
    let m = k.fresh_local("m", maybe.clone());
    let o = k.fresh_local("o", maybe.clone());
    let motive = k.lam(o, nat());
    let rec = allium_kernel::Name::new("Maybe.rec");
    // `fun m => match m with none -> 0 | some(n) -> n`.
    let (mut term, mut ty) = build::eliminator(&mut k, &rec, Some(1), &[nat()], &motive, Transparency::All).unwrap();
    for case_value in [Some(core::nat(0u64)), None] {
        let case = build::next_case(&mut k, &ty, Transparency::All).expect("a case");
        let (fields, _) = build::case_fields(&mut k, &case.dom, Transparency::All);
        let body = case_value.unwrap_or_else(|| core::local(fields[0]));
        let minor = k.lams(&fields, body);
        (term, ty) = build::add_case(&mut k, &term, &case, &minor);
    }
    let t = build::apply_typed(&mut k, &term, &ty, &[Arg::Value(core::local(m))]).unwrap();
    assert!(accepted(&mut k, "t.cases", &[m], &nat(), &t));

    if checked() {
        // A motive over numbers, for an eliminator of maybes.
        let n = k.fresh_local("n", nat());
        let wrong = k.lam(n, nat());
        assert!(build::eliminator(&mut k, &rec, Some(1), &[nat()], &wrong, Transparency::All).is_err());
        // The value eliminated must be a maybe.
        assert!(build::apply_typed(&mut k, &term, &ty, &[Arg::Value(core::nat(3u64))]).is_err());
        // A fact applied to an argument of the wrong type.
        assert!(build::fact(&mut k, "Nat.le-trans", &[Arg::Value(c("True.intro"))]).is_err());
    }
}

/// The gate gives a proved result only for what the kernel accepts, and leaves nothing behind for
/// what it rejects: a wrong term can never be reported as a proof.
#[test]
fn the_gate_refuses_a_wrong_term_and_records_nothing() {
    let mut k = allium_elab::base_core();
    let (t, v) = (k.to_kernel(&c("False")), k.to_kernel(&c("True.intro")));
    let r = gate(&mut k.env, "t.wrong", t, v);
    assert!(r.is_err(), "the kernel accepted True.intro as a proof of False");
    assert!(k.env.get(&allium_kernel::Name::new("t.wrong")).is_none());
    let (t, v) = (k.to_kernel(&c("True")), k.to_kernel(&c("True.intro")));
    let p = gate(&mut k.env, "t.right", t, v).expect("True.intro proves True");
    assert_eq!(p.decl(), "t.right");
    assert!(p.rests_on(&k.env).unwrap().is_empty());
}

/// The engine never reports "proved" for a term the kernel rejects: with every proof the search
/// finds replaced by a wrong one (a test hook), no obligation the search discharged before is
/// discharged now, no verdict is checked that rested on one, each rejection is recorded as a bug
/// in the engine, and every obligation still reported discharged names a declaration the kernel
/// holds.
#[test]
fn the_engine_never_reports_proved_for_a_term_the_kernel_rejects() {
    let file = read_proof_file(common::PROOFS).unwrap();
    let mut honest = common::elaborate(common::TARGET, "TransactionalStore");
    let before = honest.check_proofs(&file, &["lockstep", "exactly-once"]).unwrap();
    assert!(before.iter().all(|v| v.checked.is_some()), "the control: both verdicts are proved");
    assert!(before.iter().any(|v| v.obligations.iter().any(|(_, d)| *d == Discharge::Search)));

    let mut e = common::elaborate(common::TARGET, "TransactionalStore");
    e.engine.wrong_proofs = true;
    let after = e.check_proofs(&file, &["lockstep", "exactly-once"]).unwrap();
    for (b, a) in before.iter().zip(&after) {
        assert!(a.checked.is_none(), "`{}` was reported proved with wrong proofs", a.guarantee);
        for ((h, was), (_, now)) in b.obligations.iter().zip(&a.obligations) {
            if *was == Discharge::Search {
                let Discharge::Open(why) = now else { panic!("`{h}` discharged by a wrong proof") };
                assert!(why.contains("internal error"), "{h}: {why}");
            }
        }
        for (h, decl) in &a.declarations {
            assert!(e.core.env.get(&allium_kernel::Name::new(decl)).is_some(), "`{h}` names `{decl}`, which the kernel does not hold");
        }
    }
    assert!(e.internal.iter().any(|m| m.contains("engine")), "{:?}", e.internal);
}
