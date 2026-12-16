//! Binders in the proof engine (allium-rnd frontier/increments/engine-binders-audit.md, step 5a):
//! shadowing, repeated binder ids, capture. The engine's terms name each bound variable by the id
//! of a local; these tests hand-build terms where one id is bound twice, nested, which the
//! elaborator never makes today but a change of read-back could. Each walk must treat the inner
//! binder as hiding the outer name.

use allium_elab::core::{self, alpha_eq, Ex, E};
use allium_elab::search::{self, Options};
use std::collections::HashMap;
use std::rc::Rc;

fn nat_ty() -> Ex {
    core::cnst("Nat")
}

fn eq(a: Ex, b: Ex) -> Ex {
    core::apps(core::cnst("Eq"), [nat_ty(), a, b])
}

fn lam(x: u32, body: Ex) -> Ex {
    Rc::new(E::Lam(core::Binder::of_local(x), nat_ty(), body))
}

/// Why: `fun (m : Nat) => fun (m : Nat) => m` means the inner `m`; read back through the kernel
/// it must still be the inner one, never the outer.
#[test]
fn nested_lambdas_reusing_a_name_read_back_and_convert_to_the_inner_binder() {
    let mut c = allium_elab::base_core();
    let m = c.fresh_local("m", nat_ty());
    let e = lam(m, lam(m, core::local(m)));
    let k = c.to_kernel(&e);
    let back = c.from_kernel(&k);
    let (a, b) = (c.fresh_local("a", nat_ty()), c.fresh_local("b", nat_ty()));
    assert!(alpha_eq(&back, &lam(a, lam(b, core::local(b)))), "{back:?}");
    assert!(!alpha_eq(&back, &lam(a, lam(b, core::local(a)))), "{back:?}");
    let n = c.normalise(&e);
    assert!(alpha_eq(&n, &e), "{n:?}");
}

/// Why: putting a value for `x` into `x = x' ... (fun x => x)` must leave the inner function
/// alone: its `x` is its own.
#[test]
fn substituting_under_a_binder_of_the_same_id_leaves_its_bound_occurrences_alone() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let e = core::app(core::local(x), lam(x, core::local(x)));
    let r = c.subst(&e, x, &core::nat(0u64));
    assert_eq!(r, core::app(core::nat(0u64), lam(x, core::local(x))));
    let mut map = HashMap::new();
    map.insert(x, core::nat(0u64));
    assert_eq!(c.replace_locals(&e, &map), core::app(core::nat(0u64), lam(x, core::local(x))));
}

/// Why: a local bound inside a term is not mentioned by the term: the engine reads "mentions"
/// as "depends on", and a false dependency loses proofs.
#[test]
fn a_local_bound_by_an_inner_binder_is_not_mentioned_by_the_outer_term() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    assert!(!core::mentions_local_pub(&lam(x, core::local(x)), x));
    assert!(core::mentions_local_pub(&core::app(core::local(x), lam(x, core::local(x))), x));
}

/// Why: abstracting the free `f x` out of `fun x => f x` would turn the function's own `x` into
/// the outer one: a different statement.
#[test]
fn abstracting_a_target_never_reaches_a_variable_bound_at_that_point() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let z = c.fresh_local("z", nat_ty());
    let f = core::cnst("Nat.succ");
    let target = core::app(f.clone(), core::local(x));
    let e = core::app(target.clone(), lam(x, target.clone()));
    let want = core::app(core::local(z), lam(x, target.clone()));
    assert_eq!(c.abstract_term(&e, &target, z), want);
    assert_eq!(c.abstract_term_alpha(&e, &target, z), want);
}

/// Why: a metavariable made before a binder is opened may not be solved with that binder's
/// variable (it would escape its scope).
#[test]
fn a_meta_made_before_a_binder_is_opened_is_not_solved_with_its_local() {
    let mut c = allium_elab::base_core();
    let m = c.new_meta(nat_ty(), "a test hole");
    let z = c.fresh_local("z", nat_ty());
    let w = c.fresh_local("w", nat_ty());
    assert!(!c.unify(&lam(z, m.clone()), &lam(w, core::local(w))));
    let E::Meta(id) = &*m else { panic!() };
    assert!(c.snapshot()[*id as usize].is_none());
}

/// Why: `every n. (every n. n = 0) implies n = 0` speaks of two `n`s; the engine must prove it by
/// applying the hypothesis at the outer `n`, and the kernel must accept the term.
#[test]
fn a_goal_whose_binders_share_a_name_is_proved_with_the_inner_one_meant() {
    let mut c = allium_elab::base_core();
    let outer = c.fresh_local("n", nat_ty());
    let inner = c.fresh_local("n", nat_ty());
    let hyp = c.pi(inner, eq(core::local(inner), core::nat(0u64)));
    let h = c.fresh_local("h", hyp);
    let body = c.pi(h, eq(core::local(outer), core::nat(0u64)));
    let goal = c.pi(outer, body);
    let out = search::run(&mut c, &[], &goal, &Options::plain(12));
    let proof = out.proof.expect("a proof");
    let (ty, value) = (c.to_kernel(&goal), c.to_kernel(&proof));
    assert!(allium_prover::gate::gate(&mut c.env, "shadow-test", ty, value).is_ok(), "the kernel refused the proof");
}

/// Why: the same goal with the binders sharing one id (as canonical read-back could make) must
/// mean and prove the same.
#[test]
fn a_goal_whose_binders_share_an_id_means_the_inner_one() {
    let mut c = allium_elab::base_core();
    let n = c.fresh_local("n", nat_ty());
    let hyp = Rc::new(E::Pi(core::Binder::of_local(n), nat_ty(), eq(core::local(n), core::nat(0u64))));
    let h = c.fresh_local("h", hyp);
    let body = c.pi(h, eq(core::local(n), core::nat(0u64)));
    let goal = Rc::new(E::Pi(core::Binder::of_local(n), nat_ty(), body));
    // The hypothesis does not mention the outer `n`: the implication is not dependent on it.
    let E::Pi(_, _, b) = &*goal else { panic!() };
    let E::Pi(_, hty, _) = &**b else { panic!() };
    assert!(!core::mentions_local_pub(hty, n));
    let k = c.to_kernel(&goal);
    let back = c.from_kernel(&k);
    assert!(alpha_eq(&back, &goal));
}

// ---- Declared transparency (5c) and the normal-form cache (5d) --------------------------------

/// Why: the extended moves read comparisons of numbers whole; the plain search unfolds them. Which
/// one a search gets is declared in its options, and each level must do what it says.
#[test]
fn an_opaque_comparison_is_not_unfolded_where_declared_opaque_and_is_where_transparent() {
    use allium_elab::core::Transparency;
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let e = core::apps(core::cnst("Nat.ble"), [core::local(x), core::nat(1u64)]);
    let opaque = c.normalise_in(&e, Transparency::ComparisonsAndFoldsOpaque);
    assert!(alpha_eq(&opaque, &e), "{opaque:?}");
    let all = c.normalise_in(&e, Transparency::All);
    assert!(!alpha_eq(&all, &e), "{all:?}");
    // Declared, not derived: the extended options say so.
    let o = Options::plain(12).extended();
    assert_eq!((o.head, o.normal), (Transparency::FoldsOpaque, Transparency::ComparisonsAndFoldsOpaque));
    let p = Options::plain(12);
    assert_eq!((p.head, p.normal), (Transparency::All, Transparency::All));
}

fn binder_ids(e: &Ex, out: &mut Vec<u32>) {
    match &**e {
        E::Lam(x, t, b) | E::Pi(x, t, b) => {
            out.push(x.id());
            binder_ids(t, out);
            binder_ids(b, out);
        }
        E::App(f, a) => {
            binder_ids(f, out);
            binder_ids(a, out);
        }
        _ => {}
    }
}

/// Why: a cached normal form handed to two callers with the same binder ids would break the
/// engine's one invariant (every binder id unique); the cache keeps kernel terms and reads each
/// back fresh.
#[test]
fn the_cache_returns_a_term_whose_binders_are_fresh() {
    let mut c = allium_elab::base_core();
    let m = c.fresh_local("m", nat_ty());
    let e = core::app(lam(m, core::app(core::cnst("Nat.succ"), core::local(m))), core::nat(0u64));
    let wrapped = lam(c.fresh_local("k", nat_ty()), e.clone());
    let a = c.normalise(&wrapped);
    let hits = c.nf_hits;
    let b = c.normalise(&wrapped);
    assert_eq!(c.nf_hits, hits + 1, "the second normal form came from the cache");
    assert!(alpha_eq(&a, &b));
    let (mut ia, mut ib) = (Vec::new(), Vec::new());
    binder_ids(&a, &mut ia);
    binder_ids(&b, &mut ib);
    assert!(!ia.is_empty() && ia.iter().all(|x| !ib.contains(x)), "{ia:?} {ib:?}");
}

/// Why: a term with an unsolved metavariable has no fixed normal form; once the metavariable is
/// solved the term is a different one, and must not be answered from what was cached before.
#[test]
fn a_cached_normal_form_is_not_reused_after_a_meta_is_solved() {
    let mut c = allium_elab::base_core();
    let m = c.new_meta(nat_ty(), "a test hole");
    let e = core::app(core::cnst("Nat.succ"), m.clone());
    let before = c.normalise(&e);
    assert!(c.unify(&m, &core::nat(2u64)));
    let after = c.normalise(&e);
    assert!(c.defeq(&after, &core::nat(3u64)), "{after:?}");
    assert!(!alpha_eq(&before, &after));
}
