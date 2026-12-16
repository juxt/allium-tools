//! Binders in the proof engine (allium-rnd frontier/increments/engine-binders-audit.md, steps 5a
//! and 5e): shadowing, repeated names, capture. Since step 5e the engine's terms are locally
//! nameless: a bound variable is a position, only a free variable is a local, and a binder's name
//! is for display. The tests of 5a built terms where one local id was bound twice, nested; that
//! can no longer be written, so each now builds the nearest term that can (one local closed by
//! two nested binders) and checks the same intent.

use allium_elab::core::{self, Ex, E};
use allium_elab::search::{self, Options};
use std::collections::HashMap;

fn nat_ty() -> Ex {
    core::cnst("Nat")
}

fn eq(a: Ex, b: Ex) -> Ex {
    core::apps(core::cnst("Eq"), [nat_ty(), a, b])
}

/// Why: `fun (m : Nat) => fun (m : Nat) => m` means the inner `m`; read back through the kernel
/// it must still be the inner one, never the outer.
#[test]
fn nested_lambdas_reusing_a_name_read_back_and_convert_to_the_inner_binder() {
    let mut c = allium_elab::base_core();
    let m = c.fresh_local("m", nat_ty());
    let inner = c.lam(m, core::local(m));
    let e = c.lam(m, inner);
    let k = c.to_kernel(&e);
    use allium_kernel::TermKind;
    let TermKind::Lam(_, _, outer_body) = k.kind() else { panic!("{k:?}") };
    let TermKind::Lam(_, _, inner_body) = outer_body.kind() else { panic!("{k:?}") };
    assert!(matches!(inner_body.kind(), TermKind::Var(0)), "{k:?}");
    let back = c.from_kernel(&k);
    assert_eq!(back, e);
    let (a, b) = (c.fresh_local("a", nat_ty()), c.fresh_local("b", nat_ty()));
    let outer_meant = {
        let i = c.lam(b, core::local(a));
        c.lam(a, i)
    };
    assert_ne!(back, outer_meant);
    let n = c.normalise(&e);
    assert_eq!(n, e, "{n:?}");
}

/// Why: putting a value for `x` into `x (fun x => x)` must leave the inner function alone: its `x`
/// is its own.
#[test]
fn substituting_under_a_binder_of_the_same_name_leaves_its_bound_occurrences_alone() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let id = c.lam(x, core::local(x));
    let e = core::app(core::local(x), id.clone());
    let r = c.subst(&e, x, &core::nat(0u64));
    assert_eq!(r, core::app(core::nat(0u64), id.clone()));
    let mut map = HashMap::new();
    map.insert(x, core::nat(0u64));
    assert_eq!(c.replace_locals(&e, &map), core::app(core::nat(0u64), id));
}

/// Why: substituting a term with a free `x` under a binder named `x` must keep the two apart. In
/// a named representation the binder would capture it and the term would change its meaning.
#[test]
fn capture_is_impossible_when_a_term_with_a_free_x_goes_under_a_binder_named_x() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let z = c.fresh_local("z", nat_ty());
    let bound_x = c.fresh_local("x", nat_ty());
    // fun x => x + z, with z := succ(x) for the free x.
    let body = core::apps(core::cnst("Nat.add"), [core::local(bound_x), core::local(z)]);
    let f = c.lam(bound_x, body);
    let r = c.subst(&f, z, &core::app(core::cnst("Nat.succ"), core::local(x)));
    // The free x stays free, the bound one bound.
    assert!(core::mentions_local_pub(&r, x));
    let E::Lam(b, _, body) = &*r else { panic!("{r:?}") };
    assert_eq!(b.name(), "x");
    let want = core::apps(core::cnst("Nat.add"), [Ex::new(E::BVar(0)), core::app(core::cnst("Nat.succ"), core::local(x))]);
    assert_eq!(body, &want);
    // And through the kernel: the free x is a local, not the binder's variable.
    let k = allium_kernel::format::print_term(&c.to_kernel(&r), &[]);
    assert!(k.contains(&format!("$l{x}")), "{k}");
    // Applied to 5, it is 5 + succ(x), not 5 + succ(5).
    let applied = c.normalise(&core::app(r, core::nat(5u64)));
    assert!(core::mentions_local_pub(&applied, x), "{applied:?}");
}

/// Why: a local bound inside a term is not mentioned by the term: the engine reads "mentions"
/// as "depends on", and a false dependency loses proofs.
#[test]
fn a_local_bound_by_an_inner_binder_is_not_mentioned_by_the_outer_term() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let id = c.lam(x, core::local(x));
    assert!(!core::mentions_local_pub(&id, x));
    assert!(core::mentions_local_pub(&core::app(core::local(x), id), x));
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
    let inner = c.lam(x, target.clone());
    let e = core::app(target.clone(), inner.clone());
    let want = core::app(core::local(z), inner);
    assert_eq!(c.abstract_term(&e, &target, z), want);
}

/// Why (B2): a target that holds a function, normalised apart from the term it is abstracted
/// from, must still be found there: the motive of a rewrite with `filter((m -> ok(m)), xs) = ys`
/// abstracts the side with the function.
#[test]
fn abstraction_of_a_target_containing_a_binder_finds_it_in_a_separately_normalised_term() {
    let mut c = allium_elab::base_core();
    let xs = c.fresh_local("xs", nat_ty());
    let fty = c.arrow(nat_ty(), nat_ty());
    let nn = c.arrow(nat_ty(), nat_ty());
    let pty = c.arrow(fty, nn);
    let p = c.fresh_local("p", pty);
    let m = c.fresh_local("m", nat_ty());
    let f = c.lam(m, core::app(core::cnst("Nat.succ"), core::local(m)));
    let target = core::app(core::app(core::local(p), f.clone()), core::local(xs));
    let m2 = c.fresh_local("n", nat_ty());
    let f2 = c.lam(m2, core::app(core::cnst("Nat.succ"), core::local(m2)));
    let goal = eq(core::app(core::app(core::local(p), f2), core::local(xs)), core::nat(0u64));
    let (gn, tn) = (c.normalise(&goal), c.normalise(&target));
    let z = c.fresh_local("z", nat_ty());
    let abs = c.abstract_term(&gn, &tn, z);
    assert_eq!(abs, eq(core::local(z), core::nat(0u64)));
    let motive = allium_prover::build::motive(&mut c, &nat_ty(), &gn, &tn, false);
    let E::Lam(_, _, body) = &*motive else { panic!() };
    assert!(core::uses_binder(&core::Binder::named("z"), body), "the motive is constant: {motive:?}");
}

/// Why: a metavariable made before a binder is opened may not be solved with that binder's
/// variable (it would escape its scope).
#[test]
fn a_meta_made_before_a_binder_is_opened_is_not_solved_with_its_local() {
    let mut c = allium_elab::base_core();
    let m = c.new_meta(nat_ty(), "a test hole");
    let z = c.fresh_local("z", nat_ty());
    let w = c.fresh_local("w", nat_ty());
    let a = c.lam(z, m.clone());
    let b = c.lam(w, core::local(w));
    assert!(!c.unify(&a, &b));
    let E::Meta(id) = &*m else { panic!() };
    assert!(c.snapshot()[*id as usize].is_none());
}

/// Why: a metavariable made inside a binder's scope and solved only after the binder is closed
/// must still reach the binder's variable (Lean's `mkLambdaFVars`): otherwise its solution would
/// leave the variable free.
#[test]
fn a_meta_solved_after_its_binder_is_closed_reaches_the_binders_variable() {
    let mut c = allium_elab::base_core();
    let x = c.fresh_local("x", nat_ty());
    let m = c.new_meta(nat_ty(), "a test hole");
    let f = c.lam(x, core::app(core::cnst("Nat.succ"), m.clone()));
    // Solve the hole with x, as the elaborator would once it knows more.
    assert!(c.unify(&m, &core::local(x)));
    let f = c.zonk(&f);
    assert!(!core::mentions_local_pub(&f, x), "x escaped its binder: {f:?}");
    let y = c.fresh_local("y", nat_ty());
    let want = c.lam(y, core::app(core::cnst("Nat.succ"), core::local(y)));
    assert!(c.defeq(&f, &want), "{f:?}");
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

/// Why: the same goal built by closing one local twice, nested (what reusing a local for every
/// binder would make), must mean and prove the same.
#[test]
fn a_goal_whose_binders_close_one_local_twice_means_the_inner_one() {
    let mut c = allium_elab::base_core();
    let n = c.fresh_local("n", nat_ty());
    let hyp = c.pi(n, eq(core::local(n), core::nat(0u64)));
    let h = c.fresh_local("h", hyp);
    let body = c.pi(h, eq(core::local(n), core::nat(0u64)));
    let goal = c.pi(n, body);
    // The hypothesis does not mention the outer `n`: the implication is not dependent on it.
    let E::Pi(_, _, b) = &*goal else { panic!() };
    let E::Pi(_, hty, _) = &**b else { panic!() };
    assert!(!core::has_loose_bvars(hty));
    let k = c.to_kernel(&goal);
    let back = c.from_kernel(&k);
    assert_eq!(back, goal);
    let out = search::run(&mut c, &[], &goal, &Options::plain(12));
    let proof = out.proof.expect("a proof");
    let (ty, value) = (c.to_kernel(&goal), c.to_kernel(&proof));
    assert!(allium_prover::gate::gate(&mut c.env, "shadow-test-2", ty, value).is_ok(), "the kernel refused the proof");
}

/// Why (B3): a case split on a value that holds a function must revert every hypothesis that
/// mentions it, whatever its bound variables are called. `p (fun m => succ m) = true` and a goal
/// stuck on `p (fun n => succ n)`: in the `false` case the hypothesis says `false = true`. Before
/// step 5e the plain search kept the hypothesis as it was (its binder had another id) and failed.
#[test]
fn cases_on_a_value_containing_a_function_revert_every_hypothesis_that_mentions_it() {
    for (mode, opts) in [("plain", Options::plain(12)), ("extended", Options::plain(12).extended())] {
        let mut c = allium_elab::base_core();
        let fty = c.arrow(nat_ty(), nat_ty());
        let pty = c.arrow(fty, core::cnst("Bool"));
        let p = c.fresh_local("p", pty);
        let m = c.fresh_local("m", nat_ty());
        let f1 = c.lam(m, core::app(core::cnst("Nat.succ"), core::local(m)));
        let n = c.fresh_local("n", nat_ty());
        let f2 = c.lam(n, core::app(core::cnst("Nat.succ"), core::local(n)));
        let hyp = core::apps(core::cnst("Eq"), [core::cnst("Bool"), core::app(core::local(p), f1), core::cnst("Bool.true")]);
        let h = c.fresh_local("h", hyp);
        let b = c.fresh_local("_", core::cnst("Bool"));
        let motive = c.lam(b, core::prop());
        let concl = core::apps(core::cnst_l("Bool.rec", 1), [motive, core::cnst("False"), core::cnst("True"), core::app(core::local(p), f2)]);
        let goal = c.pi(h, concl);
        let goal = c.pi(p, goal);
        let out = search::run(&mut c, &[], &goal, &opts);
        let proof = out.proof.unwrap_or_else(|| panic!("{mode}: no proof"));
        let (ty, value) = (c.to_kernel(&goal), c.to_kernel(&proof));
        assert!(allium_prover::gate::gate(&mut c.env, &format!("b3-{mode}"), ty, value).is_ok(), "{mode}: the kernel refused the proof");
    }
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
    assert_eq!(opaque, e);
    let all = c.normalise_in(&e, Transparency::All);
    assert_ne!(all, e);
    // Declared, not derived: the extended options say so.
    let o = Options::plain(12).extended();
    assert_eq!((o.head, o.normal), (Transparency::FoldsOpaque, Transparency::ComparisonsAndFoldsOpaque));
    let p = Options::plain(12);
    assert_eq!((p.head, p.normal), (Transparency::All, Transparency::All));
}

/// Why: terms that differ only in the names of their bound variables are one term: they compare
/// equal, and the normal-form cache answers the second from the first.
#[test]
fn terms_differing_only_in_bound_names_compare_equal_and_share_a_cache_entry() {
    let mut c = allium_elab::base_core();
    let (a, b) = (c.fresh_local("a", nat_ty()), c.fresh_local("b", nat_ty()));
    let k = c.fresh_local("k", nat_ty());
    let succ = |x: u32| core::app(core::cnst("Nat.succ"), core::app(core::cnst("Nat.succ"), core::local(x)));
    let fa = c.lam(a, core::apps(core::cnst("Nat.add"), [succ(a), core::local(k)]));
    let fb = c.lam(b, core::apps(core::cnst("Nat.add"), [succ(b), core::local(k)]));
    assert_eq!(fa, fb);
    let na = c.normalise(&fa);
    let hits = c.nf_hits;
    let nb = c.normalise(&fb);
    assert_eq!(c.nf_hits, hits + 1, "the second normal form came from the cache");
    assert_eq!(na, nb);
}

/// Why: reading a normal form back makes no local (bound variables are positions), so no two
/// callers can share one, and the cache can hand out the same term twice.
#[test]
fn reading_back_a_normal_form_makes_no_local() {
    let mut c = allium_elab::base_core();
    let m = c.fresh_local("m", nat_ty());
    let f = c.lam(m, core::app(core::cnst("Nat.succ"), core::local(m)));
    let e = core::app(f, core::nat(0u64));
    let k = c.fresh_local("k", nat_ty());
    let wrapped = c.lam(k, e);
    let before = c.fresh_local("probe", nat_ty());
    let a = c.normalise(&wrapped);
    let b = c.normalise(&wrapped);
    let after = c.fresh_local("probe", nat_ty());
    assert_eq!(after, before + 1, "reading back made locals");
    assert_eq!(a, b);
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
    assert_ne!(before, after);
}
