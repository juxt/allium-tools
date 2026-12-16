//! Typed term builders: every proof term the engine makes, built in one place.
//!
//! The search and the routes around it (proof first, proofs that satisfy `Invariant`, the
//! verdicts) build their proofs from the prelude's constants: `And.intro`, `Or.elim`,
//! `Eq.subst` along a motive, `Eq.symm`, `Eq.trans`, `Eq.congr`, `impossible`, an inductive
//! type's eliminator with a motive and one case per alternative, the facts they apply. Each is
//! built here, by a builder that knows the construction's shape. In debug builds each builder
//! also checks its own application against the type of what it applies: every argument's type
//! (inferred for a value, the stated one for a proof) must be the one the constant asks for at
//! that place. A malformed term is then caught at the move that made it, not when the kernel
//! rejects the whole declaration ([`crate::gate`]). The check is local: arguments built by other
//! builders were checked when they were built, and it never looks inside them.
//!
//! The check is the engine's own, and untrusted like the rest of it: the kernel still checks
//! every term the gate is given. Its value is in where a mistake shows.

use crate::core::{self, Core, Ex, Transparency, E};
use allium_kernel::{Level, Name};
use std::rc::Rc;

/// An argument of an application: a value, whose type is inferred, or a proof with the statement
/// it proves (proofs are large; their statements are what the caller knows).
#[derive(Clone, Debug)]
pub enum Arg {
    Value(Ex),
    Proof(Ex, Ex),
}

impl Arg {
    fn term(&self) -> &Ex {
        match self {
            Arg::Value(e) | Arg::Proof(e, _) => e,
        }
    }
}

/// An application whose argument does not have the type its function asks for there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mismatch(pub String);

impl std::fmt::Display for Mismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// Whether the builders check what they build (debug builds).
pub const CHECKED: bool = cfg!(debug_assertions);

/// `head args...`, checked in debug builds.
pub fn apply(core: &mut Core, head: Ex, args: &[Arg]) -> Result<Ex, Mismatch> {
    if CHECKED {
        check_apply(core, &head, args)?;
    }
    Ok(core::apps(head, args.iter().map(|a| a.term().clone())))
}

/// Each argument against the domain the function's type gives it.
pub fn check_apply(core: &mut Core, head: &Ex, args: &[Arg]) -> Result<(), Mismatch> {
    let ty = core.infer(head).map_err(|e| Mismatch(format!("{}: {e}", shown(core, head))))?;
    check_args(core, head, &ty, args).map(|_| ())
}

/// `term args...`, where `term : ty`, checked in debug builds.
pub fn apply_typed(core: &mut Core, term: &Ex, ty: &Ex, args: &[Arg]) -> Result<Ex, Mismatch> {
    if CHECKED {
        check_args(core, term, ty, args)?;
    }
    Ok(core::apps(term.clone(), args.iter().map(|a| a.term().clone())))
}

fn shown(core: &Core, e: &Ex) -> String {
    crate::search::shown_term(core, e).chars().take(300).collect()
}

/// The arguments against the domains of `ty`, one by one; the type of the application. Proofs
/// are never read (they are large): a proof's statement is what its maker says it proves.
/// Unknowns still to be worked out (forward chaining's parameters) are checked once they are
/// known, not here.
fn check_args(core: &mut Core, head: &Ex, ty: &Ex, args: &[Arg]) -> Result<Ex, Mismatch> {
    let mut ty = ty.clone();
    for (i, a) in args.iter().enumerate() {
        // A type already a function type is not computed again (it may hold large arguments).
        let w = if matches!(&*ty, E::Pi(..)) { ty.clone() } else { core.whnf(&ty) };
        let E::Pi(x, dom, cod) = &*w else {
            return Err(Mismatch(format!("{} takes {} argument(s), not {}", shown(core, head), i, args.len())));
        };
        let have = match a {
            // A type, a statement or a motive: only its binders are checked, against the
            // domain's (its body is large, and where it is wrong a proof's statement shows it).
            Arg::Value(v) if forms_types(core, dom) => {
                binders_fit(core, v, dom).map_err(|why| Mismatch(format!("argument {} of {}: {why}", i + 1, shown(core, head))))?;
                None
            }
            Arg::Value(v) if core.has_unsolved(v).is_none() => Some(core.infer(v).map_err(|e| Mismatch(format!("argument {} of {}: {e}", i + 1, shown(core, head))))?),
            Arg::Value(_) => None,
            Arg::Proof(_, t) => Some(t.clone()),
        };
        if let Some(have) = have {
            // The same statement as written needs no computation to compare.
            let known = core.has_unsolved(dom).is_none() && core.has_unsolved(&have).is_none();
            if known && !(dom == &have || core::alpha_eq(dom, &have) || core.defeq(dom, &have)) {
                return Err(Mismatch(format!(
                    "argument {} of {} has type {}, where {} is wanted",
                    i + 1,
                    shown(core, head),
                    shown(core, &have),
                    shown(core, dom)
                )));
            }
        }
        ty = core::instantiate(x, cod, a.term());
    }
    Ok(ty)
}

/// Whether values of type `ty` are types, statements or functions to them (`Prop`, `A -> Prop`).
fn forms_types(core: &mut Core, ty: &Ex) -> bool {
    let mut t = ty.clone();
    loop {
        match &*core.whnf(&t) {
            E::Sort(_) => return true,
            E::Pi(x, dom, cod) => t = core.open(x, dom, cod).1,
            _ => return false,
        }
    }
}

/// The binders of a function `v` (a motive) against those of the type `ty` it is given for.
fn binders_fit(core: &mut Core, v: &Ex, ty: &Ex) -> Result<(), String> {
    let (mut v, mut ty) = (v.clone(), ty.clone());
    loop {
        let w = if matches!(&*ty, E::Pi(..)) { ty.clone() } else { core.whnf(&ty) };
        match (&*v, &*w) {
            (E::Lam(y, t, b), E::Pi(x, d, c)) => {
                if !(t == d || core.defeq(t, d)) {
                    return Err(format!("it binds a {}, where a {} is wanted", shown(core, t), shown(core, d)));
                }
                let (z, b) = core.open(y, t, b);
                ty = core::instantiate(x, c, &core::local(z));
                v = b;
            }
            _ => return Ok(()),
        }
    }
}

/// A builder's result where a mismatch is a bug in the engine: in debug builds it stops there,
/// naming the construction (release builds never check, and the kernel has the last word).
pub fn ok(what: &str, r: Result<Ex, Mismatch>) -> Ex {
    match r {
        Ok(e) => e,
        Err(m) => panic!("the proof engine built a malformed term ({what}): {m}"),
    }
}

fn c(n: &str) -> Ex {
    core::cnst(n)
}

fn v(e: &Ex) -> Arg {
    Arg::Value(e.clone())
}

/// A proof and the statement its maker knows it proves (a hypothesis's statement, the goal a
/// search proved, an equation a builder made). The builders check the statement against what the
/// construction needs there, never by re-reading the proof.
pub type Pf<'a> = (&'a Ex, &'a Ex);

fn p((proof, ty): Pf) -> Arg {
    Arg::Proof(proof.clone(), ty.clone())
}

/// What `proof` proves: in debug builds, read from the proof (so the builders that use it check
/// it against what they need); in release builds, `stated`, what its maker says it proves.
pub fn statement(core: &mut Core, proof: &Ex, stated: impl FnOnce() -> Ex) -> Ex {
    if CHECKED {
        if let Ok(t) = core.infer(proof) {
            return t;
        }
    }
    stated()
}

/// `a = b` at type `ty`.
pub fn eq(ty: &Ex, a: &Ex, b: &Ex) -> Ex {
    core::apps(c("Eq"), [ty.clone(), a.clone(), b.clone()])
}

// ---- Logic ------------------------------------------------------------------------------------

pub fn true_intro() -> Ex {
    c("True.intro")
}

/// From `pa : a`, `pb : b`, `a and b`.
pub fn and_intro(core: &mut Core, a: &Ex, b: &Ex, pa: Pf, pb: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("And.intro"), &[v(a), v(b), p(pa), p(pb)])
}

/// From `h : a and b`, `a`.
pub fn and_left(core: &mut Core, a: &Ex, b: &Ex, h: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("And.left"), &[v(a), v(b), p(h)])
}

/// From `h : a and b`, `b`.
pub fn and_right(core: &mut Core, a: &Ex, b: &Ex, h: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("And.right"), &[v(a), v(b), p(h)])
}

/// From `pa : a`, `a or b`.
pub fn or_inl(core: &mut Core, a: &Ex, b: &Ex, pa: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Or.inl"), &[v(a), v(b), p(pa)])
}

/// From `pb : b`, `a or b`.
pub fn or_inr(core: &mut Core, a: &Ex, b: &Ex, pb: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Or.inr"), &[v(a), v(b), p(pb)])
}

/// From `h : a or b`, `l : a -> goal` and `r : b -> goal`, `goal`.
pub fn or_elim(core: &mut Core, a: &Ex, b: &Ex, goal: &Ex, h: Pf, l: Pf, r: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Or.elim"), &[v(a), v(b), v(goal), p(h), p(l), p(r)])
}

/// From `f : False`, any `goal`.
pub fn impossible(core: &mut Core, goal: &Ex, f: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("impossible"), &[v(goal), p(f)])
}

/// `f a`, where `f` proves `f_ty` (an implication or a statement about every value) and `a` is
/// a premise with its statement, or a value: a hypothesis or fact applied.
pub fn app_proof(core: &mut Core, f: &Ex, f_ty: &Ex, a: Arg) -> Result<Ex, Mismatch> {
    apply_typed(core, f, f_ty, &[a])
}

// ---- Equality ---------------------------------------------------------------------------------

/// `a = a`.
pub fn eq_refl(core: &mut Core, ty: &Ex, a: &Ex) -> Result<Ex, Mismatch> {
    apply(core, c("Eq.refl"), &[v(ty), v(a)])
}

/// From `h : a = b`, `b = a`.
pub fn eq_symm(core: &mut Core, ty: &Ex, a: &Ex, b: &Ex, h: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Eq.symm"), &[v(ty), v(a), v(b), p(h)])
}

/// From `hab : a = b` and `hbc : b = c`, `a = c`.
pub fn eq_trans(core: &mut Core, ty: &Ex, a: &Ex, b: &Ex, cc: &Ex, hab: Pf, hbc: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Eq.trans"), &[v(ty), v(a), v(b), v(cc), p(hab), p(hbc)])
}

/// From `h : a = b`, `f a = f b` (at the type `fty` of `f`'s values).
pub fn eq_congr(core: &mut Core, ty: &Ex, fty: &Ex, f: &Ex, a: &Ex, b: &Ex, h: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Eq.congr"), &[v(ty), v(fty), v(f), v(a), v(b), p(h)])
}

/// From `h : a = b` and `pa : motive a`, `motive b` (the statement `pa` is known to prove may
/// differ from `motive a` by computation).
pub fn eq_subst(core: &mut Core, ty: &Ex, motive: &Ex, a: &Ex, b: &Ex, h: Pf, pa: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Eq.subst"), &[v(ty), v(motive), v(a), v(b), p(h), p(pa)])
}

/// `fun (z : ty) => body` with `target` abstracted in `body` as `z` (syntactically, or up to the
/// names of bound variables when `alpha`): the motive of a rewrite of `target`.
pub fn motive(core: &mut Core, ty: &Ex, body: &Ex, target: &Ex, alpha: bool) -> Ex {
    let z = core.fresh_local("z", ty.clone());
    let abs = if alpha { core.abstract_term_alpha(body, target, z) } else { core.abstract_term(body, target, z) };
    core.lam(z, abs)
}

/// `fun (z : ty) => body` with the local `x` replaced by `z`: the motive of a substitution of `x`.
pub fn motive_of_local(core: &mut Core, ty: &Ex, body: &Ex, x: u32) -> Ex {
    let z = core.fresh_local("z", ty.clone());
    let b = core.subst(body, x, &core::local(z));
    core.lam(z, b)
}

// ---- Inductive types --------------------------------------------------------------------------

/// The eliminator of an inductive type, at a level: `T.rec.{level} params motive`, with the
/// type of what follows (one case per alternative, then the value eliminated), worked out as
/// `tr` says (the search's own reading of heads).
pub fn eliminator(core: &mut Core, recursor: &Name, level: Option<u64>, params: &[Ex], motive: &Ex, tr: Transparency) -> Result<(Ex, Ex), Mismatch> {
    let rec = match level {
        Some(l) => Rc::new(E::Const(recursor.clone(), vec![Level::of_nat(l)])),
        None => Rc::new(E::Const(recursor.clone(), vec![])),
    };
    let mut args: Vec<Arg> = params.iter().map(v).collect();
    args.push(v(motive));
    let term = apply(core, rec, &args)?;
    let ty = core.infer_in(&term, tr).map_err(Mismatch)?;
    Ok((term, ty))
}

/// The next case an eliminator `term : (case : dom) -> rest` takes, with its type `dom`, its
/// type computed at the head as `tr` says; `None` where it takes no more.
pub struct Case {
    binder: core::Binder,
    pub dom: Ex,
    rest: Ex,
}

pub fn next_case(core: &mut Core, term_ty: &Ex, tr: Transparency) -> Option<Case> {
    match &*core.whnf_in(term_ty, tr) {
        E::Pi(y, dom, cod) => Some(Case { binder: y.clone(), dom: dom.clone(), rest: cod.clone() }),
        _ => None,
    }
}

/// A case's fields, as fresh locals, and what the case must give with them.
pub fn case_fields(core: &mut Core, case_ty: &Ex, tr: Transparency) -> (Vec<u32>, Ex) {
    let mut fields = Vec::new();
    let mut mt = case_ty.clone();
    while let E::Pi(f, fdom, fcod) = &*core.whnf_in(&mt, tr) {
        let (id, rest) = core.open(f, fdom, fcod);
        fields.push(id);
        mt = rest;
    }
    (fields, mt)
}

/// The eliminator given its next case, `minor` (a function of the case's fields to what the case
/// must give, of the case's type by construction), and the type of what follows.
pub fn add_case(_core: &mut Core, term: &Ex, case: &Case, minor: &Ex) -> (Ex, Ex) {
    (core::app(term.clone(), minor.clone()), core::instantiate(&case.binder, &case.rest, minor))
}

// ---- Facts ------------------------------------------------------------------------------------

/// A prelude fact applied to its arguments.
pub fn fact(core: &mut Core, name: &str, args: &[Arg]) -> Result<Ex, Mismatch> {
    apply(core, c(name), args)
}

/// From `p : a <= b` and `q : b <= c`, `a <= c` (`Nat.le-trans`).
pub fn le_trans(core: &mut Core, a: &Ex, b: &Ex, cc: &Ex, pab: Pf, pbc: Pf) -> Result<Ex, Mismatch> {
    apply(core, c("Nat.le-trans"), &[v(a), v(b), v(cc), p(pab), p(pbc)])
}

/// `a <= b`.
pub fn le(a: &Ex, b: &Ex) -> Ex {
    core::apps(c("Nat.le"), [a.clone(), b.clone()])
}
