//! Reduction, conversion and readback over the value domain.
//!
//! * [`unfold`] performs one head step that evaluation leaves to us: δ (a definition applied
//!   to its spine unfolds to its value, or, for a native operation on two numerals, computes
//!   its result; see [`crate::nat`]) and ι (a recursor whose major premise is, after `whnf`, a
//!   constructor application or a literal steps to the matching minor premise; see [`iota`]).
//! * [`whnf`] repeats `unfold` until the head is stuck.
//! * [`conv`] decides definitional equality by comparing values structurally, unfolding
//!   lazily: ι steps are taken first (they are never a choice), then same-headed neutrals are
//!   compared argument-wise before anything is unfolded, and otherwise the definition with
//!   the greater height unfolds first.
//! * [`quote`] reads a value back into a term in β-normal form, optionally also unfolding
//!   definitions (full normal form).
//!
//! η is not implemented (deferred by the design note): `fun x => f x` and `f` are not
//! convertible when `f` is a neutral. Adding η later only makes more terms convertible.

use crate::env::{ConstantKind, Environment, QuotKind};
use crate::inductive::RecursorVal;
use crate::level::Level;
use crate::nat;
use crate::name::Name;
use crate::term::Term;
use crate::value::{apply, eval, Env, Head, Lvl, Neutral, Value};
use std::cell::RefCell;
use std::collections::BTreeSet;

thread_local! {
    /// While a declaration is checked ([`tracking`]): the opaque definitions it may unfold, and
    /// every definition it did unfold (night plan item 23, controlled unfolding).
    static UNFOLDING: RefCell<Option<(BTreeSet<Name>, BTreeSet<Name>)>> = const { RefCell::new(None) };
}

/// Run `f` (the checking of one declaration) allowing the opaque definitions `allowed` to
/// unfold, and return what it returned with every definition it unfolded. Refusing to unfold
/// an opaque definition only makes fewer terms convertible, so no term is accepted that the
/// kernel without opacity would refuse.
pub(crate) fn tracking<R>(allowed: BTreeSet<Name>, f: impl FnOnce() -> R) -> (R, BTreeSet<Name>) {
    let before = UNFOLDING.with(|u| u.replace(Some((allowed, BTreeSet::new()))));
    let out = f();
    let used = UNFOLDING.with(|u| std::mem::replace(&mut *u.borrow_mut(), before)).map(|(_, used)| used).unwrap_or_default();
    (out, used)
}

/// May this definition unfold here? Only an opaque one needs leave: the declaration being
/// checked must ask for it.
fn may_unfold(genv: &Environment, name: &Name) -> bool {
    !genv.has_opaque() || !genv.is_opaque(name) || UNFOLDING.with(|u| u.borrow().as_ref().is_some_and(|(allowed, _)| allowed.contains(name)))
}

fn note_unfolded(name: &Name) {
    UNFOLDING.with(|u| {
        if let Some((_, used)) = u.borrow_mut().as_mut() {
            if !used.contains(name) {
                used.insert(name.clone());
            }
        }
    });
}

/// One head-reduction step on a neutral headed by a constant, if any applies.
pub fn unfold(genv: &Environment, v: &Value) -> Option<Value> {
    let Value::Neutral(n) = v else { return None };
    let Head::Const(name, levels) = &n.head else {
        return None;
    };
    match &genv.get(name)?.kind {
        // A native operation on two numerals computes its result directly (see `crate::nat`).
        // Otherwise, δ: a definition unfolds to its value applied to the spine.
        ConstantKind::Definition {
            value_val, native, ..
        } => {
            if !may_unfold(genv, name) {
                return None;
            }
            note_unfolded(name);
            native
                .and_then(|op| nat::reduce(genv, op, &n.spine))
                .or_else(|| Some(n.spine.iter().cloned().fold(value_val.clone(), apply)))
        }
        // ι: a recursor steps when its major premise is a constructor application.
        ConstantKind::Recursor(rec) => iota(genv, name, levels, rec, &n.spine),
        // The quotient's computation rule: a lift or an induction step on `Quot.mk A r a`.
        ConstantKind::Quot(k @ (QuotKind::Lift | QuotKind::Ind)) => quot_step(genv, *k, &n.spine),
        ConstantKind::Quot(QuotKind::Type | QuotKind::Mk) => None,
        // Axioms, type formers and constructors never unfold.
        ConstantKind::Axiom | ConstantKind::Inductive(_) | ConstantKind::Constructor { .. } => None,
    }
}

/// `Quot.lift A r B f h (Quot.mk A r a) rest ⟶ f a rest` and `Quot.ind A r P h (Quot.mk A r a)
/// rest ⟶ h a rest` (trusted, as Lean's). Only where the quotient argument's whnf is `Quot.mk`
/// applied to its three arguments; otherwise the term is stuck.
fn quot_step(genv: &Environment, k: QuotKind, spine: &[Value]) -> Option<Value> {
    let (func, major) = match k {
        QuotKind::Lift => (3, 5),
        QuotKind::Ind => (3, 4),
        _ => return None,
    };
    let q = whnf(genv, spine.get(major)?);
    let Value::Neutral(m) = &q else { return None };
    let Head::Const(mk, _) = &m.head else { return None };
    if !matches!(genv.get(mk).map(|c| &c.kind), Some(ConstantKind::Quot(QuotKind::Mk))) || m.spine.len() != 3 {
        return None;
    }
    let applied = apply(spine[func].clone(), m.spine[2].clone());
    Some(spine[major + 1..].iter().cloned().fold(applied, apply))
}

/// ι-reduction (trusted).
///
/// ```text
///   T.rec ps M ms is (c ps' bs) rest  ⟶  rhs_c[T.rec, ps, M, ms, bs] rest
/// ```
///
/// where `ps` are the parameters, `M` the motive, `ms` the minor premises (one per
/// constructor), `is` the indices, `c` the `k`-th constructor of `T` with fields `bs`, and
/// `rhs_c` is `ms_k bs ihs`, each inductive hypothesis being the recursor applied to the
/// same `ps M ms`, to the indices of the recursive field and to the field itself (under the
/// field's own binders when it is a function). `ps'` and `is` are ignored: well-typedness
/// makes them convertible with `ps` and the constructor's indices. `rhs_c` is an open term
/// over the context `[T.rec, ps, M, ms, bs]` (built by [`crate::inductive`]), so it is
/// evaluated in an environment holding exactly those values.
///
/// The step happens only when the major premise's whnf is a constructor of the *same*
/// family applied to all its parameters and fields. Otherwise the recursor is stuck.
fn iota(
    genv: &Environment,
    rec_name: &Name,
    levels: &[Level],
    rec: &RecursorVal,
    spine: &[Value],
) -> Option<Value> {
    let major_idx = rec.major_index();
    let major = whnf(genv, spine.get(major_idx)?);
    // A literal is the constructor it stands for: `Nat.zero`, or `Nat.succ` of its predecessor.
    if let Value::Nat(n) = &major {
        if rec.inductive.as_str() != "Nat" || !genv.is_recognised(&rec.inductive) {
            return None;
        }
        let (index, field) = nat::literal_case(n);
        return Some(iota_rule(rec_name, levels, rec, spine, index, field.as_slice()));
    }
    let Value::Neutral(m) = &major else {
        return None;
    };
    let Head::Const(ctor, _) = &m.head else {
        return None;
    };
    let ConstantKind::Constructor {
        inductive,
        index,
        nparams,
        nfields,
    } = &genv.get(ctor)?.kind
    else {
        return None;
    };
    if *inductive != rec.inductive || m.spine.len() != nparams + nfields {
        return None;
    }
    Some(iota_rule(
        rec_name,
        levels,
        rec,
        spine,
        *index,
        &m.spine[*nparams..],
    ))
}

/// The ι step itself: the rule for constructor `index`, with the constructor's `fields`.
fn iota_rule(
    rec_name: &Name,
    levels: &[Level],
    rec: &RecursorVal,
    spine: &[Value],
    index: usize,
    fields: &[Value],
) -> Value {
    let rule = &rec.rules[index];
    let mut env = Env::empty().push(Value::constant(rec_name.clone(), levels.to_vec()));
    for v in &spine[..rec.nparams + 1 + rec.rules.len()] {
        env = env.push(v.clone());
    }
    for v in fields {
        env = env.push(v.clone());
    }
    let result = eval(&env, &rule.rhs);
    spine[rec.major_index() + 1..]
        .iter()
        .cloned()
        .fold(result, apply)
}

/// Take ι steps at the head until none applies (no δ).
fn whnf_iota(genv: &Environment, v: &Value) -> Option<Value> {
    let mut out = None;
    loop {
        let cur = out.as_ref().unwrap_or(v);
        let Value::Neutral(n) = cur else { break };
        let Head::Const(name, _) = &n.head else { break };
        // ι, and the quotient's rule (a lift or induction step on `Quot.mk`), which is never a choice
        // either.
        if !matches!(
            genv.get(name).map(|c| &c.kind),
            Some(ConstantKind::Recursor(_)) | Some(ConstantKind::Quot(QuotKind::Lift | QuotKind::Ind))
        ) {
            break;
        }
        match unfold(genv, cur) {
            Some(next) => out = Some(next),
            None => break,
        }
    }
    out
}

/// Weak head normal form: unfold the head until it is stuck.
pub fn whnf(genv: &Environment, v: &Value) -> Value {
    let mut v = v.clone();
    while let Some(next) = unfold(genv, &v) {
        v = next;
    }
    v
}

/// The unfolding height of a value's head, if it can unfold.
fn height(genv: &Environment, v: &Value) -> Option<u32> {
    let Value::Neutral(n) = v else { return None };
    let Head::Const(name, _) = &n.head else {
        return None;
    };
    match &genv.get(name)?.kind {
        ConstantKind::Definition { height, .. } if may_unfold(genv, name) => Some(*height),
        _ => None,
    }
}

/// Definitional equality of two values in a context of `lvl` free variables.
pub fn conv(genv: &Environment, lvl: Lvl, a: &Value, b: &Value) -> bool {
    // ι first (milestone 2). Lazy δ below only unfolds definitions, so without this a
    // reducible recursor application would be compared structurally and judged different.
    let (ia, ib) = (whnf_iota(genv, a), whnf_iota(genv, b));
    if ia.is_some() || ib.is_some() {
        return conv(
            genv,
            lvl,
            ia.as_ref().unwrap_or(a),
            ib.as_ref().unwrap_or(b),
        );
    }
    if conv_structural(genv, lvl, a, b) {
        return true;
    }
    // Lazy δ: unfold the higher definition first; equal heights unfold both.
    match (height(genv, a), height(genv, b)) {
        // A literal against something that is not a literal (a constructor application, a
        // stuck term): compare the constructor the literal stands for.
        (None, None) => match (a, b) {
            (Value::Nat(_), Value::Nat(_)) => false,
            (Value::Nat(n), _) => conv(genv, lvl, &nat::to_constructor(n), b),
            (_, Value::Nat(n)) => conv(genv, lvl, a, &nat::to_constructor(n)),
            _ => false,
        },
        (Some(_), None) => conv(genv, lvl, &unfold(genv, a).unwrap(), b),
        (None, Some(_)) => conv(genv, lvl, a, &unfold(genv, b).unwrap()),
        (Some(ha), Some(hb)) if ha > hb => conv(genv, lvl, &unfold(genv, a).unwrap(), b),
        (Some(ha), Some(hb)) if ha < hb => conv(genv, lvl, a, &unfold(genv, b).unwrap()),
        (Some(_), Some(_)) => conv(
            genv,
            lvl,
            &unfold(genv, a).unwrap(),
            &unfold(genv, b).unwrap(),
        ),
    }
}

/// Comparison without unfolding the heads of `a` and `b` themselves.
fn conv_structural(genv: &Environment, lvl: Lvl, a: &Value, b: &Value) -> bool {
    match (a, b) {
        // Levels are closed (checked before evaluation), so comparison cannot fail.
        (Value::Sort(u), Value::Sort(v)) => u.is_equiv(v).unwrap_or(false),
        (Value::Pi(_, da, ca), Value::Pi(_, db, cb)) => {
            conv(genv, lvl, da, db)
                && conv(
                    genv,
                    lvl + 1,
                    &ca.instantiate(Value::var(lvl)),
                    &cb.instantiate(Value::var(lvl)),
                )
        }
        (Value::Lam(_, _, ca), Value::Lam(_, _, cb)) => conv(
            genv,
            lvl + 1,
            &ca.instantiate(Value::var(lvl)),
            &cb.instantiate(Value::var(lvl)),
        ),
        (Value::Nat(m), Value::Nat(n)) => m == n,
        (Value::Neutral(na), Value::Neutral(nb)) => {
            same_head(&na.head, &nb.head)
                && na.spine.len() == nb.spine.len()
                && na
                    .spine
                    .iter()
                    .zip(&nb.spine)
                    .all(|(x, y)| conv(genv, lvl, x, y))
        }
        _ => false,
    }
}

fn same_head(a: &Head, b: &Head) -> bool {
    match (a, b) {
        (Head::Var(x), Head::Var(y)) => x == y,
        (Head::Const(m, lm), Head::Const(n, ln)) => {
            m == n
                && lm.len() == ln.len()
                && lm
                    .iter()
                    .zip(ln)
                    .all(|(u, v)| u.is_equiv(v).unwrap_or(false))
        }
        _ => false,
    }
}

/// Read a value back into a term in a context of `lvl` variables. With `unfold_defs`, heads
/// are put in whnf first, giving the full βδ-normal form.
pub fn quote(genv: &Environment, lvl: Lvl, v: &Value, unfold_defs: bool) -> Term {
    let forced;
    let v = if unfold_defs {
        forced = whnf(genv, v);
        &forced
    } else {
        v
    };
    match v {
        Value::Sort(l) => Term::sort(l.clone()),
        Value::Pi(x, dom, body) => Term::pi(
            x.clone(),
            quote(genv, lvl, dom, unfold_defs),
            quote(
                genv,
                lvl + 1,
                &body.instantiate(Value::var(lvl)),
                unfold_defs,
            ),
        ),
        Value::Lam(x, dom, body) => Term::lam(
            x.clone(),
            quote(genv, lvl, dom, unfold_defs),
            quote(
                genv,
                lvl + 1,
                &body.instantiate(Value::var(lvl)),
                unfold_defs,
            ),
        ),
        Value::Neutral(n) => quote_neutral(genv, lvl, n, unfold_defs),
        Value::Nat(n) => Term::nat_lit(n.clone()),
    }
}

fn quote_neutral(genv: &Environment, lvl: Lvl, n: &Neutral, unfold_defs: bool) -> Term {
    let head = match &n.head {
        Head::Var(x) => Term::var(lvl - x - 1),
        Head::Const(c, ls) => Term::constant(c.clone(), ls.clone()),
    };
    n.spine
        .iter()
        .fold(head, |f, a| Term::app(f, quote(genv, lvl, a, unfold_defs)))
}
