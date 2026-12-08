//! Reduction, conversion and readback over the value domain.
//!
//! * [`unfold`] performs one head step that evaluation leaves to us: δ (a definition applied
//!   to its spine unfolds to its value). **ι hook:** milestone 2 adds recursor reduction to
//!   `unfold` (a recursor whose major premise is, after `whnf`, a constructor application
//!   steps to the matching minor premise). Nothing else in the kernel needs to change for it.
//! * [`whnf`] repeats `unfold` until the head is stuck.
//! * [`conv`] decides definitional equality by comparing values structurally, unfolding
//!   lazily: same-headed neutrals are compared argument-wise before anything is unfolded, and
//!   otherwise the definition with the greater height unfolds first.
//! * [`quote`] reads a value back into a term in β-normal form, optionally also unfolding
//!   definitions (full normal form).
//!
//! η is not implemented (deferred by the design note): `fun x => f x` and `f` are not
//! convertible when `f` is a neutral. Adding η later only makes more terms convertible.

use crate::env::{ConstantKind, Environment};
use crate::term::Term;
use crate::value::{apply, Head, Lvl, Neutral, Value};

/// One head-reduction step on a neutral headed by a constant, if any applies.
pub fn unfold(genv: &Environment, v: &Value) -> Option<Value> {
    let Value::Neutral(n) = v else { return None };
    let Head::Const(name, _levels) = &n.head else {
        return None;
    };
    match &genv.get(name)?.kind {
        // δ: a definition unfolds to its value applied to the spine.
        ConstantKind::Definition { value_val, .. } => {
            Some(n.spine.iter().cloned().fold(value_val.clone(), apply))
        }
        // Axioms never unfold.
        ConstantKind::Axiom => None,
        // Milestone 2: ConstantKind::Recursor { .. } => iota(genv, rec, n), stepping when
        // the major premise's whnf is a constructor application.
    }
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
        ConstantKind::Definition { height, .. } => Some(*height),
        ConstantKind::Axiom => None,
    }
}

/// Definitional equality of two values in a context of `lvl` free variables.
pub fn conv(genv: &Environment, lvl: Lvl, a: &Value, b: &Value) -> bool {
    if conv_structural(genv, lvl, a, b) {
        return true;
    }
    // Lazy δ: unfold the higher definition first; equal heights unfold both.
    match (height(genv, a), height(genv, b)) {
        (None, None) => false,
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
