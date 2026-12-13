//! Number literals and the native operations on them (trusted).
//!
//! A literal is a term holding a [`Natural`]. It means the unary numeral `Nat.succ^n Nat.zero`,
//! and the kernel treats the two as definitionally equal: where a recursor needs a constructor,
//! or conversion compares a literal with something that is not one, the literal steps to
//! `Nat.zero` (for 0) or `Nat.succ` of the predecessor literal ([`to_constructor`]). Literals are
//! what keeps arithmetic on stored numbers from walking a chain of successors. This is Lean 4's
//! design.
//!
//! **The native operations.** Four definitions reduce by a native computation when both their
//! arguments are numerals (literals, or `Nat.zero`/`Nat.succ` applied to one): `Nat.add`,
//! `Nat.mul` (2026-12-13: exact probabilities multiply), `Nat.sub` (truncated) and `Nat.le` (to
//! `True` or `False`). These are the arithmetic and
//! comparisons the elaborator emits: `+` and the money `add` are `Nat.add`; covered subtraction
//! (`-`, money `sub`) is `Nat.sub-covered`, which unfolds to `Nat.sub`; `<=` and `>=` are
//! `Nat.le`; `<` and `>` are `Nat.lt`, which unfolds to `Nat.le` of a successor; `*` and the
//! cross-multiplication that compares two probabilities are `Nat.mul`. Division and the rest are
//! not native, because nothing the elaborator produces uses them; they still compute, by their
//! definitions.
//!
//! **The trust argument.** A native result must be the value the definition would reduce to, or
//! the kernel would accept proofs that the definitions do not justify. Three things secure it.
//!
//! 1. *The definitions are the kernel's own.* A constant reduces natively only if it was
//!    declared exactly as in [`REFERENCE`] (up to binder names), and every constant the reference
//!    mentions (`Nat`, its constructors and recursor, `True`, `False`, `Nat.pred`) was itself
//!    recognised the same way, so each name means what the reference means. A library that
//!    declares a different `Nat.add`, or a different `Nat`, gets no native reduction and no
//!    literals: its definitions compute by δ and ι as usual. Recognition happens once, when the
//!    declaration is added ([`recognise`]).
//! 2. *Each native operation is the definition's value on numerals.* By induction on the second
//!    argument, using the ι rules of `Nat.rec`:
//!    `Nat.add m n` is `m + n` (`add m 0 = m`, `add m (k+1) = succ (add m k)`);
//!    `Nat.mul m n` is `m * n` (`mul m 0 = 0`, `mul m (k+1) = add (mul m k) m`);
//!    `Nat.sub m n` is `m - n` truncated at zero (`sub m 0 = m`, `sub m (k+1) = pred (sub m k)`,
//!    `pred 0 = 0`, `pred (j+1) = j`);
//!    `Nat.le m n` is `True` when `m <= n` and `False` otherwise (`le 0 n = True`,
//!    `le (k+1) 0 = False`, `le (k+1) (j+1) = le k j`).
//!    [`compute`] is those three lines over [`Natural`].
//! 3. *The arithmetic is tested against the definitions.* The kernel's tests compare every
//!    native operation with a copy of its definition under another name (which never reduces
//!    natively) on unary numerals, including zero and both sides of every comparison, and
//!    [`Natural`]'s own tests compare its multi-limb path with machine arithmetic.
//!
//! A native step needs both arguments to be numerals; otherwise the definition unfolds (δ) as
//! any other would. Native reduction only replaces a chain of δ and ι steps by its result, so it
//! never makes a term typecheck that would not have typechecked without it, given time.

use crate::conv::whnf;
use crate::env::{Decl, Environment};
use crate::name::Name;
use crate::term::{Term, TermKind};
use crate::value::{apply, Head, Value};
use std::rc::Rc;

pub use crate::natural::Natural;

/// The reference declarations: what `Nat` and the native operations must be declared as. The
/// same text appears in the kernel's logic library (`tests/std.kf`) and the elaborator's prelude
/// (`allium-elab library/prelude.kf`), which are what declare them in practice.
pub const REFERENCE: &str = r#"(kernel-format 1)
(inductive False () Prop)
(inductive True () Prop (True.intro True))
(inductive Nat () (Type 0)
  (Nat.zero Nat)
  (Nat.succ (-> Nat Nat)))
(def Nat.add (-> Nat Nat Nat)
  (fun ((m Nat) (n Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) m (fun ((k Nat) (ih Nat)) (Nat.succ ih)) n)))
(def Nat.mul (-> Nat Nat Nat)
  (fun ((m Nat) (n Nat))
    ((const Nat.rec 1) (fun ((_ Nat)) Nat) Nat.zero (fun ((k Nat) (ih Nat)) (Nat.add ih m)) n)))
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
"#;

/// A native operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NatOp {
    Add,
    Mul,
    Sub,
    Le,
}

impl NatOp {
    /// The operation a reference definition of this name reduces by, if any.
    pub(crate) fn of(name: &str) -> Option<NatOp> {
        match name {
            "Nat.add" => Some(NatOp::Add),
            "Nat.mul" => Some(NatOp::Mul),
            "Nat.sub" => Some(NatOp::Sub),
            "Nat.le" => Some(NatOp::Le),
            _ => None,
        }
    }
}

/// The result of a native operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NatResult {
    Number(Natural),
    /// `True` or `False`.
    Truth(bool),
}

/// The native operations on numerals (trusted; see the module documentation, point 2).
pub fn compute(op: NatOp, m: &Natural, n: &Natural) -> NatResult {
    match op {
        NatOp::Add => NatResult::Number(m.add(n)),
        NatOp::Mul => NatResult::Number(m.mul(n)),
        NatOp::Sub => NatResult::Number(m.sub_truncated(n)),
        NatOp::Le => NatResult::Truth(m <= n),
    }
}

thread_local! {
    static REFERENCE_DECLS: Rc<Vec<Decl>> =
        Rc::new(crate::format::parse_file(REFERENCE).expect("the reference declarations parse"));
}

/// Is `decl` one of the reference declarations, declared exactly as the reference declares it
/// (binder names aside), with every constant it mentions already recognised? Then return the
/// names it brings into the recognised set (for an inductive: the type, its constructors and its
/// recursor).
pub(crate) fn recognise(genv: &Environment, decl: &Decl) -> Option<Vec<Name>> {
    REFERENCE_DECLS.with(|refs| {
        let reference = refs.iter().find(|r| r.name() == decl.name())?;
        let mut mentioned = std::collections::BTreeSet::new();
        let names = match (reference, decl) {
            (
                Decl::Definition {
                    ty: rt, value: rv, ..
                },
                Decl::Definition { ty, value, .. },
            ) => {
                if !same(rt, ty) || !same(rv, value) {
                    return None;
                }
                rt.constants(&mut mentioned);
                rv.constants(&mut mentioned);
                vec![decl.name()]
            }
            (Decl::Inductive(r), Decl::Inductive(d)) => {
                let shapes_match = r.params.is_empty()
                    && d.params.is_empty()
                    && r.types.len() == 1
                    && d.types.len() == 1
                    && same(&r.types[0].ty, &d.types[0].ty)
                    && r.types[0].ctors.len() == d.types[0].ctors.len()
                    && r.types[0]
                        .ctors
                        .iter()
                        .zip(&d.types[0].ctors)
                        .all(|((rn, rt), (n, t))| rn == n && same(rt, t));
                if !shapes_match {
                    return None;
                }
                let t = &d.types[0];
                for (_, ct) in &t.ctors {
                    ct.constants(&mut mentioned);
                }
                mentioned.remove(&t.name);
                let mut names = vec![t.name.clone(), crate::inductive::recursor_name(&t.name)];
                names.extend(t.ctors.iter().map(|(c, _)| c.clone()));
                names
            }
            _ => return None,
        };
        mentioned
            .iter()
            .all(|c| genv.is_recognised(c))
            .then_some(names)
    })
}

/// Syntactic equality of terms, ignoring binder names.
fn same(a: &Term, b: &Term) -> bool {
    match (a.kind(), b.kind()) {
        (TermKind::Var(i), TermKind::Var(j)) => i == j,
        (TermKind::Sort(u), TermKind::Sort(v)) => u == v,
        (TermKind::Const(m, ls), TermKind::Const(n, ks)) => m == n && ls == ks,
        (TermKind::NatLit(m), TermKind::NatLit(n)) => m == n,
        (TermKind::App(f, x), TermKind::App(g, y)) => same(f, g) && same(x, y),
        (TermKind::Lam(_, t, b1), TermKind::Lam(_, u, b2))
        | (TermKind::Pi(_, t, b1), TermKind::Pi(_, u, b2)) => same(t, u) && same(b1, b2),
        (TermKind::Let(_, t, v, b1), TermKind::Let(_, u, w, b2)) => {
            same(t, u) && same(v, w) && same(b1, b2)
        }
        _ => false,
    }
}

fn nat_const(s: &str) -> Value {
    Value::constant(Name::new(s), Vec::new())
}

/// The type of every literal.
pub(crate) fn nat_type() -> Value {
    nat_const("Nat")
}

/// A literal as a constructor application: `Nat.zero` for 0, `Nat.succ` of the predecessor
/// literal otherwise. This is the definitional equality between the two spellings.
pub(crate) fn to_constructor(n: &Natural) -> Value {
    match n.pred() {
        None => nat_const("Nat.zero"),
        Some(p) => apply(nat_const("Nat.succ"), Value::Nat(p)),
    }
}

/// The number a value denotes, if its weak head normal form is a numeral: a literal, or
/// `Nat.zero`, or `Nat.succ` of a numeral. Only asked where `Nat` is the reference one.
fn numeral(genv: &Environment, v: &Value) -> Option<Natural> {
    let mut succs = 0u64;
    let mut v = whnf(genv, v);
    loop {
        match &v {
            Value::Nat(n) => return Some(n.add(&Natural::from(succs))),
            Value::Neutral(nt) => {
                let Head::Const(c, _) = &nt.head else {
                    return None;
                };
                match (c.as_str(), nt.spine.as_slice()) {
                    ("Nat.zero", []) => return Some(Natural::from(succs)),
                    ("Nat.succ", [x]) => {
                        succs += 1;
                        v = whnf(genv, x);
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
}

/// A native step: `op` applied to `spine`, when its first two arguments are numerals. Any
/// further arguments are applied to the result.
pub(crate) fn reduce(genv: &Environment, op: NatOp, spine: &[Value]) -> Option<Value> {
    let [a, b, rest @ ..] = spine else {
        return None;
    };
    let (m, n) = (numeral(genv, a)?, numeral(genv, b)?);
    let result = match compute(op, &m, &n) {
        NatResult::Number(k) => Value::Nat(k),
        NatResult::Truth(true) => nat_const("True"),
        NatResult::Truth(false) => nat_const("False"),
    };
    Some(rest.iter().cloned().fold(result, apply))
}

/// The constructor a literal stands for, as ι needs it: its index in `Nat`'s constructor list
/// and its field (`Nat.zero` has none; `Nat.succ` has the predecessor literal).
pub(crate) fn literal_case(n: &Natural) -> (usize, Option<Value>) {
    match n.pred() {
        None => (0, None),
        Some(p) => (1, Some(Value::Nat(p))),
    }
}
