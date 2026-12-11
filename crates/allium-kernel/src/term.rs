//! Kernel terms.
//!
//! Bound variables are de Bruijn *indices* (0 is the innermost binder). Binder names are kept
//! for display only and never affect typing or conversion. Terms are immutable and shared;
//! the representation is private to this module, so hash-consing or an arena can replace the
//! `Rc` later without changing the API (callers use the constructors and [`Term::kind`]).
//!
//! There are no metavariables: the kernel only sees fully elaborated terms.

use crate::level::Level;
use crate::name::Name;
use crate::natural::Natural;
use std::collections::BTreeSet;
use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Term(Rc<TermKind>);

#[derive(PartialEq, Eq, Hash, Debug)]
pub enum TermKind {
    /// A bound variable, as a de Bruijn index.
    Var(u32),
    Sort(Level),
    /// A constant with its universe-level arguments (always empty in milestone 1).
    Const(Name, Vec<Level>),
    App(Term, Term),
    /// `fun (x : ty) => body`
    Lam(Name, Term, Term),
    /// `Π (x : ty), body`
    Pi(Name, Term, Term),
    /// `let x : ty := value; body`
    Let(Name, Term, Term, Term),
    /// A natural-number literal, definitionally equal to the numeral `Nat.succ^n Nat.zero`
    /// (see [`crate::nat`]).
    NatLit(Natural),
}

impl Term {
    fn mk(k: TermKind) -> Term {
        Term(Rc::new(k))
    }

    pub fn kind(&self) -> &TermKind {
        &self.0
    }

    pub fn var(i: u32) -> Term {
        Term::mk(TermKind::Var(i))
    }

    pub fn sort(l: Level) -> Term {
        Term::mk(TermKind::Sort(l))
    }

    /// `Prop`, which is `Sort 0`.
    pub fn prop() -> Term {
        Term::sort(Level::zero())
    }

    /// `Type n`, which is `Sort (n+1)`.
    pub fn type_(n: u64) -> Term {
        Term::sort(Level::of_nat(n + 1))
    }

    pub fn constant(n: impl Into<Name>, levels: Vec<Level>) -> Term {
        Term::mk(TermKind::Const(n.into(), levels))
    }

    pub fn app(f: Term, a: Term) -> Term {
        Term::mk(TermKind::App(f, a))
    }

    pub fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
        args.into_iter().fold(f, Term::app)
    }

    pub fn lam(x: impl Into<Name>, ty: Term, body: Term) -> Term {
        Term::mk(TermKind::Lam(x.into(), ty, body))
    }

    pub fn pi(x: impl Into<Name>, ty: Term, body: Term) -> Term {
        Term::mk(TermKind::Pi(x.into(), ty, body))
    }

    /// Non-dependent function type `a → b`. `b` is written in the outer scope and shifted
    /// under the anonymous binder.
    pub fn arrow(a: Term, b: Term) -> Term {
        Term::pi(Name::anonymous(), a, b.shift(1, 0))
    }

    pub fn nat_lit(n: impl Into<Natural>) -> Term {
        Term::mk(TermKind::NatLit(n.into()))
    }

    pub fn let_(x: impl Into<Name>, ty: Term, value: Term, body: Term) -> Term {
        Term::mk(TermKind::Let(x.into(), ty, value, body))
    }

    /// Add `by` to every variable with index `>= cutoff`.
    pub fn shift(&self, by: u32, cutoff: u32) -> Term {
        if by == 0 || !self.has_var_at_least(cutoff) {
            return self.clone();
        }
        match self.kind() {
            TermKind::Var(i) if *i >= cutoff => Term::var(i + by),
            TermKind::Var(_) | TermKind::Sort(_) | TermKind::Const(..) | TermKind::NatLit(_) => {
                self.clone()
            }
            TermKind::App(f, a) => Term::app(f.shift(by, cutoff), a.shift(by, cutoff)),
            TermKind::Lam(x, t, b) => {
                Term::lam(x.clone(), t.shift(by, cutoff), b.shift(by, cutoff + 1))
            }
            TermKind::Pi(x, t, b) => {
                Term::pi(x.clone(), t.shift(by, cutoff), b.shift(by, cutoff + 1))
            }
            TermKind::Let(x, t, v, b) => Term::let_(
                x.clone(),
                t.shift(by, cutoff),
                v.shift(by, cutoff),
                b.shift(by, cutoff + 1),
            ),
        }
    }

    /// Does any variable with index `>= depth` (counted from this term's root) occur free?
    fn has_var_at_least(&self, depth: u32) -> bool {
        match self.kind() {
            TermKind::Var(i) => *i >= depth,
            TermKind::Sort(_) | TermKind::Const(..) | TermKind::NatLit(_) => false,
            TermKind::App(f, a) => f.has_var_at_least(depth) || a.has_var_at_least(depth),
            TermKind::Lam(_, t, b) | TermKind::Pi(_, t, b) => {
                t.has_var_at_least(depth) || b.has_var_at_least(depth + 1)
            }
            TermKind::Let(_, t, v, b) => {
                t.has_var_at_least(depth)
                    || v.has_var_at_least(depth)
                    || b.has_var_at_least(depth + 1)
            }
        }
    }

    /// Does the variable with index `i` occur free?
    pub fn has_loose_var(&self, i: u32) -> bool {
        match self.kind() {
            TermKind::Var(j) => *j == i,
            TermKind::Sort(_) | TermKind::Const(..) | TermKind::NatLit(_) => false,
            TermKind::App(f, a) => f.has_loose_var(i) || a.has_loose_var(i),
            TermKind::Lam(_, t, b) | TermKind::Pi(_, t, b) => {
                t.has_loose_var(i) || b.has_loose_var(i + 1)
            }
            TermKind::Let(_, t, v, b) => {
                t.has_loose_var(i) || v.has_loose_var(i) || b.has_loose_var(i + 1)
            }
        }
    }

    /// Is the term closed (no free variables)?
    pub fn is_closed(&self) -> bool {
        !self.has_var_at_least(0)
    }

    /// Substitute closed levels for universe parameters throughout the term.
    pub fn instantiate_levels(&self, params: &[Name], levels: &[Level]) -> Term {
        if params.is_empty() {
            return self.clone();
        }
        let go = |t: &Term| t.instantiate_levels(params, levels);
        match self.kind() {
            TermKind::Var(_) | TermKind::NatLit(_) => self.clone(),
            TermKind::Sort(l) => Term::sort(l.instantiate(params, levels)),
            TermKind::Const(n, ls) => Term::constant(
                n.clone(),
                ls.iter().map(|l| l.instantiate(params, levels)).collect(),
            ),
            TermKind::App(f, a) => Term::app(go(f), go(a)),
            TermKind::Lam(x, t, b) => Term::lam(x.clone(), go(t), go(b)),
            TermKind::Pi(x, t, b) => Term::pi(x.clone(), go(t), go(b)),
            TermKind::Let(x, t, v, b) => Term::let_(x.clone(), go(t), go(v), go(b)),
        }
    }

    /// Does the constant `c` occur in the term?
    pub fn mentions(&self, c: &Name) -> bool {
        match self.kind() {
            TermKind::Var(_) | TermKind::Sort(_) | TermKind::NatLit(_) => false,
            TermKind::Const(n, _) => n == c,
            TermKind::App(f, a) => f.mentions(c) || a.mentions(c),
            TermKind::Lam(_, t, b) | TermKind::Pi(_, t, b) => t.mentions(c) || b.mentions(c),
            TermKind::Let(_, t, v, b) => t.mentions(c) || v.mentions(c) || b.mentions(c),
        }
    }

    /// Every constant mentioned in the term.
    pub fn constants(&self, out: &mut BTreeSet<Name>) {
        match self.kind() {
            TermKind::Var(_) | TermKind::Sort(_) | TermKind::NatLit(_) => {}
            TermKind::Const(n, _) => {
                out.insert(n.clone());
            }
            TermKind::App(f, a) => {
                f.constants(out);
                a.constants(out);
            }
            TermKind::Lam(_, t, b) | TermKind::Pi(_, t, b) => {
                t.constants(out);
                b.constants(out);
            }
            TermKind::Let(_, t, v, b) => {
                t.constants(out);
                v.constants(out);
                b.constants(out);
            }
        }
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&crate::format::print_term(self, &[]))
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&crate::format::print_term(self, &[]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arrow_shifts_codomain() {
        // In context [x], `x → x` is `Π _ : #0, #1`.
        let t = Term::arrow(Term::var(0), Term::var(0));
        match t.kind() {
            TermKind::Pi(_, a, b) => {
                assert_eq!(a, &Term::var(0));
                assert_eq!(b, &Term::var(1));
            }
            _ => panic!("expected a Π"),
        }
    }

    #[test]
    fn loose_vars_and_closedness() {
        let id = Term::lam("x", Term::prop(), Term::var(0));
        assert!(id.is_closed());
        let open = Term::lam("x", Term::prop(), Term::var(1));
        assert!(!open.is_closed());
        assert!(open.has_loose_var(0));
        assert!(!id.has_loose_var(0));
    }

    #[test]
    fn constants_are_collected() {
        let t = Term::app(Term::constant("f", vec![]), Term::constant("a", vec![]));
        let mut s = BTreeSet::new();
        t.constants(&mut s);
        assert_eq!(
            s.into_iter().map(|n| n.to_string()).collect::<Vec<_>>(),
            ["a", "f"]
        );
    }
}
