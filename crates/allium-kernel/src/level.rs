//! Universe levels.
//!
//! Levels are stored as expressions from the start (growth check 1), so universe polymorphism
//! is an extension rather than a rewrite. In milestone 1 only *closed* levels are accepted:
//! a `Param` anywhere is rejected with [`LevelError::Param`]. A closed level denotes a natural
//! number, and two closed levels are equal exactly when they denote the same number.
//!
//! Milestone 2: kernel-generated recursors carry one universe parameter (the level of the
//! motive), instantiated with a closed level at every use (see [`Level::instantiate`]).
//! Declarations written by users are still monomorphic.
//!
//! When parameters arrive, `eval` is replaced for open levels by a normal form over
//! `max`/`imax`/`succ` of parameters (as in Lean 4's `Level.normalize` and `isEquiv`); the
//! closed case stays as it is.

use crate::name::Name;
use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    /// `imax u v` is `0` when `v` is `0`, and `max u v` otherwise. It is the level of a Π type
    /// whose codomain may be a proposition.
    IMax(Rc<Level>, Rc<Level>),
    Param(Name),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LevelError {
    /// Universe parameters are not accepted yet (milestone 1 is monomorphic).
    Param(Name),
    /// The level denotes a number too large to represent.
    Overflow,
}

impl fmt::Display for LevelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LevelError::Param(n) => write!(
                f,
                "universe parameter `{n}` is not supported: only closed levels are accepted"
            ),
            LevelError::Overflow => write!(f, "universe level too large"),
        }
    }
}

impl Level {
    pub fn zero() -> Level {
        Level::Zero
    }

    pub fn succ(l: Level) -> Level {
        Level::Succ(Rc::new(l))
    }

    pub fn max(a: Level, b: Level) -> Level {
        Level::Max(Rc::new(a), Rc::new(b))
    }

    pub fn imax(a: Level, b: Level) -> Level {
        Level::IMax(Rc::new(a), Rc::new(b))
    }

    pub fn param(n: Name) -> Level {
        Level::Param(n)
    }

    /// The literal level `succ^n zero`.
    pub fn of_nat(n: u64) -> Level {
        let mut l = Level::Zero;
        for _ in 0..n {
            l = Level::succ(l);
        }
        l
    }

    /// `Some(n)` when the level is literally `succ^n zero`.
    pub fn as_literal(&self) -> Option<u64> {
        let mut n = 0u64;
        let mut l = self;
        loop {
            match l {
                Level::Zero => return Some(n),
                Level::Succ(inner) => {
                    n += 1;
                    l = inner;
                }
                _ => return None,
            }
        }
    }

    /// The number a closed level denotes.
    pub fn eval(&self) -> Result<u64, LevelError> {
        // Peel successor chains iteratively so long literals do not deepen the stack.
        let mut succs = 0u64;
        let mut l = self;
        while let Level::Succ(inner) = l {
            succs += 1;
            l = inner;
        }
        let base = match l {
            Level::Zero => 0,
            Level::Succ(_) => unreachable!("successors peeled above"),
            Level::Max(a, b) => a.eval()?.max(b.eval()?),
            Level::IMax(a, b) => {
                let vb = b.eval()?;
                if vb == 0 {
                    // Still require `a` to be closed.
                    a.eval()?;
                    0
                } else {
                    a.eval()?.max(vb)
                }
            }
            Level::Param(n) => return Err(LevelError::Param(n.clone())),
        };
        base.checked_add(succs).ok_or(LevelError::Overflow)
    }

    /// Reject any level containing a parameter.
    pub fn check_closed(&self) -> Result<(), LevelError> {
        self.eval().map(|_| ())
    }

    /// The normal form of a closed level: the literal it denotes.
    pub fn normalise(&self) -> Result<Level, LevelError> {
        Ok(Level::of_nat(self.eval()?))
    }

    /// Definitional equality of closed levels.
    pub fn is_equiv(&self, other: &Level) -> Result<bool, LevelError> {
        Ok(self.eval()? == other.eval()?)
    }

    /// `self <= other` for closed levels.
    pub fn leq(&self, other: &Level) -> Result<bool, LevelError> {
        Ok(self.eval()? <= other.eval()?)
    }

    pub fn is_zero(&self) -> Result<bool, LevelError> {
        Ok(self.eval()? == 0)
    }

    /// Substitute `levels[i]` for the parameter `params[i]`. Used to instantiate the type of
    /// a universe-polymorphic constant at a use site; in milestone 2 only kernel-generated
    /// recursors have universe parameters.
    pub fn instantiate(&self, params: &[Name], levels: &[Level]) -> Level {
        match self {
            Level::Zero => Level::Zero,
            Level::Succ(a) => Level::succ(a.instantiate(params, levels)),
            Level::Max(a, b) => {
                Level::max(a.instantiate(params, levels), b.instantiate(params, levels))
            }
            Level::IMax(a, b) => {
                Level::imax(a.instantiate(params, levels), b.instantiate(params, levels))
            }
            Level::Param(n) => match params.iter().position(|p| p == n) {
                Some(i) => levels[i].clone(),
                None => self.clone(),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(k: u64) -> Level {
        Level::of_nat(k)
    }

    #[test]
    fn literals_evaluate_to_their_number() {
        assert_eq!(n(0).eval(), Ok(0));
        assert_eq!(n(5).eval(), Ok(5));
        assert_eq!(n(5).as_literal(), Some(5));
        assert_eq!(Level::max(n(1), n(2)).as_literal(), None);
    }

    #[test]
    fn max_and_succ_normalise() {
        let l = Level::succ(Level::max(n(1), n(3)));
        assert_eq!(l.normalise(), Ok(n(4)));
    }

    #[test]
    fn imax_is_zero_when_right_is_zero() {
        assert_eq!(Level::imax(n(3), n(0)).eval(), Ok(0));
        assert_eq!(Level::imax(n(3), n(1)).eval(), Ok(3));
        assert_eq!(Level::imax(n(0), n(2)).eval(), Ok(2));
        assert_eq!(Level::imax(n(0), Level::max(n(0), n(0))).eval(), Ok(0));
    }

    #[test]
    fn comparison_is_by_denotation() {
        let a = Level::max(n(2), Level::succ(n(0)));
        let b = Level::succ(Level::succ(Level::zero()));
        assert_eq!(a.is_equiv(&b), Ok(true));
        assert_eq!(a.is_equiv(&n(3)), Ok(false));
        assert_eq!(a.leq(&n(3)), Ok(true));
        assert_eq!(n(4).leq(&a), Ok(false));
    }

    #[test]
    fn params_are_rejected() {
        let u = Level::param(Name::new("u"));
        assert_eq!(u.eval(), Err(LevelError::Param(Name::new("u"))));
        // Even under an imax whose right side is zero.
        assert!(Level::imax(u.clone(), n(0)).check_closed().is_err());
        assert!(Level::max(n(1), u).is_equiv(&n(1)).is_err());
    }
}
