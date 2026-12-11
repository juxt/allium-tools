//! The semantic domain for normalisation by evaluation.
//!
//! Values use de Bruijn *levels* for free variables (0 is the outermost binder of the
//! context), so a value never needs shifting when it moves under a binder. Binders are
//! closures: the environment they were built in plus the body term, instantiated on demand.
//!
//! Evaluation performs β and `let` eagerly but does **not** unfold constants: a constant
//! evaluates to a neutral value with that constant as its head. Unfolding (δ, and ι from
//! milestone 2) is done lazily by [`crate::conv`], which has the global environment. This
//! keeps inferred types folded (so error messages show `Nat`, not its expansion) and lets
//! conversion compare `f a` with `f b` without unfolding `f`.
//!
//! `eval` is only ever called on terms the checker has already accepted, so its invariants
//! (indices in scope, only functions applied) hold; a violation is a kernel bug and panics.

use crate::level::Level;
use crate::name::Name;
use crate::natural::Natural;
use crate::term::{Term, TermKind};
use std::rc::Rc;

/// A de Bruijn level.
pub type Lvl = u32;

#[derive(Clone, Debug)]
pub enum Value {
    Sort(Level),
    Pi(Name, Rc<Value>, Closure),
    Lam(Name, Rc<Value>, Closure),
    /// A head that cannot reduce on its own, applied to a spine of arguments.
    Neutral(Rc<Neutral>),
    /// A natural-number literal (see [`crate::nat`]).
    Nat(Natural),
}

#[derive(Clone, Debug)]
pub struct Neutral {
    pub head: Head,
    pub spine: Vec<Value>,
}

#[derive(Clone, Debug)]
pub enum Head {
    /// A variable bound in the context, as a de Bruijn level.
    Var(Lvl),
    /// A constant. Whether it can unfold is decided by the global environment.
    Const(Name, Vec<Level>),
}

/// A persistent evaluation environment: index 0 is the head of the list.
#[derive(Clone, Debug, Default)]
pub struct Env(Option<Rc<EnvNode>>);

#[derive(Debug)]
struct EnvNode {
    value: Value,
    rest: Env,
}

impl Env {
    pub fn empty() -> Env {
        Env(None)
    }

    pub fn push(&self, v: Value) -> Env {
        Env(Some(Rc::new(EnvNode {
            value: v,
            rest: self.clone(),
        })))
    }

    pub fn lookup(&self, mut index: u32) -> Option<&Value> {
        let mut env = self;
        loop {
            let node = env.0.as_ref()?;
            if index == 0 {
                return Some(&node.value);
            }
            index -= 1;
            env = &node.rest;
        }
    }
}

#[derive(Clone, Debug)]
pub struct Closure {
    pub env: Env,
    pub body: Term,
}

impl Closure {
    pub fn instantiate(&self, arg: Value) -> Value {
        eval(&self.env.push(arg), &self.body)
    }
}

impl Value {
    /// The free variable with the given de Bruijn level.
    pub fn var(l: Lvl) -> Value {
        Value::Neutral(Rc::new(Neutral {
            head: Head::Var(l),
            spine: Vec::new(),
        }))
    }

    pub fn constant(n: Name, levels: Vec<Level>) -> Value {
        Value::Neutral(Rc::new(Neutral {
            head: Head::Const(n, levels),
            spine: Vec::new(),
        }))
    }
}

pub fn eval(env: &Env, t: &Term) -> Value {
    match t.kind() {
        TermKind::Var(i) => env
            .lookup(*i)
            .cloned()
            .unwrap_or_else(|| panic!("kernel invariant: variable #{i} out of scope in eval")),
        TermKind::Sort(l) => Value::Sort(l.clone()),
        TermKind::Const(n, ls) => Value::constant(n.clone(), ls.clone()),
        TermKind::App(f, a) => apply(eval(env, f), eval(env, a)),
        TermKind::Lam(x, ty, body) => Value::Lam(
            x.clone(),
            Rc::new(eval(env, ty)),
            Closure {
                env: env.clone(),
                body: body.clone(),
            },
        ),
        TermKind::Pi(x, ty, body) => Value::Pi(
            x.clone(),
            Rc::new(eval(env, ty)),
            Closure {
                env: env.clone(),
                body: body.clone(),
            },
        ),
        TermKind::Let(_, _, v, body) => eval(&env.push(eval(env, v)), body),
        TermKind::NatLit(n) => Value::Nat(n.clone()),
    }
}

/// Apply a value to an argument: β when the function is a λ, otherwise extend the spine.
pub fn apply(f: Value, arg: Value) -> Value {
    match f {
        Value::Lam(_, _, body) => body.instantiate(arg),
        Value::Neutral(n) => {
            let mut n = Rc::unwrap_or_clone(n);
            n.spine.push(arg);
            Value::Neutral(Rc::new(n))
        }
        Value::Pi(..) | Value::Sort(_) | Value::Nat(_) => {
            panic!("kernel invariant: application of a non-function value")
        }
    }
}
