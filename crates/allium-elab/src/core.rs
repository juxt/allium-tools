//! The elaborator's own term language and its unifier.
//!
//! Elaboration works on [`E`], a locally nameless variant of the kernel's terms: binders name a
//! *local* by a unique id instead of using de Bruijn indices, and *metavariables* stand for
//! terms still to be found. Neither reaches the kernel. Before a term is handed over it is
//! zonked (solved metavariables replaced by their solutions) and converted to a kernel
//! [`Term`] with indices; an unsolved metavariable at that point is an elaboration error.
//!
//! Reduction is not reimplemented here. To put a term in weak head normal form, or to compare
//! two closed terms, it is converted to a kernel term (free locals and unsolved metavariables
//! become constants the environment does not know, so they are stuck) and the kernel's own
//! evaluator does the work. Only unification, which the kernel does not have, lives here: a
//! first-order unifier that falls back on reduction when the heads differ.

use allium_kernel::conv;
use allium_kernel::value::{eval, Env};
use allium_kernel::{Environment, Level, Name, Natural, Term, TermKind};
use std::collections::HashMap;
use std::rc::Rc;

pub type Ex = Rc<E>;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum E {
    Sort(Level),
    Const(Name, Vec<Level>),
    /// A local: free (a hypothesis, a parameter, a stand-in) or bound by an enclosing binder.
    Local(u32),
    Meta(u32),
    App(Ex, Ex),
    /// `fun (x : ty) => body`, where `x` is the id of a local.
    Lam(u32, Ex, Ex),
    Pi(u32, Ex, Ex),
    /// A number literal: the kernel's, which stands for `Nat.succ^n Nat.zero`.
    Nat(Natural),
}

pub fn sort(l: Level) -> Ex {
    Rc::new(E::Sort(l))
}
pub fn prop() -> Ex {
    sort(Level::zero())
}
pub fn type0() -> Ex {
    sort(Level::of_nat(1))
}
pub fn cnst(n: &str) -> Ex {
    Rc::new(E::Const(Name::new(n), Vec::new()))
}
pub fn cnst_l(n: &str, level: u64) -> Ex {
    Rc::new(E::Const(Name::new(n), vec![Level::of_nat(level)]))
}
pub fn nat(n: impl Into<Natural>) -> Ex {
    Rc::new(E::Nat(n.into()))
}
pub fn local(id: u32) -> Ex {
    Rc::new(E::Local(id))
}
pub fn app(f: Ex, a: Ex) -> Ex {
    Rc::new(E::App(f, a))
}
pub fn apps(f: Ex, args: impl IntoIterator<Item = Ex>) -> Ex {
    args.into_iter().fold(f, app)
}

/// Head and arguments of an application spine.
pub fn spine(e: &Ex) -> (Ex, Vec<Ex>) {
    let mut args = Vec::new();
    let mut cur = e.clone();
    while let E::App(f, a) = &*cur {
        args.push(a.clone());
        let f = f.clone();
        cur = f;
    }
    args.reverse();
    (cur, args)
}

pub fn const_name(e: &Ex) -> Option<&str> {
    match &**e {
        E::Const(n, _) => Some(n.as_str()),
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub struct LocalInfo {
    pub name: String,
    pub ty: Ex,
}

#[derive(Clone, Debug)]
pub struct MetaInfo {
    pub ty: Ex,
    pub solution: Option<Ex>,
    /// Locals with an id below this existed when the metavariable was made; a solution may
    /// mention only those (or locals it binds itself).
    pub scope: u32,
    /// What the metavariable stands for, in the spec's words, for "could not work out" errors.
    pub what: String,
}

/// How a constant's binders are filled when it is applied (see `implicits.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgKind {
    Explicit,
    Implicit,
    /// A motive, worked out by abstracting the argument at the given binder position from
    /// the expected type.
    Motive { abstracts: usize },
}

pub struct Core {
    pub env: Environment,
    locals: Vec<LocalInfo>,
    metas: Vec<MetaInfo>,
    pub implicits: HashMap<Name, Vec<ArgKind>>,
    /// Steps left to the current proof search ([`Core::auto`]).
    pub(crate) search_steps: u64,
    /// Counts hypotheses as the proof search adds them (which pairs forward chaining has tried).
    pub(crate) search_clock: u64,
    /// Cases on a stuck choice taken along the current path of the proof search.
    pub(crate) search_splits: u32,
    /// The costly moves the current proof search may still make.
    pub(crate) search_costly: u64,
    /// The statements of the prelude facts the proof search applies, once read.
    pub(crate) lemmas: Option<Vec<(String, Ex)>>,
    /// The moves for proofs that satisfy `Invariant` (allium-elab src/invariant.rs): when set,
    /// the search applies these facts instead of [`crate::auto::LEMMAS`], and also takes the
    /// moves `crate::auto` documents as "for proofs" (equal alternatives have equal fields, a
    /// fact's premise matched against a hypothesis, the value a claim pins).
    pub(crate) proof_moves: Option<Vec<String>>,
    /// What the current search's proof used, as it stands (moves on abandoned paths removed).
    pub(crate) trail: Vec<String>,
}

const LOCAL_PREFIX: &str = "$l";
const META_PREFIX: &str = "?m";

impl Core {
    pub fn new(env: Environment) -> Core {
        Core {
            env,
            locals: Vec::new(),
            metas: Vec::new(),
            implicits: HashMap::new(),
            search_steps: 0,
            search_clock: 0,
            search_splits: 0,
            search_costly: 0,
            lemmas: None,
            proof_moves: None,
            trail: Vec::new(),
        }
    }

    // ---- Locals and metavariables ------------------------------------------------------

    pub fn fresh_local(&mut self, name: &str, ty: Ex) -> u32 {
        self.locals.push(LocalInfo {
            name: name.to_string(),
            ty,
        });
        (self.locals.len() - 1) as u32
    }

    pub fn local_info(&self, id: u32) -> &LocalInfo {
        &self.locals[id as usize]
    }

    pub fn set_local_type(&mut self, id: u32, ty: Ex) {
        self.locals[id as usize].ty = ty;
    }

    pub fn new_meta(&mut self, ty: Ex, what: &str) -> Ex {
        self.metas.push(MetaInfo {
            ty,
            solution: None,
            scope: self.locals.len() as u32,
            what: what.to_string(),
        });
        Rc::new(E::Meta((self.metas.len() - 1) as u32))
    }

    pub fn meta_info(&self, id: u32) -> &MetaInfo {
        &self.metas[id as usize]
    }

    pub(crate) fn snapshot(&self) -> Vec<Option<Ex>> {
        self.metas.iter().map(|m| m.solution.clone()).collect()
    }

    pub(crate) fn restore(&mut self, snap: Vec<Option<Ex>>) {
        for (m, s) in self.metas.iter_mut().zip(snap) {
            m.solution = s;
        }
    }

    /// `fun (x : ty) => body` over the local `x`.
    pub fn lam(&self, x: u32, body: Ex) -> Ex {
        Rc::new(E::Lam(x, self.locals[x as usize].ty.clone(), body))
    }
    pub fn pi(&self, x: u32, body: Ex) -> Ex {
        Rc::new(E::Pi(x, self.locals[x as usize].ty.clone(), body))
    }
    pub fn lams(&self, xs: &[u32], body: Ex) -> Ex {
        xs.iter().rev().fold(body, |b, x| self.lam(*x, b))
    }
    pub fn pis(&self, xs: &[u32], body: Ex) -> Ex {
        xs.iter().rev().fold(body, |b, x| self.pi(*x, b))
    }
    /// `a → b` (b does not mention the binder).
    pub fn arrow(&mut self, a: Ex, b: Ex) -> Ex {
        let x = self.fresh_local("_", a.clone());
        Rc::new(E::Pi(x, a, b))
    }

    // ---- Zonking and substitution ------------------------------------------------------

    /// Replace solved metavariables by their solutions, everywhere.
    pub fn zonk(&self, e: &Ex) -> Ex {
        match &**e {
            E::Meta(m) => match &self.metas[*m as usize].solution {
                Some(s) => self.zonk(s),
                None => e.clone(),
            },
            E::Sort(_) | E::Const(..) | E::Local(_) | E::Nat(_) => e.clone(),
            E::App(f, a) => app(self.zonk(f), self.zonk(a)),
            E::Lam(x, t, b) => Rc::new(E::Lam(*x, self.zonk(t), self.zonk(b))),
            E::Pi(x, t, b) => Rc::new(E::Pi(*x, self.zonk(t), self.zonk(b))),
        }
    }

    /// Instantiate a solved metavariable at the head (only).
    fn zonk_head(&self, e: &Ex) -> Ex {
        match &**e {
            E::Meta(m) => match &self.metas[*m as usize].solution {
                Some(s) => self.zonk_head(s),
                None => e.clone(),
            },
            _ => e.clone(),
        }
    }

    pub fn has_unsolved(&self, e: &Ex) -> Option<u32> {
        match &*self.zonk_head(e) {
            E::Meta(m) => Some(*m),
            E::Sort(_) | E::Const(..) | E::Local(_) | E::Nat(_) => None,
            E::App(f, a) => self.has_unsolved(f).or_else(|| self.has_unsolved(a)),
            E::Lam(_, t, b) | E::Pi(_, t, b) => {
                self.has_unsolved(t).or_else(|| self.has_unsolved(b))
            }
        }
    }

    fn occurs(&self, m: u32, e: &Ex) -> bool {
        match &*self.zonk_head(e) {
            E::Meta(n) => *n == m,
            E::Sort(_) | E::Const(..) | E::Local(_) | E::Nat(_) => false,
            E::App(f, a) => self.occurs(m, f) || self.occurs(m, a),
            E::Lam(_, t, b) | E::Pi(_, t, b) => self.occurs(m, t) || self.occurs(m, b),
        }
    }

    /// Locals free in `e` with id at least `from`.
    fn escapes(&self, e: &Ex, from: u32, bound: &mut Vec<u32>) -> bool {
        match &*self.zonk_head(e) {
            E::Local(x) => *x >= from && !bound.contains(x),
            E::Sort(_) | E::Const(..) | E::Meta(_) | E::Nat(_) => false,
            E::App(f, a) => self.escapes(f, from, bound) || self.escapes(a, from, bound),
            E::Lam(x, t, b) | E::Pi(x, t, b) => {
                if self.escapes(t, from, bound) {
                    return true;
                }
                bound.push(*x);
                let r = self.escapes(b, from, bound);
                bound.pop();
                r
            }
        }
    }

    /// Replace the local `x` by `v`. Binder ids are unique, so this cannot capture.
    pub fn subst(&self, e: &Ex, x: u32, v: &Ex) -> Ex {
        match &**e {
            E::Local(y) if *y == x => v.clone(),
            E::Sort(_) | E::Const(..) | E::Local(_) | E::Meta(_) | E::Nat(_) => e.clone(),
            E::App(f, a) => app(self.subst(f, x, v), self.subst(a, x, v)),
            E::Lam(y, t, b) => Rc::new(E::Lam(*y, self.subst(t, x, v), self.subst(b, x, v))),
            E::Pi(y, t, b) => Rc::new(E::Pi(*y, self.subst(t, x, v), self.subst(b, x, v))),
        }
    }

    /// Replace free locals by terms (used to swap stand-ins for declared constants).
    pub fn replace_locals(&self, e: &Ex, map: &HashMap<u32, Ex>) -> Ex {
        match &**e {
            E::Local(y) => map.get(y).cloned().unwrap_or_else(|| e.clone()),
            E::Sort(_) | E::Const(..) | E::Nat(_) => e.clone(),
            E::Meta(_) => {
                let z = self.zonk_head(e);
                if &z == e {
                    e.clone()
                } else {
                    self.replace_locals(&z, map)
                }
            }
            E::App(f, a) => app(self.replace_locals(f, map), self.replace_locals(a, map)),
            E::Lam(y, t, b) => Rc::new(E::Lam(
                *y,
                self.replace_locals(t, map),
                self.replace_locals(b, map),
            )),
            E::Pi(y, t, b) => Rc::new(E::Pi(
                *y,
                self.replace_locals(t, map),
                self.replace_locals(b, map),
            )),
        }
    }

    /// Replace every occurrence of `target` (syntactically, after zonking) by the local `x`.
    pub fn abstract_term(&self, e: &Ex, target: &Ex, x: u32) -> Ex {
        if e == target {
            return local(x);
        }
        match &**e {
            E::Sort(_) | E::Const(..) | E::Local(_) | E::Meta(_) | E::Nat(_) => e.clone(),
            E::App(f, a) => app(
                self.abstract_term(f, target, x),
                self.abstract_term(a, target, x),
            ),
            E::Lam(y, t, b) => Rc::new(E::Lam(
                *y,
                self.abstract_term(t, target, x),
                self.abstract_term(b, target, x),
            )),
            E::Pi(y, t, b) => Rc::new(E::Pi(
                *y,
                self.abstract_term(t, target, x),
                self.abstract_term(b, target, x),
            )),
        }
    }

    // ---- Conversion to and from kernel terms ---------------------------------------------

    /// The kernel term for `e`. Free locals and unsolved metavariables become constants that
    /// the environment does not declare: the kernel's evaluator treats them as stuck.
    pub fn to_kernel(&self, e: &Ex) -> Term {
        let mut stack = Vec::new();
        self.to_kernel_in(&self.zonk(e), &mut stack)
    }

    /// The kernel term for `e`, with the given locals bound outside it (outermost first), as
    /// the parameters of an inductive declaration are.
    pub fn to_kernel_under(&self, e: &Ex, bound: &[u32]) -> Term {
        let mut stack = bound.to_vec();
        self.to_kernel_in(&self.zonk(e), &mut stack)
    }

    fn to_kernel_in(&self, e: &Ex, stack: &mut Vec<u32>) -> Term {
        match &**e {
            E::Sort(l) => Term::sort(l.clone()),
            E::Const(n, ls) => Term::constant(n.clone(), ls.clone()),
            E::Local(x) => match stack.iter().rposition(|y| y == x) {
                Some(pos) => Term::var((stack.len() - 1 - pos) as u32),
                None => Term::constant(format!("{LOCAL_PREFIX}{x}").as_str(), vec![]),
            },
            E::Meta(m) => Term::constant(format!("{META_PREFIX}{m}").as_str(), vec![]),
            E::Nat(n) => Term::nat_lit(n.clone()),
            E::App(f, a) => Term::app(self.to_kernel_in(f, stack), self.to_kernel_in(a, stack)),
            E::Lam(x, t, b) | E::Pi(x, t, b) => {
                let ty = self.to_kernel_in(t, stack);
                stack.push(*x);
                let body = self.to_kernel_in(b, stack);
                stack.pop();
                let name = self.binder_name(*x);
                if matches!(&**e, E::Lam(..)) {
                    Term::lam(name.as_str(), ty, body)
                } else {
                    Term::pi(name.as_str(), ty, body)
                }
            }
        }
    }

    fn binder_name(&self, x: u32) -> String {
        let n = &self.locals[x as usize].name;
        if n.is_empty() {
            "_".to_string()
        } else {
            n.clone()
        }
    }

    pub fn from_kernel(&mut self, t: &Term) -> Ex {
        let mut stack = Vec::new();
        self.of_kernel_in(t, &mut stack)
    }

    fn of_kernel_in(&mut self, t: &Term, stack: &mut Vec<u32>) -> Ex {
        match t.kind() {
            TermKind::Var(i) => local(stack[stack.len() - 1 - *i as usize]),
            TermKind::Sort(l) => sort(l.clone()),
            TermKind::NatLit(n) => nat(n.clone()),
            TermKind::Const(n, ls) => {
                let s = n.as_str();
                if let Some(id) = s.strip_prefix(LOCAL_PREFIX).and_then(|r| r.parse().ok()) {
                    local(id)
                } else if let Some(id) = s.strip_prefix(META_PREFIX).and_then(|r| r.parse().ok())
                {
                    Rc::new(E::Meta(id))
                } else {
                    Rc::new(E::Const(n.clone(), ls.clone()))
                }
            }
            TermKind::App(f, a) => {
                let f = self.of_kernel_in(f, stack);
                app(f, self.of_kernel_in(a, stack))
            }
            TermKind::Lam(x, ty, b) | TermKind::Pi(x, ty, b) => {
                let ty = self.of_kernel_in(ty, stack);
                let id = self.fresh_local(x.as_str(), ty.clone());
                stack.push(id);
                let body = self.of_kernel_in(b, stack);
                stack.pop();
                if matches!(t.kind(), TermKind::Lam(..)) {
                    Rc::new(E::Lam(id, ty, body))
                } else {
                    Rc::new(E::Pi(id, ty, body))
                }
            }
            TermKind::Let(_, _, v, b) => {
                // Not produced by the elaborator; reduce it away.
                let v = self.of_kernel_in(v, stack);
                let id = self.fresh_local("_", prop());
                stack.push(id);
                let body = self.of_kernel_in(b, stack);
                stack.pop();
                self.subst(&body, id, &v)
            }
        }
    }

    // ---- Reduction (by the kernel's evaluator) -------------------------------------------

    /// Weak head normal form, and whether anything reduced.
    pub fn whnf_changed(&mut self, e: &Ex) -> (Ex, bool) {
        let t = self.to_kernel(e);
        let v = conv::whnf(&self.env, &eval(&Env::empty(), &t));
        let q = conv::quote(&self.env, 0, &v, false);
        if q == t {
            (self.zonk(e), false)
        } else {
            (self.from_kernel(&q), true)
        }
    }

    pub fn whnf(&mut self, e: &Ex) -> Ex {
        self.whnf_changed(e).0
    }

    /// Full normal form, unfolding definitions.
    pub fn normalise(&mut self, e: &Ex) -> Ex {
        let t = self.to_kernel(e);
        let q = conv::quote(&self.env, 0, &eval(&Env::empty(), &t), true);
        self.from_kernel(&q)
    }

    /// Definitional equality of two terms without unsolved metavariables.
    pub fn defeq(&self, a: &Ex, b: &Ex) -> bool {
        let (ta, tb) = (self.to_kernel(a), self.to_kernel(b));
        conv::conv(
            &self.env,
            0,
            &eval(&Env::empty(), &ta),
            &eval(&Env::empty(), &tb),
        )
    }

    // ---- Type inference -------------------------------------------------------------------

    pub fn infer(&mut self, e: &Ex) -> Result<Ex, String> {
        match &**e {
            E::Sort(l) => Ok(sort(Level::succ(l.clone()))),
            E::Const(n, ls) => {
                let info = self
                    .env
                    .get(n)
                    .ok_or_else(|| format!("unknown name `{n}`"))?
                    .clone();
                let ty = info.ty.instantiate_levels(&info.level_params, ls);
                Ok(self.from_kernel(&ty))
            }
            E::Local(x) => Ok(self.locals[*x as usize].ty.clone()),
            E::Meta(m) => Ok(self.metas[*m as usize].ty.clone()),
            E::Nat(_) => Ok(cnst("Nat")),
            E::App(f, a) => {
                let tf = self.infer(f)?;
                match &*self.whnf(&tf) {
                    E::Pi(x, _, b) => Ok(self.subst(b, *x, a)),
                    _ => Err("applied something that is not a function".to_string()),
                }
            }
            E::Lam(x, t, b) => {
                let tb = self.infer(b)?;
                Ok(Rc::new(E::Pi(*x, t.clone(), tb)))
            }
            E::Pi(_, t, b) => {
                let u = self.sort_of(t)?;
                let v = self.sort_of(b)?;
                Ok(sort(Level::imax(u, v)))
            }
        }
    }

    pub fn sort_of(&mut self, ty: &Ex) -> Result<Level, String> {
        let s = self.infer(ty)?;
        match &*self.whnf(&s) {
            E::Sort(l) => Ok(l.clone()),
            _ => Err("expected a type".to_string()),
        }
    }

    pub fn is_prop(&mut self, ty: &Ex) -> bool {
        matches!(self.sort_of(ty), Ok(l) if l.is_zero().unwrap_or(false))
    }

    // ---- Unification ----------------------------------------------------------------------

    /// Make `a` and `b` definitionally equal by solving metavariables. On failure nothing is
    /// assigned.
    pub fn unify(&mut self, a: &Ex, b: &Ex) -> bool {
        let snap = self.snapshot();
        if self.unify_in(a, b, 0) {
            true
        } else {
            self.restore(snap);
            false
        }
    }

    /// [`Core::unify`] for two terms in normal form: no unfolding, since neither side can
    /// compute further (the proof search unifies normal forms).
    pub fn unify_normal(&mut self, a: &Ex, b: &Ex) -> bool {
        let snap = self.snapshot();
        if self.unify_rigid(a, b) {
            true
        } else {
            self.restore(snap);
            false
        }
    }

    fn unify_rigid(&mut self, a: &Ex, b: &Ex) -> bool {
        let a = self.zonk_head(a);
        let b = self.zonk_head(b);
        if a == b {
            return true;
        }
        if let E::Meta(m) = &*a {
            return self.assign(*m, &b);
        }
        if let E::Meta(m) = &*b {
            return self.assign(*m, &a);
        }
        if let Some(ok) = self.unify_pattern(&a, &b).or_else(|| self.unify_pattern(&b, &a)) {
            return ok;
        }
        match (&*a, &*b) {
            (E::App(f1, x1), E::App(f2, x2)) => self.unify_rigid(f1, f2) && self.unify_rigid(x1, x2),
            (E::Lam(x, t1, b1), E::Lam(y, t2, b2)) | (E::Pi(x, t1, b1), E::Pi(y, t2, b2)) => {
                if !self.unify_rigid(t1, t2) {
                    return false;
                }
                let name = self.locals[*x as usize].name.clone();
                let z = self.fresh_local(&name, t1.clone());
                let (b1, b2) = (self.subst(b1, *x, &local(z)), self.subst(b2, *y, &local(z)));
                self.unify_rigid(&b1, &b2)
            }
            (E::Sort(u), E::Sort(v)) => u.is_equiv(v).unwrap_or(false),
            (E::Const(n, ls), E::Const(m, ks)) => n == m && ls == ks,
            (E::Local(x), E::Local(y)) => x == y,
            (E::Nat(m), E::Nat(n)) => m == n,
            _ => false,
        }
    }

    fn assign(&mut self, m: u32, v: &Ex) -> bool {
        let v = self.zonk(v);
        if self.occurs(m, &v) {
            return false;
        }
        let scope = self.metas[m as usize].scope;
        if self.escapes(&v, scope, &mut Vec::new()) {
            return false;
        }
        self.metas[m as usize].solution = Some(v.clone());
        // Keep the types in step, which is what solves metavariables in binder types.
        let mty = self.metas[m as usize].ty.clone();
        if let Ok(vty) = self.infer(&v) {
            if !self.unify_in(&mty, &vty, 1) {
                self.metas[m as usize].solution = None;
                return false;
            }
        }
        true
    }

    fn unify_in(&mut self, a: &Ex, b: &Ex, depth: u32) -> bool {
        if depth > 64 {
            return false;
        }
        let a = self.zonk_head(a);
        let b = self.zonk_head(b);
        if a == b {
            return true;
        }
        if let E::Meta(m) = &*a {
            return self.assign(*m, &b);
        }
        if let E::Meta(m) = &*b {
            return self.assign(*m, &a);
        }
        let (za, zb) = (self.zonk(&a), self.zonk(&b));
        if self.has_unsolved(&za).is_none() && self.has_unsolved(&zb).is_none() {
            return self.defeq(&za, &zb);
        }
        // A pattern: an unknown function applied to distinct names bound here (`?R x = t`)
        // is solved by abstracting them (`?R := fun x => t`), as Miller's patterns are.
        if let Some(ok) = self.unify_pattern(&za, &zb).or_else(|| self.unify_pattern(&zb, &za)) {
            return ok;
        }
        let snap = self.snapshot();
        let ok = match (&*za, &*zb) {
            // Structural descent always ends (the terms get smaller); only unfolding, below,
            // counts against the depth.
            (E::App(f1, x1), E::App(f2, x2)) => {
                self.unify_in(f1, f2, depth) && self.unify_in(x1, x2, depth)
            }
            (E::Lam(x, t1, b1), E::Lam(y, t2, b2)) | (E::Pi(x, t1, b1), E::Pi(y, t2, b2)) => {
                if self.unify_in(t1, t2, depth) {
                    let name = self.locals[*x as usize].name.clone();
                    let z = self.fresh_local(&name, t1.clone());
                    let (b1, b2) = (self.subst(b1, *x, &local(z)), self.subst(b2, *y, &local(z)));
                    self.unify_in(&b1, &b2, depth)
                } else {
                    false
                }
            }
            (E::Sort(u), E::Sort(v)) => u.is_equiv(v).unwrap_or(false),
            (E::Const(n, ls), E::Const(m, ks)) => n == m && ls == ks,
            (E::Local(x), E::Local(y)) => x == y,
            (E::Nat(m), E::Nat(n)) => m == n,
            _ => false,
        };
        if ok {
            return true;
        }
        self.restore(snap);
        let (wa, ca) = self.whnf_changed(&za);
        let (wb, cb) = self.whnf_changed(&zb);
        if ca || cb {
            self.unify_in(&wa, &wb, depth + 1)
        } else {
            false
        }
    }

    /// `?m x1 ... xn = t`, with `?m` unknown and the `xi` distinct locals: `?m := fun xs => t`.
    /// `None` if `a` is not of that shape.
    fn unify_pattern(&mut self, a: &Ex, b: &Ex) -> Option<bool> {
        let (head, args) = spine(a);
        let E::Meta(m) = &*self.zonk_head(&head) else { return None };
        if args.is_empty() {
            return None;
        }
        let mut xs = Vec::new();
        for x in &args {
            match &**x {
                E::Local(y) if !xs.contains(y) => xs.push(*y),
                _ => return None,
            }
        }
        let snap = self.snapshot();
        // Fresh binders, so the solution does not capture the names it abstracts.
        let mut body = b.clone();
        let mut binders = Vec::new();
        for x in &xs {
            let ty = self.locals[*x as usize].ty.clone();
            let z = self.fresh_local(&self.locals[*x as usize].name.clone(), ty);
            body = self.subst(&body, *x, &local(z));
            binders.push(z);
        }
        let v = self.lams(&binders, body);
        let m = *m;
        if self.assign_pattern(m, &v) {
            Some(true)
        } else {
            self.restore(snap);
            Some(false)
        }
    }

    /// Assign a pattern's solution: the binders it abstracts are its own, so only the locals
    /// free in it count against the unknown's scope.
    fn assign_pattern(&mut self, m: u32, v: &Ex) -> bool {
        let v = self.zonk(v);
        if self.occurs(m, &v) {
            return false;
        }
        let scope = self.metas[m as usize].scope;
        if self.escapes(&v, scope, &mut Vec::new()) {
            return false;
        }
        self.metas[m as usize].solution = Some(v.clone());
        let mty = self.metas[m as usize].ty.clone();
        if let Ok(vty) = self.infer(&v) {
            if !self.unify_in(&mty, &vty, 1) {
                self.metas[m as usize].solution = None;
                return false;
            }
        }
        true
    }
}
