//! The elaborator's own term language and its unifier.
//!
//! Elaboration works on [`E`], a locally nameless variant of the kernel's terms (step 5e,
//! 2026-12-16; Chargueraud 2012, as Lean 4 and the kernel here): a bound variable is a position
//! ([`E::BVar`], a de Bruijn index), only a free variable is a *local* with an id, and
//! *metavariables* stand for terms still to be found. A binder carries a name for display only,
//! so `==` on terms is equality up to the names of bound variables, and nothing put under a
//! binder can be captured by it. A binder is taken apart by [`Core::open`] (its variable becomes a
//! fresh local) or [`instantiate`], and made by [`Core::lam`] and [`Core::pi`] (which close a
//! local). Neither reaches the kernel. Before a term is handed over it is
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
    /// A free local: a hypothesis, a parameter, a stand-in.
    Local(u32),
    /// A variable bound by an enclosing binder: 0 the innermost.
    BVar(u32),
    Meta(u32),
    App(Ex, Ex),
    /// `fun (x : ty) => body`: the binder, the domain and the body (see [`Binder`]).
    Lam(Binder, Ex, Ex),
    Pi(Binder, Ex, Ex),
    /// A number literal: the kernel's, which stands for `Nat.succ^n Nat.zero`.
    Nat(Natural),
}

/// What a binder carries: the name its variable prints with, and nothing else. Two binders are
/// always equal, so `==` on terms ignores the names of bound variables.
#[derive(Clone, Debug)]
pub struct Binder(Name);

impl PartialEq for Binder {
    fn eq(&self, _: &Binder) -> bool {
        true
    }
}
impl Eq for Binder {}

impl Binder {
    pub fn named(name: &str) -> Binder {
        Binder(Name::new(name))
    }
    /// The name as given (empty where it has none).
    pub fn name(&self) -> &str {
        self.0.as_str()
    }
}

/// The body of a binder with `v` for its variable (`v` has no loose bound variables).
pub fn instantiate(_b: &Binder, body: &Ex, v: &Ex) -> Ex {
    instantiate_at(body, 0, v)
}

fn instantiate_at(e: &Ex, depth: u32, v: &Ex) -> Ex {
    match &**e {
        E::BVar(i) if *i == depth => v.clone(),
        E::BVar(i) if *i > depth => Rc::new(E::BVar(i - 1)),
        E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Meta(_) | E::Nat(_) => e.clone(),
        E::App(f, a) => app(instantiate_at(f, depth, v), instantiate_at(a, depth, v)),
        E::Lam(y, t, b) => Rc::new(E::Lam(y.clone(), instantiate_at(t, depth, v), instantiate_at(b, depth + 1, v))),
        E::Pi(y, t, b) => Rc::new(E::Pi(y.clone(), instantiate_at(t, depth, v), instantiate_at(b, depth + 1, v))),
    }
}

/// The local `x` made the variable of a binder about to be put around `e`.
fn close_at(e: &Ex, x: u32, depth: u32) -> Ex {
    match &**e {
        E::Local(y) if *y == x => Rc::new(E::BVar(depth)),
        E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Meta(_) | E::Nat(_) => e.clone(),
        E::App(f, a) => app(close_at(f, x, depth), close_at(a, x, depth)),
        E::Lam(y, t, b) => Rc::new(E::Lam(y.clone(), close_at(t, x, depth), close_at(b, x, depth + 1))),
        E::Pi(y, t, b) => Rc::new(E::Pi(y.clone(), close_at(t, x, depth), close_at(b, x, depth + 1))),
    }
}

/// Does the body of a binder use its variable (is the binder dependent)?
pub fn uses_binder(_b: &Binder, body: &Ex) -> bool {
    has_bvar(body, 0)
}

/// Is `e` the binder's own variable (`e` a binder's body)?
pub fn is_binder_var(_b: &Binder, e: &Ex) -> bool {
    matches!(&**e, E::BVar(0))
}

/// Does `e` mention the variable `k` places out from it?
fn has_bvar(e: &Ex, k: u32) -> bool {
    match &**e {
        E::BVar(i) => *i == k,
        E::App(f, a) => has_bvar(f, k) || has_bvar(a, k),
        E::Lam(_, t, b) | E::Pi(_, t, b) => has_bvar(t, k) || has_bvar(b, k + 1),
        _ => false,
    }
}

/// Does `e` mention a variable bound outside it (it is part of a binder's body, taken out
/// without opening the binder)?
pub fn has_loose_bvars(e: &Ex) -> bool {
    fn go(e: &Ex, depth: u32) -> bool {
        match &**e {
            E::BVar(i) => *i >= depth,
            E::App(f, a) => go(f, depth) || go(a, depth),
            E::Lam(_, t, b) | E::Pi(_, t, b) => go(t, depth) || go(b, depth + 1),
            _ => false,
        }
    }
    go(e, 0)
}

fn subst_local(e: &Ex, x: u32, v: &Ex) -> Ex {
    match &**e {
        E::Local(y) if *y == x => v.clone(),
        E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Meta(_) | E::Nat(_) => e.clone(),
        E::App(f, a) => app(subst_local(f, x, v), subst_local(a, x, v)),
        E::Lam(y, t, b) => Rc::new(E::Lam(y.clone(), subst_local(t, x, v), subst_local(b, x, v))),
        E::Pi(y, t, b) => Rc::new(E::Pi(y.clone(), subst_local(t, x, v), subst_local(b, x, v))),
    }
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
    /// Locals below `scope` it may not mention all the same: binders closed over it after it was
    /// made (see [`Core::lam`]).
    pub excluded: Vec<u32>,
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

/// A mark in the trail of solutions, for [`Core::restore`].
#[derive(Clone, Copy, Debug)]
pub struct Snapshot {
    trail: usize,
    metas: usize,
}

pub struct Core {
    pub env: Environment,
    locals: Vec<LocalInfo>,
    metas: Vec<MetaInfo>,
    /// Every change to a metavariable's solution, with the solution it replaced, so a snapshot is
    /// a mark in this trail and restoring undoes back to it (2026-12-19: copying every solution
    /// at each snapshot made long searches quadratic).
    trail: Vec<(u32, Option<Ex>)>,
    pub implicits: HashMap<Name, Vec<ArgKind>>,
    /// The environment comparisons of numbers stay whole in ([`Core::normalise_arith`]), with the
    /// number of constants it was made from.
    opaque_env: Option<(usize, Rc<Environment>)>,
    /// The environment [`Core::normalise_readable`] computes in, and how many names it was made for.
    readable_env: Option<(usize, Rc<Environment>)>,
    /// The environment folds stay whole in ([`Transparency::FoldsOpaque`]), with the number of
    /// constants it was made from.
    fold_env: Option<(usize, Rc<Environment>)>,
    /// Normal forms already computed (step 5d), keyed on the kernel term with its binders' names
    /// erased (so the same for terms equal up to bound names, step 5e), which environment, and its
    /// size. The value is the kernel normal form; its binders print with the names of the term
    /// that first put it there. Terms with unsolved metavariables are never cached.
    nf_cache: HashMap<(Term, u8, usize), Term>,
    /// How many normal forms the cache answered, and how many it computed.
    pub nf_hits: u64,
    pub nf_misses: u64,
}

/// The most normal forms the cache keeps before it starts again.
const NF_CACHE_LIMIT: usize = 200_000;

/// Which definitions computing at the head unfolds: every one, or every one but the folds of
/// [`FOLD_OPAQUE`] (what the proof search's extended moves read, 2026-12-15). Head computation,
/// type inference and unification take it per call; the plain forms ([`Core::whnf`],
/// [`Core::infer`], [`Core::unify`]) unfold everything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transparency {
    All,
    FoldsOpaque,
    /// The folds of [`FOLD_OPAQUE`] and the comparisons of [`ARITH_OPAQUE`] kept whole (on
    /// anything but numbers): the normal form the extended moves read. At the head, the same as
    /// [`Transparency::FoldsOpaque`] (step 5c).
    ComparisonsAndFoldsOpaque,
}

/// Comparisons of numbers the proof search reads as one comparison, not as their unfolding
/// (2026-12-15): `Nat.le a b` stays `Nat.le a b` in its normal forms unless both are numbers.
pub const ARITH_OPAQUE: &[&str] = &["Nat.le", "Nat.lt", "Nat.ble"];

/// A fold the extended proof search reads as one value, not as its unfolding (2026-12-15):
/// `List.reduce A B z f l` stays whole in its normal forms and heads, and the search takes a step
/// of it only by the prelude's fold facts (`List.reduce-snoc`, `List.reduce-nil`), so a claim stated
/// as a fold over a log is reasoned about one message at a time.
pub const FOLD_OPAQUE: &[&str] = &["List.reduce"];

const LOCAL_PREFIX: &str = "$l";
const META_PREFIX: &str = "?m";

impl Core {
    pub fn new(env: Environment) -> Core {
        Core {
            env,
            locals: Vec::new(),
            metas: Vec::new(),
            trail: Vec::new(),
            implicits: HashMap::new(),
            opaque_env: None,
            readable_env: None,
            fold_env: None,
            nf_cache: HashMap::new(),
            nf_hits: 0,
            nf_misses: 0,
        }
    }

    /// The kernel normal form of `t` (the kernel term of `e`) in `env`, the environment `which`
    /// names (0 all, 1 comparisons and folds whole, 2 folds whole, 3 readable), from the cache
    /// where it can be.
    fn cached_nf(&mut self, t: Term, which: u8, env: Option<&Environment>, e: &Ex) -> Term {
        let quote = |this: &Self, t: &Term| conv::quote(env.unwrap_or(&this.env), 0, &eval(&Env::empty(), t), true);
        if self.has_unsolved(e).is_some() {
            self.nf_misses += 1;
            return quote(self, &t);
        }
        let key = (erase_binder_names(&t), which, self.env.names().len());
        if let Some(q) = self.nf_cache.get(&key) {
            self.nf_hits += 1;
            return q.clone();
        }
        self.nf_misses += 1;
        let q = quote(self, &t);
        if self.nf_cache.len() >= NF_CACHE_LIMIT {
            self.nf_cache.clear();
        }
        self.nf_cache.insert(key, q.clone());
        q
    }

    // ---- Locals and metavariables ------------------------------------------------------

    pub fn fresh_local(&mut self, name: &str, ty: Ex) -> u32 {
        self.locals.push(LocalInfo {
            name: name.to_string(),
            ty,
        });
        u32::try_from(self.locals.len() - 1).expect("more locals than u32: refused rather than wrapped")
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
            scope: u32::try_from(self.locals.len()).expect("more locals than u32: refused rather than wrapped"),
            excluded: Vec::new(),
            what: what.to_string(),
        });
        Rc::new(E::Meta(u32::try_from(self.metas.len() - 1).expect("more metavariables than u32: refused rather than wrapped")))
    }

    pub fn meta_info(&self, id: u32) -> &MetaInfo {
        &self.metas[id as usize]
    }

    /// Where the solutions stand: restoring to it gives every metavariable that existed then the
    /// solution it had then; one made since keeps whatever it has (as when the snapshot copied
    /// the solutions of the metavariables it saw).
    pub fn snapshot(&self) -> Snapshot {
        Snapshot { trail: self.trail.len(), metas: self.metas.len() }
    }

    pub fn restore(&mut self, snap: Snapshot) {
        while self.trail.len() > snap.trail {
            let (m, old) = self.trail.pop().expect("a change after the mark");
            if (m as usize) < snap.metas {
                self.metas[m as usize].solution = old;
            }
        }
    }

    /// Set a metavariable's solution, keeping the one it replaces on the trail.
    fn set_solution(&mut self, m: u32, v: Option<Ex>) {
        let old = std::mem::replace(&mut self.metas[m as usize].solution, v);
        self.trail.push((m, old));
    }

    /// A binder opened: a fresh local named as the binder, of type `dom`, and the body with
    /// that local for the binder's variable.
    pub fn open(&mut self, b: &Binder, dom: &Ex, body: &Ex) -> (u32, Ex) {
        let z = self.fresh_local(b.name(), dom.clone());
        (z, instantiate(b, body, &local(z)))
    }

    /// The name a binder was given (empty where it has none).
    pub fn binder_name_raw(&self, b: &Binder) -> String {
        b.name().to_string()
    }

    /// `body` with the local `x` as the variable of a binder put around it. Solved metavariables
    /// are put in first (a solution may mention `x`); an unsolved one that may yet be solved with
    /// `x` is solved now as a new unknown applied to `x`, so that its later solution reaches the
    /// binder's variable (as Lean's `mkLambdaFVars` does).
    fn close(&mut self, x: u32, body: &Ex) -> Ex {
        let body = self.zonk(body);
        let mut pending = Vec::new();
        self.metas_seeing(&body, x, &mut pending);
        let body = if pending.is_empty() {
            body
        } else {
            for m in pending {
                self.abstract_meta(m, x);
            }
            self.zonk(&body)
        };
        close_at(&body, x, 0)
    }

    /// Unsolved metavariables in `e` whose scope admits the local `x`.
    fn metas_seeing(&self, e: &Ex, x: u32, out: &mut Vec<u32>) {
        match &**e {
            E::Meta(m) => {
                let info = &self.metas[*m as usize];
                if info.solution.is_none() && x < info.scope && !info.excluded.contains(&x) && !out.contains(m) {
                    out.push(*m);
                }
            }
            E::App(f, a) => {
                self.metas_seeing(f, x, out);
                self.metas_seeing(a, x, out);
            }
            E::Lam(_, t, b) | E::Pi(_, t, b) => {
                self.metas_seeing(t, x, out);
                self.metas_seeing(b, x, out);
            }
            _ => {}
        }
    }

    /// `?m := ?n x`, with `?n : (x : X) -> M` a new unknown that cannot see `x`.
    fn abstract_meta(&mut self, m: u32, x: u32) {
        let info = self.metas[m as usize].clone();
        let mty = self.close(x, &info.ty);
        let xty = self.locals[x as usize].ty.clone();
        let nty = Rc::new(E::Pi(Binder(Name::new(&self.locals[x as usize].name)), xty, mty));
        let mut excluded = info.excluded.clone();
        excluded.push(x);
        self.metas.push(MetaInfo { ty: nty, solution: None, scope: info.scope, excluded, what: info.what.clone() });
        let n = Rc::new(E::Meta(u32::try_from(self.metas.len() - 1).expect("more metavariables than u32: refused rather than wrapped")));
        self.set_solution(m, Some(app(n, local(x))));
    }

    /// `fun (x : ty) => body` over the local `x`.
    pub fn lam(&mut self, x: u32, body: Ex) -> Ex {
        let ty = self.zonk(&self.locals[x as usize].ty.clone());
        let body = self.close(x, &body);
        Rc::new(E::Lam(Binder(Name::new(&self.locals[x as usize].name)), ty, body))
    }
    pub fn pi(&mut self, x: u32, body: Ex) -> Ex {
        let ty = self.zonk(&self.locals[x as usize].ty.clone());
        let body = self.close(x, &body);
        Rc::new(E::Pi(Binder(Name::new(&self.locals[x as usize].name)), ty, body))
    }
    pub fn lams(&mut self, xs: &[u32], body: Ex) -> Ex {
        xs.iter().rev().fold(body, |b, x| self.lam(*x, b))
    }
    pub fn pis(&mut self, xs: &[u32], body: Ex) -> Ex {
        xs.iter().rev().fold(body, |b, x| self.pi(*x, b))
    }
    /// `a → b` (b does not mention the binder).
    pub fn arrow(&mut self, a: Ex, b: Ex) -> Ex {
        Rc::new(E::Pi(Binder::named("_"), a, b))
    }

    // ---- Zonking and substitution ------------------------------------------------------

    /// Replace solved metavariables by their solutions, everywhere.
    pub fn zonk(&self, e: &Ex) -> Ex {
        match &**e {
            E::Meta(m) => match &self.metas[*m as usize].solution {
                Some(s) => self.zonk(s),
                None => e.clone(),
            },
            E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Nat(_) => e.clone(),
            E::App(f, a) => app(self.zonk(f), self.zonk(a)),
            E::Lam(x, t, b) => Rc::new(E::Lam(x.clone(), self.zonk(t), self.zonk(b))),
            E::Pi(x, t, b) => Rc::new(E::Pi(x.clone(), self.zonk(t), self.zonk(b))),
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
            E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Nat(_) => None,
            E::App(f, a) => self.has_unsolved(f).or_else(|| self.has_unsolved(a)),
            E::Lam(_, t, b) | E::Pi(_, t, b) => {
                self.has_unsolved(t).or_else(|| self.has_unsolved(b))
            }
        }
    }

    fn occurs(&self, m: u32, e: &Ex) -> bool {
        match &*self.zonk_head(e) {
            E::Meta(n) => *n == m,
            E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Nat(_) => false,
            E::App(f, a) => self.occurs(m, f) || self.occurs(m, a),
            E::Lam(_, t, b) | E::Pi(_, t, b) => self.occurs(m, t) || self.occurs(m, b),
        }
    }

    /// Does `e` mention a local the metavariable `m` may not: one made after it, or one closed
    /// over since?
    fn escapes(&self, e: &Ex, m: u32) -> bool {
        let info = &self.metas[m as usize];
        let (from, excluded) = (info.scope, &info.excluded);
        fn go(core: &Core, e: &Ex, from: u32, excluded: &[u32]) -> bool {
            match &*core.zonk_head(e) {
                E::Local(x) => *x >= from || excluded.contains(x),
                E::Sort(_) | E::Const(..) | E::Meta(_) | E::BVar(_) | E::Nat(_) => false,
                E::App(f, a) => go(core, f, from, excluded) || go(core, a, from, excluded),
                E::Lam(_, t, b) | E::Pi(_, t, b) => go(core, t, from, excluded) || go(core, b, from, excluded),
            }
        }
        go(self, e, from, excluded)
    }

    /// Replace the free local `x` by `v`. Binders bind positions, not locals, so this cannot
    /// capture (step 5e).
    pub fn subst(&self, e: &Ex, x: u32, v: &Ex) -> Ex {
        subst_local(e, x, v)
    }

    /// Replace free locals by terms (used to swap stand-ins for declared constants).
    pub fn replace_locals(&self, e: &Ex, map: &HashMap<u32, Ex>) -> Ex {
        match &**e {
            E::Local(y) => map.get(y).cloned().unwrap_or_else(|| e.clone()),
            E::Sort(_) | E::Const(..) | E::BVar(_) | E::Nat(_) => e.clone(),
            E::Meta(_) => {
                let z = self.zonk_head(e);
                if &z == e {
                    e.clone()
                } else {
                    self.replace_locals(&z, map)
                }
            }
            E::App(f, a) => app(self.replace_locals(f, map), self.replace_locals(a, map)),
            E::Lam(y, t, b) => Rc::new(E::Lam(y.clone(), self.replace_locals(t, map), self.replace_locals(b, map))),
            E::Pi(y, t, b) => Rc::new(E::Pi(y.clone(), self.replace_locals(t, map), self.replace_locals(b, map))),
        }
    }

    /// Replace every occurrence of `target` (up to the names of bound variables) by the local
    /// `x`. `target` has no loose bound variables, so an occurrence under a binder means what
    /// `target` means.
    pub fn abstract_term(&self, e: &Ex, target: &Ex, x: u32) -> Ex {
        abstract_in(e, target, x)
    }

    // ---- Conversion to and from kernel terms ---------------------------------------------

    /// The kernel term for `e`. Free locals and unsolved metavariables become constants that
    /// the environment does not declare: the kernel's evaluator treats them as stuck.
    pub fn to_kernel(&self, e: &Ex) -> Term {
        self.to_kernel_in(&self.zonk(e), 0, &[])
    }

    /// The kernel term for `e`, with the given locals bound outside it (outermost first), as
    /// the parameters of an inductive declaration are.
    pub fn to_kernel_under(&self, e: &Ex, bound: &[u32]) -> Term {
        self.to_kernel_in(&self.zonk(e), 0, bound)
    }

    /// `depth` binders of `e` enclose the part being converted; `outer` are locals bound outside
    /// `e` altogether (outermost first).
    fn to_kernel_in(&self, e: &Ex, depth: u32, outer: &[u32]) -> Term {
        match &**e {
            E::Sort(l) => Term::sort(l.clone()),
            E::Const(n, ls) => Term::constant(n.clone(), ls.clone()),
            E::BVar(i) => Term::var(*i),
            E::Local(x) => match outer.iter().rposition(|y| y == x) {
                Some(pos) => Term::var(depth + u32::try_from(outer.len() - 1 - pos).expect("a de Bruijn index beyond u32: refused rather than wrapped")),
                None => Term::constant(format!("{LOCAL_PREFIX}{x}").as_str(), vec![]),
            },
            E::Meta(m) => Term::constant(format!("{META_PREFIX}{m}").as_str(), vec![]),
            E::Nat(n) => Term::nat_lit(n.clone()),
            E::App(f, a) => Term::app(self.to_kernel_in(f, depth, outer), self.to_kernel_in(a, depth, outer)),
            E::Lam(x, t, b) | E::Pi(x, t, b) => {
                let ty = self.to_kernel_in(t, depth, outer);
                let body = self.to_kernel_in(b, depth + 1, outer);
                let name = self.binder_name(x);
                if matches!(&**e, E::Lam(..)) {
                    Term::lam(name.as_str(), ty, body)
                } else {
                    Term::pi(name.as_str(), ty, body)
                }
            }
        }
    }

    /// The name a binder prints with (`_` where it has none).
    pub fn binder_name(&self, b: &Binder) -> String {
        let n = b.name();
        if n.is_empty() {
            "_".to_string()
        } else {
            n.to_string()
        }
    }

    /// The term for a kernel term: its variables are bound positions, so reading it back makes
    /// no local.
    pub fn from_kernel(&mut self, t: &Term) -> Ex {
        of_kernel(t)
    }
}

fn of_kernel(t: &Term) -> Ex {
    {
        match t.kind() {
            TermKind::Var(i) => Rc::new(E::BVar(*i)),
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
            TermKind::App(f, a) => app(of_kernel(f), of_kernel(a)),
            TermKind::Lam(x, ty, b) | TermKind::Pi(x, ty, b) => {
                let (ty, body) = (of_kernel(ty), of_kernel(b));
                if matches!(t.kind(), TermKind::Lam(..)) {
                    Rc::new(E::Lam(Binder(x.clone()), ty, body))
                } else {
                    Rc::new(E::Pi(Binder(x.clone()), ty, body))
                }
            }
            TermKind::Let(_, _, v, b) => {
                // Not produced by the elaborator; reduce it away.
                instantiate_at(&of_kernel(b), 0, &of_kernel(v))
            }
        }
    }
}

impl Core {

    // ---- Reduction (by the kernel's evaluator) -------------------------------------------

    /// Weak head normal form, and whether anything reduced.
    pub fn whnf_changed(&mut self, e: &Ex) -> (Ex, bool) {
        self.whnf_changed_in(e, Transparency::All)
    }

    fn whnf_changed_in(&mut self, e: &Ex, tr: Transparency) -> (Ex, bool) {
        let t = self.to_kernel(e);
        let q = if tr != Transparency::All {
            let env = self.fold_env();
            let v = conv::whnf(&env, &eval(&Env::empty(), &t));
            conv::quote(&env, 0, &v, false)
        } else {
            let v = conv::whnf(&self.env, &eval(&Env::empty(), &t));
            conv::quote(&self.env, 0, &v, false)
        };
        if q == t {
            (self.zonk(e), false)
        } else {
            (self.from_kernel(&q), true)
        }
    }

    pub fn whnf(&mut self, e: &Ex) -> Ex {
        self.whnf_changed(e).0
    }

    /// Weak head normal form, unfolding as `tr` says.
    pub fn whnf_in(&mut self, e: &Ex, tr: Transparency) -> Ex {
        self.whnf_changed_in(e, tr).0
    }

    /// Full normal form, unfolding every definition but the comparisons of numbers
    /// ([`ARITH_OPAQUE`]) applied to anything but numbers: the form the proof search reads
    /// comparisons in. Defeq to [`Core::normalise`]'s (it only unfolds less).
    /// The environment with the folds of [`FOLD_OPAQUE`] kept whole.
    fn fold_env(&mut self) -> Rc<Environment> {
        let n = self.env.names().len();
        if self.fold_env.as_ref().is_none_or(|(k, _)| *k != n) {
            self.fold_env = Some((n, Rc::new(self.env.with_opaque(FOLD_OPAQUE))));
        }
        self.fold_env.as_ref().unwrap().1.clone()
    }

    pub fn normalise_arith(&mut self, e: &Ex) -> Ex {
        let n = self.env.names().len();
        if self.opaque_env.as_ref().is_none_or(|(k, _)| *k != n) {
            let names: Vec<&str> = ARITH_OPAQUE.iter().chain(FOLD_OPAQUE).copied().collect();
            self.opaque_env = Some((n, Rc::new(self.env.with_opaque(&names))));
        }
        let env = self.opaque_env.as_ref().unwrap().1.clone();
        let t = self.to_kernel(e);
        let q = self.cached_nf(t, 1, Some(&env), e);
        let r = self.from_kernel(&q);
        self.compute_closed_comparisons(&r)
    }

    /// A comparison of two closed numbers, computed.
    fn compute_closed_comparisons(&mut self, e: &Ex) -> Ex {
        let (head, args) = spine(e);
        if let Some(n) = const_name(&head) {
            if ARITH_OPAQUE.contains(&n) && args.len() == 2 {
                let mut free = Vec::new();
                let closed = args.iter().all(|a| {
                    free.clear();
                    crate::core::free_locals_of(a, &mut free);
                    free.is_empty() && !has_loose_bvars(a) && self.has_unsolved(a).is_none()
                });
                if closed {
                    return self.normalise(e);
                }
            }
        }
        match &**e {
            E::App(f, a) => app(self.compute_closed_comparisons(f), self.compute_closed_comparisons(a)),
            E::Lam(x, t, b) => Rc::new(E::Lam(x.clone(), self.compute_closed_comparisons(t), self.compute_closed_comparisons(b))),
            E::Pi(x, t, b) => Rc::new(E::Pi(x.clone(), self.compute_closed_comparisons(t), self.compute_closed_comparisons(b))),
            _ => e.clone(),
        }
    }

    /// Full normal form, unfolding definitions.
    /// The normal form a diagnostic prints (src/diagnose.rs): the prelude's operations on
    /// numbers, truth values and sequences kept whole (`count`, `filter`, `+`, `<=`), so that what
    /// is left reads as the spec wrote it, not as their unfoldings. Defeq to [`Core::normalise`]'s.
    pub fn normalise_readable(&mut self, e: &Ex) -> Ex {
        let n = self.env.names().len();
        if self.readable_env.as_ref().is_none_or(|(k, _)| *k != n) {
            let names: Vec<String> = self
                .env
                .names()
                .iter()
                .map(|x| x.as_str().to_string())
                .filter(|x| x.split_once('.').is_some_and(|(first, _)| matches!(first, "List" | "Nat" | "Int" | "Bool" | "Rat")))
                .collect();
            let names: Vec<&str> = names.iter().map(String::as_str).collect();
            self.readable_env = Some((n, Rc::new(self.env.with_opaque(&names))));
        }
        let env = self.readable_env.as_ref().unwrap().1.clone();
        let t = self.to_kernel(e);
        let q = self.cached_nf(t, 3, Some(&env), e);
        let r = self.from_kernel(&q);
        self.compute_closed_comparisons(&r)
    }

    /// The normal form, unfolding as `tr` says: the one entry point the search reads normal forms
    /// through (step 5c).
    pub fn normalise_in(&mut self, e: &Ex, tr: Transparency) -> Ex {
        match tr {
            Transparency::All => self.normalise(e),
            Transparency::ComparisonsAndFoldsOpaque => self.normalise_arith(e),
            Transparency::FoldsOpaque => {
                let env = self.fold_env();
                let t = self.to_kernel(e);
                let q = self.cached_nf(t, 2, Some(&env), e);
                self.from_kernel(&q)
            }
        }
    }

    pub fn normalise(&mut self, e: &Ex) -> Ex {
        let t = self.to_kernel(e);
        let q = self.cached_nf(t, 0, None, e);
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
        self.infer_in(e, Transparency::All)
    }

    /// The type of `e`, computing heads as `tr` says.
    pub fn infer_in(&mut self, e: &Ex, tr: Transparency) -> Result<Ex, String> {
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
            E::BVar(_) => Err("internal error: a bound variable outside its binder".to_string()),
            E::Meta(m) => Ok(self.metas[*m as usize].ty.clone()),
            E::Nat(_) => Ok(cnst("Nat")),
            E::App(f, a) => {
                let tf = self.infer_in(f, tr)?;
                match &*self.whnf_in(&tf, tr) {
                    E::Pi(x, _, b) => Ok(instantiate(x, b, a)),
                    _ => Err("applied something that is not a function".to_string()),
                }
            }
            E::Lam(x, t, b) => {
                let (z, b) = self.open(x, t, b);
                let tb = self.infer_in(&b, tr)?;
                Ok(self.pi(z, tb))
            }
            E::Pi(x, t, b) => {
                let u = self.sort_of_in(t, tr)?;
                let (_, b) = self.open(x, t, b);
                let v = self.sort_of_in(&b, tr)?;
                Ok(sort(Level::imax(u, v)))
            }
        }
    }

    pub fn sort_of(&mut self, ty: &Ex) -> Result<Level, String> {
        self.sort_of_in(ty, Transparency::All)
    }

    fn sort_of_in(&mut self, ty: &Ex, tr: Transparency) -> Result<Level, String> {
        let s = self.infer_in(ty, tr)?;
        match &*self.whnf_in(&s, tr) {
            E::Sort(l) => Ok(l.clone()),
            _ => Err("expected a type".to_string()),
        }
    }

    pub fn is_prop(&mut self, ty: &Ex) -> bool {
        self.is_prop_in(ty, Transparency::All)
    }

    /// Is `ty` a proposition, computing heads as `tr` says?
    pub fn is_prop_in(&mut self, ty: &Ex, tr: Transparency) -> bool {
        matches!(self.sort_of_in(ty, tr), Ok(l) if l.is_zero().unwrap_or(false))
    }

    // ---- Unification ----------------------------------------------------------------------

    /// Make `a` and `b` definitionally equal by solving metavariables. On failure nothing is
    /// assigned.
    pub fn unify(&mut self, a: &Ex, b: &Ex) -> bool {
        let snap = self.snapshot();
        if self.unify_at(a, b, 0, Transparency::All) {
            true
        } else {
            self.restore(snap);
            false
        }
    }

    /// [`Core::unify`] for two terms in normal form: no unfolding, since neither side can
    /// compute further (the proof search unifies normal forms).
    pub fn unify_normal(&mut self, a: &Ex, b: &Ex) -> bool {
        self.unify_normal_in(a, b, Transparency::All)
    }

    /// [`Core::unify_normal`], computing heads as `tr` says where solving a metavariable checks
    /// its type.
    pub fn unify_normal_in(&mut self, a: &Ex, b: &Ex, tr: Transparency) -> bool {
        let snap = self.snapshot();
        if self.unify_rigid(a, b, tr) {
            true
        } else {
            self.restore(snap);
            false
        }
    }

    fn unify_rigid(&mut self, a: &Ex, b: &Ex, tr: Transparency) -> bool {
        let a = self.zonk_head(a);
        let b = self.zonk_head(b);
        if a == b {
            return true;
        }
        if let E::Meta(m) = &*a {
            return self.assign(*m, &b, tr);
        }
        if let E::Meta(m) = &*b {
            return self.assign(*m, &a, tr);
        }
        if let Some(ok) = self.unify_pattern(&a, &b, tr).or_else(|| self.unify_pattern(&b, &a, tr)) {
            return ok;
        }
        match (&*a, &*b) {
            (E::App(f1, x1), E::App(f2, x2)) => self.unify_rigid(f1, f2, tr) && self.unify_rigid(x1, x2, tr),
            (E::Lam(x, t1, b1), E::Lam(y, t2, b2)) | (E::Pi(x, t1, b1), E::Pi(y, t2, b2)) => {
                if !self.unify_rigid(t1, t2, tr) {
                    return false;
                }
                let (z, b1) = self.open(x, t1, b1);
                let b2 = instantiate(y, b2, &local(z));
                self.unify_rigid(&b1, &b2, tr)
            }
            (E::Sort(u), E::Sort(v)) => u.is_equiv(v).unwrap_or(false),
            (E::Const(n, ls), E::Const(m, ks)) => n == m && ls == ks,
            (E::Local(x), E::Local(y)) => x == y,
            (E::BVar(i), E::BVar(j)) => i == j,
            (E::Nat(m), E::Nat(n)) => m == n,
            _ => false,
        }
    }

    fn assign(&mut self, m: u32, v: &Ex, tr: Transparency) -> bool {
        let v = self.zonk(v);
        if self.occurs(m, &v) {
            return false;
        }
        if self.escapes(&v, m) {
            return false;
        }
        self.set_solution(m, Some(v.clone()));
        // Keep the types in step, which is what solves metavariables in binder types.
        let mty = self.metas[m as usize].ty.clone();
        if let Ok(vty) = self.infer_in(&v, tr) {
            if !self.unify_at(&mty, &vty, 1, tr) {
                self.set_solution(m, None);
                return false;
            }
        }
        true
    }

    fn unify_at(&mut self, a: &Ex, b: &Ex, depth: u32, tr: Transparency) -> bool {
        if depth > 64 {
            return false;
        }
        let a = self.zonk_head(a);
        let b = self.zonk_head(b);
        if a == b {
            return true;
        }
        if let E::Meta(m) = &*a {
            return self.assign(*m, &b, tr);
        }
        if let E::Meta(m) = &*b {
            return self.assign(*m, &a, tr);
        }
        let (za, zb) = (self.zonk(&a), self.zonk(&b));
        if self.has_unsolved(&za).is_none() && self.has_unsolved(&zb).is_none() {
            return self.defeq(&za, &zb);
        }
        // A pattern: an unknown function applied to distinct names bound here (`?R x = t`)
        // is solved by abstracting them (`?R := fun x => t`), as Miller's patterns are.
        if let Some(ok) = self.unify_pattern(&za, &zb, tr).or_else(|| self.unify_pattern(&zb, &za, tr)) {
            return ok;
        }
        let snap = self.snapshot();
        let ok = match (&*za, &*zb) {
            // Structural descent always ends (the terms get smaller); only unfolding, below,
            // counts against the depth.
            (E::App(f1, x1), E::App(f2, x2)) => {
                self.unify_at(f1, f2, depth, tr) && self.unify_at(x1, x2, depth, tr)
            }
            (E::Lam(x, t1, b1), E::Lam(y, t2, b2)) | (E::Pi(x, t1, b1), E::Pi(y, t2, b2)) => {
                if self.unify_at(t1, t2, depth, tr) {
                    let (z, b1) = self.open(x, t1, b1);
                    let b2 = instantiate(y, b2, &local(z));
                    self.unify_at(&b1, &b2, depth, tr)
                } else {
                    false
                }
            }
            (E::Sort(u), E::Sort(v)) => u.is_equiv(v).unwrap_or(false),
            (E::Const(n, ls), E::Const(m, ks)) => n == m && ls == ks,
            (E::Local(x), E::Local(y)) => x == y,
            (E::BVar(i), E::BVar(j)) => i == j,
            (E::Nat(m), E::Nat(n)) => m == n,
            _ => false,
        };
        if ok {
            return true;
        }
        self.restore(snap);
        let (wa, ca) = self.whnf_changed_in(&za, tr);
        let (wb, cb) = self.whnf_changed_in(&zb, tr);
        if ca || cb {
            self.unify_at(&wa, &wb, depth + 1, tr)
        } else {
            false
        }
    }

    /// `?m x1 ... xn = t`, with `?m` unknown and the `xi` distinct locals: `?m := fun xs => t`.
    /// `None` if `a` is not of that shape.
    fn unify_pattern(&mut self, a: &Ex, b: &Ex, tr: Transparency) -> Option<bool> {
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
        if self.assign_pattern(m, &v, tr) {
            Some(true)
        } else {
            self.restore(snap);
            Some(false)
        }
    }

    /// Assign a pattern's solution: the binders it abstracts are its own, so only the locals
    /// free in it count against the unknown's scope.
    fn assign_pattern(&mut self, m: u32, v: &Ex, tr: Transparency) -> bool {
        let v = self.zonk(v);
        if self.occurs(m, &v) {
            return false;
        }
        if self.escapes(&v, m) {
            return false;
        }
        self.set_solution(m, Some(v.clone()));
        let mty = self.metas[m as usize].ty.clone();
        if let Ok(vty) = self.infer_in(&v, tr) {
            if !self.unify_at(&mty, &vty, 1, tr) {
                self.set_solution(m, None);
                return false;
            }
        }
        true
    }
}

/// `t` with every binder named `_`: a cache key the same for terms that differ only in the names
/// of their bound variables.
fn erase_binder_names(t: &Term) -> Term {
    match t.kind() {
        TermKind::App(f, a) => Term::app(erase_binder_names(f), erase_binder_names(a)),
        TermKind::Lam(_, ty, b) => Term::lam("_", erase_binder_names(ty), erase_binder_names(b)),
        TermKind::Pi(_, ty, b) => Term::pi("_", erase_binder_names(ty), erase_binder_names(b)),
        _ => t.clone(),
    }
}

/// `target` replaced by the local `x` in `e`.
fn abstract_in(e: &Ex, target: &Ex, x: u32) -> Ex {
    if e == target {
        return local(x);
    }
    match &**e {
        E::Sort(_) | E::Const(..) | E::Local(_) | E::BVar(_) | E::Meta(_) | E::Nat(_) => e.clone(),
        E::App(f, a) => app(abstract_in(f, target, x), abstract_in(a, target, x)),
        E::Lam(y, t, b) => Rc::new(E::Lam(y.clone(), abstract_in(t, target, x), abstract_in(b, target, x))),
        E::Pi(y, t, b) => Rc::new(E::Pi(y.clone(), abstract_in(t, target, x), abstract_in(b, target, x))),
    }
}

/// Is the local `x` free in `e`?
pub fn mentions_local_pub(e: &Ex, x: u32) -> bool {
    match &**e {
        E::Local(y) => *y == x,
        E::App(f, a) => mentions_local_pub(f, x) || mentions_local_pub(a, x),
        E::Lam(_, t, b) | E::Pi(_, t, b) => mentions_local_pub(t, x) || mentions_local_pub(b, x),
        _ => false,
    }
}

/// The locals free in `e`.
pub fn free_locals_of(e: &Ex, out: &mut Vec<u32>) {
    match &**e {
        E::Local(x) => {
            if !out.contains(x) {
                out.push(*x);
            }
        }
        E::App(f, a) => {
            free_locals_of(f, out);
            free_locals_of(a, out);
        }
        E::Lam(_, t, b) | E::Pi(_, t, b) => {
            free_locals_of(t, out);
            free_locals_of(b, out);
        }
        _ => {}
    }
}
