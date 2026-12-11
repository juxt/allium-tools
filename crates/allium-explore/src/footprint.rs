//! What each step reads and writes, and what each claim reads: the footprints partial-order
//! reduction computes independence from ([`crate::por`]).
//!
//! The footprints are read off the kernel terms the explorer runs, not off the surface spec, so
//! they cannot disagree with what a step does. A step is a case of `fires` or `happens`:
//!
//! ```text
//! Π cfg x1 ... xn s (h1 : guard1) ... (hk : guardk). fires cfg label s (X.after cfg x1 ... s h1 ...)
//! ```
//!
//! and `X.after` unfolds to `State.mk e1 ... em`, one expression per field. A field the step
//! leaves alone is spelled `field s`; any other is written. A function-valued field written at
//! some keys is spelled as the elaborator spells an update (`λ k. if k = K then new else field s
//! k`, as a `Decision.rec` on `T.decide k K`, nested for several keys and arguments; for a
//! proposition, `field s k ∨ k = K` or `field s k ∧ ¬ k = K`), and only those keys are written.
//!
//! A *location* is a field, or one entry of a function-valued field: `balance(a1)`,
//! `position(co1, p1)`. Reads are found wherever the state is projected (`field s k`, through
//! any definition the state is passed to); a key is known where it depends only on the step's
//! arguments (its parameters, hidden choices and the settings), and is then computed for each
//! choice of them in the instance. Everything else is over-approximated: an unknown key is any
//! key, a state passed where it cannot be followed reads every field, and a post-state that is not
//! of the shape above reads and writes every field. Over-approximation can only make steps
//! dependent, never independent, so the reduction stays sound.

use crate::exec::{free_vars, Cid, Code, Data, Entry, Machine, Program, V};
use allium_kernel::{Term, TermKind};
use std::collections::BTreeSet;
use std::rc::Rc;

/// A key computed from the step's arguments: compiled under the binders in scope where it
/// occurs, each of which is an argument (its index) or not needed.
#[derive(Clone, Debug)]
pub struct KeyExpr {
    code: Rc<Code>,
    slots: Rc<[Option<usize>]>,
}

/// A location before the step's arguments are known.
#[derive(Clone, Debug)]
pub struct SymLoc {
    pub field: usize,
    /// One per argument of the field, from the first: a known key, or any (`None`). Fewer keys
    /// than arguments: any value for the rest.
    pub keys: Vec<Option<KeyExpr>>,
}

/// A location in one instance: a field, and the keys known.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Loc {
    pub field: u16,
    pub keys: Vec<Option<Data>>,
}

impl Loc {
    /// Can the two name a common entry?
    pub fn overlaps(&self, o: &Loc) -> bool {
        self.field == o.field && self.keys.iter().zip(&o.keys).all(|(a, b)| a.is_none() || b.is_none() || a == b)
    }
}

/// What one step reads and writes, before its arguments are known.
#[derive(Clone, Debug, Default)]
pub struct StepFootprint {
    /// Per guard condition, what it reads.
    pub hyps: Vec<Vec<SymLoc>>,
    /// What the state after reads (the new values, and keys that depend on the state).
    pub reads: Vec<SymLoc>,
    pub writes: Vec<SymLoc>,
    /// False where the step's shape was not recognised: it reads and writes every field.
    pub exact: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    /// The step's argument with this index (the settings are 0).
    Arg(usize),
    /// The state the step starts from.
    State,
    /// Anything else: a bound variable whose value is not known before the state.
    Local,
    /// The j-th argument of the field being written (a key of an update).
    Key(usize),
}

/// Bound on how deeply definitions are unfolded to follow the state.
const FUEL: u32 = 24;

pub struct Analyser<'a> {
    prog: &'a Program,
    state_mk: Cid,
    /// The parameters of `State.mk` (none, in practice).
    state_params: usize,
    n_fields: usize,
    decision_rec: Option<Cid>,
    not: Option<Cid>,
}

impl<'a> Analyser<'a> {
    pub fn new(prog: &'a Program, state_mk: Cid, n_fields: usize) -> Analyser<'a> {
        let state_params = match &prog.entries[state_mk as usize] {
            Entry::Ctor { nparams, .. } => *nparams,
            _ => 0,
        };
        Analyser { prog, state_mk, state_params, n_fields, decision_rec: prog.id("Decision.rec"), not: prog.id("Not") }
    }

    /// The footprint of a step, from the type of its constructor: `n_args` arguments (the
    /// settings, then its parameters and hidden choices), the state, then `n_hyps` guards.
    pub fn step(&self, ty: &Term, n_args: usize, n_hyps: usize) -> StepFootprint {
        self.try_step(ty, n_args, n_hyps).unwrap_or_else(|| self.everything(n_hyps))
    }

    fn everything(&self, n_hyps: usize) -> StepFootprint {
        let all: Vec<SymLoc> = (0..self.n_fields).map(|field| SymLoc { field, keys: vec![] }).collect();
        StepFootprint { hyps: vec![all.clone(); n_hyps], reads: all.clone(), writes: all, exact: false }
    }

    fn try_step(&self, ty: &Term, n_args: usize, n_hyps: usize) -> Option<StepFootprint> {
        let mut ctx = Vec::new();
        let mut t = ty;
        for i in 0..n_args {
            let TermKind::Pi(_, _, b) = t.kind() else { return None };
            ctx.push(Kind::Arg(i));
            t = b;
        }
        let TermKind::Pi(_, _, b) = t.kind() else { return None };
        ctx.push(Kind::State);
        t = b;
        let mut hyps = Vec::new();
        for _ in 0..n_hyps {
            let TermKind::Pi(_, d, b) = t.kind() else { return None };
            let mut r = Vec::new();
            self.reads(d, &mut ctx, &mut r, FUEL);
            hyps.push(r);
            ctx.push(Kind::Local);
            t = b;
        }
        // `fires cfg label s after`: only the state after matters.
        let (_, args) = spine(t);
        let [_, label, _, post] = args.as_slice() else { return None };
        let mut reads = Vec::new();
        self.reads(label, &mut ctx, &mut reads, FUEL);
        let mut writes = Vec::new();
        self.post(post, &mut ctx, &mut reads, &mut writes, FUEL)?;
        Some(StepFootprint { hyps, reads, writes, exact: true })
    }

    /// What a claim reads: its definition is `λ cfg s. body`.
    pub fn claim(&self, def: &Term) -> Vec<SymLoc> {
        let mut out = Vec::new();
        let TermKind::Lam(_, _, b) = def.kind() else { return self.all() };
        let TermKind::Lam(_, _, body) = b.kind() else { return self.all() };
        let mut ctx = vec![Kind::Arg(0), Kind::State];
        self.reads(body, &mut ctx, &mut out, FUEL);
        out
    }

    fn all(&self) -> Vec<SymLoc> {
        (0..self.n_fields).map(|field| SymLoc { field, keys: vec![] }).collect()
    }

    fn kind(ctx: &[Kind], i: u32) -> Kind {
        ctx[ctx.len() - 1 - i as usize]
    }

    fn is_state(ctx: &[Kind], t: &Term) -> bool {
        matches!(t.kind(), TermKind::Var(i) if Self::kind(ctx, *i) == Kind::State)
    }

    /// A key, where it depends only on the step's arguments.
    fn key(&self, t: &Term, ctx: &[Kind]) -> Option<KeyExpr> {
        let mut free = BTreeSet::new();
        free_vars(t, 0, &mut free);
        if !free.iter().all(|i| matches!(Self::kind(ctx, *i), Kind::Arg(_))) {
            return None;
        }
        let slots = ctx.iter().map(|k| if let Kind::Arg(a) = k { Some(*a) } else { None }).collect();
        Some(KeyExpr { code: self.prog.compile_under(t, ctx.len()), slots })
    }

    /// `t` reads a field of the state: a projection of the state (`State.rec ... s keys`), or
    /// the field's accessor applied to it (`field s keys`). Gives the field and the keys.
    fn state_field<'t>(&self, t: &'t Term, ctx: &[Kind]) -> Option<(usize, Vec<&'t Term>)> {
        if let Some((ctor, at, _, major, rest)) = self.prog.projection(t) {
            if ctor == self.state_mk && Self::is_state(ctx, major) {
                return Some((at.checked_sub(self.state_params)?, rest));
            }
            return None;
        }
        let (head, args) = spine(t);
        let TermKind::Const(n, _) = head.kind() else { return None };
        let c = *self.prog.ids.get(n)?;
        let Entry::Def { term, .. } = &self.prog.entries[c as usize] else { return None };
        let TermKind::Lam(_, _, body) = term.kind() else { return None };
        let first = args.first()?;
        if !Self::is_state(ctx, first) {
            return None;
        }
        let (ctor, at, _, major, rest) = self.prog.projection(body)?;
        if ctor != self.state_mk || !matches!(major.kind(), TermKind::Var(0)) || !rest.is_empty() {
            return None;
        }
        Some((at.checked_sub(self.state_params)?, args[1..].to_vec()))
    }

    fn read_field(&self, field: usize, keys: &[&Term], ctx: &mut Vec<Kind>, out: &mut Vec<SymLoc>, fuel: u32) {
        out.push(SymLoc { field, keys: keys.iter().map(|k| self.key(k, ctx)).collect() });
        for k in keys {
            self.reads(k, ctx, out, fuel);
        }
    }

    /// Every location `t` reads.
    fn reads(&self, t: &Term, ctx: &mut Vec<Kind>, out: &mut Vec<SymLoc>, fuel: u32) {
        if let Some((f, keys)) = self.state_field(t, ctx) {
            self.read_field(f, &keys, ctx, out, fuel);
            return;
        }
        match t.kind() {
            TermKind::Var(i) => {
                if Self::kind(ctx, *i) == Kind::State {
                    out.extend(self.all());
                }
            }
            TermKind::App(..) => {
                let (head, args) = spine(t);
                let passes_state = args.iter().any(|a| Self::is_state(ctx, a));
                if passes_state {
                    if let Some((body, params, extra)) = self.unfold(head, &args, ctx, fuel) {
                        for a in &args {
                            if !Self::is_state(ctx, a) {
                                self.reads(a, ctx, out, fuel);
                            }
                        }
                        let mut inner = params;
                        // The extra arguments may be keys of a field the body projects.
                        if let Some((f, keys)) = self.state_field(body, &inner) {
                            if keys.is_empty() {
                                self.read_field(f, &extra, ctx, out, fuel);
                                return;
                            }
                        }
                        self.reads(body, &mut inner, out, fuel - 1);
                        return;
                    }
                    // A state passed where it cannot be followed: it reads everything.
                    out.extend(self.all());
                }
                if !matches!(head.kind(), TermKind::Const(..)) {
                    self.reads(head, ctx, out, fuel);
                }
                for a in &args {
                    if !Self::is_state(ctx, a) {
                        self.reads(a, ctx, out, fuel);
                    }
                }
            }
            TermKind::Lam(_, _, b) => {
                ctx.push(Kind::Local);
                self.reads(b, ctx, out, fuel);
                ctx.pop();
            }
            TermKind::Pi(_, d, b) => {
                self.reads(d, ctx, out, fuel);
                ctx.push(Kind::Local);
                self.reads(b, ctx, out, fuel);
                ctx.pop();
            }
            TermKind::Let(_, _, v, b) => {
                self.reads(v, ctx, out, fuel);
                ctx.push(Kind::Local);
                self.reads(b, ctx, out, fuel);
                ctx.pop();
            }
            TermKind::Sort(_) | TermKind::Const(..) | TermKind::NatLit(_) => {}
        }
    }

    /// A definition applied to arguments: its body under as many of its parameters as are given
    /// (each with the kind of its argument, where that is a variable), and the arguments beyond.
    #[allow(clippy::type_complexity)]
    fn unfold<'t>(&self, head: &'t Term, args: &[&'t Term], ctx: &[Kind], fuel: u32) -> Option<(&'t Term, Vec<Kind>, Vec<&'t Term>)>
    where
        'a: 't,
    {
        if fuel == 0 {
            return None;
        }
        let TermKind::Const(n, _) = head.kind() else { return None };
        let c = *self.prog.ids.get(n)?;
        let Entry::Def { term, .. } = &self.prog.entries[c as usize] else { return None };
        let mut body: &'t Term = term;
        let mut params = Vec::new();
        for a in args {
            let TermKind::Lam(_, _, b) = body.kind() else { break };
            params.push(match a.kind() {
                TermKind::Var(i) => match Self::kind(ctx, *i) {
                    Kind::Key(_) => Kind::Local,
                    k => k,
                },
                _ => Kind::Local,
            });
            body = b;
        }
        // The state must be one of the parameters taken, or it is not followed.
        let taken = params.len();
        if args[taken..].iter().any(|a| Self::is_state(ctx, a)) {
            return None;
        }
        Some((body, params, args[taken..].to_vec()))
    }

    /// The fields the state after writes, and what their new values read. `None` where the shape
    /// is not recognised.
    fn post(&self, t: &Term, ctx: &mut Vec<Kind>, reads: &mut Vec<SymLoc>, writes: &mut Vec<SymLoc>, fuel: u32) -> Option<()> {
        let (head, args) = spine(t);
        let TermKind::Const(n, _) = head.kind() else { return None };
        let c = *self.prog.ids.get(n)?;
        if c == self.state_mk {
            let fields = &args[self.state_params..];
            if fields.len() != self.n_fields {
                return None;
            }
            for (i, e) in fields.iter().enumerate() {
                if matches!(self.state_field(e, ctx), Some((f, keys)) if f == i && keys.is_empty()) {
                    continue;
                }
                self.field_write(i, e, ctx, reads, writes);
            }
            return Some(());
        }
        let (body, mut params, extra) = self.unfold(head, &args, ctx, fuel)?;
        if !extra.is_empty() {
            return None;
        }
        for a in &args {
            if !matches!(a.kind(), TermKind::Var(_)) {
                self.reads(a, ctx, reads, fuel);
            }
        }
        self.post(body, &mut params, reads, writes, fuel - 1)
    }

    fn field_write(&self, field: usize, e: &Term, ctx: &mut Vec<Kind>, reads: &mut Vec<SymLoc>, writes: &mut Vec<SymLoc>) {
        let mut body = e;
        let mut q = 0;
        while let TermKind::Lam(_, _, b) = body.kind() {
            ctx.push(Kind::Key(q));
            q += 1;
            body = b;
        }
        let mut fixed = vec![None; q];
        self.update(field, body, ctx, &mut fixed, reads, writes);
        ctx.truncate(ctx.len() - q);
    }

    /// Which entries of `field` an update writes, given the keys already fixed by the decisions
    /// around it.
    fn update(&self, field: usize, t: &Term, ctx: &mut Vec<Kind>, fixed: &mut Vec<Option<KeyExpr>>, reads: &mut Vec<SymLoc>, writes: &mut Vec<SymLoc>) {
        let q = fixed.len();
        // The entry as it was: nothing written.
        if self.copies(field, t, ctx, q) {
            return;
        }
        let (head, args) = spine(t);
        // `if k_j = K then yes else no`.
        if let (TermKind::Const(n, _), [_, _, yes, no, dec]) = (head.kind(), args.as_slice()) {
            if self.prog.ids.get(n).copied() == self.decision_rec {
                if let (Some((j, key_t)), TermKind::Lam(_, _, yb), TermKind::Lam(_, _, nb)) = (self.decides_key(dec, ctx), yes.kind(), no.kind()) {
                    self.reads(key_t, ctx, reads, FUEL);
                    let k = self.key(key_t, ctx);
                    ctx.push(Kind::Local);
                    let saved = fixed[j].clone();
                    if k.is_some() {
                        fixed[j] = k;
                    }
                    self.update(field, yb, ctx, fixed, reads, writes);
                    fixed[j] = saved;
                    self.update(field, nb, ctx, fixed, reads, writes);
                    ctx.pop();
                    return;
                }
            }
        }
        // `(λ k'. body) k`: the same key under another name.
        if let (TermKind::Lam(_, _, b), [a]) = (head.kind(), args.as_slice()) {
            if let TermKind::Var(i) = a.kind() {
                if let k @ Kind::Key(_) = Self::kind(ctx, *i) {
                    ctx.push(k);
                    self.update(field, b, ctx, fixed, reads, writes);
                    ctx.pop();
                    return;
                }
            }
        }
        // A proposition: `field s k ∨ k = K` sets one entry, `field s k ∧ ¬ k = K` clears one.
        if q == 1 {
            if let (TermKind::Const(n, _), [a, b]) = (head.kind(), args.as_slice()) {
                let c = self.prog.ids.get(n).copied();
                let cond = if c == Some(self.prog.or) {
                    Some(*b)
                } else if c == Some(self.prog.and) {
                    let (h, xs) = spine(b);
                    match (h.kind(), xs.as_slice()) {
                        (TermKind::Const(m, _), [x]) if self.prog.ids.get(m).copied() == self.not => Some(*x),
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(cond) = cond {
                    if self.copies(field, a, ctx, 1) {
                        if let Some(key_t) = self.equates_key(cond, ctx, 0) {
                            self.reads(key_t, ctx, reads, FUEL);
                            writes.push(SymLoc { field, keys: vec![self.key(key_t, ctx)] });
                            return;
                        }
                    }
                }
            }
        }
        // A new value for the entries fixed so far.
        writes.push(SymLoc { field, keys: fixed.clone() });
        self.reads(t, ctx, reads, FUEL);
    }

    /// Is `t` the entry of `field` at the keys being written (`field s k1 ... kq`)?
    fn copies(&self, field: usize, t: &Term, ctx: &[Kind], q: usize) -> bool {
        match self.state_field(t, ctx) {
            Some((f, keys)) if f == field && keys.len() == q => {
                keys.iter().enumerate().all(|(j, k)| matches!(k.kind(), TermKind::Var(i) if Self::kind(ctx, *i) == Kind::Key(j)))
            }
            _ => false,
        }
    }

    /// `T.decide k_j K` (or `T.decide K k_j`): the key position and `K`.
    fn decides_key<'t>(&self, dec: &'t Term, ctx: &[Kind]) -> Option<(usize, &'t Term)> {
        let (head, args) = spine(dec);
        let TermKind::Const(n, _) = head.kind() else { return None };
        if !n.as_str().ends_with(".decide") {
            return None;
        }
        let [x, y] = args.as_slice() else { return None };
        let key_of = |t: &Term| match t.kind() {
            TermKind::Var(i) => match Self::kind(ctx, *i) {
                Kind::Key(j) => Some(j),
                _ => None,
            },
            _ => None,
        };
        match (key_of(x), key_of(y)) {
            (Some(j), None) => Some((j, *y)),
            (None, Some(j)) => Some((j, *x)),
            _ => None,
        }
    }

    /// `Eq T k_j K` (either way round): `K`.
    fn equates_key<'t>(&self, t: &'t Term, ctx: &[Kind], j: usize) -> Option<&'t Term> {
        let (head, args) = spine(t);
        let TermKind::Const(n, _) = head.kind() else { return None };
        if self.prog.ids.get(n).copied() != Some(self.prog.eq) {
            return None;
        }
        let [_, x, y] = args.as_slice() else { return None };
        let is_key = |t: &Term| matches!(t.kind(), TermKind::Var(i) if Self::kind(ctx, *i) == Kind::Key(j));
        match (is_key(x), is_key(y)) {
            (true, false) => Some(*y),
            (false, true) => Some(*x),
            _ => None,
        }
    }
}

/// `f a1 ... an` as `f` and its arguments.
fn spine(t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    let mut head = t;
    while let TermKind::App(f, a) = head.kind() {
        args.push(a);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// The locations, for one choice of the step's arguments (`args[0]` is the settings). A key
/// that cannot be computed is any key.
pub fn concrete(mach: &mut Machine, locs: &[SymLoc], args: &[V]) -> Vec<Loc> {
    let mut out: Vec<Loc> = Vec::with_capacity(locs.len());
    for l in locs {
        let keys = l
            .keys
            .iter()
            .map(|k| {
                let k = k.as_ref()?;
                let frame: Vec<V> = k.slots.iter().map(|s| s.and_then(|a| args.get(a).cloned()).unwrap_or_else(|| V::stuck("not an argument"))).collect();
                let v = mach.eval_in(&k.code, &frame);
                mach.to_data_untyped(&v).ok()
            })
            .collect::<Vec<_>>();
        // Trailing unknown keys say nothing more than fewer keys.
        let mut keys = keys;
        while keys.last().is_some_and(|k| k.is_none()) {
            keys.pop();
        }
        let loc = Loc { field: l.field as u16, keys };
        if !out.contains(&loc) {
            out.push(loc);
        }
    }
    out
}

/// Do two sets of locations overlap?
pub fn overlap(a: &[Loc], b: &[Loc]) -> bool {
    a.iter().any(|x| b.iter().any(|y| x.overlaps(y)))
}
