//! The executable reading of kernel terms.
//!
//! The explorer runs the definitions the kernel checked, not a second spelling of the spec.
//! Kernel terms (definitions, the constructor types of the transition relations, the ι rules the
//! kernel generated for every recursor) are compiled once into [`Code`] and evaluated over a
//! finite instance by a call-by-value machine:
//!
//! * a definition unfolds to its value (δ); a recursor applied to a constructor takes the
//!   kernel's own ι rule; numbers are `Nat.zero`/`Nat.succ` kept as machine integers;
//! * an axiom gets the instance's interpretation: an open type is a finite carrier, a given is
//!   a finite table, a `where` refinement is a proof (the instance was chosen to satisfy it),
//!   and `T.decide` decides equality of two finite values;
//! * proofs carry no information and evaluate to [`V::Proof`]. A recursor on a proof fires
//!   only where the kernel's elimination rule makes the result independent of the proof
//!   (a syntactic subsingleton), and gives a proof where the family eliminates only into
//!   propositions;
//! * a proposition evaluates to a type; [`Machine::decide`] turns it into a truth value:
//!   `True`, `False`, equality of finite values, the connectives, `Exists` and `Π` over a
//!   finite carrier enumerated, and `Π` over a proposition read as implication.
//!
//! Where a term cannot be run (a quantifier over every number, a value the instance does not
//! interpret), evaluation yields [`V::Stuck`] with the reason, and every caller reports it.
//! Nothing is guessed.

use allium_kernel::env::ConstantKind;
use allium_kernel::{Environment, Name, Term, TermKind};
use std::cell::OnceCell;
use std::collections::HashMap;
use std::rc::Rc;

/// A constant's index in the program.
pub type Cid = u32;

/// A compiled kernel term. Binder types of λ are dropped (never needed to run); Π keeps its
/// domain (quantifiers enumerate it).
#[derive(Debug)]
pub enum Code {
    Var(u32),
    Const(Cid),
    App(Rc<Code>, Rc<Code>),
    Lam(Rc<Code>),
    Pi(Rc<Code>, Rc<Code>),
    /// `true` for `Prop`.
    Sort(bool),
    Let(Rc<Code>, Rc<Code>),
}

#[derive(Debug)]
pub enum Entry {
    Def { term: Term, code: OnceCell<Rc<Code>> },
    Ind { is_prop: bool, nparams: usize, ctors: Vec<Cid>, ty: Term },
    Ctor { ind: Cid, nparams: usize, nfields: usize, ty: Term },
    Rec { ind: Cid, major: usize, nparams: usize, nminors: usize, prop_only: bool, rules: Vec<(usize, Term)>, code: OnceCell<Vec<Rc<Code>>> },
    Axiom { ty: Term },
}

/// Every constant of a kernel environment, compiled on demand.
pub struct Program {
    pub names: Vec<Name>,
    pub ids: HashMap<Name, Cid>,
    pub entries: Vec<Entry>,
    pub nat: Cid,
    pub nat_zero: Cid,
    pub nat_succ: Cid,
    pub true_: Cid,
    pub false_: Cid,
    pub eq: Cid,
    pub and: Cid,
    pub or: Cid,
    pub exists: Cid,
    pub dec_yes: Cid,
    pub dec_no: Cid,
    /// `finite-sum`: a sum over a finite carrier, computed (an axiom to the kernel).
    pub finite_sum: Option<Cid>,
}

impl Program {
    pub fn new(env: &Environment) -> Program {
        let mut ids = HashMap::new();
        let mut names = Vec::new();
        for n in env.names() {
            ids.insert(n.clone(), names.len() as Cid);
            names.push(n.clone());
        }
        let mut entries = Vec::new();
        for n in &names {
            let info = env.get(n).expect("a listed name is declared");
            let e = match &info.kind {
                ConstantKind::Definition { value, .. } => Entry::Def { term: value.clone(), code: OnceCell::new() },
                ConstantKind::Inductive(iv) => Entry::Ind {
                    is_prop: iv.sort.is_zero().unwrap_or(false),
                    nparams: iv.nparams,
                    ctors: iv.ctors.iter().map(|c| ids[c]).collect(),
                    ty: info.ty.clone(),
                },
                ConstantKind::Constructor { inductive, nparams, nfields, .. } => Entry::Ctor {
                    ind: ids[inductive],
                    nparams: *nparams,
                    nfields: *nfields,
                    ty: info.ty.clone(),
                },
                ConstantKind::Recursor(r) => Entry::Rec {
                    ind: ids[&r.inductive],
                    major: r.major_index(),
                    nparams: r.nparams,
                    nminors: r.rules.len(),
                    prop_only: r.prop_only.is_some(),
                    rules: r.rules.iter().map(|x| (x.nfields, x.rhs.clone())).collect(),
                    code: OnceCell::new(),
                },
                ConstantKind::Axiom => Entry::Axiom { ty: info.ty.clone() },
            };
            entries.push(e);
        }
        let id = |s: &str| ids[&Name::new(s)];
        Program {
            nat: id("Nat"),
            nat_zero: id("Nat.zero"),
            nat_succ: id("Nat.succ"),
            true_: id("True"),
            false_: id("False"),
            eq: id("Eq"),
            and: id("And"),
            or: id("Or"),
            exists: id("Exists"),
            dec_yes: id("yes"),
            dec_no: id("no"),
            finite_sum: ids.get(&Name::new("finite-sum")).copied(),
            names,
            ids,
            entries,
        }
    }

    pub fn id(&self, name: &str) -> Option<Cid> {
        self.ids.get(&Name::new(name)).copied()
    }

    pub fn name(&self, c: Cid) -> &str {
        self.names[c as usize].as_str()
    }

    pub fn compile(&self, t: &Term) -> Rc<Code> {
        Rc::new(match t.kind() {
            TermKind::Var(i) => Code::Var(*i),
            TermKind::Sort(l) => Code::Sort(l.is_zero().unwrap_or(false)),
            TermKind::Const(n, _) => Code::Const(*self.ids.get(n).unwrap_or_else(|| {
                panic!("a checked term names an undeclared constant `{n}`")
            })),
            TermKind::App(f, a) => Code::App(self.compile(f), self.compile(a)),
            TermKind::Lam(_, _, b) => Code::Lam(self.compile(b)),
            TermKind::Pi(_, d, b) => Code::Pi(self.compile(d), self.compile(b)),
            TermKind::Let(_, _, v, b) => Code::Let(self.compile(v), self.compile(b)),
        })
    }

    fn def_code(&self, c: Cid) -> Option<Rc<Code>> {
        match &self.entries[c as usize] {
            Entry::Def { term, code } => Some(code.get_or_init(|| self.compile(term)).clone()),
            _ => None,
        }
    }

    /// The compiled type of a constant (for constructors, inductive types and axioms).
    pub fn type_code(&self, c: Cid) -> Option<Rc<Code>> {
        match &self.entries[c as usize] {
            Entry::Ind { ty, .. } | Entry::Ctor { ty, .. } | Entry::Axiom { ty } => Some(self.compile(ty)),
            _ => None,
        }
    }
}

/// A persistent evaluation environment (index 0 is the innermost binder).
#[derive(Clone, Default)]
pub struct Env(Option<Rc<(V, Env)>>);

impl Env {
    pub fn push(&self, v: V) -> Env {
        Env(Some(Rc::new((v, self.clone()))))
    }

    fn lookup(&self, mut i: u32) -> V {
        let mut e = self;
        loop {
            match &e.0 {
                None => return V::stuck("a variable out of scope (an explorer bug)"),
                Some(n) => {
                    if i == 0 {
                        return n.0.clone();
                    }
                    i -= 1;
                    e = &n.1;
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct Clo {
    pub env: Env,
    pub body: Rc<Code>,
}

/// A finite function: sorted keys and their values.
pub struct Table {
    pub keys: Vec<Data>,
    pub vals: Vec<V>,
}

/// Values of the machine.
#[derive(Clone)]
pub enum V {
    /// `Prop` (true) or a type universe.
    Sort(bool),
    Pi(Rc<V>, Clo),
    Lam(Clo),
    Nat(u64),
    /// An open type, interpreted as a finite carrier.
    Carrier(u16),
    /// The i-th element of a carrier.
    Elem(u16, u32),
    /// A type former, constructor, recursor or uninterpreted axiom applied to a spine.
    Head(Cid, Rc<Vec<V>>),
    Table(Rc<Table>),
    Proof,
    Stuck(Rc<str>),
}

impl V {
    pub fn stuck(why: &str) -> V {
        V::Stuck(Rc::from(why))
    }

    fn head(c: Cid) -> V {
        V::Head(c, Rc::new(Vec::new()))
    }
}

/// A value in normal form, comparable and hashable: what states and instances are made of.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Data {
    Truth(bool),
    Nat(u64),
    Elem(u16, u32),
    Ctor(Cid, Vec<Data>),
    /// A finite function, as an association list sorted by key.
    Fun(Vec<(Data, Data)>),
    Proof,
}

pub type R<T> = Result<T, String>;

/// How to treat numbers when a type is enumerated.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    /// A quantifier in a claim or guard: it must be finite; numbers are refused.
    Quantifier,
    /// A value an instance or a step chooses: numbers range over `0..=nat_bound`.
    Choice,
}

/// The evaluator, with one instance's interpretation of the axioms.
pub struct Machine<'p> {
    pub prog: &'p Program,
    /// Per constant: the instance's interpretation of an axiom.
    pub axioms: Vec<Option<V>>,
    /// Axioms read as equality decisions (`T.decide`).
    pub deciders: Vec<bool>,
    defs: Vec<Option<V>>,
    pub nat_bound: u64,
    /// The sizes of the current instance's carriers.
    pub carrier_sizes: Vec<u32>,
}

impl<'p> Machine<'p> {
    pub fn new(prog: &'p Program, nat_bound: u64) -> Machine<'p> {
        let n = prog.entries.len();
        Machine { prog, axioms: vec![None; n], deciders: vec![false; n], defs: vec![None; n], nat_bound, carrier_sizes: Vec::new() }
    }

    /// Forget every definition's value (they may depend on the instance's axioms).
    pub fn reset_definitions(&mut self) {
        for d in &mut self.defs {
            *d = None;
        }
    }

    pub fn eval(&mut self, c: &Rc<Code>, env: &Env) -> V {
        match &**c {
            Code::Var(i) => env.lookup(*i),
            Code::Const(k) => self.constant(*k),
            Code::App(f, a) => {
                let fv = self.eval(f, env);
                let av = self.eval(a, env);
                self.apply(fv, av)
            }
            Code::Lam(b) => V::Lam(Clo { env: env.clone(), body: b.clone() }),
            Code::Pi(d, b) => {
                let dv = self.eval(d, env);
                V::Pi(Rc::new(dv), Clo { env: env.clone(), body: b.clone() })
            }
            Code::Sort(p) => V::Sort(*p),
            Code::Let(v, b) => {
                let x = self.eval(v, env);
                self.eval(b, &env.push(x))
            }
        }
    }

    /// The value of a constant by name (a definition, a type former, ...).
    pub fn named(&mut self, name: &str) -> V {
        match self.prog.id(name) {
            Some(c) => self.constant(c),
            None => V::stuck(&format!("`{name}` is not declared")),
        }
    }

    pub fn constant(&mut self, k: Cid) -> V {
        let prog = self.prog;
        match &prog.entries[k as usize] {
            Entry::Def { .. } => {
                if let Some(v) = &self.defs[k as usize] {
                    return v.clone();
                }
                let code = prog.def_code(k).unwrap();
                let v = self.eval(&code, &Env::default());
                self.defs[k as usize] = Some(v.clone());
                v
            }
            Entry::Ctor { .. } if k == prog.nat_zero => V::Nat(0),
            Entry::Ind { .. } | Entry::Ctor { .. } | Entry::Rec { .. } => V::head(k),
            Entry::Axiom { .. } => {
                if self.deciders[k as usize] || Some(k) == prog.finite_sum {
                    return V::head(k);
                }
                match &self.axioms[k as usize] {
                    Some(v) => v.clone(),
                    None => V::stuck(&format!("the instance gives no value for `{}`", prog.name(k))),
                }
            }
        }
    }

    pub fn apply(&mut self, f: V, a: V) -> V {
        match f {
            V::Lam(c) => self.eval(&c.body, &c.env.push(a)),
            V::Head(k, spine) => {
                let prog = self.prog;
                if k == prog.nat_succ && spine.is_empty() {
                    if let V::Nat(n) = a {
                        return V::Nat(n + 1);
                    }
                }
                let mut sp = Rc::unwrap_or_clone(spine);
                sp.push(a);
                match &prog.entries[k as usize] {
                    Entry::Rec { major, .. } if sp.len() == major + 1 => match self.iota(k, &sp) {
                        Some(v) => v,
                        None => V::Head(k, Rc::new(sp)),
                    },
                    Entry::Axiom { .. } if Some(k) == prog.finite_sum && sp.len() == 2 => {
                        // The sum over every element of a finite carrier.
                        let xs = match self.values_of(&sp[0], Purpose::Quantifier) {
                            Ok(xs) => xs,
                            Err(e) => return V::Stuck(Rc::from(e.as_str())),
                        };
                        let mut total = 0u64;
                        for x in xs {
                            match self.apply(sp[1].clone(), x) {
                                V::Nat(n) => total += n,
                                V::Stuck(r) => return V::Stuck(r),
                                _ => return V::stuck("a sum of something that is not a number"),
                            }
                        }
                        V::Nat(total)
                    }
                    Entry::Axiom { .. } if self.deciders[k as usize] && sp.len() == 2 => {
                        match self.equal(&sp[0], &sp[1]) {
                            Ok(true) => V::Head(prog.dec_yes, Rc::new(vec![V::Proof, V::Proof])),
                            Ok(false) => V::Head(prog.dec_no, Rc::new(vec![V::Proof, V::Proof])),
                            Err(e) => V::Stuck(Rc::from(e.as_str())),
                        }
                    }
                    _ => V::Head(k, Rc::new(sp)),
                }
            }
            V::Table(t) => match self.to_data_untyped(&a) {
                Ok(d) => match t.keys.binary_search(&d) {
                    Ok(i) => t.vals[i].clone(),
                    Err(_) => V::stuck("a finite function applied outside its domain"),
                },
                Err(e) => V::Stuck(Rc::from(e.as_str())),
            },
            V::Proof => V::Proof,
            s @ V::Stuck(_) => s,
            _ => V::stuck("a value that is not a function was applied (an explorer bug)"),
        }
    }

    /// ι, with the kernel's own rule for the constructor the major premise is built from.
    fn iota(&mut self, rec: Cid, spine: &[V]) -> Option<V> {
        let prog = self.prog;
        let Entry::Rec { ind, major, nparams, nminors, prop_only, rules, code } = &prog.entries[rec as usize] else {
            return None;
        };
        let codes = code.get_or_init(|| rules.iter().map(|(_, t)| prog.compile(t)).collect());
        let (index, fields): (usize, Vec<V>) = match &spine[*major] {
            V::Nat(0) if *ind == prog.nat => (0, vec![]),
            V::Nat(n) if *ind == prog.nat => (1, vec![V::Nat(n - 1)]),
            V::Head(c, sp) => match &prog.entries[*c as usize] {
                Entry::Ctor { ind: ci, nparams: np, nfields, .. }
                    if ci == ind && sp.len() == np + nfields =>
                {
                    let Entry::Ind { ctors, .. } = &prog.entries[*ind as usize] else { return None };
                    let index = ctors.iter().position(|x| x == c)?;
                    (index, sp[*np..].to_vec())
                }
                _ => return None,
            },
            V::Proof => {
                if *prop_only {
                    // The family eliminates only into propositions: the result is a proof.
                    return Some(V::Proof);
                }
                if rules.len() != 1 {
                    // `False`: no constructor, so this case is unreachable in a consistent run.
                    return Some(V::stuck("a case the guard rules out was reached"));
                }
                // A syntactic subsingleton: the result does not depend on which proof.
                (0, vec![V::Proof; rules[0].0])
            }
            V::Stuck(r) => return Some(V::Stuck(r.clone())),
            _ => return None,
        };
        let mut env = Env::default().push(V::head(rec));
        for v in &spine[..nparams + 1 + nminors] {
            env = env.push(v.clone());
        }
        for v in fields {
            env = env.push(v);
        }
        let mut out = self.eval(&codes[index], &env);
        for a in &spine[major + 1..] {
            out = self.apply(out, a.clone());
        }
        Some(out)
    }

    pub fn inst(&mut self, c: &Clo, a: V) -> V {
        self.eval(&c.body, &c.env.push(a))
    }

    // ---- Propositions ------------------------------------------------------------------

    /// Is this type a proposition?
    pub fn is_prop(&mut self, ty: &V) -> R<bool> {
        match ty {
            V::Head(c, _) => match &self.prog.entries[*c as usize] {
                Entry::Ind { is_prop, .. } => Ok(*is_prop),
                _ => Err(format!("`{}` is not a type", self.prog.name(*c))),
            },
            V::Pi(_, clo) => {
                let body = self.inst(clo, V::stuck("probe"));
                self.is_prop(&body)
            }
            V::Sort(_) | V::Carrier(_) => Ok(false),
            V::Stuck(r) => Err(r.to_string()),
            _ => Err("a value where a type was expected (an explorer bug)".into()),
        }
    }

    /// The truth value of a proposition.
    pub fn decide(&mut self, p: &V) -> R<bool> {
        let prog = self.prog;
        match p {
            V::Head(c, sp) => {
                let c = *c;
                if c == prog.true_ {
                    Ok(true)
                } else if c == prog.false_ {
                    Ok(false)
                } else if c == prog.eq && sp.len() == 3 {
                    self.equal(&sp[1], &sp[2])
                } else if c == prog.and && sp.len() == 2 {
                    Ok(self.decide(&sp[0])? && self.decide(&sp[1])?)
                } else if c == prog.or && sp.len() == 2 {
                    Ok(self.decide(&sp[0])? || self.decide(&sp[1])?)
                } else if c == prog.exists && sp.len() == 2 {
                    for x in self.values_of(&sp[0], Purpose::Quantifier)? {
                        let px = self.apply(sp[1].clone(), x);
                        if self.decide(&px)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                } else {
                    Err(format!("cannot decide a statement about `{}`", prog.name(c)))
                }
            }
            V::Pi(dom, clo) => {
                if self.is_prop(dom)? {
                    if !self.decide(dom)? {
                        return Ok(true);
                    }
                    let body = self.inst(clo, V::Proof);
                    self.decide(&body)
                } else {
                    for x in self.values_of(dom, Purpose::Quantifier)? {
                        let body = self.inst(clo, x);
                        if !self.decide(&body)? {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
            }
            V::Stuck(r) => Err(r.to_string()),
            _ => Err("a value where a statement was expected (an explorer bug)".into()),
        }
    }

    /// Equality of two finite values.
    pub fn equal(&mut self, a: &V, b: &V) -> R<bool> {
        Ok(self.to_data_untyped(a)? == self.to_data_untyped(b)?)
    }

    // ---- Enumeration -------------------------------------------------------------------

    /// Every value of a type within the instance (and, for choices, within the number bound).
    pub fn values_of(&mut self, ty: &V, purpose: Purpose) -> R<Vec<V>> {
        let prog = self.prog;
        match ty {
            V::Carrier(c) => {
                let n = self.carrier_size(*c);
                Ok((0..n).map(|i| V::Elem(*c, i)).collect())
            }
            V::Sort(true) => Ok(vec![V::head(prog.true_), V::head(prog.false_)]),
            V::Head(k, params) if *k == prog.nat => {
                let _ = params;
                match purpose {
                    Purpose::Quantifier => Err("it quantifies over every number, which no finite scope covers".into()),
                    Purpose::Choice => Ok((0..=self.nat_bound).map(V::Nat).collect()),
                }
            }
            V::Head(k, params) => {
                let (is_prop, nparams, ctors) = match &prog.entries[*k as usize] {
                    Entry::Ind { is_prop, nparams, ctors, .. } => (*is_prop, *nparams, ctors.clone()),
                    _ => return Err(format!("cannot list the values of `{}`", prog.name(*k))),
                };
                if is_prop {
                    // A proposition: one proof if it holds, none otherwise.
                    return Ok(if self.decide(ty)? { vec![V::Proof] } else { vec![] });
                }
                if params.len() != nparams {
                    return Err(format!("cannot list the values of `{}`", prog.name(*k)));
                }
                let mut out = Vec::new();
                for c in ctors {
                    let code = prog.type_code(c).unwrap();
                    let mut cty = self.eval(&code, &Env::default());
                    for p in params.iter() {
                        let V::Pi(_, clo) = cty else { return Err("a constructor's parameters (an explorer bug)".into()) };
                        cty = self.inst(&clo, p.clone());
                    }
                    let mut partial = vec![(params.as_ref().clone(), cty)];
                    loop {
                        let mut next = Vec::new();
                        let mut done = true;
                        for (args, t) in partial {
                            match t {
                                V::Pi(dom, clo) => {
                                    done = false;
                                    if let V::Head(dk, _) = &*dom {
                                        if dk == k {
                                            return Err(format!("`{}` is recursive; its values cannot be listed", prog.name(*k)));
                                        }
                                    }
                                    for x in self.values_of(&dom, purpose)? {
                                        let mut a2 = args.clone();
                                        a2.push(x.clone());
                                        let t2 = self.inst(&clo, x);
                                        next.push((a2, t2));
                                    }
                                }
                                other => next.push((args, other)),
                            }
                        }
                        partial = next;
                        if done {
                            break;
                        }
                    }
                    for (args, _) in partial {
                        out.push(V::Head(c, Rc::new(args)));
                    }
                }
                Ok(out)
            }
            V::Pi(dom, clo) => {
                if self.is_prop(ty)? {
                    return Ok(if self.decide(ty)? { vec![V::Proof] } else { vec![] });
                }
                // Every function from a finite domain.
                let keys = self.values_of(dom, purpose)?;
                let mut kd = Vec::new();
                let mut choices = Vec::new();
                for k in &keys {
                    kd.push(self.to_data_untyped(k)?);
                    let cod = self.inst(clo, k.clone());
                    choices.push(self.values_of(&cod, purpose)?);
                }
                let mut order: Vec<usize> = (0..keys.len()).collect();
                order.sort_by(|a, b| kd[*a].cmp(&kd[*b]));
                let mut out = Vec::new();
                let mut idx = vec![0usize; keys.len()];
                if choices.iter().any(|c| c.is_empty()) {
                    return Ok(out);
                }
                loop {
                    let t = Table {
                        keys: order.iter().map(|i| kd[*i].clone()).collect(),
                        vals: order.iter().map(|i| choices[*i][idx[*i]].clone()).collect(),
                    };
                    out.push(V::Table(Rc::new(t)));
                    let mut j = 0;
                    loop {
                        if j == keys.len() {
                            return Ok(out);
                        }
                        idx[j] += 1;
                        if idx[j] < choices[j].len() {
                            break;
                        }
                        idx[j] = 0;
                        j += 1;
                    }
                }
            }
            V::Stuck(r) => Err(r.to_string()),
            _ => Err("cannot list the values of this type".into()),
        }
    }

    fn carrier_size(&self, c: u16) -> u32 {
        self.carrier_sizes.get(c as usize).copied().unwrap_or(0)
    }

    // ---- Normal forms ------------------------------------------------------------------

    /// A value in normal form, given its type (needed for propositions and functions).
    pub fn to_data(&mut self, v: &V, ty: &V) -> R<Data> {
        match ty {
            V::Sort(true) => Ok(Data::Truth(self.decide(v)?)),
            V::Pi(dom, clo) if !self.is_prop(ty)? => {
                let keys = self.values_of(dom, Purpose::Quantifier)?;
                let mut out = Vec::new();
                for k in keys {
                    let kd = self.to_data_untyped(&k)?;
                    let fx = self.apply(v.clone(), k.clone());
                    let cod = self.inst(clo, k);
                    out.push((kd, self.to_data(&fx, &cod)?));
                }
                out.sort();
                Ok(Data::Fun(out))
            }
            _ => self.to_data_untyped(v),
        }
    }

    /// A first-order value in normal form.
    pub fn to_data_untyped(&mut self, v: &V) -> R<Data> {
        match v {
            V::Nat(n) => Ok(Data::Nat(*n)),
            V::Elem(c, i) => Ok(Data::Elem(*c, *i)),
            V::Proof => Ok(Data::Proof),
            V::Head(c, sp) => {
                let c = *c;
                if c == self.prog.true_ && sp.is_empty() {
                    return Ok(Data::Truth(true));
                }
                if c == self.prog.false_ && sp.is_empty() {
                    return Ok(Data::Truth(false));
                }
                match &self.prog.entries[c as usize] {
                    Entry::Ctor { nparams, nfields, .. } if sp.len() == nparams + nfields => {
                        let mut out = Vec::new();
                        for a in sp.iter() {
                            out.push(self.to_data_untyped(a)?);
                        }
                        Ok(Data::Ctor(c, out))
                    }
                    _ => Err(format!("cannot compare values built with `{}`", self.prog.name(c))),
                }
            }
            V::Table(t) => {
                let mut out = Vec::new();
                for (k, x) in t.keys.iter().zip(&t.vals) {
                    out.push((k.clone(), self.to_data_untyped(x)?));
                }
                Ok(Data::Fun(out))
            }
            V::Stuck(r) => Err(r.to_string()),
            V::Lam(_) => Err("cannot compare two functions".into()),
            _ => Err("cannot compare types".into()),
        }
    }

    pub fn from_data(&self, d: &Data) -> V {
        match d {
            Data::Truth(true) => V::head(self.prog.true_),
            Data::Truth(false) => V::head(self.prog.false_),
            Data::Nat(n) => V::Nat(*n),
            Data::Elem(c, i) => V::Elem(*c, *i),
            Data::Ctor(c, args) => V::Head(*c, Rc::new(args.iter().map(|a| self.from_data(a)).collect())),
            Data::Fun(pairs) => V::Table(Rc::new(Table {
                keys: pairs.iter().map(|(k, _)| k.clone()).collect(),
                vals: pairs.iter().map(|(_, v)| self.from_data(v)).collect(),
            })),
            Data::Proof => V::Proof,
        }
    }
}

