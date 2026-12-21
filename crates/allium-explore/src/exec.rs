//! The executable reading of kernel terms.
//!
//! The explorer runs the definitions the kernel checked, not a second spelling of the spec.
//! Kernel terms (definitions, the constructor types of the transition relations, the ι rules the
//! kernel generated for every recursor) are compiled once into [`Code`] and evaluated over a
//! finite instance by a call-by-value machine:
//!
//! * a definition unfolds to its value (δ); a recursor applied to a constructor takes the
//!   kernel's own ι rule; numbers are the kernel's literals, kept as machine integers, and a
//!   literal is the constructor it stands for (`Nat.zero`, or `Nat.succ` of its predecessor);
//! * a definition the kernel reduces natively (`Nat.add`, `Nat.sub`, `Nat.le`; see
//!   `allium_kernel::nat`) applied to two numbers computes by the kernel's own native operation
//!   ([`Code::Native`]), so the explorer has no arithmetic of its own;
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
//!
//! **How the machine is built** (for speed; the meaning is the kernel's). Each term is compiled
//! once, when first needed, and cached with its constant ([`Program::compile`]). Variables live
//! on one stack: each body of code runs in a frame of stack slots (its binders, then what its
//! closure captured), and a variable is compiled to its slot. A λ or Π compiles to a [`Fun`]
//! that names the few slots it captures; applying it pushes its arguments and captures and runs
//! the body (`Machine::call`). An application evaluates its arguments straight onto the stack,
//! so neither applying a λ nor taking an ι step allocates an environment. Two shapes are
//! recognised when compiled: a λ that captures nothing is made once, and a projection out of a
//! structure reads the field directly ([`Code::Proj`], justified by the recursor's own ι rule).
//!
//! To add a value kind, add a [`V`] variant and say how it is applied (`Machine::apply_from`),
//! compared ([`Machine::to_data_untyped`]) and enumerated ([`Machine::values_of`]). To add a
//! kind of code, add a [`Code`] variant, compile it in `Program::code` and run it in
//! `Machine::eval`; whatever it pushes onto the stack it must pop before returning.

use allium_kernel::env::ConstantKind;
use allium_kernel::nat::{compute, NatOp, NatResult};
use allium_kernel::{Environment, Name, Natural, Term, TermKind};
use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// A constant's index in the program.
pub type Cid = u32;

/// A compiled kernel term.
///
/// **Frames and slots.** The machine keeps the values of variables on one stack. Each body of
/// code (a definition, the body of a λ or Π, an ι rule) runs in a *frame*: a run of stack slots
/// holding first the body's own binders in binding order, then the values its closure captured.
/// A variable is compiled to its slot in that frame, so reading it is one index. A λ or Π
/// compiles to a [`Fun`], which lists the slots of the enclosing frame it captures (only the
/// variables its body mentions), so making a closure copies a few values and running one pushes
/// them back. Nothing else allocates an environment.
///
/// Binder types of λ are dropped (never needed to run); Π keeps its domain (quantifiers
/// enumerate it). A spine of applications `f a1 ... an` is one [`Code::App`] (the head is never
/// itself an application), and nested λs `λ x1 ... xn. b` are one [`Fun`] of arity `n`. `let x =
/// v in b` runs as `(λ x. b) v`. All of these are the kernel's term; only the bookkeeping changes.
#[derive(Debug)]
pub enum Code {
    /// A slot of the current frame.
    Var(u32),
    Const(Cid),
    App(Rc<Code>, Vec<Rc<Code>>),
    Lam(Rc<Fun>),
    /// The domain, and the body as a function of one argument.
    Pi(Rc<Code>, Rc<Fun>),
    /// A projection: `T.rec params motive (λ f1 ... fn. fi) x rest...` on a structure `T` (one
    /// constructor `mk`), recognised when compiled (see `Program::projection`). Where `x`
    /// evaluates to `mk params a1 ... an` it is `ai rest...`, which is what ι and then β give;
    /// otherwise (a proof, a stuck value) the application runs as written (`general`).
    Proj { ctor: Cid, at: usize, arity: usize, major: Rc<Code>, rest: Vec<Rc<Code>>, general: Rc<Code> },
    /// `true` for `Prop`.
    Sort(bool),
    /// A number literal (a stuck value for one past the machine integer).
    Lit(V),
    /// A definition the kernel reduces natively, applied to at least its two arguments. Where
    /// both are numbers the result is the kernel's native computation (what δ and ι would reach);
    /// otherwise the definition is applied as written.
    Native { op: NatOp, def: Cid, args: Vec<Rc<Code>> },
}

/// The body of a λ (of some arity) or of a Π (arity 1), with what it captures.
///
/// Its frame: slots `0..arity` are its arguments in binding order, slots `arity..` the captured
/// values in the order of `captures`.
#[derive(Debug)]
pub struct Fun {
    pub arity: usize,
    /// The slots of the enclosing frame it captures.
    pub captures: Vec<u32>,
    pub body: Rc<Code>,
    /// A λ that captures nothing (a motive, the selector of a projection) is the same value
    /// wherever it is made, so it is made once.
    closed: OnceCell<V>,
}

impl Fun {
    /// The frame of this body, given its arguments and the frame it was made in.
    pub fn frame(&self, args: Vec<V>, outer: &[V]) -> Vec<V> {
        let mut f = args;
        f.extend(self.captures.iter().map(|s| outer[*s as usize].clone()));
        f
    }
}

/// While compiling: the slot of each variable in scope, outermost first (`None` for a variable
/// the current body does not capture, which it never mentions).
struct Scope {
    slots: Vec<Option<u32>>,
}

impl Scope {
    /// `n` binders, in slots `0..n`.
    fn of(n: usize) -> Scope {
        Scope { slots: (0..n as u32).map(Some).collect() }
    }

    fn slot(&self, index: u32) -> u32 {
        let level = self.slots.len() - 1 - index as usize;
        self.slots[level].expect("a captured variable (an explorer bug)")
    }
}

/// The variables free in `t` below `depth` binders, as indices from outside those binders.
/// Binder types of λ are skipped, as the compiled code drops them.
pub(crate) fn free_vars(t: &Term, depth: u32, out: &mut BTreeSet<u32>) {
    match t.kind() {
        TermKind::Var(i) => {
            if *i >= depth {
                out.insert(*i - depth);
            }
        }
        TermKind::Sort(_) | TermKind::Const(..) | TermKind::NatLit(_) => {}
        TermKind::App(f, a) => {
            free_vars(f, depth, out);
            free_vars(a, depth, out);
        }
        TermKind::Lam(_, _, b) => free_vars(b, depth + 1, out),
        TermKind::Pi(_, d, b) => {
            free_vars(d, depth, out);
            free_vars(b, depth + 1, out);
        }
        TermKind::Let(_, _, v, b) => {
            free_vars(v, depth, out);
            free_vars(b, depth + 1, out);
        }
    }
}

#[derive(Debug)]
pub enum Entry {
    Def { term: Term, code: OnceCell<Rc<Code>>, native: Option<NatOp> },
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
    /// Per constant: its compiled type, made on first use.
    type_codes: Vec<OnceCell<Rc<Code>>>,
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
                ConstantKind::Definition { value, native, .. } => {
                    Entry::Def { term: value.clone(), code: OnceCell::new(), native: *native }
                }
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
                // The kernel quotient (K2, 2026-12-20): no model uses it yet, so the explorer does
                // not run it; a step that reaches one stops as at an axiom, and says so. Running
                // `Quot.lift` on `Quot.mk` comes with `Set` (item 49).
                ConstantKind::Quot(_) => Entry::Axiom { ty: info.ty.clone() },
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
            type_codes: (0..names.len()).map(|_| OnceCell::new()).collect(),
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

    /// Compile a closed term (a definition, a constant's type).
    pub fn compile(&self, t: &Term) -> Rc<Code> {
        self.compile_under(t, 0)
    }

    /// Compile a term under `n` binders, which run as a frame of `n` values in binding order
    /// (see [`Machine::eval_in`]).
    pub fn compile_under(&self, t: &Term, n: usize) -> Rc<Code> {
        self.code(t, &Scope::of(n))
    }

    fn code(&self, t: &Term, scope: &Scope) -> Rc<Code> {
        Rc::new(match t.kind() {
            TermKind::Var(i) => Code::Var(scope.slot(*i)),
            TermKind::Sort(l) => Code::Sort(l.is_zero().unwrap_or(false)),
            TermKind::NatLit(n) => Code::Lit(match n.to_u64() {
                Some(n) => V::Nat(n),
                None => V::stuck("a number too large for the explorer"),
            }),
            TermKind::Const(n, _) => Code::Const(*self.ids.get(n).unwrap_or_else(|| {
                panic!("a checked term names an undeclared constant `{n}`")
            })),
            TermKind::App(..) => {
                // Gather the spine `((f a1) a2) ... an`.
                let mut args = Vec::new();
                let mut head = t;
                while let TermKind::App(f, a) = head.kind() {
                    args.push(self.code(a, scope));
                    head = f;
                }
                args.reverse();
                if let TermKind::Const(n, _) = head.kind() {
                    let def = self.ids[n];
                    if let (Entry::Def { native: Some(op), .. }, 2..) = (&self.entries[def as usize], args.len()) {
                        return Rc::new(Code::Native { op: *op, def, args });
                    }
                }
                let general = Code::App(self.code(head, scope), args);
                match self.projection(t) {
                    Some((ctor, at, arity, major, rest)) => Code::Proj {
                        ctor,
                        at,
                        arity,
                        major: self.code(major, scope),
                        rest: rest.iter().map(|a| self.code(a, scope)).collect(),
                        general: Rc::new(general),
                    },
                    None => general,
                }
            }
            TermKind::Lam(..) => {
                // Gather the binders `λ x1. λ x2. ... b`.
                let mut arity = 0;
                let mut body = t;
                while let TermKind::Lam(_, _, b) = body.kind() {
                    arity += 1;
                    body = b;
                }
                Code::Lam(self.fun(body, arity, scope))
            }
            TermKind::Pi(_, d, b) => Code::Pi(self.code(d, scope), self.fun(b, 1, scope)),
            TermKind::Let(_, _, v, b) => Code::App(Rc::new(Code::Lam(self.fun(b, 1, scope))), vec![self.code(v, scope)]),
        })
    }

    /// The body `b` of `arity` binders, as a function of its arguments and of the variables of
    /// `scope` it mentions.
    fn fun(&self, b: &Term, arity: usize, scope: &Scope) -> Rc<Fun> {
        let mut free = BTreeSet::new();
        free_vars(b, arity as u32, &mut free);
        let outer = scope.slots.len();
        let mut slots = vec![None; outer];
        let mut captures = Vec::new();
        for i in free {
            let level = outer - 1 - i as usize;
            slots[level] = Some((arity + captures.len()) as u32);
            captures.push(scope.slot(i));
        }
        slots.extend((0..arity as u32).map(Some));
        let body = self.code(b, &Scope { slots });
        Rc::new(Fun { arity, captures, body, closed: OnceCell::new() })
    }

    /// Is `t` a projection out of a structure: a recursor of an inductive type with one
    /// constructor, applied to a major premise, whose minor premise selects one field
    /// (`λ f1 ... fn. fi`), and whose ι rule (the kernel's) applies the minor premise to the
    /// fields? Then the result is that field of the major premise. Gives the constructor, the
    /// field's place in the constructor's spine (after its parameters), the spine's length, the
    /// major premise and any further arguments.
    #[allow(clippy::type_complexity)]
    pub(crate) fn projection<'t>(&self, t: &'t Term) -> Option<(Cid, usize, usize, &'t Term, Vec<&'t Term>)> {
        let mut args = Vec::new();
        let mut head = t;
        while let TermKind::App(f, a) = head.kind() {
            args.push(a);
            head = f;
        }
        args.reverse();
        let TermKind::Const(n, _) = head.kind() else { return None };
        let Entry::Rec { ind, major, nparams, nminors: 1, rules, .. } = &self.entries[*self.ids.get(n)? as usize] else {
            return None;
        };
        let Entry::Ind { ctors, .. } = &self.entries[*ind as usize] else { return None };
        let [ctor] = ctors[..] else { return None };
        let Entry::Ctor { nparams: cparams, nfields, .. } = self.entries[ctor as usize] else { return None };
        if args.len() <= *major || rules.len() != 1 || rules[0].0 != nfields {
            return None;
        }
        // The rule: the minor premise (just outside the fields) applied to the fields in order.
        let mut rhs_args = Vec::new();
        let mut rhs = &rules[0].1;
        while let TermKind::App(f, a) = rhs.kind() {
            rhs_args.push(a);
            rhs = f;
        }
        rhs_args.reverse();
        let applies_minor = matches!(rhs.kind(), TermKind::Var(i) if *i as usize == nfields)
            && rhs_args.len() == nfields
            && rhs_args.iter().enumerate().all(|(k, a)| matches!(a.kind(), TermKind::Var(i) if *i as usize == nfields - 1 - k));
        if !applies_minor {
            return None;
        }
        // The minor premise: `λ f1 ... fn. fi`.
        let mut body = args[nparams + 1];
        for _ in 0..nfields {
            let TermKind::Lam(_, _, b) = body.kind() else { return None };
            body = b;
        }
        let TermKind::Var(j) = body.kind() else { return None };
        let field = nfields.checked_sub(1 + *j as usize)?;
        Some((ctor, cparams + field, cparams + nfields, args[*major], args[major + 1..].to_vec()))
    }

    fn def_code(&self, c: Cid) -> Option<Rc<Code>> {
        match &self.entries[c as usize] {
            Entry::Def { term, code, .. } => Some(code.get_or_init(|| self.compile(term)).clone()),
            _ => None,
        }
    }

    /// The compiled type of a constant (for constructors, inductive types and axioms).
    pub fn type_code(&self, c: Cid) -> Option<Rc<Code>> {
        match &self.entries[c as usize] {
            Entry::Ind { ty, .. } | Entry::Ctor { ty, .. } | Entry::Axiom { ty } => {
                Some(self.type_codes[c as usize].get_or_init(|| self.compile(ty)).clone())
            }
            _ => None,
        }
    }
}

/// A function value: a [`Fun`] and the values it captured.
#[derive(Clone)]
pub struct Clo {
    pub fun: Rc<Fun>,
    captured: Rc<[V]>,
}

/// A λ given some of its arguments, but fewer than its arity (a λ given all of them runs).
pub struct Pap {
    clo: Clo,
    given: Vec<V>,
}

/// A finite function: sorted keys and their values. The keys are shared by every table of one
/// layout (see [`crate::state`]).
pub struct Table {
    pub keys: Rc<[Data]>,
    pub vals: Vec<V>,
}

/// Values of the machine.
#[derive(Clone)]
pub enum V {
    /// `Prop` (true) or a type universe.
    Sort(bool),
    Pi(Rc<V>, Clo),
    Lam(Clo),
    Pap(Rc<Pap>),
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

impl std::fmt::Debug for V {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            V::Sort(p) => write!(f, "Sort({p})"),
            V::Pi(..) => write!(f, "Pi"),
            V::Lam(c) => write!(f, "Lam/{}", c.fun.arity),
            V::Pap(p) => write!(f, "Lam/{} given {}", p.clo.fun.arity, p.given.len()),
            V::Nat(n) => write!(f, "{n}"),
            V::Carrier(c) => write!(f, "Carrier({c})"),
            V::Elem(c, i) => write!(f, "Elem({c}, {i})"),
            V::Head(k, sp) => write!(f, "Head({k}, {:?})", sp),
            V::Table(t) => write!(f, "Table({:?})", t.keys),
            V::Proof => write!(f, "Proof"),
            V::Stuck(r) => write!(f, "Stuck({r})"),
        }
    }
}

impl V {
    pub fn stuck(why: &str) -> V {
        V::Stuck(Rc::from(why))
    }

    /// A type former, constructor, recursor or axiom not yet applied. Every one shares one empty
    /// spine, so naming a constant allocates nothing.
    fn head(c: Cid) -> V {
        thread_local! {
            static NO_ARGS: Rc<Vec<V>> = Rc::new(Vec::new());
        }
        V::Head(c, NO_ARGS.with(Rc::clone))
    }
}

/// A value in normal form, comparable and hashable: what states and instances are made of.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Data {
    Truth(bool),
    Nat(u64),
    Elem(u16, u32),
    /// A constructor applied to its parameters and fields; also a type former applied to its
    /// parameters, where a type is a parameter of a value (`Maybe.some Answer paid`).
    Ctor(Cid, Vec<Data>),
    /// An open type, where it is a parameter of a value (`List.nil Transfer`).
    Carrier(u16),
    /// A finite function, as an association list sorted by key.
    Fun(Vec<(Data, Data)>),
    Proof,
    /// `Prop` (true) or a type universe, where it is a parameter of a value (`Maybe.some Prop p`, 2026-12-21).
    Sort(bool),
}

pub type R<T> = Result<T, String>;

/// How to treat numbers when a type is enumerated.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    /// A quantifier in a claim or guard: it must be finite; numbers are refused.
    Quantifier,
    /// The keys of state: numbers range over `0..=nat_bound` (state keyed by numbers, 2026-12-13;
    /// a write beyond is cut and reported by the composition's guard, never dropped).
    Key,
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
    /// The values of variables: the current frame starts at `base`. Above the current frame are
    /// the arguments of applications being evaluated. Every operation leaves the stack as it
    /// found it.
    stack: Vec<V>,
    base: usize,
}

impl<'p> Machine<'p> {
    pub fn new(prog: &'p Program, nat_bound: u64) -> Machine<'p> {
        let n = prog.entries.len();
        Machine {
            prog,
            axioms: vec![None; n],
            deciders: vec![false; n],
            defs: vec![None; n],
            nat_bound,
            carrier_sizes: Vec::new(),
            stack: Vec::new(),
            base: 0,
        }
    }

    /// Forget every definition's value (they may depend on the instance's axioms).
    pub fn reset_definitions(&mut self) {
        for d in &mut self.defs {
            *d = None;
        }
    }

    /// Run `c`, compiled under `frame.len()` binders ([`Program::compile_under`]), with these
    /// values for them.
    pub fn eval_in(&mut self, c: &Code, frame: &[V]) -> V {
        let start = self.stack.len();
        self.stack.extend_from_slice(frame);
        self.run_frame(c, start)
    }

    /// Run `c` in the frame that starts at `start` and runs to the top of the stack; pop it.
    fn run_frame(&mut self, c: &Code, start: usize) -> V {
        let saved = std::mem::replace(&mut self.base, start);
        let out = self.eval(c);
        self.base = saved;
        self.stack.truncate(start);
        out
    }

    fn eval(&mut self, c: &Code) -> V {
        match c {
            Code::Var(s) => self.stack[self.base + *s as usize].clone(),
            Code::Const(k) => self.constant(*k),
            Code::App(f, args) => {
                let fv = self.eval(f);
                self.apply_codes(fv, args)
            }
            Code::Lam(fun) => {
                if fun.captures.is_empty() {
                    return fun.closed.get_or_init(|| V::Lam(self.closure(fun))).clone();
                }
                V::Lam(self.closure(fun))
            }
            Code::Pi(d, fun) => {
                let dv = self.eval(d);
                V::Pi(Rc::new(dv), self.closure(fun))
            }
            Code::Proj { ctor, at, arity, major, rest, general } => match self.eval(major) {
                V::Head(c, sp) if c == *ctor && sp.len() == *arity => {
                    let field = sp[*at].clone();
                    self.apply_codes(field, rest)
                }
                _ => self.eval(general),
            },
            Code::Sort(p) => V::Sort(*p),
            Code::Lit(v) => v.clone(),
            Code::Native { op, def, args } => {
                let start = self.stack.len();
                for a in args {
                    let v = self.eval(a);
                    self.stack.push(v);
                }
                let f = match (&self.stack[start], &self.stack[start + 1]) {
                    (V::Nat(m), V::Nat(n)) => {
                        let out = self.native(*op, *m, *n);
                        self.stack.drain(start..start + 2);
                        out
                    }
                    _ => self.constant(*def),
                };
                self.apply_from(f, start)
            }
        }
    }

    /// The kernel's native operation on two numbers.
    fn native(&self, op: NatOp, m: u64, n: u64) -> V {
        match compute(op, &Natural::from(m), &Natural::from(n)) {
            NatResult::Number(k) => match k.to_u64() {
                Some(k) => V::Nat(k),
                None => V::stuck("a number too large for the explorer"),
            },
            NatResult::Truth(b) => V::head(if b { self.prog.true_ } else { self.prog.false_ }),
        }
    }

    /// `f` applied to the values of `args` (evaluated in the current frame, onto the stack).
    fn apply_codes(&mut self, f: V, args: &[Rc<Code>]) -> V {
        let start = self.stack.len();
        for a in args {
            let v = self.eval(a);
            self.stack.push(v);
        }
        self.apply_from(f, start)
    }

    /// Capture, from the current frame, what `fun` mentions.
    fn closure(&self, fun: &Rc<Fun>) -> Clo {
        let captured = fun.captures.iter().map(|s| self.stack[self.base + *s as usize].clone()).collect();
        Clo { fun: fun.clone(), captured }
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
            // A decision of equality defined by cases (2026-12-13): its type makes it answer yes
            // exactly for equal values, so the machine decides it by equality, as an assumed one.
            Entry::Def { .. } if self.deciders[k as usize] => V::head(k),
            Entry::Def { .. } => {
                if let Some(v) = &self.defs[k as usize] {
                    return v.clone();
                }
                let code = prog.def_code(k).unwrap();
                let v = self.eval_in(&code, &[]);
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
        let start = self.stack.len();
        self.stack.push(a);
        self.apply_from(f, start)
    }

    /// `f a1 ... an`, exactly as applying the arguments one at a time.
    pub fn apply_all(&mut self, f: V, args: Vec<V>) -> V {
        if args.is_empty() {
            return f;
        }
        let start = self.stack.len();
        self.stack.extend(args);
        self.apply_from(f, start)
    }

    /// `f` applied to the arguments on the stack from `start` to the top, which it pops.
    fn apply_from(&mut self, f: V, start: usize) -> V {
        if self.stack.len() == start {
            return f;
        }
        match f {
            V::Lam(clo) => self.call(&clo, start),
            V::Pap(p) => {
                // The arguments given before go first.
                self.stack.splice(start..start, p.given.iter().cloned());
                self.call(&p.clo, start)
            }
            V::Head(k, spine) => {
                let args = self.stack.split_off(start);
                self.apply_head(k, spine, args)
            }
            V::Table(t) => {
                let rest = self.stack.split_off(start + 1);
                let a = self.stack.pop().unwrap();
                let out = match self.to_data_untyped(&a) {
                    Ok(d) => match t.keys.binary_search(&d) {
                        Ok(i) => t.vals[i].clone(),
                        Err(_) => V::stuck("a finite function applied outside its domain"),
                    },
                    Err(e) => V::Stuck(Rc::from(e.as_str())),
                };
                self.apply_all(out, rest)
            }
            other => {
                self.stack.truncate(start);
                match other {
                    V::Proof => V::Proof,
                    s @ V::Stuck(_) => s,
                    _ => V::stuck("a value that is not a function was applied (an explorer bug)"),
                }
            }
        }
    }

    /// A closure applied to the arguments on the stack from `start`: run its body in a frame of
    /// its arguments and captured values (β), or, given too few, wait for more.
    fn call(&mut self, clo: &Clo, start: usize) -> V {
        let arity = clo.fun.arity;
        let n = self.stack.len() - start;
        if n < arity {
            let given = self.stack.split_off(start);
            return V::Pap(Rc::new(Pap { clo: clo.clone(), given }));
        }
        let rest = self.stack.split_off(start + arity);
        self.stack.extend(clo.captured.iter().cloned());
        let out = self.run_frame(&clo.fun.body, start);
        self.apply_all(out, rest)
    }

    /// A type former, constructor, recursor or axiom applied to more arguments. The arguments
    /// join the spine one at a time, so that a recursor reduces (ι) the moment its major
    /// premise arrives and a computed axiom the moment it has its arguments; whatever is left
    /// over is applied to the result.
    fn apply_head(&mut self, k: Cid, spine: Rc<Vec<V>>, args: Vec<V>) -> V {
        let prog = self.prog;
        // A type former or constructor (other than `Nat.succ`, kept as a machine integer) only
        // collects its arguments.
        if matches!(prog.entries[k as usize], Entry::Ind { .. } | Entry::Ctor { .. }) && k != prog.nat_succ {
            if spine.is_empty() {
                return V::Head(k, Rc::new(args));
            }
            let mut sp = Rc::unwrap_or_clone(spine);
            sp.extend(args);
            return V::Head(k, Rc::new(sp));
        }
        let mut sp = Rc::unwrap_or_clone(spine);
        sp.reserve(args.len());
        let mut args = args.into_iter();
        while let Some(a) = args.next() {
            if k == prog.nat_succ && sp.is_empty() {
                if let V::Nat(n) = a {
                    return self.apply_all(V::Nat(n + 1), args.collect());
                }
            }
            sp.push(a);
            let out = match &prog.entries[k as usize] {
                Entry::Rec { major, .. } if sp.len() == major + 1 => self.iota(k, &sp),
                Entry::Axiom { .. } if Some(k) == prog.finite_sum && sp.len() == 2 => Some(self.finite_sum(&sp)),
                Entry::Axiom { .. } | Entry::Def { .. } if self.deciders[k as usize] && sp.len() == 2 => Some(match self.equal(&sp[0], &sp[1]) {
                    Ok(true) => V::Head(prog.dec_yes, Rc::new(vec![V::Proof, V::Proof])),
                    Ok(false) => V::Head(prog.dec_no, Rc::new(vec![V::Proof, V::Proof])),
                    Err(e) => V::Stuck(Rc::from(e.as_str())),
                }),
                _ => None,
            };
            if let Some(v) = out {
                return self.apply_all(v, args.collect());
            }
        }
        V::Head(k, Rc::new(sp))
    }

    /// The sum over every element of a finite carrier: `finite-sum T f`.
    fn finite_sum(&mut self, sp: &[V]) -> V {
        let xs = match self.values_of(&sp[0], Purpose::Quantifier) {
            Ok(xs) => xs,
            Err(e) => return V::Stuck(Rc::from(e.as_str())),
        };
        let mut total = V::Nat(0);
        for x in xs {
            total = match (self.apply(sp[1].clone(), x), total) {
                (V::Nat(n), V::Nat(t)) => self.native(NatOp::Add, t, n),
                (V::Stuck(r), _) | (_, V::Stuck(r)) => return V::Stuck(r),
                _ => return V::stuck("a sum of something that is not a number"),
            };
        }
        total
    }

    /// ι, with the kernel's own rule for the constructor the major premise is built from.
    fn iota(&mut self, rec: Cid, spine: &[V]) -> Option<V> {
        let prog = self.prog;
        let Entry::Rec { ind, major, nparams, nminors, prop_only, rules, code } = &prog.entries[rec as usize] else {
            return None;
        };
        // Each rule is a term under the recursor, its parameters, motive and minor premises, then
        // the constructor's fields.
        let codes = code.get_or_init(|| {
            rules.iter().map(|(nfields, t)| prog.compile_under(t, 1 + nparams + 1 + nminors + nfields)).collect()
        });
        // The rule's frame, pushed onto the stack in binding order.
        let start = self.stack.len();
        self.stack.push(V::head(rec));
        self.stack.extend_from_slice(&spine[..nparams + 1 + nminors]);
        let index = match &spine[*major] {
            V::Nat(0) if *ind == prog.nat => Some(0),
            V::Nat(n) if *ind == prog.nat => {
                self.stack.push(V::Nat(n - 1));
                Some(1)
            }
            V::Head(c, sp) => match &prog.entries[*c as usize] {
                Entry::Ctor { ind: ci, nparams: np, nfields, .. } if ci == ind && sp.len() == np + nfields => {
                    let Entry::Ind { ctors, .. } = &prog.entries[*ind as usize] else { unreachable!("a constructor's type is inductive") };
                    let index = ctors.iter().position(|x| x == c);
                    self.stack.extend_from_slice(&sp[*np..]);
                    index
                }
                _ => None,
            },
            V::Proof if !*prop_only && rules.len() == 1 => {
                // A syntactic subsingleton: the result does not depend on which proof.
                self.stack.extend((0..rules[0].0).map(|_| V::Proof));
                Some(0)
            }
            _ => None,
        };
        let Some(index) = index else {
            self.stack.truncate(start);
            return match &spine[*major] {
                // The family eliminates only into propositions: the result is a proof.
                V::Proof if *prop_only => Some(V::Proof),
                // `False`: no constructor, so this case is unreachable in a consistent run.
                V::Proof => Some(V::stuck("a case the guard rules out was reached")),
                V::Stuck(r) => Some(V::Stuck(r.clone())),
                _ => None,
            };
        };
        let out = self.run_frame(&codes[index], start);
        Some(self.apply_all(out, spine[major + 1..].to_vec()))
    }

    /// The body of a Π (or a λ of one argument) at `a`.
    pub fn inst(&mut self, c: &Clo, a: V) -> V {
        let start = self.stack.len();
        self.stack.push(a);
        self.call(c, start)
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
                } else if sp.len() == 1 && prog.id("Drawn") == Some(c) {
                    // A drawn value (2026-12-13): possible where its weight is positive.
                    match self.to_data_untyped(&sp[0])? {
                        Data::Ctor(_, f) => match f.as_slice() {
                            [Data::Nat(n), Data::Nat(d)] => Ok(*n > 0 && *d > 0),
                            _ => Err("a weight that is not a fraction of two numbers".into()),
                        },
                        _ => Err("a weight that is not a fraction".into()),
                    }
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
                    Purpose::Choice | Purpose::Key => Ok((0..=self.nat_bound).map(V::Nat).collect()),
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
                    let mut cty = self.eval_in(&code, &[]);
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
                        keys: order.iter().map(|i| kd[*i].clone()).collect::<Vec<_>>().into(),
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
                    // A type, as the parameter of a value.
                    Entry::Ind { nparams, .. } if sp.len() == *nparams => {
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
            V::Carrier(c) => Ok(Data::Carrier(*c)),
            V::Sort(p) => Ok(Data::Sort(*p)),
            V::Stuck(r) => Err(r.to_string()),
            V::Lam(_) | V::Pap(_) => Err("cannot compare two functions".into()),
            _ => Err("cannot compare types".into()),
        }
    }

    pub fn from_data(&self, d: &Data) -> V {
        match d {
            Data::Truth(true) => V::head(self.prog.true_),
            Data::Truth(false) => V::head(self.prog.false_),
            Data::Nat(n) => V::Nat(*n),
            Data::Elem(c, i) => V::Elem(*c, *i),
            Data::Carrier(c) => V::Carrier(*c),
            Data::Sort(p) => V::Sort(*p),
            Data::Ctor(c, args) => V::Head(*c, Rc::new(args.iter().map(|a| self.from_data(a)).collect())),
            Data::Fun(pairs) => V::Table(Rc::new(Table {
                keys: pairs.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>().into(),
                vals: pairs.iter().map(|(_, v)| self.from_data(v)).collect(),
            })),
            Data::Proof => V::Proof,
        }
    }
}

