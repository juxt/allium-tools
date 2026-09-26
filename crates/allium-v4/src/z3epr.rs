//! z3epr.rs (behind `z3-solver`): n-ary relational (EPR) inductive discharge of
//! `prevent <fault> by <invariant-list>`.
//!
//! Distinct from `z3check.rs`, which handles UNARY attribute observables (`balance(Account)`) for the
//! arithmetic prevent path. This module handles n-ary RELATIONS — `member(Node, Group)`,
//! `vote(Node, Value)` — a multi-parameter fault (`split_decision(v1, v2)`), and asserts the cited
//! invariants and the component's `axiom`s as inductive hypotheses. This is the machinery consensus
//! agreement needs (task #35, milestone 1: toy-consensus).
//!
//! Per action a, for `prevent F by I1..In` with axioms Ax, it checks the preservation VC
//!     Ax ∧ I1_pre ∧ … ∧ In_pre ∧ (∀p. ¬F_pre(p)) ∧ guard_a ∧ effect_a ∧ frame_a ∧ (∃p. F_post(p))
//! for UNSAT (fault stays out of reach → preserved) or SAT (a counterexample-to-induction → refuted).
//! `Number`/`bool` observables become `Int`/`Bool`; every entity sort is uninterpreted; each relation
//! is a `FuncDecl` in pre- and (if written) post-state; the frame is the usual ∀x. post = ite(hit, rhs,
//! pre). Quantifiers use `forall_const`/`exists_const` (MBQI) with no triggers; for the EPR-decidable
//! toy-consensus VC this terminates. The QAG stratification guard that makes that reliable in general is
//! the next build (see frontier/epr-discharge-design.md).
//!
//! Scope caveat: this discharges the FAULT's preservation given the cited invariants. The cited
//! invariants' own inductiveness is a separate obligation (`inductive_report`, added alongside).

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Config, Context, FuncDecl, SatResult, Solver, Sort, Symbol};

use crate::ast::{Decl, DeclKind, Item, ItemKind, Module};
use crate::expr::{BinOp, Expr, Quant, UnOp};
use crate::z3check::Verdict;

// ---------------------------------------------------------------------------
// primitive-type predicates (kept local; mirror z3check)

fn is_int(t: &str) -> bool {
    matches!(t.trim(), "Int" | "Nat" | "Number" | "Money" | "Integer")
}
fn is_bool(t: &str) -> bool {
    matches!(t.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}
fn is_prim(t: &str) -> bool {
    is_int(t) || is_bool(t)
}

/// The signature of one observable relation/attribute.
struct Obs {
    domain: Vec<String>, // sort names of the arguments, in order
    range: String,       // "bool" | numeric | entity sort
}

/// Which state a funcdecl reference reads.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Pre,
    Post,
}

/// The value-kind of an expression, to pick the right equality/translation.
enum K {
    Bool,
    Int,
    Ent,
}

struct Env<'c> {
    vals: HashMap<String, Dynamic<'c>>,
    tys: HashMap<String, String>,
}
impl<'c> Env<'c> {
    fn new() -> Self {
        Self { vals: HashMap::new(), tys: HashMap::new() }
    }
    fn child(&self) -> Self {
        Self { vals: self.vals.clone(), tys: self.tys.clone() }
    }
    fn bind(&mut self, name: &str, v: Dynamic<'c>, ty: &str) {
        self.vals.insert(name.to_string(), v);
        self.tys.insert(name.to_string(), ty.to_string());
    }
}

struct Enc<'c> {
    ctx: &'c Context,
    ent: HashMap<String, Sort<'c>>,
    int_sort: Sort<'c>,
    bool_sort: Sort<'c>,
    obs: HashMap<String, Obs>,
    pre: HashMap<String, FuncDecl<'c>>,
    post: HashMap<String, FuncDecl<'c>>,
    fresh: Cell<u32>,
}

impl<'c> Enc<'c> {
    fn sort(&self, ty: &str) -> Sort<'c> {
        if is_int(ty) {
            self.int_sort.clone()
        } else if is_bool(ty) {
            self.bool_sort.clone()
        } else {
            self.ent.get(ty.trim()).cloned().unwrap_or_else(|| self.int_sort.clone())
        }
    }

    /// A fresh constant of a given sort, as a Dynamic.
    fn fresh(&self, base: &str, ty: &str) -> Dynamic<'c> {
        let n = self.fresh.get();
        self.fresh.set(n + 1);
        FuncDecl::new(self.ctx, format!("{base}_{n}").as_str(), &[], &self.sort(ty)).apply(&[])
    }

    /// Recreate the canonical pre (S0) funcdecl per observable — used to reset state between confluence
    /// sub-checks, since FuncDecl is not Clone (Z3 returns the same decl for the same name+sorts).
    fn rebuild_pre(&mut self) {
        self.pre.clear();
        let keys: Vec<(String, Vec<String>, String)> =
            self.obs.iter().map(|(n, o)| (n.clone(), o.domain.clone(), o.range.clone())).collect();
        for (name, domain, range) in &keys {
            let dsorts: Vec<Sort<'c>> = domain.iter().map(|s| self.sort(s)).collect();
            let drefs: Vec<&Sort<'c>> = dsorts.iter().collect();
            let fd = FuncDecl::new(self.ctx, name.as_str(), &drefs, &self.sort(range));
            self.pre.insert(name.clone(), fd);
        }
    }

    fn fd(&self, name: &str, mode: Mode) -> Option<&FuncDecl<'c>> {
        if mode == Mode::Post {
            if let Some(f) = self.post.get(name) {
                return Some(f);
            }
        }
        self.pre.get(name)
    }

    /// The head observable name of an application/field expression.
    fn head_name<'e>(e: &'e Expr) -> Option<(&'e str, Vec<&'e Expr>)> {
        match e {
            Expr::App { head, args } => match head.as_ref() {
                Expr::Name(f) => Some((f.as_str(), args.iter().collect())),
                _ => None,
            },
            Expr::Field { base, name } => Some((name.as_str(), vec![base.as_ref()])),
            _ => None,
        }
    }

    fn kind_of(&self, e: &Expr, env: &Env<'c>) -> Option<K> {
        match e {
            Expr::Int(_) | Expr::Dec(..) => Some(K::Int),
            Expr::Name(n) if n == "true" || n == "false" => Some(K::Bool),
            Expr::Name(n) => {
                // a bound variable's declared type, else a nullary constant symbol's range (given head : Node)
                let ty = env.tys.get(n).cloned().or_else(|| {
                    self.obs.get(n).filter(|o| o.domain.is_empty()).map(|o| o.range.clone())
                })?;
                Some(if is_int(&ty) {
                    K::Int
                } else if is_bool(&ty) {
                    K::Bool
                } else {
                    K::Ent
                })
            }
            Expr::Unary { op: UnOp::Old, e } => self.kind_of(e, env),
            Expr::Binary { op, .. } => Some(match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul => K::Int,
                _ => K::Bool,
            }),
            _ => {
                let (name, _) = Self::head_name(e)?;
                let range = &self.obs.get(name)?.range;
                Some(if is_int(range) {
                    K::Int
                } else if is_bool(range) {
                    K::Bool
                } else {
                    K::Ent
                })
            }
        }
    }

    /// Apply an observable to its (translated) arguments, returning a Dynamic.
    fn apply_obs(&self, name: &str, args: &[&Expr], env: &Env<'c>, mode: Mode) -> Result<Dynamic<'c>, String> {
        let mut av: Vec<Dynamic<'c>> = Vec::new();
        for a in args {
            av.push(self.tdyn(a, env, mode)?);
        }
        let refs: Vec<&dyn Ast> = av.iter().map(|d| d as &dyn Ast).collect();
        let fd = self.fd(name, mode).ok_or_else(|| format!("unknown observable `{name}`"))?;
        Ok(fd.apply(&refs))
    }

    /// Translate an entity-/value-position expression to a Dynamic.
    fn tdyn(&self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Dynamic<'c>, String> {
        match e {
            Expr::Name(n) => {
                if let Some(v) = env.vals.get(n) {
                    return Ok(v.clone());
                }
                // a nullary constant symbol (`given head : Node`, `given tail : Node`)
                if self.obs.get(n).map(|o| o.domain.is_empty()).unwrap_or(false) {
                    return self.apply_obs(n, &[], env, mode);
                }
                Err(format!("unbound `{n}`"))
            }
            Expr::Int(v) => Ok(Dynamic::from_ast(&Int::from_i64(self.ctx, *v))),
            Expr::Unary { op: UnOp::Old, e } => self.tdyn(e, env, Mode::Pre),
            _ => {
                let (name, args) = Self::head_name(e).ok_or("unsupported value expr")?;
                self.apply_obs(name, &args, env, mode)
            }
        }
    }

    fn tint(&self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Int<'c>, String> {
        match e {
            Expr::Name(n) => {
                // a bound numeric variable
                if let Some(v) = env.vals.get(n) {
                    return v.as_int().ok_or_else(|| format!("`{n}` is not numeric"));
                }
                // a nullary numeric observable (`observable state available : Number`)
                if self.obs.get(n).map(|o| o.domain.is_empty()).unwrap_or(false) {
                    return self.apply_obs(n, &[], env, mode)?.as_int().ok_or("not an int observable".into());
                }
                Err(format!("unbound numeric `{n}`"))
            }
            Expr::Int(n) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Dec(n, _d) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Unary { op: UnOp::Old, e } => self.tint(e, env, Mode::Pre),
            Expr::Binary { op, lhs, rhs } => {
                let l = self.tint(lhs, env, mode)?;
                let r = self.tint(rhs, env, mode)?;
                Ok(match op {
                    BinOp::Add => l + r,
                    BinOp::Sub => l - r,
                    BinOp::Mul => l * r,
                    _ => return Err(format!("unsupported int op {op:?}")),
                })
            }
            _ => {
                let (name, args) = Self::head_name(e).ok_or("unsupported int expr")?;
                Ok(self.apply_obs(name, &args, env, mode)?.as_int().ok_or("not an int observable")?)
            }
        }
    }

    fn tbool(&self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Bool<'c>, String> {
        match e {
            Expr::Name(n) if n == "true" => Ok(Bool::from_bool(self.ctx, true)),
            Expr::Name(n) if n == "false" => Ok(Bool::from_bool(self.ctx, false)),
            Expr::Unary { op: UnOp::Not, e } => Ok(self.tbool(e, env, mode)?.not()),
            Expr::Unary { op: UnOp::Old, e } => self.tbool(e, env, Mode::Pre),
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::And => Ok(Bool::and(self.ctx, &[&self.tbool(lhs, env, mode)?, &self.tbool(rhs, env, mode)?])),
                BinOp::Or => Ok(Bool::or(self.ctx, &[&self.tbool(lhs, env, mode)?, &self.tbool(rhs, env, mode)?])),
                BinOp::Implies => Ok(self.tbool(lhs, env, mode)?.implies(&self.tbool(rhs, env, mode)?)),
                BinOp::Lt => Ok(self.tint(lhs, env, mode)?.lt(&self.tint(rhs, env, mode)?)),
                BinOp::Gt => Ok(self.tint(lhs, env, mode)?.gt(&self.tint(rhs, env, mode)?)),
                BinOp::Le => Ok(self.tint(lhs, env, mode)?.le(&self.tint(rhs, env, mode)?)),
                BinOp::Ge => Ok(self.tint(lhs, env, mode)?.ge(&self.tint(rhs, env, mode)?)),
                BinOp::Eq | BinOp::Ne => {
                    let b = match self.kind_of(lhs, env).or_else(|| self.kind_of(rhs, env)) {
                        Some(K::Bool) => self.tbool(lhs, env, mode)?._eq(&self.tbool(rhs, env, mode)?),
                        Some(K::Int) => self.tint(lhs, env, mode)?._eq(&self.tint(rhs, env, mode)?),
                        _ => self.tdyn(lhs, env, mode)?._eq(&self.tdyn(rhs, env, mode)?),
                    };
                    Ok(if *op == BinOp::Ne { b.not() } else { b })
                }
                _ => Err(format!("unsupported bool op {op:?}")),
            },
            Expr::Quant { q, vars, ty, body } => {
                if vars.is_empty() {
                    return Err("quantifier has no variables".into());
                }
                // a comma binder `every m n : Node ::` binds several variables of ONE type
                let tyname = ty.clone().ok_or("quantifier needs an entity type")?;
                let mut qenv = env.child();
                let mut consts: Vec<Dynamic<'c>> = Vec::new();
                for v in vars {
                    let c = self.fresh(&format!("q_{v}"), &tyname);
                    qenv.bind(v, c.clone(), &tyname);
                    consts.push(c);
                }
                let inner = self.tbool(body, &qenv, mode)?;
                let refs: Vec<&dyn Ast> = consts.iter().map(|c| c as &dyn Ast).collect();
                match q {
                    Quant::Every => Ok(z3::ast::forall_const(self.ctx, &refs, &[], &inner)),
                    Quant::No => Ok(z3::ast::forall_const(self.ctx, &refs, &[], &inner.not())),
                    Quant::Some => Ok(z3::ast::exists_const(self.ctx, &refs, &[], &inner)),
                    Quant::ExistsOne => Err("`exists` unique unsupported".into()),
                }
            }
            // a boolean-valued bound name (an action's `still_pending : bool` parameter, say)
            Expr::Name(n) if env.vals.contains_key(n) => {
                env.vals[n].as_bool().ok_or_else(|| format!("`{n}` is not boolean"))
            }
            _ => {
                let (name, args) = Self::head_name(e).ok_or("unsupported bool expr")?;
                Ok(self.apply_obs(name, &args, env, mode)?.as_bool().ok_or("not a bool observable")?)
            }
        }
    }
}

/// One `ensures` write: observable `obs` at argument tuple `args` gets value `rhs`. `bound` holds the
/// universally-quantified variables of a BULK update (`ensures every R :: left_rnd(n, R) = …`), which appear
/// as arguments in `args`; for a plain point write it is empty.
struct Write {
    obs: String,
    args: Vec<Expr>,
    rhs: Expr,
    bound: Vec<(String, String)>,
}

/// Match a conjunct as a point write `obs(args) = rhs`, a bare relation (→ true), or a negated one (→ false).
fn match_point_write(c: &Expr, tru: &Expr, fal: &Expr) -> Option<(String, Vec<Expr>, Expr)> {
    if let Expr::Binary { op: BinOp::Eq, lhs, rhs } = c {
        if let Some((f, args)) = Enc::head_name(lhs) {
            return Some((f.into(), args.into_iter().cloned().collect(), (**rhs).clone()));
        }
        // a nullary observable write (`available = old(available) - 1`)
        if let Expr::Name(n) = lhs.as_ref() {
            return Some((n.clone(), vec![], (**rhs).clone()));
        }
    }
    if let Expr::Unary { op: UnOp::Not, e } = c {
        if let Some((f, args)) = Enc::head_name(e) {
            return Some((f.into(), args.into_iter().cloned().collect(), fal.clone()));
        }
    }
    if let Some((f, args)) = Enc::head_name(c) {
        return Some((f.into(), args.into_iter().cloned().collect(), tru.clone()));
    }
    None
}

fn effect_writes(e: &Expr) -> Vec<Write> {
    fn conj<'a>(e: &'a Expr, acc: &mut Vec<&'a Expr>) {
        if let Expr::Binary { op: BinOp::And, lhs, rhs } = e {
            conj(lhs, acc);
            conj(rhs, acc);
        } else {
            acc.push(e);
        }
    }
    let mut cs = Vec::new();
    conj(e, &mut cs);
    let tru = Expr::Name("true".into());
    let fal = Expr::Name("false".into());
    let mut out = Vec::new();
    for c in cs {
        // peel any leading `every v : T ::` binders — a bulk update over those variables
        let (bound, inner) = peel_forall(c);
        if let Some((obs, args, rhs)) = match_point_write(inner, &tru, &fal) {
            out.push(Write { obs, args, rhs, bound });
        }
    }
    out
}

/// If `it` is a FIXED function/relation symbol (`given idn(Node) : Id`, `given le(Id, Id)`, `given head : Node`)
/// rather than a `means` definition, return its (domain sorts, range). A symbol has untyped domain params
/// (sorts ride in `params`, like State) and either no body (a relation, range bool) or a single type-name
/// body (a function). A `means` definition has typed params or a compound body, so it stays inlinable.
fn symbol_given(it: &Item, src: &str) -> Option<(Vec<String>, String)> {
    if it.kind != ItemKind::Given || it.name.is_none() {
        return None;
    }
    // typed params => it binds variables => it's a definition, not a symbol
    if it.param_types.iter().any(|t| !t.is_empty()) {
        return None;
    }
    let domain: Vec<String> = it.params.iter().filter(|s| !s.is_empty()).cloned().collect();
    match it.body {
        None => {
            // bodyless with a domain: a fixed relation (range bool). A bare `given foo` is nothing.
            if domain.is_empty() {
                None
            } else {
                Some((domain, "bool".into()))
            }
        }
        Some(bsp) => {
            let range = bsp.slice(src).trim().to_string();
            // a symbol's range is a single type token (primitive or Capitalised sort); anything with
            // whitespace/operators, or a lowercase/numeric token, is a `means` definition body.
            let is_type = !range.is_empty()
                && !range.contains(char::is_whitespace)
                && range.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '/')
                && (is_prim(&range) || range.chars().next().is_some_and(|c| c.is_uppercase()));
            if is_type {
                Some((domain, range))
            } else {
                None
            }
        }
    }
}

/// Collect the component that declares `fault_name`, its observables, entity sorts, and defs, plus any
/// symbols imported from a contract it is parameterised by / satisfies.
fn build_enc<'c>(ctx: &'c Context, d: &Decl, src: &str, imported: &Imported) -> Result<Enc<'c>, String> {
    let mut obs: HashMap<String, Obs> = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::State) {
        let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
        let range = bsp.slice(src).trim().to_string();
        // observable domain sorts ride in `params` (name-position sorts), e.g. member(Node, Group)
        let domain: Vec<String> = it.params.iter().filter(|s| !s.is_empty()).cloned().collect();
        if obs.insert(name.clone(), Obs { domain, range }).is_some() {
            return Err(format!("observable `{name}` declared twice (n-ary EPR path keys relations by name)"));
        }
    }
    // fixed function/relation symbols declared as typed givens (idn, le, next, head, …). No action writes
    // them, so they get a pre funcdecl and no post — the frame leaves them unchanged across the transition.
    for it in d.items.iter() {
        if let Some((domain, range)) = symbol_given(it, src) {
            let name = it.name.clone().unwrap();
            obs.entry(name).or_insert(Obs { domain, range });
        }
    }
    // imported relations/functions (Q/member, …)
    for (name, o) in &imported.obs {
        obs.entry(name.clone()).or_insert(Obs { domain: o.domain.clone(), range: o.range.clone() });
    }
    if obs.is_empty() {
        return Err("no observables found".into());
    }

    // every non-primitive sort mentioned as a domain or range is an uninterpreted entity sort
    let mut ent_names: Vec<String> = Vec::new();
    for s in &imported.ents {
        if !ent_names.contains(s) {
            ent_names.push(s.clone());
        }
    }
    for o in obs.values() {
        for s in o.domain.iter().chain(std::iter::once(&o.range)) {
            if !s.is_empty() && !is_prim(s) && !ent_names.contains(s) {
                ent_names.push(s.clone());
            }
        }
    }
    let ent: HashMap<String, Sort<'c>> =
        ent_names.iter().map(|n| (n.clone(), Sort::uninterpreted(ctx, Symbol::String(n.clone())))).collect();
    let int_sort = Sort::int(ctx);
    let bool_sort = Sort::bool(ctx);

    let mut enc = Enc {
        ctx,
        ent,
        int_sort,
        bool_sort,
        obs,
        pre: HashMap::new(),
        post: HashMap::new(),
        fresh: Cell::new(0),
    };
    // pre funcdecl per observable
    let keys: Vec<(String, Vec<String>, String)> =
        enc.obs.iter().map(|(n, o)| (n.clone(), o.domain.clone(), o.range.clone())).collect();
    for (name, domain, range) in &keys {
        let dsorts: Vec<Sort<'c>> = domain.iter().map(|s| enc.sort(s)).collect();
        let drefs: Vec<&Sort<'c>> = dsorts.iter().collect();
        let fd = FuncDecl::new(ctx, name.as_str(), &drefs, &enc.sort(range));
        enc.pre.insert(name.clone(), fd);
    }
    Ok(enc)
}

/// Inline the component's `given` DEFINITIONS into an expression. Fixed function/relation symbols
/// (`given idn(Node) : Id`) are NOT definitions — they become funcdecls in `build_enc`, so exclude them
/// here or they would be wrongly substituted away.
fn defs_of(d: &Decl, src: &str) -> HashMap<String, (Vec<String>, Expr)> {
    let mut defs = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::Given && it.body.is_some()) {
        if symbol_given(it, src).is_some() {
            continue;
        }
        if let Some(name) = &it.name {
            let body = crate::expr::parse_predicate(it.body.unwrap().slice(src).trim()).0;
            defs.insert(name.clone(), (it.params.clone(), body));
        }
    }
    defs
}

fn parse_body(sp: crate::span::Span, src: &str, defs: &HashMap<String, (Vec<String>, Expr)>) -> Expr {
    crate::monitor::inline_defs(&crate::expr::parse_predicate(sp.slice(src).trim()).0, defs)
}

/// Symbols pulled from a contract a component is parameterised by / satisfies, renamed into the `alias/`
/// namespace so they line up with how the component refers to them (`Q/Node`, `Q/member`, `Q/intersect`).
#[derive(Default)]
struct Imported {
    ents: Vec<String>,                             // extra entity sorts (Q/Node, …)
    obs: Vec<(String, Obs)>,                       // extra fixed relations/functions (Q/member, …)
    axioms: Vec<(String, Expr)>,                   // extra axioms, keyed by their namespaced name
    defs: Vec<(String, Vec<String>, Expr)>,        // extra given-definitions (Q/chosen_at, …)
}

/// Prefix a type name with `alias/` if it is a contract-local name.
fn ns_ty(t: &str, alias: &str, local: &HashSet<String>) -> String {
    if local.contains(t) {
        format!("{alias}/{t}")
    } else {
        t.to_string()
    }
}

/// Rewrite every contract-local name in an expression into the `alias/` namespace (quantifier types, call
/// heads, field names, and bare names), so a contract axiom reads in the component's vocabulary.
fn ns_expr(e: &Expr, alias: &str, local: &HashSet<String>) -> Expr {
    let ns = |b: &Expr| Box::new(ns_expr(b, alias, local));
    match e {
        Expr::Quant { q, vars, ty, body } => Expr::Quant {
            q: q.clone(),
            vars: vars.clone(),
            ty: ty.as_ref().map(|t| ns_ty(t, alias, local)),
            body: ns(body),
        },
        Expr::Sum { vars, ty, body } => Expr::Sum {
            vars: vars.clone(),
            ty: ty.as_ref().map(|t| ns_ty(t, alias, local)),
            body: ns(body),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary { op: op.clone(), lhs: ns(lhs), rhs: ns(rhs) },
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: ns(e) },
        Expr::Cond { cond, then_, els } => Expr::Cond { cond: ns(cond), then_: ns(then_), els: ns(els) },
        Expr::App { head, args } => {
            Expr::App { head: ns(head), args: args.iter().map(|a| ns_expr(a, alias, local)).collect() }
        }
        Expr::Field { base, name } => Expr::Field {
            base: ns(base),
            name: if local.contains(name) { format!("{alias}/{name}") } else { name.clone() },
        },
        Expr::Name(n) => Expr::Name(if local.contains(n) { format!("{alias}/{n}") } else { n.clone() }),
        other => other.clone(),
    }
}

/// Gather the symbols a component imports from the contracts it is parameterised by (`(Q : Quorum)`),
/// satisfies (`satisfies (q : Q/Quorum)`), or brings in with `use`.
fn import_bundle(d: &Decl, module: &Module, src: &str) -> Imported {
    let mut out = Imported::default();
    // alias -> contract-name, from functor params and `satisfies` clauses
    let mut binds: Vec<(String, String)> = Vec::new();
    for p in d.params.iter().chain(d.satisfies.iter()) {
        let base = p.ty.split('(').next().unwrap_or(&p.ty).trim();
        let cname = base.rsplit('/').next().unwrap_or(base).trim();
        if !cname.is_empty() {
            binds.push((p.name.clone(), cname.to_string()));
        }
    }
    for (alias, cname) in binds {
        let Some(c) = module.decls.iter().find(|c| c.kind == DeclKind::Contract && c.name == cname) else {
            continue;
        };
        // contract-local names: entities and every named item (so axiom/relation refs get prefixed)
        let mut local: HashSet<String> = HashSet::new();
        for it in &c.items {
            if let Some(n) = &it.name {
                local.insert(n.clone());
            }
        }
        let defs_c = defs_of(c, src);
        for it in c.items.iter().filter(|it| it.kind == ItemKind::Entity) {
            if let Some(n) = &it.name {
                out.ents.push(format!("{alias}/{n}"));
            }
        }
        // fixed relations/functions declared in the contract (given member(Node, Group), etc.)
        for it in &c.items {
            if let Some((domain, range)) = symbol_given(it, src) {
                let n = it.name.clone().unwrap();
                let dom: Vec<String> = domain.iter().map(|s| ns_ty(s, &alias, &local)).collect();
                out.obs.push((format!("{alias}/{n}"), Obs { domain: dom, range: ns_ty(&range, &alias, &local) }));
            }
        }
        for it in c.items.iter().filter(|it| it.kind == ItemKind::Axiom && it.body.is_some()) {
            let Some(n) = &it.name else { continue };
            let body = parse_body(it.body.unwrap(), src, &defs_c);
            out.axioms.push((format!("{alias}/{n}"), ns_expr(&body, &alias, &local)));
        }
        // contract given-DEFINITIONS (means bodies), rewritten and namespaced
        for it in c.items.iter().filter(|it| it.kind == ItemKind::Given && it.body.is_some()) {
            if symbol_given(it, src).is_some() {
                continue;
            }
            let Some(n) = &it.name else { continue };
            let body = parse_body(it.body.unwrap(), src, &defs_c);
            out.defs.push((format!("{alias}/{n}"), it.params.clone(), ns_expr(&body, &alias, &local)));
        }
    }
    out
}

/// Assert the frame + effect for one action into `solver`, given the action's params bound in `aenv`.
/// Returns the set of written observable names (so callers know a post-vocabulary exists).
fn assert_effect_frame<'c>(
    enc: &mut Enc<'c>,
    solver: &Solver<'c>,
    ens: &Expr,
    aenv: &Env<'c>,
    suffix: &str,
) -> Result<Vec<String>, String> {
    let writes = effect_writes(ens);
    // group writes by observable
    let mut by_obs: HashMap<String, Vec<&Write>> = HashMap::new();
    for w in &writes {
        if enc.obs.contains_key(&w.obs) {
            by_obs.entry(w.obs.clone()).or_default().push(w);
        }
    }
    // post funcdecls
    for name in by_obs.keys() {
        let o = &enc.obs[name];
        let dsorts: Vec<Sort<'c>> = o.domain.iter().map(|s| enc.sort(s)).collect();
        let drefs: Vec<&Sort<'c>> = dsorts.iter().collect();
        let range = enc.sort(&o.range);
        let fd = FuncDecl::new(enc.ctx, format!("{name}__post{suffix}").as_str(), &drefs, &range);
        enc.post.insert(name.clone(), fd);
    }
    for (name, wl) in &by_obs {
        let o = &enc.obs[name];
        let is_bool_obs = is_bool(&o.range);
        // fresh universally-quantified argument tuple
        let xs: Vec<Dynamic<'c>> =
            o.domain.iter().enumerate().map(|(i, s)| enc.fresh(&format!("fx{i}_{name}"), s)).collect();
        let x_exprs: Vec<Expr> = Vec::new(); // placeholder, xs are already Dynamics
        let _ = x_exprs;
        let pre_app = {
            let refs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
            enc.pre[name].apply(&refs)
        };
        let post_app = {
            let refs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
            enc.post[name].apply(&refs)
        };
        // per write: hit condition (over fixed argument positions only) and an env binding the bulk-update's
        // quantified variables to the free argument positions, so the rhs reads in terms of them.
        let write_hit_env = |enc: &Enc<'c>, w: &Write| -> Result<(Bool<'c>, Env<'c>), String> {
            let mut wenv = aenv.child();
            let mut hits: Vec<Bool<'c>> = Vec::new();
            for (j, arg) in w.args.iter().enumerate() {
                if let Expr::Name(v) = arg {
                    if let Some((bn, bt)) = w.bound.iter().find(|(n, _)| n == v) {
                        wenv.bind(bn, xs[j].clone(), bt);
                        continue; // a bulk-update position ranges freely — no equality
                    }
                }
                let tgt = enc.tdyn(arg, aenv, Mode::Pre)?;
                hits.push(xs[j]._eq(&tgt));
            }
            let hit_refs: Vec<&Bool<'c>> = hits.iter().collect();
            let hit = if hit_refs.is_empty() {
                Bool::from_bool(enc.ctx, true)
            } else {
                Bool::and(enc.ctx, &hit_refs)
            };
            Ok((hit, wenv))
        };
        let frame_eq = if is_bool_obs {
            let mut val = pre_app.as_bool().ok_or("pre not bool")?;
            for w in wl {
                let (hit, wenv) = write_hit_env(enc, w)?;
                let rhs = enc.tbool(&w.rhs, &wenv, Mode::Pre)?;
                val = hit.ite(&rhs, &val);
            }
            post_app.as_bool().ok_or("post not bool")?._eq(&val)
        } else {
            let mut val = pre_app.as_int().ok_or("pre not int")?;
            for w in wl {
                let (hit, wenv) = write_hit_env(enc, w)?;
                let rhs = enc.tint(&w.rhs, &wenv, Mode::Pre)?;
                val = hit.ite(&rhs, &val);
            }
            post_app.as_int().ok_or("post not int")?._eq(&val)
        };
        let xrefs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
        solver.assert(&z3::ast::forall_const(enc.ctx, &xrefs, &[], &frame_eq));
    }
    Ok(by_obs.keys().cloned().collect())
}

/// Bind an item's parameters (fault or action) to fresh consts of their declared types.
fn bind_params<'c>(enc: &Enc<'c>, env: &mut Env<'c>, it: &Item) -> Result<Vec<Dynamic<'c>>, String> {
    let mut cs = Vec::new();
    for (i, name) in it.params.iter().enumerate() {
        let ty = it.param_types.get(i).filter(|s| !s.is_empty()).cloned();
        let Some(ty) = ty else {
            return Err(format!("parameter `{name}` has no declared type"));
        };
        let c = enc.fresh(name, &ty);
        env.bind(name, c.clone(), &ty);
        cs.push(c);
    }
    Ok(cs)
}

/// Discharge `prevent <fault_name> by <cited>` inductively across every action, asserting the cited
/// invariants and the component's axioms as hypotheses. Returns a single aggregate verdict.
pub fn prevent_inductive(module: &Module, src: &str, fault_name: &str, cited: &[String]) -> Verdict {
    let Some(d) = module.decls.iter().find(|d| {
        d.items.iter().any(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name))
    }) else {
        return Verdict::Unsupported(format!("no component declares fault `{fault_name}`"));
    };
    let mut cfg = Config::new();
    // hang backstop: even if the QAG guard misjudges the fragment, Z3 returns `unknown` rather than diverge
    cfg.set_param_value("timeout", "10000");
    let ctx = Context::new(&cfg);
    let imported = import_bundle(d, module, src);
    let mut enc = match build_enc(&ctx, d, src, &imported) {
        Ok(e) => e,
        Err(u) => return Verdict::Unsupported(u),
    };
    // component defs plus imported contract definitions (Q/chosen_at, …)
    let mut defs = defs_of(d, src);
    for (name, params, body) in &imported.defs {
        defs.insert(name.clone(), (params.clone(), body.clone()));
    }

    let fault_it =
        d.items.iter().find(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name)).unwrap();
    let Some(fbsp) = fault_it.body else {
        return Verdict::Unsupported("fault has no body".into());
    };
    if fault_it.params.is_empty() {
        return Verdict::Unsupported("fault has no parameters".into());
    }
    let fault_body = parse_body(fbsp, src, &defs);

    // axioms: the component's own plus those imported from its contracts (Q/intersect, …), kept named so the
    // fragment guard can localise a cycle to the clause that induces it
    let mut named_axioms: Vec<(String, Expr)> = d
        .items
        .iter()
        .filter(|it| it.kind == ItemKind::Axiom && it.body.is_some())
        .map(|it| (it.name.clone().unwrap_or_default(), parse_body(it.body.unwrap(), src, &defs)))
        .collect();
    for (name, body) in &imported.axioms {
        named_axioms.push((name.clone(), body.clone()));
    }
    let axiom_names: HashSet<String> = named_axioms.iter().map(|(n, _)| n.clone()).collect();

    // A cited name is either an INVARIANT (assumed pre, and proved inductive) or an AXIOM (rigid — already
    // asserted globally, so a citation of it is redundant-but-legal, exactly as the research specs write
    // `… by …, Q/intersect`). Anything else is an error.
    let mut cited_invs: Vec<(String, Expr)> = Vec::new();
    for name in cited {
        if let Some(it) = d
            .items
            .iter()
            .find(|it| it.kind == ItemKind::Invariant && it.name.as_deref() == Some(name.as_str()))
        {
            let Some(body_src) = it.effective_body_src(src) else {
                return Verdict::Unsupported(format!("cited invariant `{name}` has no body"));
            };
            // rely-conditioned invariant desugars to `(Y) implies (B)` before inlining defs
            let body = crate::monitor::inline_defs(&crate::expr::parse_predicate(&body_src).0, &defs);
            cited_invs.push((name.clone(), body));
        } else if axiom_names.contains(name) {
            // rigid axiom (component or imported), already in `axioms`; nothing to add
        } else {
            return Verdict::Unsupported(format!("cited `{name}` is neither an invariant nor an axiom"));
        }
    }

    // EPR fragment guard: if the VC's quantifier-alternation graph has a cycle, Z3 can't be trusted to
    // decide it — refuse with the inducing cycle (localised to the clause that closes it) rather than rely
    // on an MBQI fluke.
    {
        let mut formulas: Vec<(String, &Expr)> = vec![(format!("fault {fault_name}"), &fault_body)];
        formulas.extend(named_axioms.iter().map(|(n, e)| (n.clone(), e)));
        formulas.extend(cited_invs.iter().map(|(n, e)| (n.clone(), e)));
        if let Some((cycle, why)) = qag_cycle(&enc.obs, &formulas) {
            let because = if why.is_empty() { String::new() } else { format!(" — {}", why.join("; ")) };
            return Verdict::Unsupported(format!("not-in-epr: {}{}", cycle.join(" -> "), because));
        }
    }

    // Base case: an `init` must establish the cited invariants and exclude the fault. Without one, we prove
    // only the inductive step (the diagnostic says so). With one, a green result is a full safety proof.
    if let Some(init_it) = d.items.iter().find(|it| it.kind == ItemKind::Init) {
        if let Some(isp) = init_it.body {
            let init = parse_body(isp, src, &defs);
            let base_env = Env::new();
            let solver = Solver::new(&ctx);
            for (_, ax) in &named_axioms {
                match enc.tbool(ax, &base_env, Mode::Pre) {
                    Ok(b) => solver.assert(&b),
                    Err(u) => return Verdict::Unsupported(format!("axiom: {u}")),
                }
            }
            match enc.tbool(&init, &base_env, Mode::Pre) {
                Ok(b) => solver.assert(&b),
                Err(u) => return Verdict::Unsupported(format!("init: {u}")),
            }
            for (name, inv) in &cited_invs {
                solver.push();
                let inv_b = match enc.tbool(inv, &base_env, Mode::Pre) {
                    Ok(b) => b,
                    Err(u) => return Verdict::Unsupported(format!("init invariant: {u}")),
                };
                solver.assert(&inv_b.not());
                let r = solver.check();
                solver.pop(1);
                match r {
                    SatResult::Unsat => {}
                    SatResult::Unknown => return Verdict::Unknown,
                    SatResult::Sat => {
                        return Verdict::Refuted(format!("the initial state does not establish cited invariant `{name}`"));
                    }
                }
            }
            solver.push();
            let mut fenv = Env::new();
            let cs = match bind_params(&enc, &mut fenv, fault_it) {
                Ok(c) => c,
                Err(u) => return Verdict::Unsupported(u),
            };
            let body = match enc.tbool(&fault_body, &fenv, Mode::Pre) {
                Ok(b) => b,
                Err(u) => return Verdict::Unsupported(format!("init fault: {u}")),
            };
            let refs: Vec<&dyn Ast> = cs.iter().map(|d| d as &dyn Ast).collect();
            solver.assert(&z3::ast::exists_const(&ctx, &refs, &[], &body));
            let r = solver.check();
            solver.pop(1);
            match r {
                SatResult::Unsat => {}
                SatResult::Unknown => return Verdict::Unknown,
                SatResult::Sat => {
                    return Verdict::Refuted(format!("the initial state already admits fault `{fault_name}`"));
                }
            }
        }
    }

    let actions: Vec<&Item> = d.items.iter().filter(|it| it.kind == ItemKind::Action).collect();
    if actions.is_empty() {
        return Verdict::Unsupported("no actions".into());
    }

    let mut any_action_writes_fault = false;
    let mut not_inductive: Option<(String, String, String)> = None; // (invariant, breaking action, witness)

    for act in &actions {
        let Some(ens) = act.ensures_expr(src) else { continue };
        let ens = crate::monitor::inline_defs(&ens, &defs);
        let writes = effect_writes(&ens);
        let act_name = act.name.clone().unwrap_or_default();
        // does this action write an observable the fault reads? any cited invariant reads?
        let touches_fault = writes.iter().any(|w| fault_reads(&fault_body, &w.obs));
        let touches_inv = cited_invs.iter().any(|(_, inv)| writes.iter().any(|w| fault_reads(inv, &w.obs)));
        if !touches_fault && !touches_inv {
            continue; // irrelevant to this obligation
        }

        let solver = Solver::new(&ctx);
        enc.post.clear();

        // action params
        let mut aenv = Env::new();
        if let Err(u) = bind_params(&enc, &mut aenv, act) {
            return Verdict::Unsupported(u);
        }
        // effect + frame (populates enc.post for written observables)
        if let Err(u) = assert_effect_frame(&mut enc, &solver, &ens, &aenv, "") {
            return Verdict::Unsupported(format!("effect/frame: {u}"));
        }
        // guard
        if let Some(rsp) = act.requires {
            let req = crate::monitor::inline_defs(&crate::expr::parse_predicate(rsp.slice(src).trim()).0, &defs);
            match enc.tbool(&req, &aenv, Mode::Pre) {
                Ok(g) => solver.assert(&g),
                Err(u) => return Verdict::Unsupported(format!("guard: {u}")),
            }
        }
        // shared hypotheses: axioms (rigid), every cited invariant (pre), and ¬fault (pre)
        let empty = Env::new();
        for (_, ax) in &named_axioms {
            match enc.tbool(ax, &empty, Mode::Pre) {
                Ok(b) => solver.assert(&b),
                Err(u) => return Verdict::Unsupported(format!("axiom: {u}")),
            }
        }
        for (_, inv) in &cited_invs {
            match enc.tbool(inv, &empty, Mode::Pre) {
                Ok(b) => solver.assert(&b),
                Err(u) => return Verdict::Unsupported(format!("invariant: {u}")),
            }
        }
        {
            let mut fenv = Env::new();
            let cs = match bind_params(&enc, &mut fenv, fault_it) {
                Ok(c) => c,
                Err(u) => return Verdict::Unsupported(u),
            };
            let body = match enc.tbool(&fault_body, &fenv, Mode::Pre) {
                Ok(b) => b,
                Err(u) => return Verdict::Unsupported(format!("fault pre: {u}")),
            };
            let refs: Vec<&dyn Ast> = cs.iter().map(|d| d as &dyn Ast).collect();
            solver.assert(&z3::ast::forall_const(&ctx, &refs, &[], &body.not()));
        }

        // goal 1 — can this action reach the fault? Bind the fault params as named consts (∃ elided: they
        // are fresh) so a SAT model yields a concrete witness.
        if touches_fault {
            any_action_writes_fault = true;
            solver.push();
            let mut genv = Env::new();
            let cs = match bind_params(&enc, &mut genv, fault_it) {
                Ok(c) => c,
                Err(u) => return Verdict::Unsupported(u),
            };
            let body = match enc.tbool(&fault_body, &genv, Mode::Post) {
                Ok(b) => b,
                Err(u) => return Verdict::Unsupported(format!("fault post: {u}")),
            };
            solver.assert(&body);
            let r = solver.check();
            let refuted = match r {
                SatResult::Unsat => None,
                SatResult::Unknown => Some(Verdict::Unknown),
                SatResult::Sat => {
                    let binds: Vec<(String, Dynamic)> =
                        fault_it.params.iter().cloned().zip(cs.iter().cloned()).collect();
                    let cti = cti_witness(&solver, &binds);
                    Some(Verdict::Refuted(format!(
                        "action `{act_name}` can reach fault `{fault_name}` even under {} — {cti}",
                        if cited.is_empty() { "the stated invariants".into() } else { cited.join(", ") }
                    )))
                }
            };
            solver.pop(1);
            if let Some(v) = refuted {
                return v;
            }
        }

        // goal 2.. — is each cited invariant preserved by this action? Peel its ∀-prefix into named consts
        // and assert the negated body, so a SAT model names the binding that breaks it.
        for (name, inv) in &cited_invs {
            solver.push();
            let (qvars, body_e) = peel_forall(inv);
            let mut ienv = Env::new();
            let mut binds: Vec<(String, Dynamic)> = Vec::new();
            for (v, t) in &qvars {
                let c = enc.fresh(v, t);
                ienv.bind(v, c.clone(), t);
                binds.push((v.clone(), c));
            }
            let body = match enc.tbool(body_e, &ienv, Mode::Post) {
                Ok(b) => b,
                Err(u) => return Verdict::Unsupported(format!("invariant post: {u}")),
            };
            solver.assert(&body.not());
            let r = solver.check();
            match r {
                SatResult::Unsat => {}
                SatResult::Unknown => {
                    solver.pop(1);
                    return Verdict::Unknown;
                }
                SatResult::Sat => {
                    let cti = cti_witness(&solver, &binds);
                    not_inductive.get_or_insert((name.clone(), act_name.clone(), cti));
                }
            }
            solver.pop(1);
        }
    }

    if !any_action_writes_fault {
        return Verdict::Unsupported("no fault-writing action (fall back to per-action report)".into());
    }
    if let Some((inv, act, cti)) = not_inductive {
        return Verdict::Refuted(format!(
            "the cited invariant `{inv}` is not itself inductive: action `{act}` can break it ({cti}), so the citation is not a standing hypothesis"
        ));
    }
    Verdict::Proved
}

// ---------------------------------------------------------------------------
// QAG stratification guard (the EPR fragment check).
//
// A VC is in the decidable EPR fragment iff its quantifier-alternation graph is acyclic (Padon et al.,
// POPL'16; Ivy's decidability doc). We build a per-sort approximation of that graph and refuse a cyclic
// one rather than hand Z3 something it can only answer with `unknown`/divergence. Edges come from two
// sources: FUNCTION symbols f : A → B draw A → B (relations, with bool range, draw none), and an
// existential `some y : B` nested under universals of sorts A₁… draws Aᵢ → B (Skolem function Aᵢ → B).

/// The QAG edge set, each edge tagged with a human explanation of what induced it (for localisation).
type Edges = HashMap<(String, String), String>;

/// Function/relation symbol edges: a function (entity range) draws domain-sort → range-sort; a relation
/// (bool range) or numeric attribute draws nothing.
fn qag_function_edges(obs: &HashMap<String, Obs>, edges: &mut Edges) {
    // iterate in sorted name order so the recorded edge provenance is deterministic (HashMap order is not)
    let mut names: Vec<&String> = obs.keys().collect();
    names.sort();
    for name in names {
        let o = &obs[name];
        if o.domain.is_empty() || is_prim(&o.range) {
            continue;
        }
        for a in &o.domain {
            if !is_prim(a) {
                edges
                    .entry((a.clone(), o.range.clone()))
                    .or_insert_with(|| format!("function symbol `{name}` from {a} to {}", o.range));
            }
        }
    }
}

/// Existential-under-universal edges, POLARITY-AWARE. Under an odd number of negations a `∀` Skolemises
/// like a `∃` (and draws edges) and vice versa, so a surface-only walk misses real cycles. `pos` is the
/// current polarity (true = positive/asserted, false = under an odd negation). At the effective polarity a
/// binder is universal (extends the enclosing set) or existential (draws an edge from each enclosing sort).
fn qag_quant_edges(e: &Expr, univ: &[String], pos: bool, label: &str, edges: &mut Edges) {
    match e {
        Expr::Quant { q, ty, body, .. } => {
            // effective role of the binder at this polarity; `no x :: P` == `∀x ¬P`, so its body is negated
            let universal = match q {
                Quant::Every | Quant::No => pos,
                Quant::Some | Quant::ExistsOne => !pos,
            };
            let body_pos = if matches!(q, Quant::No) { !pos } else { pos };
            if universal {
                let mut u = univ.to_vec();
                if let Some(t) = ty {
                    u.push(t.clone());
                }
                qag_quant_edges(body, &u, body_pos, label, edges);
            } else {
                if let Some(t) = ty {
                    for s in univ {
                        edges.entry((s.clone(), t.clone())).or_insert_with(|| {
                            format!("`{label}` has an existential over {t} nested under a universal over {s}")
                        });
                    }
                }
                qag_quant_edges(body, univ, body_pos, label, edges);
            }
        }
        Expr::Sum { ty, body, .. } => {
            let mut u = univ.to_vec();
            if let Some(t) = ty {
                u.push(t.clone());
            }
            qag_quant_edges(body, &u, pos, label, edges);
        }
        Expr::Unary { op: UnOp::Not, e } => qag_quant_edges(e, univ, !pos, label, edges),
        Expr::Binary { op: BinOp::Implies, lhs, rhs } => {
            qag_quant_edges(lhs, univ, !pos, label, edges); // antecedent is negated
            qag_quant_edges(rhs, univ, pos, label, edges);
        }
        Expr::Binary { lhs, rhs, .. } => {
            qag_quant_edges(lhs, univ, pos, label, edges);
            qag_quant_edges(rhs, univ, pos, label, edges);
        }
        Expr::Unary { e, .. } => qag_quant_edges(e, univ, pos, label, edges),
        Expr::Cond { cond, then_, els } => {
            // a condition sits in both polarities; be conservative and walk it both ways
            qag_quant_edges(cond, univ, pos, label, edges);
            qag_quant_edges(cond, univ, !pos, label, edges);
            qag_quant_edges(then_, univ, pos, label, edges);
            qag_quant_edges(els, univ, pos, label, edges);
        }
        Expr::App { head, args } => {
            qag_quant_edges(head, univ, pos, label, edges);
            args.iter().for_each(|a| qag_quant_edges(a, univ, pos, label, edges));
        }
        Expr::Field { base, .. } => qag_quant_edges(base, univ, pos, label, edges),
        _ => {}
    }
}

/// Return a cycle in the edge set as a readable node path (`A -> B -> A`), or None if acyclic.
/// DETERMINISTIC: nodes and adjacency are held in sorted (BTree) order so the same spec always reports the
/// same cycle (HashMap iteration order is randomised per run, which made this stochastic). A self-loop is
/// preferred — it is the shortest, clearest cycle and the common case (e.g. `∃x:T` under `∀x:T`).
fn qag_find_cycle(edges: &Edges) -> Option<Vec<String>> {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (a, b) in edges.keys() {
        adj.entry(a).or_default().push(b);
    }
    for succ in adj.values_mut() {
        succ.sort_unstable();
        succ.dedup();
    }
    // prefer a self-loop (A -> A), scanning nodes in sorted order
    for (&n, succ) in &adj {
        if succ.contains(&n) {
            return Some(vec![n.to_string(), n.to_string()]);
        }
    }
    // otherwise a deterministic DFS (sorted start nodes, sorted neighbours) yields a stable cycle
    let starts: Vec<&str> = adj.keys().copied().collect(); // BTreeMap keys are already sorted
    for start in starts {
        let mut stack: Vec<(&str, Vec<String>)> = vec![(start, vec![start.to_string()])];
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        while let Some((node, path)) = stack.pop() {
            if !seen.insert(node) {
                continue;
            }
            // push in reverse so the smallest neighbour is explored first (LIFO), for a stable, tidy path
            for &next in adj.get(node).into_iter().flatten().rev() {
                if let Some(pos) = path.iter().position(|p| p == next) {
                    let mut cyc = path[pos..].to_vec();
                    cyc.push(next.to_string());
                    return Some(cyc);
                }
                let mut np = path.clone();
                np.push(next.to_string());
                stack.push((next, np));
            }
        }
    }
    None
}

/// Build the QAG from the named theory formulas (fault, cited invariants, axioms) plus the function symbols.
/// Returns the cycle path and the localised explanations of the edges that close it, or None if acyclic.
fn qag_cycle(obs: &HashMap<String, Obs>, formulas: &[(String, &Expr)]) -> Option<(Vec<String>, Vec<String>)> {
    let mut edges: Edges = HashMap::new();
    qag_function_edges(obs, &mut edges);
    // Each theory formula appears in the VC both as a positive hypothesis and (via the negated goal, for the
    // fault and each invariant) at negative polarity. Walk both so no alternation edge is missed.
    for (name, f) in formulas {
        qag_quant_edges(f, &[], true, name, &mut edges);
        qag_quant_edges(f, &[], false, name, &mut edges);
    }
    let cycle = qag_find_cycle(&edges)?;
    // localise: the explanations for the edges that make up the cycle
    let mut why: Vec<String> = Vec::new();
    for w in cycle.windows(2) {
        if let Some(desc) = edges.get(&(w[0].clone(), w[1].clone())) {
            if !why.contains(desc) {
                why.push(desc.clone());
            }
        }
    }
    Some((cycle, why))
}

/// Peel the leading universal binders off an invariant, returning the (var, type) pairs and the inner body.
/// `every n0, n1 : Node :: P` yields ([(n0,Node),(n1,Node)], P). A non-universal invariant yields ([], self).
fn peel_forall(e: &Expr) -> (Vec<(String, String)>, &Expr) {
    let mut vars = Vec::new();
    let mut cur = e;
    while let Expr::Quant { q: Quant::Every, vars: vs, ty: Some(t), body } = cur {
        for v in vs {
            vars.push((v.clone(), t.clone()));
        }
        cur = body;
    }
    (vars, cur)
}

/// Read a counterexample binding out of the solver's model: `n0=Node!0, n1=Node!1, …`.
fn cti_witness<'c>(solver: &Solver<'c>, binds: &[(String, Dynamic<'c>)]) -> String {
    let Some(m) = solver.get_model() else { return "witness unavailable".into() };
    let parts: Vec<String> = binds
        .iter()
        .map(|(n, c)| match m.eval(c, true) {
            Some(v) => format!("{n}={v}"),
            None => format!("{n}=?"),
        })
        .collect();
    if parts.is_empty() {
        "counterexample state exists".into()
    } else {
        format!("counterexample {}", parts.join(", "))
    }
}

/// Does the fault body read observable `obs`?
fn fault_reads(body: &Expr, obs: &str) -> bool {
    match body {
        Expr::App { head, args } => {
            let here = matches!(head.as_ref(), Expr::Name(f) if f == obs);
            here || args.iter().any(|a| fault_reads(a, obs))
        }
        Expr::Field { base, name } => name == obs || fault_reads(base, obs),
        // a bare name reads a nullary observable (`available >= 0`)
        Expr::Name(n) => n == obs,
        Expr::Binary { lhs, rhs, .. } => fault_reads(lhs, obs) || fault_reads(rhs, obs),
        Expr::Unary { e, .. } => fault_reads(e, obs),
        Expr::Quant { body, .. } | Expr::Sum { body, .. } => fault_reads(body, obs),
        Expr::Cond { cond, then_, els } => {
            fault_reads(cond, obs) || fault_reads(then_, obs) || fault_reads(els, obs)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Invariant-confluence (coordination-avoidance) — the semantic dual of the frame-based anomaly surface.
//
// analyse::anomaly_surface is STRUCTURAL: it reports that two actions conflict and which invariants the
// conflict touches. This pass decides the sharp, semantic question (Bailis et al., VLDB'15): given two
// concurrent instances of actions A and B, EACH of which preserves invariant I on its own, can the MERGE
// of their effects violate I? If yes, I is not invariant-confluent under {A, B} — coordination is required
// to preserve it. If no, the merge provably preserves I, so A ∥ B is safe to run coordination-free.
//
// Per (A, B, I), with A's and B's entity parameters taken DISTINCT (the concurrent-different-key case):
//   preserves(A, I): I(pre) ∧ axioms ∧ guard_A ∧ ¬I(post_A)                              UNSAT ⇒ A keeps I
//   preserves(B, I): likewise                                                            UNSAT ⇒ B keeps I
//   merge:           I(pre) ∧ axioms ∧ guard_A ∧ guard_B ∧ distinct ∧ ¬I(post_{A then B})  SAT ⇒ breaks I
// A pair is reported NeedsCoordination only when both singles preserve and the merge breaks I, so the
// verdict is genuinely about concurrency, not a plain single-action preservation bug. The QAG/EPR guard is
// intentionally not run here: a SAT model is a sound counterexample regardless of fragment, and a definite
// UNSAT from Z3 is a real proof; only an `unknown` is reported (as Unknown), backstopped by the timeout.

#[derive(Debug, Clone, PartialEq)]
pub enum ConfVerdict {
    /// The concurrent merge provably preserves the invariant — safe coordination-free.
    Confluent,
    /// The merge can break the invariant even though each action alone preserves it; witness attached.
    NeedsCoordination(String),
    /// An individual action already breaks the invariant — a preservation bug, not a coordination story.
    NotSingleInductive(String),
    Unknown,
    Unsupported(String),
}

#[derive(Debug, Clone)]
pub struct ConfluenceFinding {
    pub component: String,
    pub action_a: String,
    pub action_b: String,
    pub invariant: String,
    pub verdict: ConfVerdict,
}

/// Rename a free variable `from` to `to` throughout an expression, respecting quantifier shadowing.
fn rename_var(e: &Expr, from: &str, to: &str) -> Expr {
    match e {
        Expr::Name(n) if n == from => Expr::Name(to.into()),
        Expr::App { head, args } => Expr::App {
            head: Box::new(rename_var(head, from, to)),
            args: args.iter().map(|a| rename_var(a, from, to)).collect(),
        },
        Expr::Field { base, name } => {
            Expr::Field { base: Box::new(rename_var(base, from, to)), name: name.clone() }
        }
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: op.clone(),
            lhs: Box::new(rename_var(lhs, from, to)),
            rhs: Box::new(rename_var(rhs, from, to)),
        },
        Expr::Unary { op, e } => Expr::Unary { op: op.clone(), e: Box::new(rename_var(e, from, to)) },
        Expr::Cond { cond, then_, els } => Expr::Cond {
            cond: Box::new(rename_var(cond, from, to)),
            then_: Box::new(rename_var(then_, from, to)),
            els: Box::new(rename_var(els, from, to)),
        },
        Expr::Quant { q, vars, ty, body } if !vars.iter().any(|v| v == from) => Expr::Quant {
            q: q.clone(),
            vars: vars.clone(),
            ty: ty.clone(),
            body: Box::new(rename_var(body, from, to)),
        },
        _ => e.clone(),
    }
}

/// One action instance to apply concurrently: its ensures, optional guard, and typed parameters.
struct Instance {
    ens: Expr,
    req: Option<Expr>,
    params: Vec<(String, String)>,
}

/// Run one confluence sub-check: from a common pre-state S0 satisfying `inv` and the axioms, with EVERY
/// instance's guard evaluated at S0 (both concurrently enabled), apply the instances' effects SEQUENTIALLY
/// (each step's post becomes the next step's pre) and ask whether `inv` can fail at the final state. The
/// sequential fold is what makes shared read-modify-writes COMPOSE (two decrements of one pool land as −2,
/// not last-write-wins −1) while disjoint-key writes stay independent. SAT ⇒ the merge can break `inv`.
fn confluence_check<'c>(
    enc: &mut Enc<'c>,
    ctx: &'c Context,
    axioms: &[Expr],
    inv: &Expr,
    instances: &[&Instance],
    distinct: &[(String, String)],
) -> Result<(SatResult, String), String> {
    let solver = Solver::new(ctx);
    enc.post.clear();
    enc.rebuild_pre(); // start every sub-check from the canonical S0

    // bind every instance's parameters into one environment
    let mut env = Env::new();
    let mut by_name: HashMap<String, Dynamic<'c>> = HashMap::new();
    let mut ptype: HashMap<String, String> = HashMap::new();
    let mut binds: Vec<(String, Dynamic<'c>)> = Vec::new();
    for inst in instances {
        for (n, t) in &inst.params {
            let c = enc.fresh(n, t);
            env.bind(n, c.clone(), t);
            by_name.insert(n.clone(), c.clone());
            ptype.insert(n.clone(), t.clone());
            binds.push((n.clone(), c));
        }
    }
    for (a, b) in distinct {
        if let (Some(x), Some(y)) = (by_name.get(a), by_name.get(b)) {
            solver.assert(&x._eq(y).not());
        }
    }

    let empty = Env::new();
    // S0: axioms, the invariant, and EVERY guard hold at the common pre-state (all concurrently enabled)
    for ax in axioms {
        solver.assert(&enc.tbool(ax, &empty, Mode::Pre)?);
    }
    solver.assert(&enc.tbool(inv, &empty, Mode::Pre)?);
    for inst in instances {
        if let Some(r) = &inst.req {
            solver.assert(&enc.tbool(r, &env, Mode::Pre)?);
        }
    }

    // sequential effect fold: frame each instance (a distinct post-name per step), then commit its post into
    // `pre` for the next step so a shared location read-modified by a later step sees the earlier result.
    for (k, inst) in instances.iter().enumerate() {
        enc.post.clear();
        assert_effect_frame(enc, &solver, &inst.ens, &env, &k.to_string())?;
        if k + 1 < instances.len() {
            let written: Vec<String> = enc.post.keys().cloned().collect();
            for name in written {
                let fd = enc.post.remove(&name).unwrap();
                enc.pre.insert(name, fd);
            }
        }
    }
    // the invariant fails at the final state (Mode::Post reads the last step's writes, else the committed pre)
    solver.assert(&enc.tbool(inv, &empty, Mode::Post)?.not());
    let r = solver.check();

    let mut witness = if r == SatResult::Sat { cti_witness(&solver, &binds) } else { String::new() };
    // reveal the coupling: rigid `given` entity-functions that collapse two distinct params onto one key
    // (parent(a)=parent(a__b)) are exactly why "independent" instances interfere — surface them.
    if r == SatResult::Sat {
        if let Some(m) = solver.get_model() {
            let mut coupling: Vec<String> = Vec::new();
            for (an, bn) in distinct {
                let (Some(a), Some(b)) = (by_name.get(an), by_name.get(bn)) else { continue };
                let mut fns: Vec<(&String, &Obs)> = enc
                    .obs
                    .iter()
                    .filter(|(_, o)| o.domain.len() == 1 && !is_prim(&o.range) && !is_bool(&o.range))
                    .collect();
                fns.sort_by(|x, y| x.0.cmp(y.0));
                for (fname, o) in fns {
                    if ptype.get(an).map(|t| t == &o.domain[0]).unwrap_or(false) {
                        if let Some(fd) = enc.pre.get(fname) {
                            let fa = fd.apply(&[a as &dyn Ast]);
                            let fb = fd.apply(&[b as &dyn Ast]);
                            if let (Some(va), Some(vb)) = (m.eval(&fa, true), m.eval(&fb, true)) {
                                if format!("{va}") == format!("{vb}") {
                                    coupling.push(format!("{fname}({an})={fname}({bn})"));
                                }
                            }
                        }
                    }
                }
            }
            if !coupling.is_empty() {
                witness = format!("{witness} — coupled by {}", coupling.join(", "));
            }
        }
    }
    Ok((r, witness))
}

/// Decide invariant-confluence for every (action-pair, invariant) whose actions both write state the
/// invariant reads. Returns one finding per checked triple.
pub fn i_confluence(module: &Module, src: &str) -> Vec<ConfluenceFinding> {
    let mut out = Vec::new();
    for d in &module.decls {
        let cname = d.name.clone();
        let has_inv = d.items.iter().any(|it| it.kind == ItemKind::Invariant);
        let has_act = d.items.iter().any(|it| it.kind == ItemKind::Action);
        if !has_inv || !has_act {
            continue;
        }
        let mut cfg = Config::new();
        cfg.set_param_value("timeout", "10000");
        let ctx = Context::new(&cfg);
        let imported = import_bundle(d, module, src);
        let mut enc = match build_enc(&ctx, d, src, &imported) {
            Ok(e) => e,
            Err(u) => {
                out.push(ConfluenceFinding {
                    component: cname.clone(),
                    action_a: String::new(),
                    action_b: String::new(),
                    invariant: String::new(),
                    verdict: ConfVerdict::Unsupported(u),
                });
                continue;
            }
        };
        let mut defs = defs_of(d, src);
        for (name, params, body) in &imported.defs {
            defs.insert(name.clone(), (params.clone(), body.clone()));
        }
        let axioms: Vec<Expr> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Axiom && it.body.is_some())
            .map(|it| parse_body(it.body.unwrap(), src, &defs))
            .chain(imported.axioms.iter().map(|(_, e)| e.clone()))
            .collect();

        let invariants: Vec<(String, Expr)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Invariant)
            .filter_map(|it| {
                let name = it.name.clone().unwrap_or_default();
                let bsrc = it.effective_body_src(src)?;
                let body = crate::monitor::inline_defs(&crate::expr::parse_predicate(&bsrc).0, &defs);
                Some((name, body))
            })
            .collect();

        // action instances (only those that write)
        let actions: Vec<(&Item, Expr, Option<Expr>)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Action)
            .filter_map(|it| {
                let ens = crate::monitor::inline_defs(&it.ensures_expr(src)?, &defs);
                let req = it.requires.map(|rsp| {
                    crate::monitor::inline_defs(&crate::expr::parse_predicate(rsp.slice(src).trim()).0, &defs)
                });
                Some((it, ens, req))
            })
            .collect();

        let inst_of = |it: &Item, ens: &Expr, req: &Option<Expr>, suffix: &str| -> Instance {
            let mut ens = ens.clone();
            let mut req = req.clone();
            let mut params = Vec::new();
            for (i, p) in it.params.iter().enumerate() {
                let ty = it.param_types.get(i).cloned().unwrap_or_default();
                let newn = if suffix.is_empty() { p.clone() } else { format!("{p}{suffix}") };
                if !suffix.is_empty() {
                    ens = rename_var(&ens, p, &newn);
                    req = req.map(|r| rename_var(&r, p, &newn));
                }
                params.push((newn, ty));
            }
            Instance { ens, req, params }
        };

        for (iname, inv) in &invariants {
            for i in 0..actions.len() {
                for j in i..actions.len() {
                    let (a_it, a_ens, a_req) = &actions[i];
                    let (b_it, b_ens, b_req) = &actions[j];
                    // relevance: both actions must write some observable the invariant reads
                    let writes_touch = |ens: &Expr| {
                        effect_writes(ens).iter().any(|w| fault_reads(inv, &w.obs))
                    };
                    if !writes_touch(a_ens) || !writes_touch(b_ens) {
                        continue;
                    }
                    let inst_a = inst_of(a_it, a_ens, a_req, "");
                    let inst_b = inst_of(b_it, b_ens, b_req, "__b");
                    // distinct-key assumption: corresponding entity params of A and B taken different
                    let mut distinct = Vec::new();
                    for (k, (an, at)) in inst_a.params.iter().enumerate() {
                        if let Some((bn, bt)) = inst_b.params.get(k) {
                            if at == bt && !is_prim(at) {
                                distinct.push((an.clone(), bn.clone()));
                            }
                        }
                    }

                    let verdict = (|| {
                        let (pa, _) = confluence_check(&mut enc, &ctx, &axioms, inv, &[&inst_a], &[])?;
                        if pa == SatResult::Unknown {
                            return Ok(ConfVerdict::Unknown);
                        }
                        if pa == SatResult::Sat {
                            return Ok(ConfVerdict::NotSingleInductive(
                                a_it.name.clone().unwrap_or_default(),
                            ));
                        }
                        let (pb, _) = confluence_check(&mut enc, &ctx, &axioms, inv, &[&inst_b], &[])?;
                        if pb == SatResult::Unknown {
                            return Ok(ConfVerdict::Unknown);
                        }
                        if pb == SatResult::Sat {
                            return Ok(ConfVerdict::NotSingleInductive(
                                b_it.name.clone().unwrap_or_default(),
                            ));
                        }
                        let (mg, wit) =
                            confluence_check(&mut enc, &ctx, &axioms, inv, &[&inst_a, &inst_b], &distinct)?;
                        Ok(match mg {
                            SatResult::Unsat => ConfVerdict::Confluent,
                            SatResult::Unknown => ConfVerdict::Unknown,
                            SatResult::Sat => ConfVerdict::NeedsCoordination(wit),
                        })
                    })()
                    .unwrap_or_else(ConfVerdict::Unsupported);

                    out.push(ConfluenceFinding {
                        component: cname.clone(),
                        action_a: a_it.name.clone().unwrap_or_default(),
                        action_b: b_it.name.clone().unwrap_or_default(),
                        invariant: iname.clone(),
                        verdict,
                    });
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Semantic commutativity / schedule-independence (#46): the Newman lifting.
//
// Local confluence + termination ⇒ global confluence (Newman's lemma): if every pair of actions COMMUTES
// (applying A then B reaches the same state as B then A, from any common state where both are enabled), then
// any two schedules of the same multiset of operations reach ONE state — parallel execution equals sequential,
// the property a replicated / reordered / achronic system needs. The frame-based `commute()` is a structural
// SUFFICIENT condition (disjoint footprints); this decides the semantic question with Z3, so commuting-but-
// overlapping actions (two counter increments: +a then +b = +b then +a) are recognised, and genuinely
// order-dependent ones (two register writes) are refuted with a diverging witness.

#[derive(Debug, Clone)]
pub struct CommuteFinding {
    pub component: String,
    pub action_a: String,
    pub action_b: String,
    pub commutes: bool,
    pub witness: String,
}

/// Rebuild a funcdecl by an explicit name with observable `obs`'s domain/range sorts (Z3 returns the same
/// decl for the same name+sorts, so this recovers a frame's post decl or the canonical S0 decl by name).
fn decl_named<'c>(enc: &Enc<'c>, full: &str, obs: &str) -> FuncDecl<'c> {
    let o = &enc.obs[obs];
    let dsorts: Vec<Sort<'c>> = o.domain.iter().map(|s| enc.sort(s)).collect();
    let drefs: Vec<&Sort<'c>> = dsorts.iter().collect();
    FuncDecl::new(enc.ctx, full, &drefs, &enc.sort(&o.range))
}

/// Decide whether actions `a` and `b` commute: from a common S0 where both guards hold, is the state after
/// a-then-b equal to the state after b-then-a on every observable? UNSAT (no difference) ⇒ commute.
fn commute_check<'c>(
    enc: &mut Enc<'c>,
    ctx: &'c Context,
    axioms: &[Expr],
    a: &Instance,
    b: &Instance,
) -> Result<(SatResult, String), String> {
    let solver = Solver::new(ctx);
    enc.rebuild_pre();
    let mut env = Env::new();
    let mut binds: Vec<(String, Dynamic<'c>)> = Vec::new();
    for inst in [a, b] {
        for (n, t) in &inst.params {
            let c = enc.fresh(n, t);
            env.bind(n, c.clone(), t);
            binds.push((n.clone(), c));
        }
    }
    let empty = Env::new();
    for ax in axioms {
        solver.assert(&enc.tbool(ax, &empty, Mode::Pre)?);
    }
    // both enabled at the common pre-state
    if let Some(r) = &a.req {
        solver.assert(&enc.tbool(r, &env, Mode::Pre)?);
    }
    if let Some(r) = &b.req {
        solver.assert(&enc.tbool(r, &env, Mode::Pre)?);
    }

    // a-then-b: frame a over S0, commit into pre, frame b over the result
    enc.post.clear();
    let a1 = assert_effect_frame(enc, &solver, &a.ens, &env, "ab0")?;
    for o in &a1 {
        let fd = decl_named(enc, &format!("{o}__postab0"), o);
        enc.pre.insert(o.clone(), fd);
    }
    enc.post.clear();
    let ab_last = assert_effect_frame(enc, &solver, &b.ens, &env, "ab1")?;

    // b-then-a: reset to S0, then frame b, commit, frame a
    enc.rebuild_pre();
    enc.post.clear();
    let b1 = assert_effect_frame(enc, &solver, &b.ens, &env, "ba0")?;
    for o in &b1 {
        let fd = decl_named(enc, &format!("{o}__postba0"), o);
        enc.pre.insert(o.clone(), fd);
    }
    enc.post.clear();
    let ba_last = assert_effect_frame(enc, &solver, &a.ens, &env, "ba1")?;
    enc.rebuild_pre();

    // compare the two final states on every observable either order wrote
    let mut written: BTreeSet<String> = BTreeSet::new();
    written.extend(a1.iter().cloned());
    written.extend(ab_last.iter().cloned());
    written.extend(b1.iter().cloned());
    written.extend(ba_last.iter().cloned());

    let mut diffs: Vec<Bool<'c>> = Vec::new();
    // retain each observable's two final applications so a SAT model can report the diverging values
    let mut probes: Vec<(String, Dynamic<'c>, Dynamic<'c>)> = Vec::new();
    for o in &written {
        // AB-final decl for o: b's write (ab1) if present, else a's (ab0), else S0
        let ab_name =
            if ab_last.contains(o) { format!("{o}__postab1") } else if a1.contains(o) { format!("{o}__postab0") } else { o.clone() };
        let ba_name =
            if ba_last.contains(o) { format!("{o}__postba1") } else if b1.contains(o) { format!("{o}__postba0") } else { o.clone() };
        let abd = decl_named(enc, &ab_name, o);
        let bad = decl_named(enc, &ba_name, o);
        let od = &enc.obs[o];
        let xs: Vec<Dynamic<'c>> =
            od.domain.iter().enumerate().map(|(i, s)| enc.fresh(&format!("cx{i}_{o}"), s)).collect();
        let xrefs: Vec<&dyn Ast> = xs.iter().map(|d| d as &dyn Ast).collect();
        let ab_app = abd.apply(&xrefs);
        let ba_app = bad.apply(&xrefs);
        diffs.push(ab_app._eq(&ba_app).not());
        probes.push((o.clone(), ab_app, ba_app));
    }
    if diffs.is_empty() {
        return Ok((SatResult::Unsat, String::new()));
    }
    let refs: Vec<&Bool<'c>> = diffs.iter().collect();
    solver.assert(&Bool::or(ctx, &refs));
    let r = solver.check();
    let witness = if r == SatResult::Sat {
        let mut w = cti_witness(&solver, &binds);
        if let Some(m) = solver.get_model() {
            for (o, ab, ba) in &probes {
                if let (Some(av), Some(bv)) = (m.eval(ab, true), m.eval(ba, true)) {
                    if format!("{av}") != format!("{bv}") {
                        let diverge = format!("{o}: {av} (a;b) vs {bv} (b;a)");
                        w = if w == "counterexample state exists" { diverge } else { format!("{w}; {diverge}") };
                        break;
                    }
                }
            }
        }
        w
    } else {
        String::new()
    };
    Ok((r, witness))
}

/// Decide semantic commutativity for every pair of actions in a spec. If all pairs commute, the component is
/// schedule-independent (Newman: any interleaving of the same operations converges to one state).
pub fn schedule_independence(module: &Module, src: &str) -> Vec<CommuteFinding> {
    let mut out = Vec::new();
    for d in &module.decls {
        let cname = d.name.clone();
        if !d.items.iter().any(|it| it.kind == ItemKind::Action) {
            continue;
        }
        let mut cfg = Config::new();
        cfg.set_param_value("timeout", "10000");
        let ctx = Context::new(&cfg);
        let imported = import_bundle(d, module, src);
        let mut enc = match build_enc(&ctx, d, src, &imported) {
            Ok(e) => e,
            Err(_) => continue,
        };
        let mut defs = defs_of(d, src);
        for (name, params, body) in &imported.defs {
            defs.insert(name.clone(), (params.clone(), body.clone()));
        }
        let axioms: Vec<Expr> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Axiom && it.body.is_some())
            .map(|it| parse_body(it.body.unwrap(), src, &defs))
            .chain(imported.axioms.iter().map(|(_, e)| e.clone()))
            .collect();
        let actions: Vec<(&Item, Expr, Option<Expr>)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Action)
            .filter_map(|it| {
                let ens = crate::monitor::inline_defs(&it.ensures_expr(src)?, &defs);
                let req = it.requires.map(|rsp| {
                    crate::monitor::inline_defs(&crate::expr::parse_predicate(rsp.slice(src).trim()).0, &defs)
                });
                Some((it, ens, req))
            })
            .collect();

        let inst_of = |it: &Item, ens: &Expr, req: &Option<Expr>, suffix: &str| -> Instance {
            let mut ens = ens.clone();
            let mut req = req.clone();
            let mut params = Vec::new();
            for (i, p) in it.params.iter().enumerate() {
                let ty = it.param_types.get(i).cloned().unwrap_or_default();
                let newn = if suffix.is_empty() { p.clone() } else { format!("{p}{suffix}") };
                if !suffix.is_empty() {
                    ens = rename_var(&ens, p, &newn);
                    req = req.map(|r| rename_var(&r, p, &newn));
                }
                params.push((newn, ty));
            }
            Instance { ens, req, params }
        };

        for i in 0..actions.len() {
            for j in i..actions.len() {
                let (a_it, a_ens, a_req) = &actions[i];
                let (b_it, b_ens, b_req) = &actions[j];
                let inst_a = inst_of(a_it, a_ens, a_req, "");
                let inst_b = inst_of(b_it, b_ens, b_req, "__b");
                let (commutes, witness) = match commute_check(&mut enc, &ctx, &axioms, &inst_a, &inst_b) {
                    Ok((SatResult::Unsat, _)) => (true, String::new()),
                    Ok((SatResult::Sat, w)) => (false, w),
                    _ => continue, // unknown/unsupported: report nothing rather than a guess
                };
                out.push(CommuteFinding {
                    component: cname.clone(),
                    action_a: a_it.name.clone().unwrap_or_default(),
                    action_b: b_it.name.clone().unwrap_or_default(),
                    commutes,
                    witness,
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    // Toy consensus: agreement (no two nodes decide different values) over three entity sorts with
    // quantifier alternation, discharged with the quorum-intersection axiom. See milestone 1 in
    // frontier/epr-discharge-design.md.
    const BASE: &str = r#"-- allium: 4
component Consensus
  entity Node
  entity Group
  entity Value
  observable state member(Node, Group) : bool
  observable state vote(Node, Value) : bool
  observable state decision(Value) : bool
  axiom intersect means every q1 : Group :: every q2 : Group :: some n : Node :: member(n, q1) and member(n, q2)
  given chosen_at(g : Group, v : Value) means every n : Node :: member(n, g) implies vote(n, v)
  fault split_decision(v1 : Value, v2 : Value) means decision(v1) and decision(v2) and (not (v1 = v2))
  invariant single_vote means every n : Node :: every v : Value :: every w : Value :: (vote(n, v) and vote(n, w)) implies v = w
  invariant decision_backed means every v : Value :: decision(v) implies some g : Group :: chosen_at(g, v)
  action cast_vote(n : Node, v : Value) requires not (some w : Value :: vote(n, w)) ensures vote(n, v)
  action decide(v : Value, g : Group) requires chosen_at(g, v) ensures decision(v)
  prevent split_decision by single_vote, decision_backed
end
"#;

    fn discharge(src: &str, cited: &[&str]) -> Verdict {
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> = cited.iter().map(|s| s.to_string()).collect();
        prevent_inductive(&m, src, "split_decision", &cited)
    }

    #[test]
    fn agreement_proved_with_all_hypotheses() {
        assert_eq!(discharge(BASE, &["single_vote", "decision_backed"]), Verdict::Proved);
    }

    const BASE_WITH_INIT: &str = r#"-- allium: 4
component Consensus
  entity Node
  entity Group
  entity Value
  observable state member(Node, Group) : bool
  observable state vote(Node, Value) : bool
  observable state decision(Value) : bool
  axiom intersect means every q1 : Group :: every q2 : Group :: some n : Node :: member(n, q1) and member(n, q2)
  given chosen_at(g : Group, v : Value) means every n : Node :: member(n, g) implies vote(n, v)
  fault split_decision(v1 : Value, v2 : Value) means decision(v1) and decision(v2) and (not (v1 = v2))
  invariant single_vote means every n : Node :: every v : Value :: every w : Value :: (vote(n, v) and vote(n, w)) implies v = w
  invariant decision_backed means every v : Value :: decision(v) implies some g : Group :: chosen_at(g, v)
  init (every n : Node :: every v : Value :: not vote(n, v)) and (every v : Value :: not decision(v))
  action cast_vote(n : Node, v : Value) requires not (some w : Value :: vote(n, w)) ensures vote(n, v)
  action decide(v : Value, g : Group) requires chosen_at(g, v) ensures decision(v)
  prevent split_decision by single_vote, decision_backed
end
"#;

    #[test]
    fn base_case_verified_with_init() {
        // the empty initial state establishes both invariants and excludes the fault
        assert_eq!(discharge(BASE_WITH_INIT, &["single_vote", "decision_backed"]), Verdict::Proved);
    }

    #[test]
    fn base_case_refuted_when_init_admits_fault_region() {
        // an init that decides a value without establishing the invariants fails the base case
        let bad = BASE_WITH_INIT.replace(
            "init (every n : Node :: every v : Value :: not vote(n, v)) and (every v : Value :: not decision(v))",
            "init some v : Value :: decision(v)",
        );
        match discharge(&bad, &["single_vote", "decision_backed"]) {
            Verdict::Refuted(w) => assert!(w.contains("initial state"), "expected an init failure, got: {w}"),
            other => panic!("expected Refuted (base case), got {other:?}"),
        }
    }

    #[test]
    fn refuted_without_single_vote() {
        // a node could vote twice, so two quorums back different values
        assert!(matches!(discharge(BASE, &["decision_backed"]), Verdict::Refuted(_)));
    }

    #[test]
    fn refuted_without_decision_backed() {
        assert!(matches!(discharge(BASE, &["single_vote"]), Verdict::Refuted(_)));
    }

    #[test]
    fn refuted_without_intersection_axiom() {
        // remove the axiom: disjoint quorums can each decide a different value
        let no_ax: String = BASE.lines().filter(|l| !l.contains("axiom intersect")).collect::<Vec<_>>().join("\n");
        assert!(matches!(discharge(&no_ax, &["single_vote", "decision_backed"]), Verdict::Refuted(_)));
    }

    #[test]
    fn refuted_when_cited_invariant_not_inductive() {
        // drop cast_vote's guard: single_vote is no longer preserved
        let weak = BASE.replace(
            "action cast_vote(n : Node, v : Value) requires not (some w : Value :: vote(n, w)) ensures vote(n, v)",
            "action cast_vote(n : Node, v : Value) ensures vote(n, v)",
        );
        match discharge(&weak, &["single_vote", "decision_backed"]) {
            Verdict::Refuted(w) => assert!(w.contains("single_vote") && w.contains("inductive"), "got: {w}"),
            other => panic!("expected Refuted (single_vote not inductive), got {other:?}"),
        }
    }

    // Single-module leader election: exercises a FUNCTION symbol (idn : Node -> Id, injective) and a fixed
    // total order (le), with a cited axiom in the `by` list. See milestone 2 in the design doc.
    const ELECTION: &str = r#"-- allium: 4
component Election
  entity Node
  entity Id
  given idn(Node) : Id
  given le(Id, Id) : bool
  axiom le_refl  means every x : Id :: le(x, x)
  axiom le_trans means every x : Id :: every y : Id :: every z : Id :: (le(x, y) and le(y, z)) implies le(x, z)
  axiom le_anti  means every x : Id :: every y : Id :: (le(x, y) and le(y, x)) implies x = y
  axiom le_total means every x : Id :: every y : Id :: le(x, y) or le(y, x)
  axiom idn_inj  means every m : Node :: every n : Node :: idn(m) = idn(n) implies m = n
  observable state leader(Node) : bool
  fault two_leaders(x : Node, y : Node) means leader(x) and leader(y) and (not (x = y))
  invariant leader_has_max means every x : Node :: every y : Node :: leader(x) implies le(idn(y), idn(x))
  action elect(x : Node) requires every y : Node :: le(idn(y), idn(x)) ensures leader(x)
  prevent two_leaders by leader_has_max, idn_inj
end
"#;

    fn discharge_election(src: &str) -> Verdict {
        let m = crate::analyse::analyse(src).module;
        prevent_inductive(&m, src, "two_leaders", &["leader_has_max".into(), "idn_inj".into()])
    }

    #[test]
    fn election_proved_with_function_symbol_and_cited_axiom() {
        // a function symbol (idn) and a cited axiom (idn_inj) both go through
        assert_eq!(discharge_election(ELECTION), Verdict::Proved);
    }

    #[test]
    fn election_refuted_without_injectivity() {
        let no_inj: String =
            ELECTION.lines().filter(|l| !l.contains("axiom idn_inj")).collect::<Vec<_>>().join("\n");
        // idn_inj is still cited but no longer an axiom nor invariant -> unsupported citation; drop it too
        let no_inj = no_inj.replace("by leader_has_max, idn_inj", "by leader_has_max");
        assert!(matches!(discharge_election_cited(&no_inj, &["leader_has_max"]), Verdict::Refuted(_)));
    }

    #[test]
    fn election_refuted_without_antisymmetry() {
        let no_anti: String =
            ELECTION.lines().filter(|l| !l.contains("axiom le_anti")).collect::<Vec<_>>().join("\n");
        assert!(matches!(discharge_election(&no_anti), Verdict::Refuted(_)));
    }

    fn discharge_election_cited(src: &str, cited: &[&str]) -> Verdict {
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> = cited.iter().map(|s| s.to_string()).collect();
        prevent_inductive(&m, src, "two_leaders", &cited)
    }

    #[test]
    fn consensus_is_in_epr() {
        // the toy-consensus QAG is Value -> Group -> Node, acyclic
        let m = crate::analyse::analyse(BASE).module;
        assert_eq!(discharge(BASE, &["single_vote", "decision_backed"]), Verdict::Proved);
        let _ = m;
    }

    // Functor form: consensus parameterised by a Quorum contract, referring to `Q/Node`, `Q/member`,
    // `Q/intersect`. The discharge must pull the contract's axiom across the module boundary.
    const FUNCTOR: &str = r#"-- allium: 4
contract Quorum
  entity Node
  entity Group
  given member(Node, Group)
  axiom intersect means every q1 : Group :: every q2 : Group :: some n : Node :: member(n, q1) and member(n, q2)
end

component Consensus (Q : Quorum)
  entity Value
  observable state vote(Q/Node, Value) : bool
  observable state decision(Value) : bool
  given chosen_at(g : Q/Group, v : Value) means every n : Q/Node :: Q/member(n, g) implies vote(n, v)
  fault split_decision(v1 : Value, v2 : Value) means decision(v1) and decision(v2) and (not (v1 = v2))
  invariant single_vote means every n : Q/Node :: every v : Value :: every w : Value :: (vote(n, v) and vote(n, w)) implies v = w
  invariant decision_backed means every v : Value :: decision(v) implies some g : Q/Group :: chosen_at(g, v)
  action cast_vote(n : Q/Node, v : Value) requires not (some w : Value :: vote(n, w)) ensures vote(n, v)
  action decide(v : Value, g : Q/Group) requires chosen_at(g, v) ensures decision(v)
  prevent split_decision by single_vote, decision_backed, Q/intersect
end
"#;

    #[test]
    fn multivar_binder_and_bool_action_param() {
        // `every x, y : Node ::` (one comma binder, two vars) and a bool action parameter both encode
        let src = r#"-- allium: 4
component MV
  entity Node
  observable state leader(Node) : bool
  observable state flag(Node) : bool
  fault two_leaders(x : Node, y : Node) means leader(x) and leader(y) and (not (x = y))
  invariant at_most_one means every x, y : Node :: (leader(x) and leader(y)) implies x = y
  action elect(x : Node, ok : bool) requires (every y : Node :: not leader(y)) ensures leader(x) and flag(x) = ok
  prevent two_leaders by at_most_one
end
"#;
        let m = crate::analyse::analyse(src).module;
        assert_eq!(prevent_inductive(&m, src, "two_leaders", &["at_most_one".into()]), Verdict::Proved);
    }

    #[test]
    fn functor_consensus_proved_with_imported_axiom() {
        let m = crate::analyse::analyse(FUNCTOR).module;
        let cited = vec!["single_vote".into(), "decision_backed".into(), "Q/intersect".into()];
        assert_eq!(prevent_inductive(&m, FUNCTOR, "split_decision", &cited), Verdict::Proved);
    }

    #[test]
    fn functor_consensus_refuted_when_contract_lacks_intersection() {
        // drop the contract's axiom (and the citation of it): agreement fails across the module boundary
        let weak: String = FUNCTOR.lines().filter(|l| !l.contains("axiom intersect")).collect::<Vec<_>>().join("\n");
        let m = crate::analyse::analyse(&weak).module;
        let cited = vec!["single_vote".into(), "decision_backed".into()];
        assert!(matches!(prevent_inductive(&m, &weak, "split_decision", &cited), Verdict::Refuted(_)));
    }

    // The canonical hard EPR exhibit: ring leader election (Padon et al., PLDI'16). Exercises a function
    // symbol (idn), two total-order contracts via a two-parameter functor, a binary `pending` relation
    // havoc'd through a bool action parameter, and the full four-clause supplied inductive invariant.
    #[test]
    fn ring_leader_election_discharged() {
        let src = include_str!("../tests/fixtures/LeaderElection.allium");
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> = [
            "leader_has_max_id",
            "self_not_pending",
            "no_smaller_pending_across",
            "no_smaller_pending_middle",
            "no_smaller_pending_wrap",
            "idn_injective",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(prevent_inductive(&m, src, "two_leaders", &cited), Verdict::Proved);
    }

    #[test]
    fn ring_leader_election_refuted_without_middle_clause() {
        // dropping the middle ring clause leaves the invariant non-inductive — receive_forward breaks it
        let src = include_str!("../tests/fixtures/LeaderElection.allium");
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> = ["leader_has_max_id", "self_not_pending", "no_smaller_pending_across", "no_smaller_pending_wrap", "idn_injective"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert!(matches!(prevent_inductive(&m, src, "two_leaders", &cited), Verdict::Refuted(_)));
    }

    #[test]
    fn qag_polarity_catches_negated_alternation() {
        // f : B -> A gives edge B->A. The hypothesis `not (some x:A :: every y:B :: rel(x,y))` is, at its
        // asserted (positive) polarity, a negation: x:A becomes universal and y:B existential, drawing A->B.
        // Together that is a cycle A->B->A which a surface-only (polarity-blind) walk would miss.
        let mut obs: HashMap<String, Obs> = HashMap::new();
        obs.insert("f".into(), Obs { domain: vec!["B".into()], range: "A".into() });
        let (e, _) = crate::expr::parse_predicate("not (some x : A :: every y : B :: rel(x, y))");
        assert!(qag_cycle(&obs, &[("test".to_string(), &e)]).is_some(), "polarity-aware QAG should find the A->B->A cycle");
    }

    #[test]
    fn qag_acyclic_positive_not_flagged() {
        // a plain positive `∀∀∃` over relations draws only Group->Node — acyclic
        let obs: HashMap<String, Obs> = HashMap::new();
        let (e, _) = crate::expr::parse_predicate(
            "every q1 : Group :: every q2 : Group :: some n : Node :: member(n, q1)",
        );
        assert!(qag_cycle(&obs, &[("test".to_string(), &e)]).is_none());
    }

    #[test]
    fn paxos_exceeds_the_per_sort_guard() {
        // Paxos-made-EPR is decidable under Ivy's precise per-argument-position stratification, but our
        // per-sort approximation collapses distinct positions and sees an alternation cycle (and, with the
        // guard bypassed, MBQI times out rather than proving it). The honest outcome is `not-in-epr`, not a
        // spurious proof. This test pins that boundary; lifting it needs the precise stratification.
        let src = include_str!("../tests/fixtures/Paxos.allium");
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> =
            ["proposals_unique", "vote_has_proposal", "decision_chosen", "proposal_is_safe"]
                .iter()
                .map(|s| s.to_string())
                .collect();
        match prevent_inductive(&m, src, "split_decision", &cited) {
            Verdict::Unsupported(u) => {
                assert!(u.starts_with("not-in-epr:"), "expected not-in-epr, got: {u}");
                // the localised guard names the clause and the shape that breaks stratification
                assert!(u.contains("proposal_is_safe"), "should localise to the offending clause: {u}");
                assert!(u.contains("existential") && u.contains("universal"), "should explain the shape: {u}");
            }
            other => panic!("expected not-in-epr for Paxos under the per-sort guard, got {other:?}"),
        }
    }

    #[test]
    fn not_in_epr_message_is_deterministic() {
        // Paxos has several alternation cycles; the reported one must be STABLE across runs (the cycle
        // finder was non-deterministic because it iterated HashMaps whose order is randomised per run).
        let src = include_str!("../tests/fixtures/Paxos.allium");
        let cited: Vec<String> =
            ["proposals_unique", "vote_has_proposal", "decision_chosen", "proposal_is_safe"]
                .iter()
                .map(|s| s.to_string())
                .collect();
        let mut msgs = std::collections::HashSet::new();
        for _ in 0..30 {
            let m = crate::analyse::analyse(src).module; // fresh HashMaps (random seed) each run
            if let Verdict::Unsupported(u) = prevent_inductive(&m, src, "split_decision", &cited) {
                msgs.insert(u);
            }
        }
        assert_eq!(msgs.len(), 1, "not-in-epr message must be identical every run: {msgs:?}");
    }

    #[test]
    fn paxos_made_epr_discharges() {
        // the FAITHFUL rendering: one_b/left_rnd as state, stored-max invariant, existential-antecedent
        // decision_chosen. QAG is {Round,Value}->Quorum->Node, acyclic, and it proves (fast, genuinely EPR).
        let src = include_str!("../tests/fixtures/PaxosEPR.allium");
        let m = crate::analyse::analyse(src).module;
        let cited: Vec<String> = [
            "proposals_unique", "vote_has_proposal", "decision_chosen", "no_vote_none", "obmv_one_b",
            "one_b_left", "obmv_none_novote", "obmv_max_voted", "obmv_max_is_max", "safe_proposal",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        assert_eq!(prevent_inductive(&m, src, "split_decision", &cited), Verdict::Proved);
    }

    #[test]
    fn bulk_update_preserves_invariant() {
        // a quantified `ensures every a :: frozen(a) = old(frozen(a)) or owns(c, a)` (freeze all of a
        // sanctioned client's accounts) is encoded as a bulk frame update and discharges.
        let src = include_str!("../tests/fixtures/SanctionsFreeze.allium");
        let m = crate::analyse::analyse(src).module;
        assert_eq!(prevent_inductive(&m, src, "sanctioned_unfrozen", &["sanctioned_all_frozen".into()]), Verdict::Proved);
    }

    #[test]
    fn bulk_update_refuted_without_the_bulk() {
        // freezing without the bulk update leaves the invariant broken
        let src = include_str!("../tests/fixtures/SanctionsFreeze.allium");
        let weak = src.replace(
            "ensures  sanctioned(c) and (every a : Account :: frozen(a) = (old(frozen(a)) or owns(c, a)))",
            "ensures  sanctioned(c)",
        );
        let m = crate::analyse::analyse(&weak).module;
        assert!(matches!(prevent_inductive(&m, &weak, "sanctioned_unfrozen", &["sanctioned_all_frozen".into()]), Verdict::Refuted(_)));
    }

    #[test]
    fn cyclic_qag_is_refused_not_in_epr() {
        // add `every node in some quorum` (Node -> Group), closing a cycle with intersect (Group -> Node)
        let cyclic = BASE.replace(
            "invariant single_vote",
            "invariant every_node_quorumed means every n : Node :: some g : Group :: member(n, g)\n  invariant single_vote",
        );
        match discharge(&cyclic, &["single_vote", "decision_backed", "every_node_quorumed"]) {
            Verdict::Unsupported(u) => {
                assert!(u.starts_with("not-in-epr:"), "expected not-in-epr, got: {u}");
                assert!(u.contains("Node") && u.contains("Group"), "cycle should name the sorts: {u}");
            }
            other => panic!("expected Unsupported(not-in-epr), got {other:?}"),
        }
    }

    // Regression guard (#52): the CTI witness must be deterministic — same input, byte-identical verdict.
    // Guards against HashMap-iteration order or Z3 model-name nondeterminism creeping into the witness.
    #[test]
    fn cti_witness_is_deterministic() {
        let src = "-- allium: 4\ncomponent C\n  entity Node\n  observable state flag(Node) : bool\n  fault bad(n : Node) means flag(n)\n  invariant clear means every n : Node :: not flag(n)\n  action raise(n : Node) ensures flag(n)\n  prevent bad by clear\nend\n";
        let m = crate::analyse::analyse(src).module;
        let v1 = prevent_inductive(&m, src, "bad", &["clear".to_string()]);
        let v2 = prevent_inductive(&m, src, "bad", &["clear".to_string()]);
        assert_eq!(v1, v2, "CTI witness must be deterministic across runs");
        assert!(matches!(v1, Verdict::Refuted(_)), "expected a refutation with a witness, got {v1:?}");
    }

    // --- invariant-confluence (coordination-avoidance) ---

    fn confl(src: &str) -> Vec<ConfluenceFinding> {
        let m = crate::analyse::analyse(src).module;
        i_confluence(&m, src)
    }

    // Two doctors going off concurrently: each go_off preserves coverage (the other is still on), but the
    // MERGE can drop coverage to zero. The classic write skew — must be flagged as needing coordination.
    const ONCALL: &str = r#"-- allium: 4
component OnCall
  entity Doctor
  observable state on_call(Doctor) : bool
  given other(Doctor) : Doctor
  axiom others_differ means every d : Doctor :: not (other(d) = d)
  invariant coverage means some d : Doctor :: on_call(d)
  action go_off(d : Doctor)
    requires on_call(other(d))
    ensures  not on_call(d)
end
"#;

    #[test]
    fn write_skew_needs_coordination() {
        let f = confl(ONCALL);
        let go = f
            .iter()
            .find(|x| x.action_a == "go_off" && x.action_b == "go_off" && x.invariant == "coverage")
            .expect("expected a go_off/go_off × coverage finding");
        assert!(
            matches!(go.verdict, ConfVerdict::NeedsCoordination(_)),
            "write skew must need coordination, got {:?}",
            go.verdict
        );
    }

    // Per-account credit/debit: each action touches only its own account, so two instances on DISTINCT
    // accounts never interfere. A non-negative-balance invariant is invariant-confluent — coordination-free.
    const LEDGER: &str = r#"-- allium: 4
component Ledger
  entity Account
  observable state balance(Account) : Number
  invariant solvent means every a : Account :: balance(a) >= 0
  action credit(a : Account)
    ensures balance(a) = old(balance(a)) + 1
end
"#;

    #[test]
    fn disjoint_credit_is_confluent() {
        let f = confl(LEDGER);
        let c = f
            .iter()
            .find(|x| x.action_a == "credit" && x.action_b == "credit" && x.invariant == "solvent")
            .expect("expected a credit/credit × solvent finding");
        assert_eq!(c.verdict, ConfVerdict::Confluent, "disjoint per-key credit must be confluent; got {:?}", c.verdict);
    }

    // --- schedule-independence / semantic commutativity (#46) ---

    fn commutes_of(src: &str, a: &str, b: &str) -> bool {
        let m = crate::analyse::analyse(src).module;
        schedule_independence(&m, src)
            .into_iter()
            .find(|f| (f.action_a == a && f.action_b == b) || (f.action_a == b && f.action_b == a))
            .map(|f| f.commutes)
            .unwrap_or_else(|| panic!("no commute finding for {a}/{b}"))
    }

    // Two increments to a shared counter commute (a+b = b+a), even though their footprints overlap — the
    // frame-based test would call them conflicting; the semantic check sees they converge.
    const COUNTER: &str = r#"-- allium: 4
component C
  observable state total : Number
  action bump ensures total = old(total) + 1
  action bump2 ensures total = old(total) + 2
end
"#;

    #[test]
    fn overlapping_counter_increments_commute() {
        assert!(commutes_of(COUNTER, "bump", "bump2"), "two increments of one counter must commute");
    }

    // Two register writes to the same cell do NOT commute: a-then-b leaves b, b-then-a leaves a.
    const REG: &str = r#"-- allium: 4
component R
  observable state cell : Number
  action set1 ensures cell = 1
  action set2 ensures cell = 2
end
"#;

    #[test]
    fn distinct_register_writes_do_not_commute() {
        assert!(!commutes_of(REG, "set1", "set2"), "two register writes to one cell must not commute");
    }
}
