//! SPIKE Stage B (behind `z3-solver`): a REAL path from the parsed v4 AST to a Z3-backed
//! single-action preservation check for a `fault … means` region (`prevent <fault>`).
//!
//! Consumes the literal spec through the normal parse/analyse path (entity-body attributes are already
//! surfaced as observables `a(E):T`, and observables are keyed by (name, domain) — `flags(Account)` and
//! `flags(Transfer)` are distinct). It elaborates:
//!   * one uninterpreted Z3 sort per entity; Int for Number/Nat, Bool for bool;
//!   * a FuncDecl per observable, keyed by (name, domain), pre- and (if written) post-state;
//!   * set membership `tag in setobs(x)` as an uninterpreted Bool per (set observable, domain, tag);
//!   * the fault body as a predicate over one entity element;
//!   * per action, `requires` as guard, `ensures` as effect, and the implicit frame as `ite`/forall;
//!   * the preservation VC: (∀e ¬fault(e)) ∧ guard ∧ effect ∧ frame ⊢ (∀e ¬fault′(e)),
//!     discharged by asserting its negation and reading Z3's verdict.

use std::collections::{HashMap, HashSet};

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Config, Context, FuncDecl, SatResult, Solver, Sort, Symbol};

use crate::ast::{ItemKind, Module};
use crate::expr::{BinOp, Expr, Quant, UnOp};

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Refuted(String),
    Unknown,
    Unsupported(String),
}

type Key = (String, String); // (observable name, domain entity type)

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Pre,
    Post,
}

/// Discharge `prevent <fault>` for `fault_name`, checking preservation by the action `action_name`,
/// in the first component that declares the fault.
pub fn prevent_fault_via(module: &Module, src: &str, fault_name: &str, action_name: &str) -> Verdict {
    let Some(d) = module.decls.iter().find(|d| {
        d.items.iter().any(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name))
    }) else {
        return Verdict::Unsupported(format!("no component declares fault `{fault_name}`"));
    };

    let cfg = Config::new();
    let ctx = Context::new(&cfg);

    // observables keyed by (name, domain) -> range type text
    let mut obs: HashMap<Key, String> = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::State) {
        let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
        let domain = it.params.first().cloned().unwrap_or_default();
        obs.insert((name.clone(), domain), bsp.slice(src).trim().to_string());
    }
    if obs.is_empty() {
        return Verdict::Unsupported("no observables found".into());
    }

    // entity sorts: every non-primitive domain or range type
    let mut ents: HashSet<String> = HashSet::new();
    for ((_, dom), range) in &obs {
        if !dom.is_empty() && !is_prim(dom) {
            ents.insert(dom.clone());
        }
        if !is_prim(range) && !is_set(range) {
            ents.insert(range.clone());
        }
    }
    let ent_sorts: HashMap<String, Sort> =
        ents.iter().map(|n| (n.clone(), Sort::uninterpreted(&ctx, Symbol::String(n.clone())))).collect();
    let int_sort = Sort::int(&ctx);
    let bool_sort = Sort::bool(&ctx);

    // `given` defs (incl. bare `f(x) means …`, now parsed as Given) for inlining
    let mut defs: HashMap<String, (Vec<String>, Expr)> = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::Given && it.body.is_some()) {
        if let Some(name) = &it.name {
            let body = crate::expr::parse_predicate(it.body.unwrap().slice(src).trim()).0;
            defs.insert(name.clone(), (it.params.clone(), body));
        }
    }

    let fault_it = d
        .items
        .iter()
        .find(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name))
        .unwrap();
    let (Some(fault_var), Some(fbsp)) = (fault_it.params.first(), fault_it.body) else {
        return Verdict::Unsupported("fault has no parameter or body".into());
    };
    let fault_ty = fault_it.param_types.first().filter(|s| !s.is_empty()).cloned();
    let fault_body =
        crate::monitor::inline_defs(&crate::expr::parse_predicate(fbsp.slice(src).trim()).0, &defs);
    let Some(fault_ent) = fault_ty.or_else(|| infer_entity(&fault_body, fault_var, &obs)) else {
        return Verdict::Unsupported(format!("cannot infer entity type of fault var `{fault_var}`"));
    };

    let Some(act) =
        d.items.iter().find(|it| it.kind == ItemKind::Action && it.name.as_deref() == Some(action_name))
    else {
        return Verdict::Unsupported(format!("no action `{action_name}`"));
    };
    let Some(avar) = act.params.first() else {
        return Verdict::Unsupported("action has no parameter".into());
    };
    let aent = act
        .param_types
        .first()
        .filter(|s| !s.is_empty())
        .cloned()
        .or_else(|| act.ensures_expr(src).and_then(|e| infer_entity(&e, avar, &obs)));
    let Some(aent) = aent else {
        return Verdict::Unsupported(format!("cannot infer entity type of action var `{avar}`"));
    };

    let mut enc = Enc {
        ctx: &ctx,
        obs: &obs,
        ent_sorts: &ent_sorts,
        int_sort: &int_sort,
        bool_sort: &bool_sort,
        pre: HashMap::new(),
        post: HashMap::new(),
        mem: HashMap::new(),
    };
    // pre funcdecls for every observable
    for ((name, dom), range) in &obs {
        let dom_sorts: Vec<Sort> = if dom.is_empty() { vec![] } else { vec![enc.sort(dom)] };
        let dref: Vec<&Sort> = dom_sorts.iter().collect();
        let fd = FuncDecl::new(&ctx, format!("{name}__{dom}").as_str(), &dref, &enc.sort(range));
        enc.pre.insert((name.clone(), dom.clone()), fd);
    }

    let solver = Solver::new(&ctx);

    // Nat: numeric observables >= 0, forall over their domain
    for ((name, dom), range) in &obs {
        if is_int(range) && !dom.is_empty() {
            let x = FuncDecl::new(&ctx, format!("nx_{name}_{dom}").as_str(), &[], &enc.sort(dom)).apply(&[]);
            let ge = enc.pre[&(name.clone(), dom.clone())]
                .apply(&[&x])
                .as_int()
                .unwrap()
                .ge(&Int::from_i64(&ctx, 0));
            solver.assert(&z3::ast::forall_const(&ctx, &[&x as &dyn Ast], &[], &ge));
        }
    }

    // pre-state: ∀ e. ¬fault(e)
    let a_pre = FuncDecl::new(&ctx, "a_pre", &[], &enc.sort(&fault_ent)).apply(&[]);
    let mut env = Env::new();
    env.bind(fault_var, &a_pre, &fault_ent);
    let pre_fault = match enc.tb(&fault_body, &env, Mode::Pre) {
        Ok(b) => b,
        Err(u) => return Verdict::Unsupported(u),
    };
    solver.assert(&z3::ast::forall_const(&ctx, &[&a_pre as &dyn Ast], &[], &pre_fault.not()));

    // the action's effect + frame
    let Some(ens) = act.ensures_expr(src) else {
        return Verdict::Unsupported("action has no ensures".into());
    };
    let ens = crate::monitor::inline_defs(&ens, &defs);
    let writes = ensures_writes(&ens);
    let t = FuncDecl::new(&ctx, "p_act", &[], &enc.sort(&aent)).apply(&[]);
    let mut aenv = Env::new();
    aenv.bind(avar, &t, &aent);

    // post funcdecls per written (obs, domain), numeric AND boolean (e.g. resolved(t)=true/false).
    let mut by_key: HashMap<Key, Vec<(&Expr, &Expr)>> = HashMap::new();
    for (o, tgt, rhs) in &writes {
        let dom = match enc.entity_of(tgt, &aenv) {
            Some(dm) => dm,
            None => continue,
        };
        let key = (o.clone(), dom);
        if obs.contains_key(&key) {
            by_key.entry(key).or_default().push((tgt, rhs));
        }
    }
    for key in by_key.keys() {
        let (name, dom) = key;
        let range = obs.get(key).cloned().unwrap_or_else(|| "Number".into());
        let dref = [enc.sort(dom)];
        let fd = FuncDecl::new(&ctx, format!("{name}__{dom}__post").as_str(), &[&dref[0]], &enc.sort(&range));
        enc.post.insert(key.clone(), fd);
    }
    // frame: ∀x. obs_post(x) = ite(x=tgt, rhs_pre, obs_pre(x)). Int and Bool observables alike.
    for (key, wl) in &by_key {
        let (name, dom) = key;
        let is_bool_obs = obs.get(key).map(|r| is_bool(r)).unwrap_or(false);
        let x = FuncDecl::new(&ctx, format!("fx_{name}_{dom}").as_str(), &[], &enc.sort(dom)).apply(&[]);
        let frame = if is_bool_obs {
            let mut val = enc.pre[key].apply(&[&x]).as_bool().unwrap();
            for (tgt, rhs) in wl {
                let tgt_v = match enc.tent(tgt, &aenv, Mode::Pre) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                let rhs_v = match enc.tb(rhs, &aenv, Mode::Pre) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                val = x._eq(&tgt_v).ite(&rhs_v, &val);
            }
            enc.post[key].apply(&[&x]).as_bool().unwrap()._eq(&val)
        } else {
            let mut val = enc.pre[key].apply(&[&x]).as_int().unwrap();
            for (tgt, rhs) in wl {
                let tgt_v = match enc.tent(tgt, &aenv, Mode::Pre) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                let rhs_v = match enc.ti(rhs, &aenv, Mode::Pre) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                val = x._eq(&tgt_v).ite(&rhs_v, &val);
            }
            enc.post[key].apply(&[&x]).as_int().unwrap()._eq(&val)
        };
        solver.assert(&z3::ast::forall_const(&ctx, &[&x as &dyn Ast], &[], &frame));
    }

    // guard
    if let Some(rsp) = act.requires {
        let req =
            crate::monitor::inline_defs(&crate::expr::parse_predicate(rsp.slice(src).trim()).0, &defs);
        match enc.tb(&req, &aenv, Mode::Pre) {
            Ok(g) => solver.assert(&g),
            Err(u) => return Verdict::Unsupported(u),
        }
    }

    // negated goal: ∃ a. fault_post(a)
    let a_post = FuncDecl::new(&ctx, "a_post", &[], &enc.sort(&fault_ent)).apply(&[]);
    let mut genv = Env::new();
    genv.bind(fault_var, &a_post, &fault_ent);
    let goal = match enc.tb(&fault_body, &genv, Mode::Post) {
        Ok(b) => b,
        Err(u) => return Verdict::Unsupported(u),
    };
    solver.assert(&goal);

    match solver.check() {
        SatResult::Unsat => Verdict::Proved,
        SatResult::Unknown => Verdict::Unknown,
        SatResult::Sat => {
            let m = solver.get_model().unwrap();
            let mut parts = Vec::new();
            for ((name, dom), range) in &obs {
                if dom == &fault_ent && is_int(range) {
                    if let Some(v) = m
                        .eval(&enc.pre[&(name.clone(), dom.clone())].apply(&[&a_post]).as_int().unwrap(), true)
                        .and_then(|v| v.as_i64())
                    {
                        parts.push(format!("{name}={v}"));
                    }
                }
            }
            parts.sort();
            Verdict::Refuted(format!("counterexample: witness {fault_ent} with {}", parts.join(", ")))
        }
    }
}

// ---------------------------------------------------------------------------

struct Env<'c> {
    vals: HashMap<String, Dynamic<'c>>,
    tys: HashMap<String, String>,
}
impl<'c> Env<'c> {
    fn new() -> Self {
        Self { vals: HashMap::new(), tys: HashMap::new() }
    }
    fn bind(&mut self, name: &str, v: &Dynamic<'c>, ty: &str) {
        self.vals.insert(name.to_string(), v.clone());
        self.tys.insert(name.to_string(), ty.to_string());
    }
}

struct Enc<'c> {
    ctx: &'c Context,
    obs: &'c HashMap<Key, String>,
    ent_sorts: &'c HashMap<String, Sort<'c>>,
    int_sort: &'c Sort<'c>,
    bool_sort: &'c Sort<'c>,
    pre: HashMap<Key, FuncDecl<'c>>,
    post: HashMap<Key, FuncDecl<'c>>,
    mem: HashMap<(String, String, String), FuncDecl<'c>>, // (set obs, domain, tag) -> Bool fn
}

impl<'c> Enc<'c> {
    fn sort(&self, ty: &str) -> Sort<'c> {
        if is_int(ty) {
            self.int_sort.clone()
        } else if is_bool(ty) {
            self.bool_sort.clone()
        } else {
            self.ent_sorts.get(ty).cloned().unwrap_or_else(|| self.int_sort.clone())
        }
    }

    /// The entity type of an entity-valued expression.
    fn entity_of(&self, e: &Expr, env: &Env<'c>) -> Option<String> {
        match e {
            Expr::Name(n) => env.tys.get(n).cloned(),
            Expr::Unary { op: UnOp::Old, e } => self.entity_of(e, env),
            Expr::App { head, args } if args.len() == 1 => {
                if let Expr::Name(f) = head.as_ref() {
                    let dom = self.entity_of(&args[0], env)?;
                    return self.obs.get(&(f.clone(), dom)).cloned();
                }
                None
            }
            Expr::Field { base, name } => {
                let dom = self.entity_of(base, env)?;
                self.obs.get(&(name.clone(), dom)).cloned()
            }
            _ => None,
        }
    }

    /// The (obs, domain) key an application/field refers to, plus the arg expr.
    fn obs_ref<'e>(&self, e: &'e Expr, env: &Env<'c>) -> Option<(Key, &'e Expr)> {
        match e {
            Expr::App { head, args } if args.len() == 1 => {
                if let Expr::Name(f) = head.as_ref() {
                    let dom = self.entity_of(&args[0], env)?;
                    return Some(((f.clone(), dom), &args[0]));
                }
                None
            }
            Expr::Field { base, name } => {
                let dom = self.entity_of(base, env)?;
                Some(((name.clone(), dom), base))
            }
            _ => None,
        }
    }

    fn fd(&self, key: &Key, mode: Mode) -> Option<&FuncDecl<'c>> {
        if mode == Mode::Post {
            if let Some(f) = self.post.get(key) {
                return Some(f);
            }
        }
        self.pre.get(key)
    }

    fn tent(&self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Dynamic<'c>, String> {
        match e {
            Expr::Name(n) => env.vals.get(n).cloned().ok_or_else(|| format!("unbound `{n}`")),
            Expr::Unary { op: UnOp::Old, e } => self.tent(e, env, Mode::Pre),
            _ => {
                let (key, arg) = self.obs_ref(e, env).ok_or("unsupported entity expr")?;
                let a = self.tent(arg, env, mode)?;
                let fd = self.fd(&key, mode).ok_or_else(|| format!("unknown observable `{}`", key.0))?;
                Ok(fd.apply(&[&a]))
            }
        }
    }

    fn ti(&self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Int<'c>, String> {
        match e {
            Expr::Int(n) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Dec(n, _d) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Unary { op: UnOp::Old, e } => self.ti(e, env, Mode::Pre),
            Expr::Binary { op, lhs, rhs } => {
                let l = self.ti(lhs, env, mode)?;
                let r = self.ti(rhs, env, mode)?;
                Ok(match op {
                    BinOp::Add => l + r,
                    BinOp::Sub => l - r,
                    BinOp::Mul => l * r,
                    _ => return Err(format!("unsupported int op {op:?}")),
                })
            }
            Expr::App { .. } | Expr::Field { .. } => {
                let (key, arg) = self.obs_ref(e, env).ok_or("unsupported int expr")?;
                let a = self.tent(arg, env, mode)?;
                let fd = self.fd(&key, mode).ok_or_else(|| format!("unknown observable `{}`", key.0))?;
                Ok(fd.apply(&[&a]).as_int().unwrap())
            }
            Expr::Name(n) => self
                .pre
                .get(&(n.clone(), String::new()))
                .map(|f| f.apply(&[]).as_int().unwrap())
                .ok_or_else(|| format!("unbound int `{n}`")),
            _ => Err("unsupported int expr".into()),
        }
    }

    /// Membership `tag in setobs(arg)` -> uninterpreted Bool per (setobs, domain, tag).
    fn membership(&mut self, tag: &str, set_expr: &Expr, env: &Env<'c>, mode: Mode) -> Result<Bool<'c>, String> {
        let (key, arg) = self.obs_ref(set_expr, env).ok_or("`in` rhs is not a set observable")?;
        let (set_name, dom) = key;
        let a = self.tent(arg, env, mode)?;
        let mkey = (set_name.clone(), dom.clone(), tag.to_string());
        if !self.mem.contains_key(&mkey) {
            let fd = FuncDecl::new(
                self.ctx,
                format!("mem_{set_name}_{dom}_{tag}").as_str(),
                &[&self.sort(&dom)],
                self.bool_sort,
            );
            self.mem.insert(mkey.clone(), fd);
        }
        Ok(self.mem[&mkey].apply(&[&a]).as_bool().unwrap())
    }

    fn tb(&mut self, e: &Expr, env: &Env<'c>, mode: Mode) -> Result<Bool<'c>, String> {
        match e {
            Expr::Binary { op: BinOp::In, lhs, rhs } => {
                let tag = match lhs.as_ref() {
                    Expr::Name(t) => t.clone(),
                    _ => return Err("`in` lhs is not a tag".into()),
                };
                self.membership(&tag, rhs, env, mode)
            }
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::And => Ok(Bool::and(self.ctx, &[&self.tb(lhs, env, mode)?, &self.tb(rhs, env, mode)?])),
                BinOp::Or => Ok(Bool::or(self.ctx, &[&self.tb(lhs, env, mode)?, &self.tb(rhs, env, mode)?])),
                BinOp::Implies => Ok(self.tb(lhs, env, mode)?.implies(&self.tb(rhs, env, mode)?)),
                BinOp::Lt => Ok(self.ti(lhs, env, mode)?.lt(&self.ti(rhs, env, mode)?)),
                BinOp::Gt => Ok(self.ti(lhs, env, mode)?.gt(&self.ti(rhs, env, mode)?)),
                BinOp::Le => Ok(self.ti(lhs, env, mode)?.le(&self.ti(rhs, env, mode)?)),
                BinOp::Ge => Ok(self.ti(lhs, env, mode)?.ge(&self.ti(rhs, env, mode)?)),
                BinOp::Eq | BinOp::Ne => {
                    let b = if self.is_bool_expr(lhs, env) {
                        self.tb(lhs, env, mode)?._eq(&self.tb(rhs, env, mode)?)
                    } else if self.entity_of(lhs, env).is_some() {
                        self.tent(lhs, env, mode)?._eq(&self.tent(rhs, env, mode)?)
                    } else {
                        self.ti(lhs, env, mode)?._eq(&self.ti(rhs, env, mode)?)
                    };
                    Ok(if *op == BinOp::Ne { b.not() } else { b })
                }
                _ => Err(format!("unsupported bool op {op:?}")),
            },
            Expr::Unary { op: UnOp::Not, e } => Ok(self.tb(e, env, mode)?.not()),
            Expr::Unary { op: UnOp::Old, e } => self.tb(e, env, Mode::Pre),
            Expr::Name(n) if n == "true" => Ok(Bool::from_bool(self.ctx, true)),
            Expr::Name(n) if n == "false" => Ok(Bool::from_bool(self.ctx, false)),
            Expr::App { .. } | Expr::Field { .. } => {
                let (key, arg) = self.obs_ref(e, env).ok_or("unsupported bool expr")?;
                let a = self.tent(arg, env, mode)?;
                let fd = self.fd(&key, mode).ok_or_else(|| format!("unknown observable `{}`", key.0))?;
                Ok(fd.apply(&[&a]).as_bool().unwrap())
            }
            Expr::Quant { q, vars, ty, body } => {
                let tyname = ty.clone().ok_or("quantifier needs an entity type")?;
                if vars.len() != 1 {
                    return Err("only single-variable quantifiers supported".into());
                }
                let v = FuncDecl::new(self.ctx, format!("q_{}", vars[0]).as_str(), &[], &self.sort(&tyname)).apply(&[]);
                let mut qenv = Env { vals: env.vals.clone(), tys: env.tys.clone() };
                qenv.bind(&vars[0], &v, &tyname);
                let inner = self.tb(body, &qenv, mode)?;
                match q {
                    Quant::Every => Ok(z3::ast::forall_const(self.ctx, &[&v as &dyn Ast], &[], &inner)),
                    Quant::No => Ok(z3::ast::forall_const(self.ctx, &[&v as &dyn Ast], &[], &inner.not())),
                    Quant::Some => Ok(z3::ast::exists_const(self.ctx, &[&v as &dyn Ast], &[], &inner)),
                    Quant::ExistsOne => Err("`exists` unique unsupported".into()),
                }
            }
            _ => Err("unsupported bool expr".into()),
        }
    }

    fn is_bool_expr(&self, e: &Expr, env: &Env<'c>) -> bool {
        match e {
            Expr::Name(n) => n == "true" || n == "false",
            Expr::Unary { op: UnOp::Old, e } => self.is_bool_expr(e, env),
            _ => self
                .obs_ref(e, env)
                .map(|(k, _)| self.obs.get(&k).map(|r| is_bool(r)).unwrap_or(false))
                .unwrap_or(false),
        }
    }
}

fn is_int(t: &str) -> bool {
    matches!(t.trim(), "Int" | "Nat" | "Number" | "Money" | "Integer")
}
fn is_bool(t: &str) -> bool {
    matches!(t.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}
fn is_set(t: &str) -> bool {
    t.trim_start().starts_with("set")
}
fn is_prim(t: &str) -> bool {
    is_int(t) || is_bool(t)
}

/// find the entity type of `var` from the first observable applied to it
fn infer_entity(body: &Expr, var: &str, obs: &HashMap<Key, String>) -> Option<String> {
    fn go(e: &Expr, var: &str, obs: &HashMap<Key, String>) -> Option<String> {
        match e {
            Expr::App { head, args } => {
                if let (Expr::Name(f), [Expr::Name(v)]) = (head.as_ref(), args.as_slice()) {
                    if v == var {
                        return obs.keys().find(|(n, _)| n == f).map(|(_, d)| d.clone());
                    }
                }
                args.iter().find_map(|a| go(a, var, obs))
            }
            Expr::Field { base, name } => {
                if let Expr::Name(v) = base.as_ref() {
                    if v == var {
                        return obs.keys().find(|(n, _)| n == name).map(|(_, d)| d.clone());
                    }
                }
                go(base, var, obs)
            }
            Expr::Binary { lhs, rhs, .. } => go(lhs, var, obs).or_else(|| go(rhs, var, obs)),
            Expr::Unary { e, .. } => go(e, var, obs),
            Expr::Quant { body, .. } | Expr::Sum { body, .. } => go(body, var, obs),
            _ => None,
        }
    }
    go(body, var, obs)
}

/// split an `ensures` conjunction into (observable, target, rhs) writes.
fn ensures_writes(e: &Expr) -> Vec<(String, Expr, Expr)> {
    let mut cs = Vec::new();
    fn conj<'a>(e: &'a Expr, acc: &mut Vec<&'a Expr>) {
        if let Expr::Binary { op: BinOp::And, lhs, rhs } = e {
            conj(lhs, acc);
            conj(rhs, acc);
        } else {
            acc.push(e);
        }
    }
    conj(e, &mut cs);
    let mut out = Vec::new();
    for c in cs {
        if let Expr::Binary { op: BinOp::Eq, lhs, rhs } = c {
            let (obs, target) = match lhs.as_ref() {
                Expr::App { head, args } if args.len() == 1 => match head.as_ref() {
                    Expr::Name(f) => (Some(f.clone()), Some(args[0].clone())),
                    _ => (None, None),
                },
                Expr::Field { base, name } => (Some(name.clone()), Some((**base).clone())),
                _ => (None, None),
            };
            if let (Some(o), Some(t)) = (obs, target) {
                out.push((o, t, (**rhs).clone()));
            }
        }
    }
    out
}

/// Observable names applied anywhere in an expression (App heads and Field names).
fn observables_in(e: &Expr) -> HashSet<String> {
    let mut out = HashSet::new();
    fn go(e: &Expr, out: &mut HashSet<String>) {
        match e {
            Expr::App { head, args } => {
                if let Expr::Name(f) = head.as_ref() {
                    out.insert(f.clone());
                }
                args.iter().for_each(|a| go(a, out));
            }
            Expr::Field { base, name } => {
                out.insert(name.clone());
                go(base, out);
            }
            Expr::Binary { lhs, rhs, .. } => {
                go(lhs, out);
                go(rhs, out);
            }
            Expr::Unary { e, .. } => go(e, out),
            Expr::Quant { body, .. } | Expr::Sum { body, .. } => go(body, out),
            Expr::Cond { cond, then_, els } => {
                go(cond, out);
                go(then_, out);
                go(els, out);
            }
            _ => {}
        }
    }
    go(e, &mut out);
    out
}

fn collect_defs(d: &crate::ast::Decl, src: &str) -> HashMap<String, (Vec<String>, Expr)> {
    let mut defs = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::Given && it.body.is_some()) {
        if let Some(name) = &it.name {
            defs.insert(
                name.clone(),
                (it.params.clone(), crate::expr::parse_predicate(it.body.unwrap().slice(src).trim()).0),
            );
        }
    }
    defs
}

/// Per-action verdicts: discharge `prevent <fault>` against every action whose `ensures` writes an
/// observable the fault reads. A fault is Proved overall only if every such writer preserves it.
pub fn prevent_fault_report(module: &Module, src: &str, fault_name: &str) -> Vec<(String, Verdict)> {
    let Some(d) = module.decls.iter().find(|d| {
        d.items.iter().any(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name))
    }) else {
        return vec![("<no such fault>".into(), Verdict::Unsupported(fault_name.into()))];
    };
    let defs = collect_defs(d, src);
    let fault_it =
        d.items.iter().find(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name)).unwrap();
    let fobs: HashSet<String> = fault_it
        .body
        .map(|b| observables_in(&crate::monitor::inline_defs(&crate::expr::parse_predicate(b.slice(src).trim()).0, &defs)))
        .unwrap_or_default();
    let mut out = Vec::new();
    for act in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
        let Some(name) = &act.name else { continue };
        let written: HashSet<String> = act
            .ensures_expr(src)
            .map(|e| {
                ensures_writes(&crate::monitor::inline_defs(&e, &defs)).into_iter().map(|(o, _, _)| o).collect()
            })
            .unwrap_or_default();
        if written.intersection(&fobs).next().is_some() {
            out.push((name.clone(), prevent_fault_via(module, src, fault_name, name)));
        }
    }
    out
}

/// `prevent <fault>`: Proved iff every fault-writing action preserves it; else the first non-Proved.
pub fn prevent_fault(module: &Module, src: &str, fault_name: &str) -> Verdict {
    for (_, v) in prevent_fault_report(module, src, fault_name) {
        if v != Verdict::Proved {
            return v;
        }
    }
    Verdict::Proved
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ledger_src() -> &'static str {
        include_str!("../tests/fixtures/Ledger.allium")
    }

    // ---- balance bounds, BOTH directions, across ALL fault-writing actions ----

    #[test]
    fn overdraft_proved_by_all_actions() {
        let src = ledger_src();
        let m = crate::analyse::analyse(src).module;
        let report = prevent_fault_report(&m, src, "overdrawn");
        for (act, v) in &report {
            assert_eq!(*v, Verdict::Proved, "overdrawn must be preserved by `{act}`, got {v:?}");
        }
        // all four posting actions are checked
        let names: Vec<&str> = report.iter().map(|(n, _)| n.as_str()).collect();
        for a in ["post_single", "create_pending", "post_pending", "void_pending"] {
            assert!(names.contains(&a), "expected `{a}` among overdrawn writers, got {names:?}");
        }
        assert_eq!(prevent_fault(&m, src, "overdrawn"), Verdict::Proved);
    }

    #[test]
    fn overcredit_proved_by_all_actions() {
        let src = ledger_src();
        let m = crate::analyse::analyse(src).module;
        for (act, v) in prevent_fault_report(&m, src, "overcredited") {
            assert_eq!(v, Verdict::Proved, "overcredited must be preserved by `{act}`, got {v:?}");
        }
        assert_eq!(prevent_fault(&m, src, "overcredited"), Verdict::Proved);
    }

    #[test]
    fn two_phase_overdraft_proved_guard_free() {
        // post_pending (pending->posted, sum invariant) and void_pending (decreases pending) carry NO
        // would_overdraw guard, yet preserve overdrawn by their arithmetic alone.
        let src = ledger_src();
        let m = crate::analyse::analyse(src).module;
        assert_eq!(prevent_fault_via(&m, src, "overdrawn", "post_pending"), Verdict::Proved);
        assert_eq!(prevent_fault_via(&m, src, "overdrawn", "void_pending"), Verdict::Proved);
        assert_eq!(prevent_fault_via(&m, src, "overcredited", "post_pending"), Verdict::Proved);
        assert_eq!(prevent_fault_via(&m, src, "overcredited", "void_pending"), Verdict::Proved);
    }

    // ---- bug variants: dropping a guard is caught, mapped to the TB error ----

    #[test]
    fn dropping_debit_guard_is_caught_exceeds_credits() {
        let src = ledger_src().replace("and not would_overdraw(t.debit_account, t.amount)", "");
        let m = crate::analyse::analyse(&src).module;
        match prevent_fault(&m, &src, "overdrawn") {
            Verdict::Refuted(w) => println!("BUG exceeds_credits: {w}"),
            other => panic!("dropping would_overdraw must be caught, got {other:?}"),
        }
    }

    #[test]
    fn dropping_credit_guard_is_caught_exceeds_debits() {
        let src = ledger_src().replace("and not would_overcredit(t.credit_account, t.amount)", "");
        let m = crate::analyse::analyse(&src).module;
        match prevent_fault(&m, &src, "overcredited") {
            Verdict::Refuted(w) => println!("BUG exceeds_debits: {w}"),
            other => panic!("dropping would_overcredit must be caught, got {other:?}"),
        }
    }
}
