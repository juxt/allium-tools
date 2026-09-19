//! SPIKE Stage B (behind `z3-solver`): a REAL path from the parsed v4 AST to a Z3-backed
//! single-action preservation check for a `fault … means` region (the `prevent <fault>` obligation).
//!
//! Parallel to the lra/sat/arith tiers — it reads the same `Module`/`Item`/`Expr`, reuses the
//! existing `given`-def inliner, and touches none of them. It elaborates:
//!   * one uninterpreted Z3 sort per entity; Int for Number/Nat, Bool for bool;
//!   * a FuncDecl per standalone observable (`observable state f(E):T`), pre- and (if written) post-state;
//!   * the fault body as a predicate over one entity element;
//!   * per action, `requires` as guard, `ensures` as effect, and the implicit frame as `ite`/forall;
//!   * the preservation VC: (∀e ¬fault(e)) ∧ guard ∧ effect ∧ frame ⊢ (∀e ¬fault′(e)),
//!     discharged by asserting its negation and reading Z3's verdict.
//!
//! KNOWN LIMIT (see the report / tests): entity-body attributes (`entity A { x : Nat }`) are discarded
//! by the parser's `skip_balanced`, so observables must be STANDALONE (`observable state x(A):Nat`).
//! Set-enum membership (`tag in a.flags`) is modelled as a bool observable here. Both are the identified
//! next increments before the literal `Ledger.allium` can be discharged unchanged.

use std::collections::{HashMap, HashSet};

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Config, Context, FuncDecl, SatResult, Solver, Sort, Symbol};

use crate::ast::{ItemKind, Module};
use crate::expr::{BinOp, Expr, Quant, UnOp};

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The fault is preserved (unreachable in one step from a fault-free state): PROVED.
    Proved,
    /// A counterexample state exists; carries a human-readable witness.
    Refuted(String),
    Unknown,
    /// The spec uses a construct this spike path does not model yet (with the reason).
    Unsupported(String),
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Ty {
    Int,
    Bool,
    Ent(String),
    Unknown,
}

/// Discharge `prevent <fault>` for the first component in `module` that declares `fault_name`.
pub fn prevent_fault(module: &Module, src: &str, fault_name: &str) -> Verdict {
    let Some(d) = module.decls.iter().find(|d| {
        d.items.iter().any(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name))
    }) else {
        return Verdict::Unsupported(format!("no component declares fault `{fault_name}`"));
    };

    let cfg = Config::new();
    let ctx = Context::new(&cfg);

    // --- collect standalone observables: name -> (domain entity type | None, range type text) ---
    let mut obs_ty: HashMap<String, (Option<String>, String)> = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::State) {
        let (Some(name), Some(bsp)) = (&it.name, it.body) else { continue };
        let range = bsp.slice(src).trim().to_string();
        let domain = it.params.first().cloned();
        obs_ty.insert(name.clone(), (domain, range));
    }
    if obs_ty.is_empty() {
        return Verdict::Unsupported(
            "no standalone `observable state` declarations found (entity-body attributes are not \
             retained by the parser — see module docs)"
                .into(),
        );
    }

    // --- entity sorts: every non-primitive type mentioned as a domain or range ---
    let mut ent_names: HashSet<String> = HashSet::new();
    for (dom, range) in obs_ty.values() {
        if let Some(dn) = dom {
            if !is_prim(dn) {
                ent_names.insert(dn.clone());
            }
        }
        if !is_prim(range) {
            ent_names.insert(range.clone());
        }
    }
    let ent_sorts: HashMap<String, Sort> =
        ent_names.iter().map(|n| (n.clone(), Sort::uninterpreted(&ctx, Symbol::String(n.clone())))).collect();
    let int_sort = Sort::int(&ctx);
    let bool_sort = Sort::bool(&ctx);
    let sort_of = |ty: &str| -> Sort {
        if is_int(ty) {
            int_sort.clone()
        } else if is_bool(ty) {
            bool_sort.clone()
        } else {
            ent_sorts.get(ty).cloned().unwrap_or_else(|| int_sort.clone())
        }
    };

    // --- pre-state FuncDecl per observable ---
    let mut pre: HashMap<String, FuncDecl> = HashMap::new();
    for (name, (dom, range)) in &obs_ty {
        let domain_sorts: Vec<Sort> = dom.iter().map(|d| sort_of(d)).collect();
        let dref: Vec<&Sort> = domain_sorts.iter().collect();
        pre.insert(name.clone(), FuncDecl::new(&ctx, name.as_str(), &dref, &sort_of(range)));
    }

    // --- `given` defs for inlining (replicated collection; reuses the shared inliner) ---
    let mut defs: HashMap<String, (Vec<String>, Expr)> = HashMap::new();
    for it in d.items.iter().filter(|it| it.kind == ItemKind::Given && it.body.is_some()) {
        if let Some(name) = &it.name {
            let body = crate::expr::parse_predicate(it.body.unwrap().slice(src).trim()).0;
            defs.insert(name.clone(), (it.params.clone(), body));
        }
    }

    // --- the fault predicate + its entity type (inferred from usage) ---
    let fault_it = d.items.iter().find(|it| it.kind == ItemKind::Fault && it.name.as_deref() == Some(fault_name)).unwrap();
    let (Some(fault_var), Some(fbsp)) = (fault_it.params.first(), fault_it.body) else {
        return Verdict::Unsupported("fault has no parameter or body".into());
    };
    let fault_body = crate::monitor::inline_defs(&crate::expr::parse_predicate(fbsp.slice(src).trim()).0, &defs);
    let Some(fault_ent) = infer_var_entity(&fault_body, fault_var, &obs_ty) else {
        return Verdict::Unsupported(format!("could not infer the entity type of fault variable `{fault_var}`"));
    };

    let enc = Enc { ctx: &ctx, obs_ty: &obs_ty, ent_sorts: &ent_sorts, int_sort: &int_sort, bool_sort: &bool_sort };
    let solver = Solver::new(&ctx);

    // --- standing type invariant: numeric observables are Nat (>= 0), forall over their domain ---
    for (name, (dom, range)) in &obs_ty {
        if is_int(range) {
            if let Some(dn) = dom {
                // bind a fresh element of the domain and forall-close pre(name)(x) >= 0
                let x = FuncDecl::new(&ctx, format!("_x_{name}").as_str(), &[], &sort_of(dn)).apply(&[]);
                let ge = pre[name].apply(&[&x]).as_int().unwrap().ge(&Int::from_i64(&ctx, 0));
                solver.assert(&z3::ast::forall_const(&ctx, &[&x as &dyn Ast], &[], &ge));
            }
        }
    }

    // --- pre-state: no account is overdrawn.  ∀ a. ¬fault(a) ---
    let a_pre = FuncDecl::new(&ctx, "_a_pre", &[], &enc.sort(&fault_ent)).apply(&[]);
    let mut env = Env::new();
    env.bind(fault_var, &a_pre, &fault_ent);
    let pre_fault = enc.tb(&fault_body, &env, Mode::Pre, &pre, &HashMap::new());
    let pre_fault = match pre_fault {
        Ok(b) => b,
        Err(u) => return Verdict::Unsupported(u),
    };
    solver.assert(&z3::ast::forall_const(&ctx, &[&a_pre as &dyn Ast], &[], &pre_fault.not()));

    // --- the action(s) that can write the fault's observables ---
    let fault_obs = observables_in(&fault_body);
    let mut covered = Vec::new();
    let mut post: HashMap<String, FuncDecl> = HashMap::new();

    for act in d.items.iter().filter(|it| it.kind == ItemKind::Action) {
        let Some(ens) = act.ensures_expr(src) else { continue };
        let ens = crate::monitor::inline_defs(&ens, &defs);
        let writes = ensures_writes(&ens); // Vec<(obs, target_expr, rhs_expr)>
        if writes.is_empty() || !writes.iter().any(|(o, _, _)| fault_obs.contains(o)) {
            continue; // this action cannot affect the fault region
        }
        let Some(avar) = act.params.first() else { continue };
        let Some(aent) = infer_var_entity_multi(&ens, avar, &obs_ty) else {
            return Verdict::Unsupported(format!("could not infer entity type of action param `{avar}`"));
        };
        covered.push(act.name.clone().unwrap_or_default());

        // fresh action-parameter constant
        let t = FuncDecl::new(&ctx, format!("_p_{avar}").as_str(), &[], &enc.sort(&aent)).apply(&[]);
        let mut aenv = Env::new();
        aenv.bind(avar, &t, &aent);

        // post FuncDecls for written observables
        let written: HashSet<String> = writes.iter().map(|(o, _, _)| o.clone()).collect();
        for o in &written {
            let (dom, range) = &obs_ty[o];
            let domain_sorts: Vec<Sort> = dom.iter().map(|d| enc.sort(d)).collect();
            let dref: Vec<&Sort> = domain_sorts.iter().collect();
            post.entry(o.clone()).or_insert_with(|| FuncDecl::new(&ctx, format!("{o}_post").as_str(), &dref, &enc.sort(range)));
        }

        // frame: for each written obs, ∀x. obs_post(x) = ite(x = target, rhs_pre, obs_pre(x))
        // (multiple writes of one obs fold into nested ites)
        let mut by_obs: HashMap<String, Vec<(&Expr, &Expr)>> = HashMap::new();
        for (o, tgt, rhs) in &writes {
            by_obs.entry(o.clone()).or_default().push((tgt, rhs));
        }
        for (o, wl) in &by_obs {
            let (dom, _) = &obs_ty[o];
            let dom = dom.clone().unwrap_or_else(|| "Int".into());
            let x = FuncDecl::new(&ctx, format!("_fx_{o}").as_str(), &[], &enc.sort(&dom)).apply(&[]);
            let mut val = pre[o].apply(&[&x]).as_int().unwrap();
            for (tgt, rhs) in wl {
                let tgt_v = match enc.tent(tgt, &aenv, Mode::Pre, &pre) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                let rhs_v = match enc.ti_pp(rhs, &aenv, Mode::Pre, &pre, &HashMap::new()) {
                    Ok(v) => v,
                    Err(u) => return Verdict::Unsupported(u),
                };
                let hit = x._eq(&tgt_v);
                val = hit.ite(&rhs_v, &val);
            }
            let frame = post[o].apply(&[&x]).as_int().unwrap()._eq(&val);
            solver.assert(&z3::ast::forall_const(&ctx, &[&x as &dyn Ast], &[], &frame));
        }

        // guard: requires (inlined) in pre-state
        if let Some(rsp) = act.requires {
            let req = crate::monitor::inline_defs(&crate::expr::parse_predicate(rsp.slice(src).trim()).0, &defs);
            match enc.tb(&req, &aenv, Mode::Pre, &pre, &HashMap::new()) {
                Ok(g) => solver.assert(&g),
                Err(u) => return Verdict::Unsupported(u),
            }
        }

        // goal (negated preservation): ∃ a. fault_post(a). A free const is existential under check().
        let a_post = FuncDecl::new(&ctx, "_a_post", &[], &enc.sort(&fault_ent)).apply(&[]);
        let mut genv = Env::new();
        genv.bind(fault_var, &a_post, &fault_ent);
        let goal = match enc.tb(&fault_body, &genv, Mode::Post, &pre, &post) {
            Ok(b) => b,
            Err(u) => return Verdict::Unsupported(u),
        };
        solver.assert(&goal);

        return match solver.check() {
            SatResult::Unsat => Verdict::Proved,
            SatResult::Unknown => Verdict::Unknown,
            SatResult::Sat => {
                let m = solver.get_model().unwrap();
                let gi = |f: &FuncDecl, x: &Dynamic| {
                    m.eval(&f.apply(&[x]).as_int().unwrap(), true).and_then(|v| v.as_i64())
                };
                let mut parts = Vec::new();
                for o in fault_obs.iter() {
                    if let Some((Some(_), r)) = obs_ty.get(o) {
                        if is_int(r) {
                            if let Some(v) = gi(&pre[o], &a_post) {
                                parts.push(format!("{o}(witness)={v}"));
                            }
                        }
                    }
                }
                Verdict::Refuted(format!("counterexample: witness account with {}", parts.join(", ")))
            }
        };
    }

    Verdict::Unsupported(format!("no action writes the fault's observables {fault_obs:?}"))
}

// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Pre,
    Post,
}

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
    obs_ty: &'c HashMap<String, (Option<String>, String)>,
    ent_sorts: &'c HashMap<String, Sort<'c>>,
    int_sort: &'c Sort<'c>,
    bool_sort: &'c Sort<'c>,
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

    fn fd<'a>(&self, name: &str, mode: Mode, pre: &'a HashMap<String, FuncDecl<'c>>, post: &'a HashMap<String, FuncDecl<'c>>) -> Option<&'a FuncDecl<'c>> {
        if mode == Mode::Post {
            if let Some(f) = post.get(name) {
                return Some(f);
            }
        }
        pre.get(name)
    }

    /// entity-valued expression -> Dynamic
    fn tent(&self, e: &Expr, env: &Env<'c>, mode: Mode, pre: &HashMap<String, FuncDecl<'c>>) -> Result<Dynamic<'c>, String> {
        match e {
            Expr::Name(n) => env.vals.get(n).cloned().ok_or_else(|| format!("unbound entity name `{n}`")),
            Expr::Unary { op: UnOp::Old, e } => self.tent(e, env, Mode::Pre, pre),
            Expr::App { head, args } if args.len() == 1 => {
                if let Expr::Name(f) = head.as_ref() {
                    let arg = self.tent(&args[0], env, mode, pre)?;
                    let fd = pre.get(f).ok_or_else(|| format!("unknown observable `{f}`"))?;
                    return Ok(fd.apply(&[&arg]));
                }
                Err("unsupported entity application".into())
            }
            Expr::Field { base, name } => {
                let arg = self.tent(base, env, mode, pre)?;
                let fd = pre.get(name).ok_or_else(|| format!("unknown observable `{name}`"))?;
                Ok(fd.apply(&[&arg]))
            }
            _ => Err("unsupported entity expression".into()),
        }
    }

    /// integer-valued expression, honouring the post-state map for written observables
    fn ti_pp(&self, e: &Expr, env: &Env<'c>, mode: Mode, pre: &HashMap<String, FuncDecl<'c>>, post: &HashMap<String, FuncDecl<'c>>) -> Result<Int<'c>, String> {
        match e {
            Expr::Int(n) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Dec(n, _d) => Ok(Int::from_i64(self.ctx, *n)),
            Expr::Unary { op: UnOp::Old, e } => self.ti_pp(e, env, Mode::Pre, pre, post),
            Expr::Binary { op, lhs, rhs } => {
                let l = self.ti_pp(lhs, env, mode, pre, post)?;
                let r = self.ti_pp(rhs, env, mode, pre, post)?;
                Ok(match op {
                    BinOp::Add => l + r,
                    BinOp::Sub => l - r,
                    BinOp::Mul => l * r,
                    _ => return Err(format!("unsupported int operator {op:?}")),
                })
            }
            Expr::App { head, args } if args.len() == 1 => {
                if let Expr::Name(f) = head.as_ref() {
                    let arg = self.tent(&args[0], env, mode, pre)?;
                    let fd = self.fd(f, mode, pre, post).ok_or_else(|| format!("unknown observable `{f}`"))?;
                    return Ok(fd.apply(&[&arg]).as_int().unwrap());
                }
                Err("unsupported int application".into())
            }
            Expr::Field { base, name } => {
                let arg = self.tent(base, env, mode, pre)?;
                let fd = self.fd(name, mode, pre, post).ok_or_else(|| format!("unknown observable `{name}`"))?;
                Ok(fd.apply(&[&arg]).as_int().unwrap())
            }
            Expr::Name(n) => pre.get(n).map(|f| f.apply(&[]).as_int().unwrap()).ok_or_else(|| format!("unbound int name `{n}`")),
            _ => Err("unsupported int expression".into()),
        }
    }

    /// boolean-valued expression (formula), honouring pre/post
    fn tb(&self, e: &Expr, env: &Env<'c>, mode: Mode, pre: &HashMap<String, FuncDecl<'c>>, post: &HashMap<String, FuncDecl<'c>>) -> Result<Bool<'c>, String> {
        match e {
            Expr::Binary { op, lhs, rhs } => match op {
                BinOp::And => Ok(Bool::and(self.ctx, &[&self.tb(lhs, env, mode, pre, post)?, &self.tb(rhs, env, mode, pre, post)?])),
                BinOp::Or => Ok(Bool::or(self.ctx, &[&self.tb(lhs, env, mode, pre, post)?, &self.tb(rhs, env, mode, pre, post)?])),
                BinOp::Implies => Ok(self.tb(lhs, env, mode, pre, post)?.implies(&self.tb(rhs, env, mode, pre, post)?)),
                BinOp::Lt => Ok(self.ti_pp(lhs, env, mode, pre, post)?.lt(&self.ti_pp(rhs, env, mode, pre, post)?)),
                BinOp::Gt => Ok(self.ti_pp(lhs, env, mode, pre, post)?.gt(&self.ti_pp(rhs, env, mode, pre, post)?)),
                BinOp::Le => Ok(self.ti_pp(lhs, env, mode, pre, post)?.le(&self.ti_pp(rhs, env, mode, pre, post)?)),
                BinOp::Ge => Ok(self.ti_pp(lhs, env, mode, pre, post)?.ge(&self.ti_pp(rhs, env, mode, pre, post)?)),
                BinOp::Eq | BinOp::Ne => {
                    let b = match self.ety(lhs, env) {
                        Ty::Ent(_) => {
                            let l = self.tent(lhs, env, mode, pre)?;
                            let r = self.tent(rhs, env, mode, pre)?;
                            l._eq(&r)
                        }
                        Ty::Bool => {
                            let l = self.tb(lhs, env, mode, pre, post)?;
                            let r = self.tb(rhs, env, mode, pre, post)?;
                            l._eq(&r)
                        }
                        _ => {
                            let l = self.ti_pp(lhs, env, mode, pre, post)?;
                            let r = self.ti_pp(rhs, env, mode, pre, post)?;
                            l._eq(&r)
                        }
                    };
                    Ok(if *op == BinOp::Ne { b.not() } else { b })
                }
                _ => Err(format!("unsupported bool operator {op:?}")),
            },
            Expr::Unary { op: UnOp::Not, e } => Ok(self.tb(e, env, mode, pre, post)?.not()),
            Expr::Unary { op: UnOp::Old, e } => self.tb(e, env, Mode::Pre, pre, post),
            Expr::App { head, args } if args.len() == 1 => {
                if let Expr::Name(f) = head.as_ref() {
                    let arg = self.tent(&args[0], env, mode, pre)?;
                    let fd = self.fd(f, mode, pre, post).ok_or_else(|| format!("unknown observable `{f}`"))?;
                    return Ok(fd.apply(&[&arg]).as_bool().unwrap());
                }
                Err("unsupported bool application".into())
            }
            Expr::Field { base, name } => {
                let arg = self.tent(base, env, mode, pre)?;
                let fd = self.fd(name, mode, pre, post).ok_or_else(|| format!("unknown observable `{name}`"))?;
                Ok(fd.apply(&[&arg]).as_bool().unwrap())
            }
            Expr::Name(n) => pre.get(n).map(|f| f.apply(&[]).as_bool().unwrap()).ok_or_else(|| format!("unbound bool name `{n}`")),
            Expr::Quant { q, vars, ty, body } => {
                let tyname = ty.clone().ok_or("quantifier needs an explicit entity type in this spike")?;
                if vars.len() != 1 {
                    return Err("only single-variable quantifiers supported".into());
                }
                let v = FuncDecl::new(self.ctx, format!("_q_{}", vars[0]).as_str(), &[], &self.sort(&tyname)).apply(&[]);
                let mut qenv = Env { vals: env.vals.clone(), tys: env.tys.clone() };
                qenv.bind(&vars[0], &v, &tyname);
                let inner = self.tb(body, &qenv, mode, pre, post)?;
                match q {
                    Quant::Every => Ok(z3::ast::forall_const(self.ctx, &[&v as &dyn Ast], &[], &inner)),
                    Quant::No => Ok(z3::ast::forall_const(self.ctx, &[&v as &dyn Ast], &[], &inner.not())),
                    Quant::Some => Ok(z3::ast::exists_const(self.ctx, &[&v as &dyn Ast], &[], &inner)),
                    Quant::ExistsOne => Err("`exists` (unique) not supported in this spike".into()),
                }
            }
            _ => Err("unsupported bool expression".into()),
        }
    }

    /// crude type inference sufficient for equality dispatch
    fn ety(&self, e: &Expr, env: &Env<'c>) -> Ty {
        match e {
            Expr::Int(_) | Expr::Dec(_, _) => Ty::Int,
            Expr::Unary { op: UnOp::Old, e } => self.ety(e, env),
            Expr::Unary { op: UnOp::Not, .. } => Ty::Bool,
            Expr::Binary { op, .. } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Pow => Ty::Int,
                _ => Ty::Bool,
            },
            Expr::Name(n) => env.tys.get(n).map(|t| Ty::Ent(t.clone())).unwrap_or_else(|| {
                self.obs_ty.get(n).map(|(_, r)| prim_ty(r)).unwrap_or(Ty::Unknown)
            }),
            Expr::App { head, .. } => {
                if let Expr::Name(f) = head.as_ref() {
                    self.obs_ty.get(f).map(|(_, r)| prim_ty(r)).unwrap_or(Ty::Unknown)
                } else {
                    Ty::Unknown
                }
            }
            Expr::Field { name, .. } => self.obs_ty.get(name).map(|(_, r)| prim_ty(r)).unwrap_or(Ty::Unknown),
            _ => Ty::Unknown,
        }
    }
}

fn prim_ty(t: &str) -> Ty {
    if is_int(t) {
        Ty::Int
    } else if is_bool(t) {
        Ty::Bool
    } else {
        Ty::Ent(t.to_string())
    }
}

fn is_int(t: &str) -> bool {
    matches!(t.trim(), "Int" | "Nat" | "Number" | "Money" | "Integer")
}
fn is_bool(t: &str) -> bool {
    matches!(t.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}
fn is_prim(t: &str) -> bool {
    is_int(t) || is_bool(t)
}

/// observable names applied anywhere in an expression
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

/// find the entity type of `var` from the first observable applied to it
fn infer_var_entity(body: &Expr, var: &str, obs_ty: &HashMap<String, (Option<String>, String)>) -> Option<String> {
    fn go(e: &Expr, var: &str, obs_ty: &HashMap<String, (Option<String>, String)>) -> Option<String> {
        match e {
            Expr::App { head, args } => {
                if let (Expr::Name(f), [Expr::Name(v)]) = (head.as_ref(), args.as_slice()) {
                    if v == var {
                        if let Some((Some(dom), _)) = obs_ty.get(f) {
                            return Some(dom.clone());
                        }
                    }
                }
                args.iter().find_map(|a| go(a, var, obs_ty))
            }
            Expr::Field { base, name } => {
                if let Expr::Name(v) = base.as_ref() {
                    if v == var {
                        if let Some((Some(dom), _)) = obs_ty.get(name) {
                            return Some(dom.clone());
                        }
                    }
                }
                go(base, var, obs_ty)
            }
            Expr::Binary { lhs, rhs, .. } => go(lhs, var, obs_ty).or_else(|| go(rhs, var, obs_ty)),
            Expr::Unary { e, .. } => go(e, var, obs_ty),
            Expr::Quant { body, .. } | Expr::Sum { body, .. } => go(body, var, obs_ty),
            _ => None,
        }
    }
    go(body, var, obs_ty)
}

fn infer_var_entity_multi(body: &Expr, var: &str, obs_ty: &HashMap<String, (Option<String>, String)>) -> Option<String> {
    infer_var_entity(body, var, obs_ty)
}

/// split an `ensures` conjunction into (observable, target, rhs) writes.
fn ensures_writes(e: &Expr) -> Vec<(String, Expr, Expr)> {
    let mut out = Vec::new();
    fn conjuncts<'a>(e: &'a Expr, acc: &mut Vec<&'a Expr>) {
        if let Expr::Binary { op: BinOp::And, lhs, rhs } = e {
            conjuncts(lhs, acc);
            conjuncts(rhs, acc);
        } else {
            acc.push(e);
        }
    }
    let mut cs = Vec::new();
    conjuncts(e, &mut cs);
    for c in cs {
        if let Expr::Binary { op: BinOp::Eq, lhs, rhs } = c {
            let (obs, target) = match lhs.as_ref() {
                Expr::App { head, args } if args.len() == 1 => {
                    if let Expr::Name(f) = head.as_ref() {
                        (Some(f.clone()), Some(args[0].clone()))
                    } else {
                        (None, None)
                    }
                }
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

#[cfg(test)]
mod tests {
    use super::*;

    // The single-phase TigerBeetle ledger, transcribed into the fragment the v4 AST currently
    // retains: standalone observables (entity-body attributes are dropped by the parser), and a
    // bool `restricted` flag in place of `DebitsMustNotExceedCredits in a.flags`.
    fn ledger(guarded: bool) -> String {
        let guard = if guarded {
            "requires well_formed(t) and not would_overdraw(debit_account(t), amount(t))"
        } else {
            "requires well_formed(t)"
        };
        format!(
            r#"-- allium: 4
component Ledger
  entity Account
  entity Transfer
  observable state debit_account(Transfer) : Account
  observable state credit_account(Transfer) : Account
  observable state amount(Transfer) : Number
  observable state debits_posted(Account) : Number
  observable state debits_pending(Account) : Number
  observable state credits_posted(Account) : Number
  observable state restricted(Account) : bool

  given well_formed(t) means amount(t) > 0 and debit_account(t) <> credit_account(t)
  given would_overdraw(a, amt) means restricted(a) and debits_pending(a) + debits_posted(a) + amt > credits_posted(a)

  fault overdrawn(a) means restricted(a) and debits_pending(a) + debits_posted(a) > credits_posted(a)

  action post_single(t)
    {guard}
    ensures debits_posted(debit_account(t)) = old(debits_posted(debit_account(t))) + amount(t)
        and credits_posted(credit_account(t)) = old(credits_posted(credit_account(t))) + amount(t)
end
"#
        )
    }

    #[test]
    fn ledger_guarded_proves() {
        let src = ledger(true);
        let pr = crate::analyse::analyse(&src);
        let v = prevent_fault(&pr.module, &src, "overdrawn");
        assert_eq!(v, Verdict::Proved, "guarded ledger should preserve overdrawn-freedom");
    }

    #[test]
    fn ledger_buggy_refutes() {
        let src = ledger(false);
        let pr = crate::analyse::analyse(&src);
        match prevent_fault(&pr.module, &src, "overdrawn") {
            Verdict::Refuted(w) => println!("LEDGER BUGGY {w}"),
            other => panic!("expected counterexample, got {other:?}"),
        }
    }
}
