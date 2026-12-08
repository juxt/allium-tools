//! Inductive families: declaration checking and recursor generation (trusted).
//!
//! A declaration names one type former with `n` parameters and some indices, and its
//! constructors:
//!
//! ```text
//!   T  : Π (ps : Ps) (is : Is), Sort l
//!   cₖ : Π (ps : Ps) (bs : Bₖ), T ps idxₖ
//! ```
//!
//! It is accepted when (Lean 4's rules, for a single non-mutual, non-nested family):
//!
//! 1. `T`'s type is a type, and after the parameters and indices it is a sort `Sort l`.
//! 2. Each constructor type is a type (with `T` in scope), its result is `T` applied to the
//!    parameters *unchanged* (by de Bruijn level) and to indices in which `T` does not occur.
//! 3. **Strict positivity.** In each field type, `T` occurs, if at all, only as the result of
//!    a Π telescope: `Π (ys : Ys), T ps idx` with `T` absent from every `Ys` and from `idx`.
//!    Each such field is *recursive* and gets an inductive hypothesis in the recursor.
//! 4. **Universe constraint.** Unless `T` is a proposition (`l = 0`), every field's type
//!    lives in a sort no larger than `Sort l`.
//!
//! The kernel then generates the recursor `T.rec`:
//!
//! ```text
//!   T.rec.{u} : Π (ps : Ps)
//!                 (motive : Π (is : Is), T ps is → Sort u)
//!                 (mₖ : Π (bs : Bₖ) (ihs : IHₖ), motive idxₖ (cₖ ps bs))   -- one per constructor
//!                 (is : Is) (t : T ps is), motive is t
//! ```
//!
//! where for each recursive field `b : Π (ys : Ys), T ps idx` the hypothesis is
//! `ih : Π (ys : Ys), motive idx (b ys)`. Its ι rule is in [`crate::conv`].
//!
//! **Elimination level.** A family in `Type` (or higher) eliminates into any sort: the
//! recursor has the universe parameter `u`. A family in `Prop` eliminates only into `Prop`
//! (the recursor has no universe parameter and its motive returns `Prop`), unless it is a
//! *syntactic subsingleton*: no constructors, or one constructor each of whose fields is a
//! proof or appears verbatim among the result's indices. That exception lets `False` prove
//! anything, `Eq` cast between types and `And` project into any sort; `Or` and `Exists` stay
//! in `Prop`, which is what keeps `Prop` proof-irrelevant in principle.
//!
//! Recursor types and ι right-hand sides are built from values with de Bruijn levels (so
//! nothing needs shifting) and read back with [`quote`] at the depth where they sit. The
//! generated type is then checked by the ordinary type checker, at `u := 0` and `u := 1`, as
//! a guard against bugs in this module.
//!
//! Room left for growth: [`InductiveDecl`] holds a list of types sharing parameters (mutual
//! families), and positivity rejects nested occurrences with a dedicated error, which is
//! where a nested-inductive translation would hook in.

use crate::check::{self, Ctx};
use crate::conv::{conv, quote, whnf};
use crate::env::{ConstantInfo, ConstantKind, Environment, PropRule};
use crate::error::{ErrorKind, Shown};
use crate::level::Level;
use crate::name::Name;
use crate::term::Term;
use crate::value::{apply, eval, Env, Head, Lvl, Value};
use std::collections::BTreeSet;
use std::rc::Rc;

/// An inductive declaration as submitted to the kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveDecl {
    /// Parameters shared by every type former; each type is in scope of those before it.
    pub params: Vec<(Name, Term)>,
    /// The type formers. Exactly one is accepted for now; a list leaves room for mutual
    /// families.
    pub types: Vec<InductiveType>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveType {
    pub name: Name,
    /// The type former's type after the parameters (its indices, then a sort), in scope of
    /// the parameters.
    pub ty: Term,
    /// Constructor names and types, in scope of the parameters. The family itself is
    /// referred to as a constant and must be applied to the parameters.
    pub ctors: Vec<(Name, Term)>,
}

impl InductiveDecl {
    /// The name of the first type former.
    pub fn name(&self) -> Name {
        self.types
            .first()
            .map(|t| t.name.clone())
            .unwrap_or_else(Name::anonymous)
    }
}

/// What the environment records about a type former.
#[derive(Clone, Debug)]
pub struct InductiveVal {
    pub nparams: usize,
    pub nindices: usize,
    /// The level `l` of the family's sort `Sort l`.
    pub sort: Level,
    pub ctors: Vec<Name>,
    pub recursor: Name,
}

/// What the environment records about a generated recursor.
#[derive(Clone, Debug)]
pub struct RecursorVal {
    pub inductive: Name,
    pub nparams: usize,
    pub nindices: usize,
    /// One rule per constructor, in declaration order.
    pub rules: Vec<RecRule>,
    /// `Some(reason)` when the recursor eliminates only into `Prop`.
    pub prop_only: Option<String>,
}

impl RecursorVal {
    /// Position of the major premise in the recursor's arguments:
    /// parameters, motive, minor premises, indices, major.
    pub fn major_index(&self) -> usize {
        self.nparams + 1 + self.rules.len() + self.nindices
    }
}

/// The ι rule for one constructor.
#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: usize,
    /// The right-hand side, an open term over the context
    /// `[T.rec, params, motive, minors, fields]` (outermost first).
    pub rhs: Term,
}

/// The name of the recursor's universe parameter (the motive's sort).
pub const MOTIVE_LEVEL: &str = "u";

/// The name of the recursor generated for the family `name`.
pub fn recursor_name(name: &Name) -> Name {
    Name::new(&format!("{name}.rec"))
}

/// The family being declared, as the checks below need it.
struct Family {
    name: Name,
    nparams: usize,
    nindices: usize,
    sort: Level,
}

/// What constructor checking learns about each constructor.
struct CtorShape {
    name: Name,
    /// For each field: its name, the level of its type's sort, and whether the field appears
    /// verbatim among the constructor's result indices.
    fields: Vec<(Name, Level, bool)>,
}

fn var(l: usize) -> Value {
    Value::var(l as Lvl)
}

fn vars(range: std::ops::Range<usize>) -> Vec<Value> {
    range.map(var).collect()
}

fn apps(head: Value, args: impl IntoIterator<Item = Value>) -> Value {
    args.into_iter().fold(head, apply)
}

fn q(genv: &Environment, lvl: usize, v: &Value) -> Term {
    quote(genv, lvl as Lvl, v, false)
}

/// `Π (x₁ : A₁) … (xₙ : Aₙ), body` over binder types already read back at their depths.
fn pis(binders: &[(Name, Term)], body: Term) -> Term {
    binders
        .iter()
        .rev()
        .fold(body, |b, (x, t)| Term::pi(x.clone(), t.clone(), b))
}

/// Read back binder types given as values, the first sitting at depth `base`.
fn quoted(genv: &Environment, base: usize, binders: &[(Name, Value)]) -> Vec<(Name, Term)> {
    binders
        .iter()
        .enumerate()
        .map(|(k, (x, t))| (x.clone(), q(genv, base + k, t)))
        .collect()
}

/// Walk the Π telescope of `ty` (after whnf at each step), binding binder `k` to the
/// variable with level `start + k`, for at most `limit` binders. Returns the binders (each
/// type valid at its own depth) and the whnf of the remainder.
fn telescope(
    genv: &Environment,
    ty: &Value,
    start: usize,
    limit: Option<usize>,
) -> (Vec<(Name, Value)>, Value) {
    let mut out = Vec::new();
    let mut cur = whnf(genv, ty);
    while limit != Some(out.len()) {
        let Value::Pi(x, dom, cod) = &cur else { break };
        let next = cod.instantiate(var(start + out.len()));
        out.push((x.clone(), (**dom).clone()));
        cur = whnf(genv, &next);
    }
    (out, cur)
}

/// Instantiate the leading parameter binders of a constructor type.
fn instantiate_params(genv: &Environment, ty: &Value, params: &[Value]) -> Value {
    let mut cur = ty.clone();
    for p in params {
        match whnf(genv, &cur) {
            Value::Pi(_, _, cod) => cur = cod.instantiate(p.clone()),
            _ => unreachable!("kernel invariant: constructor types start with the parameters"),
        }
    }
    cur
}

/// Does the constant `c` occur in `v` (read back without unfolding)? No definition can
/// mention a family before it is declared, so a syntactic check is exact up to reduction
/// that only removes occurrences.
fn occurs(genv: &Environment, lvl: usize, v: &Value, c: &Name) -> bool {
    q(genv, lvl, v).mentions(c)
}

/// Is `v` the family applied to its parameters (levels `0..nparams`, up to conversion) and
/// to indices in which it does not occur?
fn is_family_app(genv: &Environment, fam: &Family, lvl: usize, v: &Value) -> bool {
    let Value::Neutral(n) = v else { return false };
    let Head::Const(c, _) = &n.head else {
        return false;
    };
    *c == fam.name
        && n.spine.len() == fam.nparams + fam.nindices
        && (0..fam.nparams).all(|i| conv(genv, lvl as Lvl, &n.spine[i], &var(i)))
        && n.spine[fam.nparams..]
            .iter()
            .all(|a| !occurs(genv, lvl, a, &fam.name))
}

/// Strict positivity of one field type (rule 3), Lean's `check_positivity`.
fn check_positivity(
    genv: &Environment,
    fam: &Family,
    ctx: &Ctx,
    ty: &Value,
    ctor: &Name,
    field: usize,
    field_ty: &Shown,
) -> Result<(), ErrorKind> {
    let ty = whnf(genv, ty);
    let lvl = ctx.lvl() as usize;
    if !occurs(genv, lvl, &ty, &fam.name) {
        return Ok(());
    }
    match &ty {
        Value::Pi(x, dom, cod) => {
            if occurs(genv, lvl, dom, &fam.name) {
                return Err(ErrorKind::NonPositive {
                    constructor: ctor.clone(),
                    inductive: fam.name.clone(),
                    field,
                    field_ty: field_ty.clone(),
                });
            }
            let inner = ctx.bind(x, (**dom).clone());
            let body = cod.instantiate(var(lvl));
            check_positivity(genv, fam, &inner, &body, ctor, field, field_ty)
        }
        _ if is_family_app(genv, fam, lvl, &ty) => Ok(()),
        _ => Err(ErrorKind::InvalidOccurrence {
            constructor: ctor.clone(),
            inductive: fam.name.clone(),
            field,
            field_ty: field_ty.clone(),
        }),
    }
}

/// Check one constructor (rules 2 to 4) given its closed type.
fn check_ctor(
    genv: &Environment,
    fam: &Family,
    ctor: &Name,
    closed: &Term,
) -> Result<CtorShape, ErrorKind> {
    check::infer_sort(genv, &Ctx::empty(), closed)?;
    let mut ctx = Ctx::empty();
    let mut cur = eval(&Env::empty(), closed);
    for p in 0..fam.nparams {
        match whnf(genv, &cur) {
            Value::Pi(x, dom, cod) => {
                ctx = ctx.bind(&x, (*dom).clone());
                cur = cod.instantiate(var(p));
            }
            _ => unreachable!("kernel invariant: constructor types start with the parameters"),
        }
    }
    let mut fields = Vec::new();
    loop {
        match whnf(genv, &cur) {
            Value::Pi(x, dom, cod) => {
                let lvl = ctx.lvl() as usize;
                let field = fields.len() + 1;
                let dom_t = q(genv, lvl, &dom);
                let field_ty = ctx.show(&dom_t);
                let field_sort = check::infer_sort(genv, &ctx, &dom_t)?;
                // Rule 4: fields of a non-propositional family fit in its universe.
                if !fam.sort.is_zero().map_err(ErrorKind::Level)?
                    && !field_sort.leq(&fam.sort).map_err(ErrorKind::Level)?
                {
                    return Err(ErrorKind::FieldUniverseTooHigh {
                        constructor: ctor.clone(),
                        field,
                        field_ty,
                        field_sort,
                        inductive_sort: fam.sort.clone(),
                    });
                }
                check_positivity(genv, fam, &ctx, &dom, ctor, field, &field_ty)?;
                fields.push((x.clone(), field_sort));
                ctx = ctx.bind(&x, (*dom).clone());
                cur = cod.instantiate(var(lvl));
            }
            target => {
                let lvl = ctx.lvl() as usize;
                if !is_family_app(genv, fam, lvl, &target) {
                    return Err(ErrorKind::WrongConstructorTarget {
                        constructor: ctor.clone(),
                        inductive: fam.name.clone(),
                        found: ctx.show_value(genv, &target),
                    });
                }
                let Value::Neutral(n) = &target else {
                    unreachable!("checked by is_family_app")
                };
                let indices = &n.spine[fam.nparams..];
                let is_index = |l: usize| {
                    indices.iter().any(|v| {
                        matches!(v, Value::Neutral(m)
                            if m.spine.is_empty() && matches!(m.head, Head::Var(x) if x as usize == l))
                    })
                };
                let fields = fields
                    .into_iter()
                    .enumerate()
                    .map(|(j, (x, s))| (x, s, is_index(fam.nparams + j)))
                    .collect();
                return Ok(CtorShape {
                    name: ctor.clone(),
                    fields,
                });
            }
        }
    }
}

/// The elimination rule: `Some(reason)` when a family in `Prop` must eliminate only into
/// `Prop`, `None` when it may eliminate into any sort.
fn prop_only_reason(shapes: &[CtorShape]) -> Result<Option<String>, ErrorKind> {
    match shapes {
        [] => Ok(None),
        [c] => {
            for (j, (x, sort, is_index)) in c.fields.iter().enumerate() {
                if !sort.is_zero().map_err(ErrorKind::Level)? && !is_index {
                    let which = if x.is_anonymous() {
                        format!("field {}", j + 1)
                    } else {
                        format!("field {} (`{x}`)", j + 1)
                    };
                    return Ok(Some(format!(
                        "has a constructor `{}` whose {which} is neither a proof nor an index",
                        c.name
                    )));
                }
            }
            Ok(None)
        }
        _ => Ok(Some("has more than one constructor".into())),
    }
}

/// Binders `(name, type)`, each type valid at its own depth.
type Binders = Vec<(Name, Value)>;

/// If the field type is recursive (`Π (ys : Ys), T ps idx`, as positivity guarantees for
/// any field mentioning `T`), return `ys` bound from level `start` and the indices `idx`.
fn recursive_shape(
    genv: &Environment,
    fam: &Family,
    field_ty: &Value,
    start: usize,
) -> Option<(Binders, Vec<Value>)> {
    let (ys, result) = telescope(genv, field_ty, start, None);
    let Value::Neutral(n) = &result else {
        return None;
    };
    match &n.head {
        Head::Const(c, _) if *c == fam.name => Some((ys, n.spine[fam.nparams..].to_vec())),
        _ => None,
    }
}

/// The short name of a constructor, for the minor premise's binder (display only).
fn short(n: &Name) -> Name {
    let s = n.as_str();
    Name::new(s.rsplit('.').next().unwrap_or(s))
}

/// Generate the recursor's type and its ι rules.
fn generate_recursor(
    genv: &Environment,
    fam: &Family,
    former_ty: &Value,
    ctors: &[(Name, Value)],
    elim: Level,
) -> (Term, Vec<RecRule>) {
    let np = fam.nparams;
    let ni = fam.nindices;
    let nc = ctors.len();
    let family = |args: Vec<Value>| apps(Value::constant(fam.name.clone(), vec![]), args);

    // ---- The type ------------------------------------------------------------------------
    // Parameters at levels 0..np.
    let (pbs, after_params) = telescope(genv, former_ty, 0, Some(np));
    let params = vars(0..np);
    let mut tele = quoted(genv, 0, &pbs);

    // Motive at level np: Π (is : Is) (t : T ps is), Sort elim.
    let motive_lvl = np;
    let motive = var(motive_lvl);
    {
        let (mut bs, _) = telescope(genv, &after_params, np, None);
        bs.push((
            Name::new("t"),
            family([params.clone(), vars(np..np + ni)].concat()),
        ));
        let ty = pis(&quoted(genv, np, &bs), Term::sort(elim));
        tele.push((Name::new("motive"), ty));
    }

    // Minor premises at levels np+1..np+1+nc.
    for (k, (cname, cty)) in ctors.iter().enumerate() {
        let d0 = np + 1 + k;
        let cty = instantiate_params(genv, cty, &params);
        let (fields, target) = telescope(genv, &cty, d0, None);
        let nf = fields.len();
        let Value::Neutral(tn) = &target else {
            unreachable!("constructor targets were checked")
        };
        let idx = tn.spine[np..].to_vec();
        let mut bs = quoted(genv, d0, &fields);
        let mut d = d0 + nf;
        for (j, (_, fty)) in fields.iter().enumerate() {
            if let Some((ys, yidx)) = recursive_shape(genv, fam, fty, d) {
                let ny = ys.len();
                let field_app = apps(var(d0 + j), vars(d..d + ny));
                let body = apply(apps(motive.clone(), yidx), field_app);
                let ih = pis(&quoted(genv, d, &ys), q(genv, d + ny, &body));
                bs.push((Name::new("ih"), ih));
                d += 1;
            }
        }
        let ctor_app = apps(
            Value::constant(cname.clone(), vec![]),
            [params.clone(), vars(d0..d0 + nf)].concat(),
        );
        let body = apply(apps(motive.clone(), idx), ctor_app);
        tele.push((short(cname), pis(&bs, q(genv, d, &body))));
    }

    // Indices and major premise, then the result `motive is t`.
    let base = np + 1 + nc;
    let (mut bs, _) = telescope(genv, &after_params, base, None);
    bs.push((
        Name::new("t"),
        family([params.clone(), vars(base..base + ni)].concat()),
    ));
    let body = apps(motive.clone(), vars(base..base + ni + 1));
    tele.extend(quoted(genv, base, &bs));
    let rec_ty = pis(&tele, q(genv, base + ni + 1, &body));

    // ---- The ι rules ---------------------------------------------------------------------
    // Context: level 0 is the recursor itself, then params, motive, minors, fields.
    let rec = var(0);
    let params = vars(1..1 + np);
    let motive = var(1 + np);
    let minors = vars(2 + np..2 + np + nc);
    let f0 = 2 + np + nc;
    let mut rules = Vec::new();
    for (k, (cname, cty)) in ctors.iter().enumerate() {
        let cty = instantiate_params(genv, cty, &params);
        let (fields, _) = telescope(genv, &cty, f0, None);
        let nf = fields.len();
        let d = f0 + nf;
        let mut rhs = q(genv, d, &apps(minors[k].clone(), vars(f0..d)));
        for (j, (_, fty)) in fields.iter().enumerate() {
            if let Some((ys, yidx)) = recursive_shape(genv, fam, fty, d) {
                let ny = ys.len();
                let field_app = apps(var(f0 + j), vars(d..d + ny));
                let call = apps(
                    rec.clone(),
                    [
                        params.clone(),
                        vec![motive.clone()],
                        minors.clone(),
                        yidx,
                        vec![field_app],
                    ]
                    .concat(),
                );
                let body = q(genv, d + ny, &call);
                let ih = quoted(genv, d, &ys)
                    .into_iter()
                    .rev()
                    .fold(body, |b, (x, t)| Term::lam(x, t, b));
                rhs = Term::app(rhs, ih);
            }
        }
        rules.push(RecRule {
            ctor: cname.clone(),
            nfields: nf,
            rhs,
        });
    }
    (rec_ty, rules)
}

/// Check an inductive declaration and add the type former, constructors and recursor.
/// On error the caller removes anything added.
pub(crate) fn add_inductive(genv: &mut Environment, d: &InductiveDecl) -> Result<(), ErrorKind> {
    let name = d.name();
    if genv.prop_rule() != PropRule::Impredicative {
        return Err(ErrorKind::InductiveNeedsImpredicativeProp(name));
    }
    let [ind] = d.types.as_slice() else {
        return Err(ErrorKind::MutualInductive {
            types: d.types.len(),
        });
    };
    let rec_name = recursor_name(&name);
    let mut seen = BTreeSet::new();
    for n in [&name, &rec_name]
        .into_iter()
        .chain(ind.ctors.iter().map(|(c, _)| c))
    {
        if genv.contains(n) || !seen.insert(n.clone()) {
            return Err(ErrorKind::DuplicateDeclaration(n.clone()));
        }
    }
    let close = |body: &Term| {
        d.params
            .iter()
            .rev()
            .fold(body.clone(), |b, (x, t)| Term::pi(x.clone(), t.clone(), b))
    };

    // Rule 1: the type former.
    let former_ty = close(&ind.ty);
    check::infer_sort(genv, &Ctx::empty(), &former_ty)?;
    let former_val = eval(&Env::empty(), &former_ty);
    let np = d.params.len();
    let (binders, result) = telescope(genv, &former_val, 0, None);
    let Value::Sort(sort) = &result else {
        let names: Vec<Name> = binders.iter().map(|(x, _)| x.clone()).collect();
        return Err(ErrorKind::InductiveNotASort {
            inductive: name,
            found: Shown::new(q(genv, binders.len(), &result), &names),
        });
    };
    let fam = Family {
        name: name.clone(),
        nparams: np,
        nindices: binders.len() - np,
        sort: sort.normalise().map_err(ErrorKind::Level)?,
    };
    let former_info = |ctors: Vec<Name>| ConstantInfo {
        name: name.clone(),
        level_params: Vec::new(),
        ty: former_ty.clone(),
        ty_val: former_val.clone(),
        kind: ConstantKind::Inductive(Rc::new(InductiveVal {
            nparams: fam.nparams,
            nindices: fam.nindices,
            sort: fam.sort.clone(),
            ctors,
            recursor: rec_name.clone(),
        })),
    };
    // The family is in scope while its constructors are checked.
    genv.insert(former_info(Vec::new()));

    // Rules 2 to 4: the constructors.
    let mut shapes = Vec::new();
    let mut ctors = Vec::new();
    for (cname, cty) in &ind.ctors {
        let closed = close(cty);
        shapes.push(check_ctor(genv, &fam, cname, &closed)?);
        ctors.push((cname.clone(), closed));
    }
    genv.insert(former_info(ctors.iter().map(|(c, _)| c.clone()).collect()));
    let mut ctor_vals = Vec::new();
    for (index, ((cname, closed), shape)) in ctors.iter().zip(&shapes).enumerate() {
        let ty_val = eval(&Env::empty(), closed);
        ctor_vals.push((cname.clone(), ty_val.clone()));
        genv.insert(ConstantInfo {
            name: cname.clone(),
            level_params: Vec::new(),
            ty: closed.clone(),
            ty_val,
            kind: ConstantKind::Constructor {
                inductive: name.clone(),
                index,
                nparams: np,
                nfields: shape.fields.len(),
            },
        });
    }

    // The recursor, at the elimination level the family allows.
    let prop_only = if fam.sort.is_zero().map_err(ErrorKind::Level)? {
        prop_only_reason(&shapes)?
    } else {
        None
    };
    let (elim, level_params) = match prop_only {
        Some(_) => (Level::zero(), Vec::new()),
        None => {
            let u = Name::new(MOTIVE_LEVEL);
            (Level::param(u.clone()), vec![u])
        }
    };
    let (rec_ty, rules) = generate_recursor(genv, &fam, &former_val, &ctor_vals, elim);
    // Defence in depth: the generated type must check (at both a propositional and a
    // non-propositional motive when the recursor is polymorphic).
    for l in [0, 1] {
        let inst =
            rec_ty.instantiate_levels(&level_params, &vec![Level::of_nat(l); level_params.len()]);
        check::infer_sort(genv, &Ctx::empty(), &inst)?;
    }
    genv.insert(ConstantInfo {
        name: rec_name,
        level_params,
        ty_val: eval(&Env::empty(), &rec_ty),
        ty: rec_ty,
        kind: ConstantKind::Recursor(Rc::new(RecursorVal {
            inductive: name,
            nparams: np,
            nindices: fam.nindices,
            rules,
            prop_only,
        })),
    });
    Ok(())
}
