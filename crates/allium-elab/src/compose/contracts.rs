//! Contracts as the public API (decided 2026-12-11).
//!
//! A component's public API is the contracts it satisfies, as an OCaml signature is. A contract
//! may take parameters (a telescope, as a component's header is), and `satisfies C(args)` binds
//! them to the component's own parameters; a component may satisfy several. Everything in a
//! component not in a contract it satisfies is private.
//!
//! This module holds the three checks that follow, each over the surface tree:
//!
//! * **Privacy.** Another component (through a parameter typed by a concrete component), an
//!   extension (`extends`) or a claim made at the deployment that names a private item is
//!   refused, with the advice the decision gives: its owner publishes it in a contract, or the
//!   one relying on it asserts it by extending the owner.
//! * **PRIN-9 by construction.** A contract's guarantees may mention only the contract's
//!   parameters, its own declarations, the world and `def`s; anything else is named in an error.
//! * **What `satisfies` checks.** The contract's guarantees and watches, with its parameters
//!   replaced by the component's arguments ([`Satisfied::claims`]).

use super::*;
use crate::sequences::COMBINATORS;

/// Names any claim may use without declaring them: the sequence combinators, truth values and
/// maybes, and the few functions the elaborator knows by name.
const BUILTIN: &[&str] = &["not", "true", "false", "some", "none", "_", "total", "initial", "p99", "id", "emitted", "acknowledged", "within"];

fn is_builtin(n: &str) -> bool {
    BUILTIN.contains(&n) || COMBINATORS.contains(&n) || crate::probability::OPERATIONS.contains(&n)
}

/// What a member declares by name, and what kind of thing it is.
fn declared(m: &Member) -> Option<(&Name, &'static str)> {
    Some(match m {
        Member::State(s) => (&s.name, "state"),
        Member::Action(a) => (&a.name, "action"),
        Member::Claim(k) => (&k.name, k.kind.keyword()),
        Member::Given(g) => (&g.name, "given"),
        Member::Type(t) => (&t.name, "type"),
        Member::Entity(e) => (&e.name, "entity"),
        Member::Dimension(d) => (&d.name, "dimension"),
        Member::Definition(d) => (&d.name, "definition"),
        Member::Requires(r) => (&r.name, "requirement"),
        Member::Setting(s) => (&s.name, "setting"),
        Member::Open(o) => (&o.name, "definition"),
        Member::Instance(i) => (&i.name, "instance"),
        Member::Placeholder(_) | Member::Supply(_) | Member::Link(_) => return None,
    })
}

/// Every name a list of members declares, with the constructors of the sums among them.
pub(super) fn declared_names(ms: &[Member]) -> HashSet<String> {
    let mut out = HashSet::new();
    for m in ms {
        if let Some((n, _)) = declared(m) {
            out.insert(n.text.clone());
        }
        if let Member::Type(TypeDecl { definition: Some(TypeDef::Sum(alts)), .. }) = m {
            out.extend(alts.iter().map(|a| a.name.text.clone()));
        }
    }
    out
}

/// The names a file declares outside any component: its world and its `def`s.
pub(super) fn world_names(spec: &Spec) -> HashSet<String> {
    let ms: Vec<Member> = spec.items.iter().filter_map(|i| match i { Item::Member(m) => Some(m.clone()), _ => None }).collect();
    declared_names(&ms)
}

/// A component the spec or a library declares, by name (not a contract).
fn concrete<'a>(name: &str, spec: &'a Spec, lib: &Lib<'a>) -> Option<&'a Component> {
    spec.items
        .iter()
        .find_map(|i| match i {
            Item::Component(c) if c.kind == ComponentKind::Component && c.name.text == name => Some(c),
            _ => None,
        })
        .or_else(|| lib.providers.get(name).map(|(c, _)| *c))
}

/// The contracts `c` satisfies that are known, each with the type expression naming it.
fn contracts_of<'a, 'c>(c: &'c Component, lib: &Lib<'a>) -> Vec<(&'a Component, &'c TypeExpr)> {
    c.satisfies.iter().filter_map(|s| lib.contracts.get(&s.name.text).map(|(k, _)| (*k, s))).collect()
}

/// What `c` publishes: every declaration of the contracts it satisfies, and its own parameters
/// it passes to them.
fn public_names(c: &Component, lib: &Lib) -> HashSet<String> {
    let mut out = HashSet::new();
    for (k, s) in contracts_of(c, lib) {
        out.extend(declared_names(&k.members));
        for a in &s.args {
            if let ExprKind::Name(n) = &a.kind {
                out.insert(n.clone());
            }
        }
    }
    out
}

/// `c`'s private items: what it declares (and its header's parameters) that no contract it
/// satisfies publishes.
fn private_items(c: &Component, lib: &Lib) -> HashMap<String, &'static str> {
    let public = public_names(c, lib);
    let mut out = HashMap::new();
    for m in &c.members {
        if let Some((n, what)) = declared(m) {
            if !public.contains(&n.text) {
                out.insert(n.text.clone(), what);
            }
        }
    }
    for p in c.header() {
        if !public.contains(&p.name.text) {
            out.insert(p.name.text.clone(), "parameter");
        }
    }
    out
}

fn contract_list(c: &Component) -> String {
    if c.satisfies.is_empty() {
        "none".to_string()
    } else {
        crate::system::and_list(&c.satisfies.iter().map(|s| format!("`{}`", s.name.text)).collect::<Vec<_>>())
    }
}

/// The refusal, in the words of the decision.
fn refusal(item: &str, what: &str, owner: &Component, in_extension: bool) -> String {
    let o = &owner.name.text;
    if in_extension {
        format!(
            "`{item}` ({what}) is private to `{o}`: an extension sees only what `{o}` publishes in the contracts it satisfies ({}). To rely on it, its owner must publish it in a contract, or you can assert what you need yourself here, in those published terms",
            contract_list(owner)
        )
    } else {
        format!(
            "`{item}` ({what}) is private to `{o}`; to rely on it, its owner must publish it in a contract, or you can assert it yourself by extending `{o}`"
        )
    }
}

// ---- Free names -------------------------------------------------------------------------------

/// The names a pattern binds: every name in it that is not a constructor or `_` (`answered(_, a)`
/// binds `a`).
fn pattern_binders(p: &Expr, ctors: &HashSet<String>, out: &mut Vec<String>) {
    match &p.kind {
        ExprKind::Name(n) if n != "_" && !ctors.contains(n) && !is_builtin(n) => out.push(n.clone()),
        ExprKind::Apply { args, .. } => {
            for a in args {
                pattern_binders(&a.value, ctors, out);
            }
        }
        ExprKind::Choice(xs) | ExprKind::Tuple(xs) => {
            for x in xs {
                pattern_binders(x, ctors, out);
            }
        }
        _ => {}
    }
}

/// Each free name an expression uses, with where it is used. A field access `x.f` uses `x`, and
/// is reported whole through `fields`.
fn free_names(e: &Expr, ctors: &HashSet<String>, bound: &mut Vec<String>, out: &mut Vec<(String, Span)>, fields: &mut Vec<(String, String, Span)>) {
    match &e.kind {
        ExprKind::Name(n) => {
            if !bound.contains(n) {
                out.push((n.clone(), e.span));
            }
        }
        ExprKind::Field { target, field } => {
            if let ExprKind::Name(t) = &target.kind {
                if !bound.contains(t) {
                    fields.push((t.clone(), field.clone(), e.span));
                }
            }
            free_names(target, ctors, bound, out, fields);
        }
        ExprKind::Quantified { binders, body, .. } => {
            let mark = bound.len();
            bound.extend(binders.iter().map(|b| b.name.text.clone()));
            free_names(body, ctors, bound, out, fields);
            bound.truncate(mark);
        }
        ExprKind::ArmFn { pattern, body } => {
            let mark = bound.len();
            let mut bs = Vec::new();
            pattern_binders(pattern, ctors, &mut bs);
            bound.extend(bs);
            free_names(pattern, ctors, bound, out, fields);
            free_names(body, ctors, bound, out, fields);
            bound.truncate(mark);
        }
        ExprKind::Match { scrutinee, arms } => {
            free_names(scrutinee, ctors, bound, out, fields);
            for a in arms {
                let mark = bound.len();
                let mut bs = Vec::new();
                pattern_binders(&a.pattern, ctors, &mut bs);
                bound.extend(bs);
                free_names(&a.body, ctors, bound, out, fields);
                bound.truncate(mark);
            }
        }
        ExprKind::At { expr, .. } => free_names(expr, ctors, bound, out, fields),
        _ => {
            for c in e.children() {
                free_names(c, ctors, bound, out, fields);
            }
        }
    }
}

/// Every expression a member holds, with the names it binds around them (an action's
/// parameters, a definition's).
fn member_exprs(m: &Member) -> (Vec<String>, Vec<&Expr>) {
    fn effects<'e>(es: &'e [Effect], out: &mut Vec<&'e Expr>) {
        for e in es {
            match e {
                Effect::Becomes { target, value } | Effect::Assign { target, value } => {
                    out.push(target);
                    out.push(value);
                }
                Effect::Match(m) => {
                    out.push(&m.scrutinee);
                    for a in &m.arms {
                        effects(&a.effects, out);
                    }
                }
                Effect::Bare(x) => out.push(x),
                Effect::Nothing(_) => {}
                Effect::Every { effect, .. } => effects(std::slice::from_ref(&**effect), out),
            }
        }
    }
    let mut out = Vec::new();
    let mut bound = Vec::new();
    match m {
        Member::Claim(k) => out.extend(k.body.iter()),
        Member::Action(a) => {
            bound.extend(a.params.iter().map(|p| p.name.text.clone()));
            out.extend(a.with.iter());
            out.extend(a.guard.iter());
            effects(a.effect_list(), &mut out);
        }
        Member::Definition(d) => {
            bound.extend(d.params.iter().map(|p| p.name.text.clone()));
            out.push(&d.body);
        }
        Member::Given(g) => {
            bound.extend(g.params.iter().flatten().map(|p| p.name.text.clone()));
            out.extend(g.narrowed.iter());
            out.extend(g.where_clause.iter());
        }
        Member::State(s) => {
            bound.extend(s.params.iter().flatten().map(|p| p.name.text.clone()));
            out.extend(s.start.iter());
        }
        _ => {}
    }
    (bound, out)
}

fn by_names(m: &Member) -> &[Name] {
    match m {
        Member::Claim(k) => &k.by,
        _ => &[],
    }
}

// ---- Privacy ----------------------------------------------------------------------------------

/// Every place the spec relies on a private item, refused (decision of 2026-12-11).
pub(super) fn privacy_errors(spec: &Spec, lib: &Lib) -> Errs {
    let mut errors = Vec::new();
    let mut ctors = world_names(spec);
    for s in &lib.specs {
        ctors.extend(world_names(s));
    }
    for item in &spec.items {
        let Item::Component(c) = item else { continue };
        let decl = format!("{} `{}`", c.kind.keyword(), c.name.text);
        // An extension sees only the public part of what it extends.
        for x in &c.extends {
            let Some(owner) = concrete(&x.text, spec, lib) else { continue };
            let private = private_items(owner, lib);
            let own = declared_names(&c.members);
            for m in &c.members {
                let (mut bound, exprs) = member_exprs(m);
                let mut used = Vec::new();
                let mut fields = Vec::new();
                for e in exprs {
                    free_names(e, &ctors, &mut bound, &mut used, &mut fields);
                }
                used.extend(by_names(m).iter().map(|n| (n.text.clone(), n.span)));
                let mut seen = HashSet::new();
                for (n, span) in used {
                    if own.contains(&n) || !seen.insert(n.clone()) {
                        continue;
                    }
                    if let Some(what) = private.get(&n) {
                        errors.push(err(span, &decl, refusal(&n, what, owner, true)));
                    }
                }
            }
        }
        // A parameter typed by a concrete component shows only its public part.
        let typed: HashMap<String, &Component> = c
            .header()
            .iter()
            .filter_map(|p| {
                let t = p.ty.as_ref()?;
                if lib.contracts.contains_key(&t.name.text) {
                    return None;
                }
                Some((p.name.text.clone(), concrete(&t.name.text, spec, lib)?))
            })
            .collect();
        if typed.is_empty() {
            continue;
        }
        for m in &c.members {
            errors.extend(qualified_uses(m, &typed, &ctors, lib, &decl));
        }
    }
    // Claims made at the deployment, about the instances it binds.
    for item in &spec.items {
        let Item::Deploy(d) = item else { continue };
        let mut typed: HashMap<String, Vec<&Component>> = HashMap::new();
        for m in &d.members {
            if let DeployMember::Binding(b) = m {
                for alt in &b.alternatives {
                    let alts: Vec<&Expr> = match &alt.kind {
                        ExprKind::Choice(xs) => xs.iter().collect(),
                        _ => vec![alt],
                    };
                    for a in alts {
                        if let Some(c) = head_name(a).and_then(|h| concrete(h, spec, lib)) {
                            for n in &b.names {
                                typed.entry(n.text.clone()).or_default().push(c);
                            }
                        }
                    }
                }
            }
        }
        for m in &d.members {
            let DeployMember::Claim(k) = m else { continue };
            for (inst, owners) in &typed {
                for owner in owners {
                    let one: HashMap<String, &Component> = [(inst.clone(), *owner)].into_iter().collect();
                    errors.extend(qualified_uses(&Member::Claim(k.clone()), &one, &ctors, lib, &format!("guarantee `{}` of the deployment", k.name.text)));
                }
            }
        }
    }
    errors
}

/// Uses of `p.item` (in an expression, or `by p.item`) where `p` stands for a concrete component
/// and `item` is private to it.
fn qualified_uses(m: &Member, typed: &HashMap<String, &Component>, ctors: &HashSet<String>, lib: &Lib, decl: &str) -> Errs {
    let mut errors = Vec::new();
    let (mut bound, exprs) = member_exprs(m);
    let mut used = Vec::new();
    let mut fields = Vec::new();
    for e in exprs {
        free_names(e, ctors, &mut bound, &mut used, &mut fields);
    }
    for n in by_names(m) {
        if let Some((t, f)) = n.text.split_once('.') {
            fields.push((t.to_string(), f.to_string(), n.span));
        }
    }
    let mut seen = HashSet::new();
    for (t, f, span) in fields {
        let Some(owner) = typed.get(&t) else { continue };
        if !seen.insert((t.clone(), f.clone(), owner.name.text.clone())) {
            continue;
        }
        if let Some(what) = private_items(owner, lib).get(&f) {
            errors.push(err(span, decl, refusal(&f, what, owner, false)));
        }
    }
    errors
}

// ---- PRIN-9 -----------------------------------------------------------------------------------

/// A contract's guarantees and watches mention only its parameters, its own declarations, the
/// world and `def`s (PRIN-9 by construction). `world` is what the contract's file declares
/// outside any component; `inherited`, what the contracts it extends declare.
pub(super) fn prin9_errors(k: &Component, world: &HashSet<String>, inherited: &HashSet<String>) -> Errs {
    let mut errors = Vec::new();
    let params: HashSet<String> = k.header().iter().map(|p| p.name.text.clone()).collect();
    let mut own = declared_names(&k.members);
    own.extend(inherited.iter().cloned());
    let allowed = |n: &str| params.contains(n) || own.contains(n) || world.contains(n) || is_builtin(n);
    for m in &k.members {
        let Member::Claim(c) = m else { continue };
        let decl = format!("{} `{}` of contract `{}`", c.kind.keyword(), c.name.text, k.name.text);
        let mut used = Vec::new();
        let mut fields = Vec::new();
        if let Some(b) = &c.body {
            free_names(b, world, &mut Vec::new(), &mut used, &mut fields);
        }
        used.extend(c.by.iter().map(|n| (n.text.clone(), n.span)));
        let mut seen = HashSet::new();
        for (n, span) in used {
            if allowed(&n) || !seen.insert(n.clone()) {
                continue;
            }
            errors.push(err(
                span,
                &decl,
                format!(
                    "`{n}` is not a parameter of `{}`, one of its own declarations, part of the world or a `def`: a contract states only what an outsider can observe (PRIN-9), so its guarantees mention only {}",
                    k.name.text,
                    if params.is_empty() { "what it declares, the world and `def`s".to_string() } else { format!("its parameters ({}), what it declares, the world and `def`s", crate::system::and_list(&k.header().iter().map(|p| format!("`{}`", p.name.text)).collect::<Vec<_>>())) }
                ),
            ));
        }
    }
    errors
}

// ---- What `satisfies` checks ------------------------------------------------------------------

/// A contract a component satisfies, with its parameters bound to the component's arguments.
pub(super) struct Satisfied<'a> {
    pub contract: &'a Component,
    /// Each contract parameter, with what the component passes for it.
    pub binding: Vec<(String, Expr)>,
    /// The alternatives of the sums the spec and its library declare: the constants a pattern
    /// in a claim compares with.
    pub constants: HashSet<String>,
}

impl Satisfied<'_> {
    /// The contract's guarantees and watches, in the component's terms.
    pub fn claims(&self) -> Vec<Claim> {
        let map: HashMap<&str, &Expr> = self.binding.iter().map(|(p, e)| (p.as_str(), e)).collect();
        self.contract
            .members
            .iter()
            .filter_map(|m| match m {
                Member::Claim(c) => Some(Claim {
                    body: c.body.as_ref().map(|b| crate::subst::substitute(b, &map.iter().map(|(p, e)| (*p, *e)).collect::<Vec<_>>(), &|n| self.constants.contains(n))),
                    ..c.clone()
                }),
                _ => None,
            })
            .collect()
    }
}

/// The contracts the designed component satisfies, their arguments checked against its header;
/// errors for an unknown contract, a wrong number of arguments, or an argument whose type is not
/// the contract parameter's.
pub(super) fn satisfied<'a>(comp: &Component, lib: &Lib<'a>) -> Result<Vec<Satisfied<'a>>, Errs> {
    let decl = format!("component `{}`", comp.name.text);
    let mut errors = Vec::new();
    let mut out = Vec::new();
    let mut names: HashMap<String, String> = HashMap::new();
    let constants: HashSet<String> = lib
        .specs
        .iter()
        .flat_map(|s| s.items.iter())
        .flat_map(|i| match i {
            Item::Member(m) => crate::subst::alternatives([m]),
            Item::Component(c) => crate::subst::alternatives(&c.members),
            _ => HashSet::new(),
        })
        .collect();
    for s in &comp.satisfies {
        let Some((k, _)) = lib.contracts.get(&s.name.text).copied() else {
            errors.push(err(s.span, &decl, format!("`{}` satisfies `{}`, which is not a contract the spec or a loaded library declares", comp.name.text, s.name.text)));
            continue;
        };
        let header = k.header();
        if header.len() != s.args.len() {
            errors.push(err(s.span, &decl, format!("`{}` takes {} argument(s) (its parameters {}), found {}", k.name.text, header.len(), crate::system::and_list(&header.iter().map(|p| format!("`{}`", p.name.text)).collect::<Vec<_>>()), s.args.len())));
            continue;
        }
        let mut binding: Vec<(String, Expr)> = Vec::new();
        for (p, a) in header.iter().zip(&s.args) {
            // An argument computed from the parameters (`UniformCharacters(otp-character(alphabet))`,
            // as the system form reads it): substituted into the contract's claims, whose
            // elaboration checks its type (2026-12-13).
            let ExprKind::Name(arg) = &a.kind else {
                binding.push((p.name.text.clone(), a.clone()));
                continue;
            };
            let Some(cp) = comp.header().iter().find(|q| &q.name.text == arg) else {
                errors.push(err(a.span, &decl, format!("`{arg}` is not a parameter of `{}`: `satisfies {}` binds the contract's parameters to the component's own", comp.name.text, k.name.text)));
                continue;
            };
            // The parameter's type, with the contract's earlier parameters replaced by what is
            // passed for them (the header is a telescope).
            let map: HashMap<String, Expr> = binding.iter().cloned().collect();
            let want = p.ty.as_ref().map(|t| printer::type_expr(&map_type(t, &mut Vec::new(), &|n| map.get(n).cloned())));
            let have = cp.ty.as_ref().map(printer::type_expr);
            if want.is_some() && want != have {
                errors.push(err(a.span, &decl, format!(
                    "`{}`'s parameter `{}` is `{}`, but `{}` passes `{arg}`, which is `{}`",
                    k.name.text,
                    p.name.text,
                    want.unwrap_or_default(),
                    comp.name.text,
                    have.unwrap_or_else(|| "untyped".into())
                )));
            }
            binding.push((p.name.text.clone(), a.clone()));
        }
        for m in &k.members {
            if let Member::Claim(c) = m {
                if let Some(prev) = names.insert(c.name.text.clone(), k.name.text.clone()) {
                    errors.push(err(c.name.span, &decl, format!("`{}` is promised by both `{prev}` and `{}`, which `{}` satisfies: a name clash", c.name.text, k.name.text, comp.name.text)));
                }
            }
        }
        out.push(Satisfied { contract: k, binding, constants: constants.clone() });
    }
    for m in &comp.members {
        if let Member::Claim(c) = m {
            if let (Some(k), Some(_)) = (names.get(&c.name.text), &c.body) {
                errors.push(err(c.name.span, &decl, format!("`{}` is already promised by `{k}`, which `{}` satisfies: the component keeps it as the contract states it, so it is not stated again", c.name.text, comp.name.text)));
            }
        }
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors)
    }
}
