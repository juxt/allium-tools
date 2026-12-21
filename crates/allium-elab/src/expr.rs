//! Expressions: names, applications, arithmetic, comparisons, connectives and quantifiers.
//!
//! Elaboration is type-directed. Parameter and binder types that the spec leaves out become
//! metavariables, solved by unification as the expression is elaborated (`apply(t)` learns
//! that `t` is a `Transfer` from `key(t)`). Two value-indexed rules live here:
//!
//! * money in two currencies is never silently mixed: where the indices differ, a `where`
//!   refinement equating them is looked for and the value is cast along it; otherwise it is an
//!   error naming both types;
//! * subtraction of never-negative values needs a proof that it is exact, found among the
//!   action's guard conditions; otherwise it is an error naming the guard that would cover it.

use crate::core::{self, Ex, E};
use crate::elab::{Elab, NoteKind, StateKind, TypeKind};
use crate::error::ElabError;
use crate::EVENTUALLY_WITHDRAWN;
use allium_surface::ast::*;
use allium_surface::printer;

/// What an expression is elaborated in.
#[derive(Clone)]
pub struct Cx {
    /// The declaration, for messages: "action `apply`".
    pub decl: String,
    pub cfg: Option<u32>,
    pub state: Option<u32>,
    pub locals: Vec<(String, u32)>,
    /// Guard conditions in force, as locals holding their proofs.
    pub hyps: Vec<u32>,
    /// In an action's guard: an unknown name inside an alternative (`ttl(w)`) binds it, and an
    /// undeclared measure is unconstrained.
    pub patterns: bool,
    /// Values the guard binds that are not parameters of the action.
    pub hidden: Vec<u32>,
    /// The guarantee being elaborated, if any (a frame bound becomes a marker named after it).
    pub claim: Option<String>,
    /// In a definition's body: each truth-value parameter with its argument computed as a `Bool`
    /// in the caller (`flip(n = 0)`), so that `match b` decides it (2026-12-13).
    pub truths: Vec<(String, Ex)>,
    /// In an effect: the step's state and what earlier effects of the step set (effects are in
    /// order, core forms Q1), so a check reads the value the effect will read.
    pub after: Option<(u32, std::collections::HashMap<u32, Ex>)>,
    /// A value taken apart where a predicate names it whole (`d -> d.p == p`, `d` of a sum of one
    /// alternative): its local, and the local of each of its fields by name, so that `d.p` reads
    /// the field the case split bound, as the pattern `debited(x, _, _) -> x == p` does.
    pub fields_of: Vec<(u32, Vec<(String, u32)>)>,
}

impl Cx {
    pub fn new(decl: &str) -> Cx {
        Cx {
            decl: decl.to_string(),
            cfg: None,
            state: None,
            locals: Vec::new(),
            hyps: Vec::new(),
            patterns: false,
            hidden: Vec::new(),
            claim: None,
            truths: Vec::new(),
            after: None,
            fields_of: Vec::new(),
        }
    }

    fn local(&self, x: &str) -> Option<u32> {
        self.locals.iter().rev().find(|(n, _)| n == x).map(|(_, id)| *id)
    }
}

type R<T> = Result<T, ElabError>;

impl<'s> Elab<'s> {
    fn e(&self, cx: &Cx, span: Span, msg: impl Into<String>) -> ElabError {
        ElabError::at(span, Some(&cx.decl), msg)
    }

    /// A truth value.
    pub(crate) fn prop_expr(&mut self, cx: &mut Cx, e: &Expr) -> Result<Ex, ()> {
        match self.truth(cx, e) {
            Ok(p) => Ok(p),
            Err(err) => {
                self.errors.push(err);
                Err(())
            }
        }
    }

    pub(crate) fn truth(&mut self, cx: &mut Cx, e: &Expr) -> R<Ex> {
        let (t, ty) = self.expr(cx, e)?;
        if self.core.unify(&ty, &core::prop()) {
            Ok(t)
        } else if core::const_name(&self.core.whnf(&self.core.zonk(&ty))) == Some("Bool") {
            // A computed truth value (a draw from `bernoulli`, 2026-12-13): it holds when it is true.
            Ok(core::apps(core::cnst("Eq"), [core::cnst("Bool"), t, core::cnst("Bool.true")]))
        } else {
            let shown = self.render(&ty);
            Err(self.e(
                cx,
                e.span,
                format!("`{}` is {}, not a truth value", printer::expr(e), shown_type(&shown)),
            ))
        }
    }

    /// `m |> any(t -> P)` or `m |> all(t -> P)` where `m` is a maybe: the `match` it reads as.
    fn maybe_quantifier(&mut self, cx: &mut Cx, left: &Expr, right: &Expr) -> Option<Expr> {
        let ExprKind::Apply { function, args } = &right.kind else { return None };
        let ExprKind::Name(q) = &function.kind else { return None };
        if !matches!(q.as_str(), "any" | "all") || !self.is_unbound(cx, q) || args.len() != 1 {
            return None;
        }
        let ExprKind::ArmFn { pattern, body } = &args[0].value.kind else { return None };
        if !matches!(&pattern.kind, ExprKind::Name(_)) {
            return None;
        }
        // Is `left` a maybe? Read it once, leaving no trace.
        let (n, notes, locals) = (self.errors.len(), self.notes.len(), cx.locals.len());
        let ty = self.expr(cx, left).ok().map(|(_, t)| t);
        self.errors.truncate(n);
        self.notes.truncate(notes);
        cx.locals.truncate(locals);
        let ty = self.core.whnf(&self.core.zonk(&ty?));
        let (head, _) = core::spine(&ty);
        if core::const_name(&head) != Some("Maybe") {
            return None;
        }
        let span = right.span;
        let name = |n: &str| Expr { kind: ExprKind::Name(n.into()), span };
        let some = Expr { kind: ExprKind::Apply { function: Box::new(name("some")), args: vec![Arg { label: None, value: (**pattern).clone() }] }, span };
        let empty = name(if q == "all" { "true" } else { "false" });
        Some(Expr {
            kind: ExprKind::Match { scrutinee: Box::new(left.clone()), arms: vec![ExprArm { pattern: some, body: (**body).clone() }, ExprArm { pattern: name("none"), body: empty }] },
            span: Span { start: left.span.start, line: left.span.line, column: left.span.column, end: right.span.end },
        })
    }

    /// Elaborate an expression, giving the term and its type.
    pub(crate) fn expr(&mut self, cx: &mut Cx, e: &Expr) -> R<(Ex, Ex)> {
        match &e.kind {
            ExprKind::Name(x) => self.name(cx, e, x, &[]),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(f) => {
                    // A constructor's fields may be given by name (`settings(acks := all-in-sync,
                    // ...)`, 2026-12-19): read in the order the constructor declares them, every
                    // field once.
                    if args.iter().any(|a| a.label.is_some()) {
                        if let Some(info) = self.ctors.get(f.as_str()).filter(|_| cx.local(f).is_none()).cloned() {
                            let mut slots: Vec<Option<&Expr>> = vec![None; info.fields.len()];
                            for (i, a) in args.iter().enumerate() {
                                let at = match &a.label {
                                    None if args[..i].iter().all(|x| x.label.is_none()) => i,
                                    None => return Err(self.e(cx, a.value.span, format!("`{f}`: a field given by position follows one given by name"))),
                                    Some(l) => match info.fields.iter().position(|x| x == l) {
                                        Some(at) => at,
                                        None => return Err(self.e(cx, a.value.span, format!("`{f}` has no field `{l}`; its fields are {}", info.fields.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")))),
                                    },
                                };
                                if at >= slots.len() || slots[at].is_some() {
                                    return Err(self.e(cx, a.value.span, format!("`{f}`: the field `{}` is given twice", info.fields.get(at).cloned().unwrap_or_default())));
                                }
                                slots[at] = Some(&a.value);
                            }
                            if let Some(missing) = slots.iter().position(|x| x.is_none()) {
                                return Err(self.e(cx, e.span, format!("`{f}` needs its field `{}`", info.fields[missing])));
                            }
                            let args: Vec<&Expr> = slots.into_iter().map(|x| x.unwrap()).collect();
                            return self.name(cx, e, f, &args);
                        }
                    }
                    for a in args {
                        if let Some(l) = &a.label {
                            return Err(self.e(
                                cx,
                                a.value.span,
                                format!("labelled arguments (`{l}:`) are not yet supported here"),
                            ));
                        }
                    }
                    let args: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
                    self.name(cx, e, f, &args)
                }
                // `a.first(p)`: a value that is a function, applied (2026-12-15).
                _ => self.apply_value(cx, e, function, args),
            },
            ExprKind::Number(n) => {
                // Leading zeros are a spelling; the kernel's numeral has one spelling per number.
                let digits = n.trim_start_matches('0');
                match allium_kernel::Natural::from_decimal(if digits.is_empty() { "0" } else { digits }) {
                    Some(v) => Ok((core::nat(v), core::cnst("Nat"))),
                    None => Err(self.e(
                        cx,
                        e.span,
                        format!("the number `{n}` is not yet supported (whole numbers only)"),
                    )),
                }
            }
            ExprKind::Not(x) => {
                let p = self.truth(cx, x)?;
                Ok((core::app(core::cnst("Not"), p), core::prop()))
            }
            // `m |> any(t -> P)`, `m |> all(t -> P)` over a maybe (decided 2026-12-16, core forms
            // Q9: a maybe is a collection of at most one): `match m some(t) -> P none -> false end`,
            // `true` for `all`, which holds of an empty one.
            // `x |> f(a)` is `f(a, x)`.
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } => {
                if let Some(m) = self.maybe_quantifier(cx, left, right) {
                    return self.expr(cx, &m);
                }
                match right.piped(left) {
                    Some(call) => self.expr(cx, &call),
                    None => Err(self.e(
                        cx,
                        right.span,
                        format!("after `|>` comes a combinator or a definition (`s |> filter(p)`), not `{}`", printer::expr(right)),
                    )),
                }
            }
            ExprKind::Binary { op, left, right } => self.binary(cx, e, *op, left, right),
            ExprKind::Quantified {
                quantifier,
                binders,
                body,
            } => self.quantified(cx, e, *quantifier, binders, body),
            ExprKind::Quantity { .. } => Err(self.e(
                cx,
                e.span,
                format!("quantities such as `{}` are not yet supported", printer::expr(e)),
            )),
            ExprKind::Field { target, field } => match self.project(cx, e, target, field) {
                Some(r) => r,
                None => Err(self.e(
                cx,
                e.span,
                format!(
                    "`{}`: only a provider the component requires can be named this way (`{}.{field}` where `{}` is a `requires`)",
                    printer::expr(e),
                    printer::expr(target),
                    printer::expr(target)
                ),
            )),
            },
            ExprKind::At { expr, context } => match &context.kind {
                ExprKind::Name(n) if n == "initial" => {
                    if cx.state.is_none() {
                        return Err(self.e(cx, e.span, "`@ initial` reads state, and no state is in view here"));
                    }
                    let saved = cx.state;
                    cx.state = Some(self.initial_local);
                    let r = self.expr(cx, expr);
                    cx.state = saved;
                    r
                }
                _ => Err(self.e(
                    cx,
                    e.span,
                    format!(
                        "`@ {}` is supported only as `@ initial`, or as `(...) @ after X` around a whole claim",
                        printer::expr(context)
                    ),
                )),
            },
            ExprKind::Before { answer, frame, bound } => self.frame_bound(cx, e, answer, frame, bound),
            ExprKind::Placeholder(_) => Err(self.e(cx, e.span, "a placeholder cannot be elaborated")),
            ExprKind::Choice(_) => Err(self.e(cx, e.span, "alternatives (`a | b`) belong in a deployment's call")),
            ExprKind::Tuple(_) => Err(self.e(cx, e.span, "parameters in parentheses (`(n, _)`) start a function of several arguments, `(n, _) -> n + 1`, an argument of `reduce`")),
            ExprKind::Map(_) => Err(self.e(cx, e.span, "a map (`{ k: v }`) is an argument of `scope`, not a value a claim can use")),
            ExprKind::Typed { .. } => Err(self.e(cx, e.span, format!("`{}`: a parameter with its type is read only among a function's parameters, before `->`", printer::expr(e)))),
            ExprKind::ArmFn { .. } => Err(self.e(
                cx,
                e.span,
                format!("`{}`: a match arm used as a function is an argument of `map` or `distinct-by`", printer::expr(e)),
            )),
            ExprKind::Match { scrutinee, arms } => self.match_value(cx, e, scrutinee, arms),
        }
    }

    fn name(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> R<(Ex, Ex)> {
        // The composition's internal operations on sequences (never written in a spec).
        if matches!(x, "$nil" | "$snoc" | "$tail" | "$first" | "$length" | "$view" | "$merge" | "$waiting" | "$within" | "$within-view" | "$advance" | "$measure" | "$has" | "$remove-first" | "$cons" | "$typed") {
            return self.sequence_op(cx, e, x, args);
        }
        // `eventually` is withdrawn (decided 2026-12-13): no bare "eventually".
        if x == "eventually" && self.is_unbound(cx, x) && self.definition(x).is_none() {
            return Err(self.e(cx, e.span, EVENTUALLY_WITHDRAWN));
        }
        // `$sent(v)`: the content of an output, read in the state before the step (the
        // composition marks it so; never written in a spec). Its value is `v`.
        if let ("$sent", [v]) = (x, args) {
            return self.expr(cx, v);
        }
        // Finite probability (2026-12-13).
        if self.is_probability_op(cx, x) {
            return self.probability_op(cx, e, x, args);
        }
        // `f |> updated(x, v)` (2026-12-15, provisional): the function `f` with its value at `x`
        // replaced by `v`.
        if x == "updated" && args.len() == 3 && self.is_unbound(cx, x) && self.definition(x).is_none() {
            return self.updated(cx, e, args);
        }
        // A combinator over sequences, and a pure definition.
        if self.is_combinator(cx, x) {
            return self.combinator(cx, e, x, args);
        }
        if cx.local(x).is_none() {
            if let Some(d) = self.definition(x) {
                let mut terms = Vec::new();
                for a in args {
                    let (t, ty) = self.expr(cx, a)?;
                    terms.push((t, ty, (*a).clone()));
                }
                return self.apply_definition(cx, e, d, terms);
            }
        }
        if x == "total" && args.len() == 2 && cx.local(x).is_none() && !self.givens.contains_key(x) {
            return self.total(cx, e, args);
        }
        // A local: parameter, binder, pattern variable.
        if let Some(id) = cx.local(x) {
            if !args.is_empty() {
                return Err(self.e(cx, e.span, format!("`{x}` is a value, not a function")));
            }
            let ty = self.core.local_info(id).ty.clone();
            return Ok((core::local(id), ty));
        }
        // A setting: its value in the configuration under consideration.
        if let Some(i) = self.settings.iter().position(|s| s.name == x) {
            if !args.is_empty() {
                return Err(self.e(cx, e.span, format!("the setting `{x}` takes no arguments")));
            }
            let Some(cfg) = cx.cfg else {
                return Err(self.e(cx, e.span, format!("the setting `{x}` cannot be used here")));
            };
            let kty = self.settings[i].kty.clone();
            return Ok((
                core::app(core::cnst(&self.k(x)), core::local(cfg)),
                core::cnst(&kty),
            ));
        }
        // An alternative of a setting's choice.
        if let Some(&(si, ai)) = self.alts.get(x) {
            let alt = self.settings[si].alts[ai].clone();
            if args.len() != alt.payload.len() {
                return Err(self.e(
                    cx,
                    e.span,
                    format!("`{x}` carries {} value(s), found {}", alt.payload.len(), args.len()),
                ));
            }
            let mut t = core::cnst(&alt.kname);
            for (a, pty) in args.iter().zip(&alt.payload) {
                let v = match &a.kind {
                    ExprKind::Name(n) if cx.patterns && self.is_unbound(cx, n) => {
                        // A pattern: `dedup_memory = ttl(w)` binds w.
                        let id = self.core.fresh_local(n, pty.clone());
                        cx.locals.push((n.clone(), id));
                        cx.hidden.push(id);
                        core::local(id)
                    }
                    _ => {
                        let (v, vty) = self.expr(cx, a)?;
                        self.coerce(cx, v, &vty, pty, a.span, a)?
                    }
                };
                t = core::app(t, v);
            }
            let ty = core::cnst(&self.settings[si].kty);
            return Ok((t, ty));
        }
        // A constructor: `answered(t, paid)`, `some(t)`, `none`, `true`.
        if !self.states.iter().any(|s| s.name == x) && !self.givens.contains_key(x) {
            if let Some(r) = self.constructor(cx, e, x, args) {
                return r;
            }
        }
        // State: its value in the state under consideration.
        if let Some(i) = self.states.iter().position(|s| s.name == x) {
            let Some(s) = cx.state else {
                return Err(self.e(
                    cx,
                    e.span,
                    format!("the state `{x}` cannot be used here (no state is in view)"),
                ));
            };
            let st = self.states[i].clone();
            if args.len() != st.params.len() {
                return Err(self.e(
                    cx,
                    e.span,
                    format!("`{x}` takes {} argument(s), found {}", st.params.len(), args.len()),
                ));
            }
            let mut t = core::app(core::local(st.stub), core::local(s));
            let mut result = st.result.clone();
            for (a, p) in args.iter().zip(&st.params) {
                let (v, vty) = self.expr(cx, a)?;
                let pty = self.core.local_info(*p).ty.clone();
                let v = self.coerce(cx, v, &vty, &pty, a.span, a)?;
                result = self.core.subst(&result, *p, &v);
                t = core::app(t, v);
            }
            return Ok((t, result));
        }
        // A given function or constant.
        if let Some(g) = self.givens.get(x).cloned() {
            if args.len() != g.nparams {
                return Err(self.e(
                    cx,
                    e.span,
                    format!("`{x}` takes {} argument(s), found {}", g.nparams, args.len()),
                ));
            }
            let mut t = core::cnst(&g.kname);
            let mut ty = self.core.infer(&t).map_err(|m| self.e(cx, e.span, m))?;
            for a in args {
                let E::Pi(y, dom, cod) = &*ty.clone() else { unreachable!() };
                let (v, vty) = self.expr(cx, a)?;
                let v = self.coerce(cx, v, &vty, dom, a.span, a)?;
                ty = core::instantiate(y, cod, &v);
                t = core::app(t, v);
            }
            return Ok((t, ty));
        }
        // An undeclared measure of time since a state became true: `steps-since-seen(k)`.
        if let Some(st) = x.strip_prefix("steps-since-") {
            if let Some(i) = self
                .states
                .iter()
                .position(|s| s.name == st && s.kind == StateKind::Predicate)
            {
                if !cx.patterns {
                    return Err(self.e(
                        cx,
                        e.span,
                        format!("`{x}` is not declared, and can stand in only in an action's guard"),
                    ));
                }
                let st = self.states[i].clone();
                if args.len() != st.params.len() {
                    return Err(self.e(cx, e.span, format!("`{x}` takes the arguments of `{}`", st.name)));
                }
                for (a, p) in args.iter().zip(&st.params) {
                    let (v, vty) = self.expr(cx, a)?;
                    let pty = self.core.local_info(*p).ty.clone();
                    self.coerce(cx, v, &vty, &pty, a.span, a)?;
                }
                let id = self.core.fresh_local(x, core::cnst("Nat"));
                cx.hidden.push(id);
                self.note(
                    NoteKind::Assumed,
                    e.span,
                    format!(
                        "`{}` is not declared; in {} it is elaborated as unconstrained (any number of steps). \
                         This allows more runs than the spec intends: proofs stay sound, but a counterexample \
                         through it may be spurious",
                        printer::expr(e),
                        cx.decl
                    ),
                );
                return Ok((core::local(id), core::cnst("Nat")));
            }
        }
        // Names may contain `-`, so `a-b` is one name. Where it is unknown but its parts are
        // known, the author most likely meant a subtraction.
        if let Some(parts) = self.hyphen_split(cx, x) {
            let meant = parts.join(" - ");
            let shown = printer::expr(e).replacen(x, &meant, 1);
            return Err(self.e(
                cx,
                e.span,
                format!(
                    "unknown name `{x}`: did you mean `{shown}`? names may contain `-`, so subtraction needs spaces"
                ),
            ));
        }
        // A name of a provider the component requires, written without the binding.
        let qualified: Vec<String> = self
            .states
            .iter()
            .map(|s| s.name.clone())
            .chain(self.givens.keys().cloned())
            .filter(|n| n.rsplit_once('.').is_some_and(|(b, m)| m == x && !b.contains('.') && !n.contains(".landed-")))
            .collect();
        if let [q] = qualified.as_slice() {
            let b = q.split_once('.').unwrap().0;
            return Err(self.e(
                cx,
                e.span,
                format!("unknown name `{x}`: did you mean `{q}`? `{x}` belongs to what `{b}` is bound to, so the component names it through `{b}`"),
            ));
        }
        Err(self.e(cx, e.span, format!("unknown name `{x}`")))
    }

    /// `total(balance, c)`: the sum of a dimension-valued state over every value of its
    /// parameter whose index is `c`. A whole number of minor units.
    fn total(&mut self, cx: &mut Cx, e: &Expr, args: &[&Expr]) -> R<(Ex, Ex)> {
        let Some(s) = cx.state else {
            return Err(self.e(cx, e.span, "`total` reads state, and no state is in view here"));
        };
        let ExprKind::Name(f) = &args[0].kind else {
            return Err(self.e(cx, args[0].span, "the first argument of `total` is a state with one parameter, such as `balance`"));
        };
        let Some(i) = self.states.iter().position(|x| &x.name == f) else {
            return Err(self.e(cx, args[0].span, format!("`{f}` is not state; `total` adds up a state's values")));
        };
        let st = self.states[i].clone();
        if st.params.len() != 1 {
            return Err(self.e(cx, args[0].span, format!("`total` adds up a state with one parameter; `{f}` has {}", st.params.len())));
        }
        let p = st.params[0];
        let pty = self.core.zonk(&self.core.local_info(p).ty.clone());
        let Some((d, ix)) = self.dim_of(&st.result) else {
            return Err(self.e(cx, args[0].span, format!("`total` adds up values of a dimension, such as money; `{f}` is not one")));
        };
        if self.dims[d].int {
            return Err(self.e(cx, args[0].span, format!("`total` of `{f}`, whose dimension is carried by `Integer`, is not yet supported (only `Natural` carriers)")));
        }
        let ixty = self.core.infer(&ix).map_err(|m| self.e(cx, e.span, m))?;
        let (c, cty) = self.expr(cx, args[1])?;
        let c = self.coerce(cx, c, &cty, &ixty, args[1].span, args[1])?;
        let a = self.core.fresh_local("a", pty.clone());
        let ix_a = self.core.subst(&ix, p, &core::local(a));
        let k = self.dims[d].kname.clone();
        let read = core::apps(core::local(st.stub), [core::local(s), core::local(a)]);
        let val = core::apps(core::cnst(&format!("{k}.value")), [ix_a.clone(), read]);
        let eq = core::apps(core::cnst("Eq"), [ixty.clone(), ix_a.clone(), c.clone()]);
        let decide = self
            .decide_axiom(&ixty, e.span, &cx.decl.clone())
            .ok_or_else(|| self.e(cx, e.span, "cannot decide equality of the index"))?;
        let dvar = self.core.fresh_local("_", core::app(core::cnst("Decision"), eq.clone()));
        let motive = self.core.lam(dvar, core::cnst("Nat"));
        let h = self.core.fresh_local("same", eq.clone());
        let yes = self.core.lam(h, val);
        let n = self.core.fresh_local("other", core::app(core::cnst("Not"), eq.clone()));
        let no = self.core.lam(n, core::nat(0));
        let term = core::apps(core::cnst_l("Decision.rec", 1), [eq, motive, yes, no, core::apps(decide, [ix_a, c])]);
        let sum = core::apps(core::cnst("finite-sum"), [pty, self.core.lam(a, term)]);
        Ok((sum, core::cnst("Nat")))
    }

    /// `answer before frame passes bound` (PRIN-8): a hidden marker records a step that moves
    /// the frame from at most the bound to past it while the answer does not hold; the claim
    /// is that no such step happens. The marker is indexed by the claim's binders in scope.
    fn frame_bound(&mut self, cx: &mut Cx, e: &Expr, answer: &Expr, frame: &Expr, bound: &Expr) -> R<(Ex, Ex)> {
        let (Some(s), Some(claim)) = (cx.state, cx.claim.clone()) else {
            return Err(self.e(cx, e.span, "a bound in a frame (`before ... passes ...`) can only be a guarantee's"));
        };
        if s == self.initial_local {
            return Err(self.e(cx, e.span, "a bound in a frame cannot be read `@ initial`"));
        }
        let p = self.truth(cx, answer)?;
        let (f, fty) = self.expr(cx, frame)?;
        let f = self.coerce(cx, f, &fty, &core::cnst("Nat"), frame.span, frame).map_err(|_| {
            self.e(cx, frame.span, format!("the frame `{}` must be a position (a whole number, such as an offset)", printer::expr(frame)))
        })?;
        let (b, bty) = self.expr(cx, bound)?;
        let b = self.coerce(cx, b, &bty, &core::cnst("Nat"), bound.span, bound).map_err(|_| {
            self.e(cx, bound.span, format!("the bound `{}` must be a position in the frame's units", printer::expr(bound)))
        })?;
        let binders: Vec<u32> = cx.locals.iter().map(|(_, id)| *id).collect();
        let mut params = Vec::new();
        for id in &binders {
            let info = self.core.local_info(*id).clone();
            params.push(self.core.fresh_local(&info.name, info.ty));
        }
        let n = self.markers.iter().filter(|m| self.states[m.state].name.starts_with(&format!("{claim}."))).count();
        let name = if n == 0 { format!("{claim}.missed") } else { format!("{claim}.missed-{}", n + 1) };
        let mut met_params = Vec::new();
        for id in &binders {
            let info = self.core.local_info(*id).clone();
            met_params.push(self.core.fresh_local(&info.name, info.ty));
        }
        self.add_marker_state(&name, params, e.span);
        let state = self.states.len() - 1;
        let met_name = name.replace(".missed", ".met");
        self.add_marker_state(&met_name, met_params, e.span);
        let met = self.states.len() - 1;
        self.witnesses.insert(claim.clone(), met_name);
        self.markers.push(crate::elab::Marker { state, met, s, binders: binders.clone(), answer: p, frame: f, bound: b });
        self.note(
            NoteKind::Assumed,
            e.span,
            format!(
                "{}: `{}` is checked as a safety property in the frame's own terms: a hidden record marks any step that moves `{}` past `{}` while `{}` does not hold, and the guarantee is that none does",
                cx.decl,
                printer::expr(e),
                printer::expr(frame),
                printer::expr(bound),
                printer::expr(answer)
            ),
        );
        let st = self.states[state].stub;
        let read = core::apps(core::app(core::local(st), core::local(s)), binders.iter().map(|x| core::local(*x)));
        Ok((core::app(core::cnst("Not"), read), core::prop()))
    }

    /// A name the spec could mean on its own: in scope, declared, or a whole number.
    fn is_known(&self, cx: &Cx, n: &str) -> bool {
        (!n.is_empty() && n.chars().all(|c| c.is_ascii_digit())) || !self.is_unbound(cx, n)
    }

    /// `a-b-c` split at its hyphens into two or more parts, each a known name or number, if
    /// there is such a split (the first found, preferring longer leading parts).
    fn hyphen_split(&self, cx: &Cx, x: &str) -> Option<Vec<String>> {
        let words: Vec<&str> = x.split('-').collect();
        if words.len() < 2 || words.iter().any(|w| w.is_empty()) {
            return None;
        }
        fn go(this: &Elab, cx: &Cx, words: &[&str], first: bool) -> Option<Vec<String>> {
            if words.is_empty() {
                return Some(Vec::new());
            }
            // The whole remainder is not tried as the first part: that is the unknown name.
            let longest = if first { words.len() - 1 } else { words.len() };
            for n in (1..=longest).rev() {
                let part = words[..n].join("-");
                if this.is_known(cx, &part) {
                    if let Some(mut rest) = go(this, cx, &words[n..], false) {
                        rest.insert(0, part);
                        return Some(rest);
                    }
                }
            }
            None
        }
        go(self, cx, &words, true)
    }

    pub(crate) fn is_unbound(&self, cx: &Cx, n: &str) -> bool {
        cx.local(n).is_none()
            && !self.settings.iter().any(|s| s.name == n)
            && !self.alts.contains_key(n)
            && !self.states.iter().any(|s| s.name == n)
            && !self.givens.contains_key(n)
            && !self.ctors.contains_key(n)
            && !matches!(n, "some" | "none" | "true" | "false")
    }

    /// One argument of a constructor at type `dom`: in a guard, a name not yet bound binds the
    /// value found there (`parse(r) = some(t)` binds `t`); otherwise an expression.
    pub(crate) fn ctor_arg(&mut self, cx: &mut Cx, a: &Expr, dom: &Ex) -> R<Ex> {
        if let ExprKind::Name(n) = &a.kind {
            if cx.patterns && self.is_unbound(cx, n) {
                let id = self.core.fresh_local(n, dom.clone());
                cx.locals.push((n.clone(), id));
                cx.hidden.push(id);
                return Ok(core::local(id));
            }
        }
        self.expr_at(cx, a, dom)
    }

    /// An expression where a value of type `expected` is wanted: a function written in place
    /// (`_ -> none`, `p -> some(1)`) where a function is wanted; otherwise any expression, made
    /// to fit (2026-12-15).
    pub(crate) fn expr_at(&mut self, cx: &mut Cx, a: &Expr, expected: &Ex) -> R<Ex> {
        if let ExprKind::ArmFn { pattern, body } = &a.kind {
            let w = self.core.whnf(&self.core.zonk(expected));
            if let E::Pi(y, dom, cod) = &*w {
                let (y, dom, cod) = (y.clone(), dom.clone(), cod.clone());
                let (name, ty) = match &pattern.kind {
                    ExprKind::Name(n) if n == "_" || self.is_unbound(cx, n) => (n.clone(), None),
                    ExprKind::Typed { expr, ty } => match &expr.kind {
                        ExprKind::Name(n) if n == "_" || self.is_unbound(cx, n) => (n.clone(), Some((**ty).clone())),
                        _ => return Err(self.e(cx, pattern.span, format!("`{}`: the parameter of a function written in place is a name or `_`", printer::expr(pattern)))),
                    },
                    _ => return Err(self.e(cx, pattern.span, format!("`{}`: the parameter of a function written in place is a name or `_` (a function of one value)", printer::expr(pattern)))),
                };
                if let Some(te) = ty {
                    let n = self.errors.len();
                    let Ok(t) = self.type_expr(cx, &te) else {
                        let first = self.errors.drain(n..).next();
                        return Err(first.unwrap_or_else(|| self.e(cx, te.span, "a type that could not be elaborated")));
                    };
                    if !self.core.unify(&t, &dom) {
                        let (st, sd) = (self.render(&t), self.render(&dom));
                        return Err(self.e(cx, te.span, format!("the parameter is {}, where the function is given {}", shown_type(&st), shown_type(&sd))));
                    }
                }
                let x = self.core.fresh_local(if name == "_" { "x" } else { &name }, dom.clone());
                let mark = cx.locals.len();
                if name != "_" {
                    cx.locals.push((name.clone(), x));
                }
                let want = core::instantiate(&y, &cod, &core::local(x));
                let r = (|| {
                    let (t, ty) = self.expr(cx, body)?;
                    self.coerce(cx, t, &ty, &want, body.span, body)
                })();
                cx.locals.truncate(mark);
                return Ok(self.core.lam(x, r?));
            }
        }
        // An alternative several sums declare, where one of them is expected (S-7).
        if let Some(r) = self.shared_at(cx, a, expected) {
            return r;
        }
        let (v, vty) = self.expr(cx, a)?;
        self.coerce(cx, v, &vty, expected, a.span, a)
    }

    /// `a`, an alternative several of the spec's sums declare (`full`, `full(n)`), read as the
    /// alternative of the sum `expected` names. None where `a` is not one, or `expected` is none
    /// of its sums.
    pub(crate) fn shared_at(&mut self, cx: &mut Cx, a: &Expr, expected: &Ex) -> Option<R<Ex>> {
        let (x, args): (&str, Vec<&Expr>) = match &a.kind {
            ExprKind::Name(x) => (x, Vec::new()),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(x) => (x, args.iter().map(|g| &g.value).collect()),
                _ => return None,
            },
            _ => return None,
        };
        if !self.shared.contains_key(x) || cx.local(x).is_some() {
            return None;
        }
        let w = self.core.whnf(&self.core.zonk(expected));
        let ind = core::const_name(&w)?.to_string();
        let sum = self.shared[x].iter().find(|s| self.k(s) == ind)?.clone();
        let c = self.ctors.get(&crate::elab::shared_ctor_key(&sum, x))?.clone();
        if args.len() != c.nfields {
            return Some(Err(self.e(cx, a.span, format!("`{x}` carries {} value(s), found {}", c.nfields, args.len()))));
        }
        let mut t = core::cnst(&c.kname);
        let mut ty = match self.core.infer(&t) {
            Ok(ty) => ty,
            Err(m) => return Some(Err(self.e(cx, a.span, m))),
        };
        for g in args {
            let E::Pi(y, dom, cod) = &*ty.clone() else { return None };
            let v = match self.ctor_arg(cx, g, dom) {
                Ok(v) => v,
                Err(err) => return Some(Err(err)),
            };
            t = core::app(t, v.clone());
            ty = core::instantiate(y, cod, &v);
        }
        Some(Ok(t))
    }

    /// `f(args)` where `f` is a value that is a function, not a name (`a.first(p)`, 2026-12-15).
    fn apply_value(&mut self, cx: &mut Cx, e: &Expr, function: &Expr, args: &[Arg]) -> R<(Ex, Ex)> {
        let (mut f, mut fty) = self.expr(cx, function)?;
        for a in args {
            if let Some(l) = &a.label {
                return Err(self.e(cx, a.value.span, format!("labelled arguments (`{l}:`) are not yet supported here")));
            }
            let w = self.core.whnf(&self.core.zonk(&fty));
            let E::Pi(y, dom, cod) = &*w else {
                let shown = self.render(&fty);
                return Err(self.e(cx, e.span, format!("`{}` is {}, not a function: it cannot be applied to `{}`", printer::expr(function), shown_type(&shown), printer::expr(&a.value))));
            };
            let (y, dom, cod) = (y.clone(), dom.clone(), cod.clone());
            let v = self.expr_at(cx, &a.value, &dom)?;
            fty = core::instantiate(&y, &cod, &v);
            f = core::app(f, v);
        }
        Ok((f, fty))
    }

    /// `x.field` where `x` is a value of a sum with one alternative that has that field
    /// (`a.n` of a `window(n, first, ok)`, 2026-12-15). `None` where `x` is not such a value (a
    /// provider's name, read elsewhere).
    fn project(&mut self, cx: &mut Cx, e: &Expr, target: &Expr, field: &str) -> Option<R<(Ex, Ex)>> {
        let n = self.errors.len();
        let (t, ty) = match self.expr(cx, target) {
            Ok(r) => r,
            Err(err) => {
                self.errors.truncate(n);
                // A provider's name is read by the composition, not here.
                return if matches!(target.kind, ExprKind::Name(_)) { None } else { Some(Err(err)) };
            }
        };
        if let E::Local(id) = &*t {
            if let Some((_, fs)) = cx.fields_of.iter().rev().find(|(v, _)| v == id) {
                if let Some((_, f)) = fs.iter().find(|(n, _)| n == field) {
                    let fty = self.core.local_info(*f).ty.clone();
                    return Some(Ok((core::local(*f), fty)));
                }
            }
        }
        let ty = self.core.zonk(&ty);
        let w = self.core.whnf(&ty);
        let (head, params) = core::spine(&w);
        let ind = core::const_name(&head)?.to_string();
        // `p.key`: an entity's identity, read by its given (decided 2026-12-16).
        let entity = self.identity_fields.keys().map(|(e, _)| e.clone()).find(|e| self.types.get(e).is_some_and(|k| matches!(k, TypeKind::Const(c) if core::const_name(c) == Some(ind.as_str()))));
        if let Some(en) = entity {
            let given = self.identity_fields.get(&(en.clone(), field.to_string()))?.clone();
            let call = Expr { kind: ExprKind::Apply { function: Box::new(Expr { kind: ExprKind::Name(given), span: e.span }), args: vec![Arg { label: None, value: target.clone() }] }, span: e.span };
            return Some(self.expr(cx, &call));
        }
        let info = self.ctors.values().find(|c| self.k(&c.sum) == ind).cloned()?;
        let Some(allium_kernel::env::ConstantKind::Inductive(iv)) = self.core.env.get(&allium_kernel::Name::new(&ind)).map(|c| c.kind.clone()) else { return None };
        if iv.ctors.len() != 1 || !params.is_empty() {
            return Some(Err(self.e(cx, e.span, format!("`{}`: a field is read from a value of a sum with one alternative; `{}` has {}", printer::expr(e), info.sum, iv.ctors.len()))));
        }
        let Some(i) = info.fields.iter().position(|f| f == field) else {
            return Some(Err(self.e(cx, e.span, format!("`{}` has no field `{field}`; its fields are {}", info.sum, info.fields.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", ")))));
        };
        // The field's type, which must not depend on an earlier field.
        let mut cty = match self.core.infer(&core::cnst(&info.kname)) {
            Ok(t) => t,
            Err(m) => return Some(Err(self.e(cx, e.span, m))),
        };
        let mut earlier = Vec::new();
        let mut fty = None;
        for k in 0..info.nfields {
            let E::Pi(y, dom, cod) = &*cty.clone() else { break };
            if k == i {
                if earlier.iter().any(|x| crate::core::mentions_local_pub(dom, *x)) {
                    return Some(Err(self.e(cx, e.span, format!("the field `{field}` of `{}` has a type that depends on an earlier field: reading it alone is not yet supported", info.sum))));
                }
                fty = Some(dom.clone());
            }
            let (z, rest) = self.core.open(y, dom, cod);
            earlier.push(z);
            cty = rest;
        }
        let fty = fty?;
        let ctors = iv.ctors.clone();
        Some(
            self.case_on(cx, t, &ty, &ind, &[], &ctors, &fty, e.span, &mut |_, _, _, fields| Ok(core::local(fields[i])))
                .map(|p| (p, fty.clone())),
        )
    }

    /// `f |> updated(x, v)`: `f` with its value at `x` replaced by `v` (2026-12-15; Scala's
    /// `Map.updated`, Lean's `Function.update`).
    fn updated(&mut self, cx: &mut Cx, e: &Expr, args: &[&Expr]) -> R<(Ex, Ex)> {
        let (f, fty) = self.expr(cx, args[2])?;
        let w = self.core.whnf(&self.core.zonk(&fty));
        let E::Pi(y, dom, cod) = &*w else {
            let shown = self.render(&fty);
            return Err(self.e(cx, args[2].span, format!("`updated(x, v)` changes one value of a function; `{}` is {}", printer::expr(args[2]), shown_type(&shown))));
        };
        let (y, dom, cod) = (y.clone(), dom.clone(), cod.clone());
        if crate::core::uses_binder(&y, &cod) {
            return Err(self.e(cx, e.span, "`updated(x, v)` of a function whose result type depends on its argument is not yet supported"));
        }
        let xv = self.expr_at(cx, args[0], &dom)?;
        let vv = self.expr_at(cx, args[1], &cod)?;
        let dom = self.core.zonk(&dom);
        let cod = self.core.zonk(&cod);
        let decl = cx.decl.clone();
        let Some(dec) = self.decide_axiom(&dom, e.span, &decl) else {
            return Err(self.e(cx, e.span, "cannot decide equality of the function's arguments"));
        };
        let ty = self.core.arrow(dom.clone(), cod.clone());
        Ok((core::apps(core::cnst("Function.updated"), [dom, cod, dec, f, xv, vv]), ty))
    }

    /// `true`, `false`, `none`, `some(x)`, or a constructor of one of the spec's sums
    /// (`answered(t, paid)`), if `x` is one.
    fn constructor(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> Option<R<(Ex, Ex)>> {
        let arity = |n: usize| -> Result<(), String> {
            if args.len() == n {
                Ok(())
            } else {
                Err(format!("`{x}` carries {n} value(s), found {}", args.len()))
            }
        };
        let r = match x {
            "true" | "false" if cx.local(x).is_none() => arity(0)
                .map(|_| (core::cnst(if x == "true" { "True" } else { "False" }), core::prop()))
                .map_err(|m| self.e(cx, e.span, m)),
            "none" if cx.local(x).is_none() => arity(0).map_err(|m| self.e(cx, e.span, m)).map(|_| {
                let a = self.core.new_meta(core::type0(), "what `none` is a maybe of");
                (core::app(core::cnst("Maybe.none"), a.clone()), core::app(core::cnst("Maybe"), a))
            }),
            "some" if cx.local(x).is_none() => match arity(1) {
                Err(m) => Err(self.e(cx, e.span, m)),
                Ok(()) => {
                    let a = self.core.new_meta(core::type0(), "what `some(...)` is a maybe of");
                    self.ctor_arg(cx, args[0], &a)
                        .map(|v| (core::apps(core::cnst("Maybe.some"), [a.clone(), v]), core::app(core::cnst("Maybe"), a)))
                }
            },
            // An alternative only one sum declares so far (a sum over types used once,
            // 2026-12-19): that one.
            _ if self.shared.get(x).is_some_and(|ss| ss.len() == 1) && cx.local(x).is_none() => {
                let key = crate::elab::shared_ctor_key(&self.shared[x][0], x);
                let c = self.ctors.get(&key)?.clone();
                if let Err(m) = arity(c.nfields) {
                    return Some(Err(self.e(cx, e.span, m)));
                }
                let mut t = core::cnst(&c.kname);
                let mut ty = match self.core.infer(&t) {
                    Ok(ty) => ty,
                    Err(m) => return Some(Err(self.e(cx, e.span, m))),
                };
                for a in args {
                    let E::Pi(y, dom, cod) = &*ty.clone() else { unreachable!() };
                    let v = match self.ctor_arg(cx, a, dom) {
                        Ok(v) => v,
                        Err(err) => return Some(Err(err)),
                    };
                    ty = core::instantiate(y, cod, &v);
                    t = core::app(t, v);
                }
                Ok((t, ty))
            }
            _ if self.shared.contains_key(x) && cx.local(x).is_none() => {
                let sums = self.shared[x].iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(" and ");
                Err(self.e(cx, e.span, format!(
                    "`{x}` is an alternative of {sums}, and nothing here says which: write it where a value of one of them is expected (a parameter, a field, a state of that type, or compared with one) (S-7: constructors are resolved by the expected type; a form naming the type is not yet decided, D-1)"
                )))
            }
            _ => {
                let c = self.ctors.get(x)?.clone();
                let _ = &c.sum;
                if let Err(m) = arity(c.nfields) {
                    return Some(Err(self.e(cx, e.span, m)));
                }
                let mut t = core::cnst(&c.kname);
                let mut ty = match self.core.infer(&t) {
                    Ok(ty) => ty,
                    Err(m) => return Some(Err(self.e(cx, e.span, m))),
                };
                for a in args {
                    let E::Pi(y, dom, cod) = &*ty.clone() else { unreachable!() };
                    let v = match self.ctor_arg(cx, a, dom) {
                        Ok(v) => v,
                        Err(err) => return Some(Err(err)),
                    };
                    ty = core::instantiate(y, cod, &v);
                    t = core::app(t, v);
                }
                Ok((t, ty))
            }
        };
        Some(r)
    }

    /// The dimension a type belongs to, with its index, if it is one.
    fn dim_of(&mut self, ty: &Ex) -> Option<(usize, Ex)> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        let name = core::const_name(&head)?;
        let i = self.dims.iter().position(|d| d.kname == name)?;
        (args.len() == 1).then(|| (i, args[0].clone()))
    }

    /// A dimension's type as the surface writes it: `Money(c1)`, or `clock.Ticks` for a unit
    /// written with no index.
    fn dim_shown(&mut self, d: usize, ix: &Ex) -> String {
        if self.dims[d].unindexed {
            self.dims[d].name.clone()
        } else {
            let n = self.dims[d].name.clone();
            format!("{n}({})", self.render(ix))
        }
    }

    fn is_number(&mut self, ty: &Ex) -> bool {
        let w = self.core.whnf(ty);
        core::const_name(&w) == Some("Nat")
    }

    /// Make `v : actual` usable at `expected`: by unification, or, for a dimension whose index
    /// differs, by casting along a `where` refinement that equates the indices.
    pub(crate) fn coerce(
        &mut self,
        cx: &Cx,
        v: Ex,
        actual: &Ex,
        expected: &Ex,
        span: Span,
        src: &Expr,
    ) -> R<Ex> {
        if self.core.unify(actual, expected) {
            return Ok(v);
        }
        // A whole number or an amount, where a signed whole number is needed (provisional). Not
        // where an amount carried by `Integer` is needed: that is a dimension, read below.
        if self.numeric_kind(expected) == Some(true) && self.dim_of(expected).is_none() {
            if let Some(i) = self.as_int(&v, actual) {
                return Ok(i);
            }
        }
        // A computed truth value (`b <- bernoulli(p)`) where a truth value is needed: `b = true`;
        // `true` or `false` where a computed one is needed (2026-12-13).
        {
            let (ew, aw) = (self.core.whnf(&self.core.zonk(expected)), self.core.whnf(&self.core.zonk(actual)));
            let is_prop = |t: &Ex| matches!(&**t, E::Sort(l) if l.is_zero().unwrap_or(false));
            if is_prop(&ew) && core::const_name(&aw) == Some("Bool") {
                return Ok(core::apps(core::cnst("Eq"), [core::cnst("Bool"), v, core::cnst("Bool.true")]));
            }
            if core::const_name(&ew) == Some("Bool") && is_prop(&aw) {
                match core::const_name(&v) {
                    Some("True") => return Ok(core::cnst("Bool.true")),
                    Some("False") => return Ok(core::cnst("Bool.false")),
                    _ => {}
                }
            }
        }
        // `some(x)` where a maybe of another type is needed (`some(1)` for an `Integer?`): its
        // content coerced (2026-12-13).
        {
            let (va, vargs) = core::spine(&self.core.whnf(&v));
            let (ah, aargs) = core::spine(&self.core.whnf(actual));
            let (eh, eargs) = core::spine(&self.core.whnf(expected));
            if core::const_name(&va) == Some("Maybe.some") && vargs.len() == 2 && core::const_name(&ah) == Some("Maybe") && core::const_name(&eh) == Some("Maybe") && aargs.len() == 1 && eargs.len() == 1 {
                let inner_src = match &src.kind {
                    ExprKind::Apply { args, .. } if args.len() == 1 => args[0].value.clone(),
                    _ => src.clone(),
                };
                let x = self.coerce(cx, vargs[1].clone(), &aargs[0], &eargs[0], span, &inner_src)?;
                return Ok(core::apps(core::cnst("Maybe.some"), [eargs[0].clone(), x]));
            }
        }
        // A whole-number literal is a value of a dimension in minor units: `0` money.
        if let (ExprKind::Number(_), Some((d, ix))) = (&src.kind, self.dim_of(expected)) {
            if self.is_number(actual) {
                let k = self.dims[d].kname.clone();
                let v = if self.dims[d].int { core::app(core::cnst("Int.of-nat"), v) } else { v };
                return Ok(core::apps(core::cnst(&format!("{k}.of")), [ix, v]));
            }
        }
        if let (Some((da, ia)), Some((db, ib))) = (self.dim_of(actual), self.dim_of(expected)) {
            if da == db {
                if let Some(cast) = self.cast_index(da, &v, &ia, &ib) {
                    return Ok(cast);
                }
                let (dn, ia_s, ib_s) = (
                    self.dims[da].name.clone(),
                    self.render(&ia),
                    self.render(&ib),
                );
                return Err(self.e(
                    cx,
                    span,
                    format!(
                        "`{}` is `{dn}({ia_s})` but `{dn}({ib_s})` is needed here, and nothing in the spec \
                         says `{ia_s} = {ib_s}`",
                        printer::expr(src)
                    ),
                ));
            }
        }
        let (a, x) = (self.render(actual), self.render(expected));
        Err(self.e(
            cx,
            span,
            format!(
                "`{}` is {}, but {} is needed here",
                printer::expr(src),
                shown_type(&a),
                shown_type(&x)
            ),
        ))
    }

    /// Cast `v : D(from)` to `D(to)` along a refinement `from = to` (or `to = from`).
    fn cast_index(&mut self, dim: usize, v: &Ex, from: &Ex, to: &Ex) -> Option<Ex> {
        let k = self.dims[dim].kname.clone();
        for eqn in self.equations.clone() {
            for flipped in [false, true] {
                let Some((p, ty)) = self.fact(&eqn) else { break };
                let (head, args) = core::spine(&ty);
                if core::const_name(&head) != Some("Eq") || args.len() != 3 {
                    break;
                }
                let (ity, l, r) = (args[0].clone(), args[1].clone(), args[2].clone());
                let pair = if flipped {
                    core::apps(core::cnst("Eq"), [ity.clone(), to.clone(), from.clone()])
                } else {
                    core::apps(core::cnst("Eq"), [ity.clone(), from.clone(), to.clone()])
                };
                let stated = core::apps(core::cnst("Eq"), [ity.clone(), l, r]);
                if !self.core.unify(&stated, &pair) {
                    continue;
                }
                let proof = if flipped {
                    core::apps(core::cnst("Eq.symm"), [ity.clone(), to.clone(), from.clone(), p])
                } else {
                    p
                };
                let x = self.core.fresh_local("c", ity.clone());
                let family = self.core.lam(x, core::app(core::cnst(&k), core::local(x)));
                return Some(core::apps(
                    core::cnst("Eq.cast"),
                    [ity, family, from.clone(), to.clone(), proof, v.clone()],
                ));
            }
        }
        None
    }

    fn binary(&mut self, cx: &mut Cx, e: &Expr, op: BinaryOp, l: &Expr, r: &Expr) -> R<(Ex, Ex)> {
        match op {
            BinaryOp::And | BinaryOp::Or => {
                let a = self.truth(cx, l)?;
                let b = self.truth(cx, r)?;
                let c = if op == BinaryOp::And { "And" } else { "Or" };
                Ok((core::apps(core::cnst(c), [a, b]), core::prop()))
            }
            BinaryOp::Implies => {
                let a = self.truth(cx, l)?;
                let b = self.truth(cx, r)?;
                Ok((self.core.arrow(a, b), core::prop()))
            }
            BinaryOp::Eq | BinaryOp::NotEq | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge if self.rational_comparison_applies(l, r) => {
                self.rational_comparison(cx, op, l, r).unwrap()
            }
            BinaryOp::Div => self.fraction(cx, l, r),
            BinaryOp::Eq | BinaryOp::NotEq => {
                let (a, aty) = self.expr(cx, l)?;
                let b = self.expr_at(cx, r, &aty)?;
                // Truth values agree (`=` between truth values); an unknown type is not taken
                // to be one.
                let aty = self.core.zonk(&aty);
                let is_truth = matches!(&*self.core.whnf(&aty), E::Sort(l) if l.is_zero().unwrap_or(false));
                let eq = if is_truth {
                    core::apps(core::cnst("Iff"), [a, b])
                } else {
                    core::apps(core::cnst("Eq"), [aty, a, b])
                };
                let eq = if op == BinaryOp::NotEq {
                    core::app(core::cnst("Not"), eq)
                } else {
                    eq
                };
                Ok((eq, core::prop()))
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge if self.either_int(cx, l, r)? => {
                let (_, a, b) = self.comparable(cx, e, l, r)?;
                let (x, y) = if matches!(op, BinaryOp::Le | BinaryOp::Lt) { (a, b) } else { (b, a) };
                let k = if matches!(op, BinaryOp::Le | BinaryOp::Ge) { "Int.le" } else { "Int.lt" };
                Ok((core::apps(core::cnst(k), [x, y]), core::prop()))
            }
            BinaryOp::Add | BinaryOp::Sub if self.either_int(cx, l, r)? => {
                // Over a dimension carried by `Integer` (2026-12-13): both sides of one dimension
                // at one index, the result of it too.
                if let Some((d, ix, ty)) = self.int_dimension_of(cx, l, r)? {
                    let (a, aty) = self.expr(cx, l)?;
                    let (b, bty) = self.expr(cx, r)?;
                    let a = self.coerce(cx, a, &aty, &ty, l.span, l)?;
                    let b = self.coerce(cx, b, &bty, &ty, r.span, r)?;
                    let k = self.dims[d].kname.clone();
                    let f = if op == BinaryOp::Add { "add" } else { "sub" };
                    return Ok((core::apps(core::cnst(&format!("{k}.{f}")), [ix, a, b]), ty));
                }
                let (_, a, b) = self.comparable(cx, e, l, r)?;
                let k = if op == BinaryOp::Add { "Int.add" } else { "Int.sub" };
                Ok((core::apps(core::cnst(k), [a, b]), core::cnst("Int")))
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let (a, aty) = self.expr(cx, l)?;
                let (b, bty) = self.expr(cx, r)?;
                let (a, b) = self.numeric_pair(cx, e, "compare", (a, aty, l), (b, bty, r))?;
                let (a, b) = (a.0, b.0);
                let le = |x: Ex, y: Ex| core::apps(core::cnst("Nat.le"), [x, y]);
                let lt = |x: Ex, y: Ex| core::apps(core::cnst("Nat.lt"), [x, y]);
                let t = match op {
                    BinaryOp::Le => le(a, b),
                    BinaryOp::Lt => lt(a, b),
                    BinaryOp::Ge => le(b, a),
                    _ => lt(b, a),
                };
                Ok((t, core::prop()))
            }
            BinaryOp::Add | BinaryOp::Sub => {
                let (a, aty) = self.expr(cx, l)?;
                let (b, bty) = self.expr(cx, r)?;
                let what = if op == BinaryOp::Add { "add" } else { "subtract" };
                let (x, y) = self.numeric_pair(cx, e, what, (a, aty.clone(), l), (b, bty, r))?;
                let dim = self.dim_of(&aty);
                if op == BinaryOp::Add {
                    return Ok(match dim {
                        Some((d, ix)) => {
                            let k = self.dims[d].kname.clone();
                            (
                                core::apps(core::cnst(&format!("{k}.add")), [ix, x.1, y.1]),
                                aty,
                            )
                        }
                        None => (core::apps(core::cnst("Nat.add"), [x.0, y.0]), aty),
                    });
                }
                // Subtraction: exact only where a guard shows the subtrahend is covered.
                let need = core::apps(core::cnst("Nat.le"), [y.0.clone(), x.0.clone()]);
                // In an effect, what the subtraction will read: effects are in order (core forms
                // Q1), so after `n := n + 1`, `n - 1` reads `(n + 1) - 1`. The guard speaks of the
                // values before the step, so it covers only what no earlier effect changed.
                let read = match &cx.after {
                    Some((s, after)) if !after.is_empty() => crate::behaviour::replace_reads(&need, *s, after),
                    _ => need.clone(),
                };
                let h = match self.covering_hyp(cx, &read) {
                    Some(h) => Some(h),
                    // By computation (`1 <= n + 1`), or a short search from the guard. The proof
                    // goes to the kernel with the step.
                    None if self.core.unify(&read, &core::cnst("True")) => Some(core::cnst("True.intro")),
                    None => {
                        let given: Vec<(Ex, Ex)> = cx.hyps.iter().map(|h| (core::local(*h), self.core.local_info(*h).ty.clone())).collect();
                        crate::search::run(&mut self.core, &given, &read, &crate::search::Options::plain(6)).proof
                    }
                };
                let Some(h) = h else {
                    let what = match dim {
                        Some((d, _)) => format!("`{}` is never negative", self.dims[d].name),
                        None => "a count is never negative".to_string(),
                    };
                    return Err(self.e(
                        cx,
                        e.span,
                        format!(
                            "`{}` may be negative, and {what}: the guard must show `{} >= {}`",
                            printer::expr(e),
                            printer::expr(l),
                            printer::expr(r)
                        ),
                    ));
                };
                Ok(match dim {
                    Some((d, ix)) => {
                        let k = self.dims[d].kname.clone();
                        (
                            core::apps(core::cnst(&format!("{k}.sub")), [ix, x.1, y.1, h]),
                            aty,
                        )
                    }
                    None => (
                        core::apps(core::cnst("Nat.sub-covered"), [x.0, y.0, h]),
                        aty,
                    ),
                })
            }
            // `base * power(base, n - 1)`: a product of whole numbers (2026-12-13); the kernel
            // computes `Nat.mul` natively. A dimension has no product (money times money).
            BinaryOp::Mul if !self.either_int(cx, l, r)? => {
                let (a, aty) = self.expr(cx, l)?;
                let (b, bty) = self.expr(cx, r)?;
                if self.dim_of(&aty).is_some() || self.dim_of(&bty).is_some() {
                    return Err(self.e(cx, e.span, format!("`{}` multiplies values of a dimension, which have no product", printer::expr(e))));
                }
                let (x, y) = self.numeric_pair(cx, e, "multiply", (a, aty.clone(), l), (b, bty, r))?;
                Ok((core::apps(core::cnst("Nat.mul"), [x.0, y.0]), aty))
            }
            BinaryOp::Within | BinaryOp::Over => Err(self.e(
                cx,
                e.span,
                format!("`{}` is deferred", op.symbol()),
            )),
            BinaryOp::Concat => self.concat(cx, e, l, r),
            _ => Err(self.e(
                cx,
                e.span,
                format!("the operator `{}` is not yet supported", op.symbol()),
            )),
        }
    }

    /// Two operands of an arithmetic or comparison operator: both numbers, or both values of
    /// one dimension at one index. Gives, for each, its number (the carrier) and its value
    /// after any cast.
    #[allow(clippy::type_complexity)]
    fn numeric_pair(
        &mut self,
        cx: &mut Cx,
        e: &Expr,
        what: &str,
        a: (Ex, Ex, &Expr),
        b: (Ex, Ex, &Expr),
    ) -> R<((Ex, Ex), (Ex, Ex))> {
        let (av, aty, ae) = a;
        let (bv, bty, be) = b;
        if let Some((d, ix)) = self.dim_of(&aty) {
            let bv = match self.coerce(cx, bv.clone(), &bty, &aty, be.span, be) {
                Ok(v) => v,
                Err(_) => {
                    let ixs = self.render(&ix);
                    let ashown = self.dim_shown(d, &ix);
                    let other = self.dim_of(&bty);
                    let bshown = match &other {
                        Some((d2, jx)) => format!("`{}`", self.dim_shown(*d2, jx)),
                        None => shown_type(&self.render(&bty)),
                    };
                    // The same dimension at another index (`Money(c1)`, `Money(c2)`): say which
                    // equality is missing. Another dimension (`clock.Ticks`, `other.Ticks`): two
                    // units, never converted silently (decided 2026-12-17, question 10).
                    let why = match &other {
                        Some((d2, j)) if *d2 == d && !self.dims[d].unindexed => format!(", and nothing in the spec says `{ixs} == {}`", self.render(j)),
                        _ => String::new(),
                    };
                    return Err(self.e(
                        cx,
                        e.span,
                        format!(
                            "cannot {what} `{}` and `{}`: `{}` is `{ashown}` but `{}` is {bshown}{why}",
                            printer::expr(ae),
                            printer::expr(be),
                            printer::expr(ae),
                            printer::expr(be)
                        ),
                    ));
                }
            };
            let k = self.dims[d].kname.clone();
            let val = |x: &Ex| core::apps(core::cnst(&format!("{k}.value")), [ix.clone(), x.clone()]);
            return Ok(((val(&av), av), (val(&bv), bv)));
        }
        if self.is_number(&aty) {
            let bv = self.coerce(cx, bv, &bty, &core::cnst("Nat"), be.span, be)?;
            return Ok(((av.clone(), av), (bv.clone(), bv)));
        }
        // The left side's type is unknown: let the right side decide.
        if self.is_number(&bty) && self.core.unify(&aty, &core::cnst("Nat")) {
            return Ok(((av.clone(), av), (bv.clone(), bv)));
        }
        // An amount on the right (`back <= count`, `count : Ticks`): the left is one too.
        if let Some((d, ix)) = self.dim_of(&bty) {
            if self.core.unify(&aty, &bty) {
                let k = self.dims[d].kname.clone();
                let val = |x: &Ex| core::apps(core::cnst(&format!("{k}.value")), [ix.clone(), x.clone()]);
                return Ok(((val(&av), av), (val(&bv), bv)));
            }
        }
        let shown = self.render(&aty);
        Err(self.e(
            cx,
            e.span,
            format!("cannot {what} `{}`: it is {}", printer::expr(ae), shown_type(&shown)),
        ))
    }

    /// `Some(true)` for a signed whole number, `Some(false)` for a whole number or an amount.
    pub(crate) fn numeric_kind(&mut self, ty: &Ex) -> Option<bool> {
        let w = self.core.whnf(ty);
        match core::const_name(&w) {
            Some("Int") => Some(true),
            Some("Nat") => Some(false),
            _ => self.dim_of(ty).map(|(d, _)| self.dims[d].int),
        }
    }

    /// `v : ty` as a signed whole number, where it is a number or an amount (whose currency is
    /// then not kept: provisional).
    pub(crate) fn as_int(&mut self, v: &Ex, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        match core::const_name(&w) {
            Some("Int") => Some(v.clone()),
            Some("Nat") => Some(core::app(core::cnst("Int.of-nat"), v.clone())),
            _ => {
                let (d, ix) = self.dim_of(ty)?;
                let k = self.dims[d].kname.clone();
                let value = core::apps(core::cnst(&format!("{k}.value")), [ix, v.clone()]);
                Some(if self.dims[d].int { value } else { core::app(core::cnst("Int.of-nat"), value) })
            }
        }
    }

    /// Whether either side of an operator is a signed whole number (elaborated twice where so;
    /// elaboration has no effects but metavariables).
    fn either_int(&mut self, cx: &mut Cx, l: &Expr, r: &Expr) -> R<bool> {
        let n = self.errors.len();
        let mut probe = |this: &mut Self, x: &Expr| -> bool {
            match this.expr(cx, x) {
                Ok((_, ty)) => this.numeric_kind(&ty) == Some(true),
                Err(_) => false,
            }
        };
        let r = probe(self, l) || probe(self, r);
        self.errors.truncate(n);
        Ok(r)
    }

    /// The dimension carried by `Integer` of either operand, its index and its type, if either is
    /// one (the left one's where both are).
    fn int_dimension_of(&mut self, cx: &mut Cx, l: &Expr, r: &Expr) -> R<Option<(usize, Ex, Ex)>> {
        for x in [l, r] {
            let n = self.errors.len();
            let ty = self.expr(cx, x).map(|(_, ty)| ty);
            self.errors.truncate(n);
            if let Ok(ty) = ty {
                if let Some((d, ix)) = self.dim_of(&ty) {
                    if self.dims[d].int {
                        return Ok(Some((d, ix, ty)));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Two operands made comparable: both signed (`true`) where either is, else both whole
    /// numbers (the carriers of amounts of one currency).
    pub(crate) fn comparable(&mut self, cx: &mut Cx, e: &Expr, l: &Expr, r: &Expr) -> R<(bool, Ex, Ex)> {
        let (a, aty) = self.expr(cx, l)?;
        let (b, bty) = self.expr(cx, r)?;
        if self.numeric_kind(&aty) == Some(true) || self.numeric_kind(&bty) == Some(true) {
            let conv = |this: &mut Self, v: &Ex, ty: &Ex, x: &Expr| {
                this.as_int(v, ty).ok_or_else(|| {
                    let shown = this.render(ty);
                    this.e(cx, x.span, format!("`{}` is {}, not a number", printer::expr(x), shown_type(&shown)))
                })
            };
            let a = conv(self, &a, &aty, l)?;
            let b = conv(self, &b, &bty, r)?;
            return Ok((true, a, b));
        }
        let (x, y) = self.numeric_pair(cx, e, "compare", (a, aty, l), (b, bty, r))?;
        Ok((false, x.0, y.0))
    }

    /// A guard condition that proves `need`, if one is in force.
    fn covering_hyp(&mut self, cx: &Cx, need: &Ex) -> Option<Ex> {
        for h in cx.hyps.iter().rev() {
            let ty = self.core.local_info(*h).ty.clone();
            if self.core.unify(&ty, need) {
                return Some(core::local(*h));
            }
        }
        None
    }

    fn quantified(
        &mut self,
        cx: &mut Cx,
        e: &Expr,
        q: Quantifier,
        binders: &[Param],
        body: &Expr,
    ) -> R<(Ex, Ex)> {
        let mark = cx.locals.len();
        let mut ids = Vec::new();
        for b in binders {
            // A written type is checked (the composition renames a library's `Record` with the
            // names it qualifies, 2026-12-16); an unwritten one is inferred.
            let written = match &b.ty {
                Some(t) => {
                    let n = self.errors.len();
                    match self.type_expr(cx, t) {
                        Ok(t) => Some(t),
                        Err(()) => {
                            cx.locals.truncate(mark);
                            let first = self.errors.drain(n..).next();
                            return Err(first.unwrap_or_else(|| self.e(cx, t.span, "a type that could not be elaborated")));
                        }
                    }
                }
                None => None,
            };
            let ty = match written {
                Some(t) => t,
                None => self.core.new_meta(
                    core::type0(),
                    &format!("the type of `{}` in `{}`", b.name.text, printer::expr(e)),
                ),
            };
            let id = self.core.fresh_local(&b.name.text, ty);
            cx.locals.push((b.name.text.clone(), id));
            ids.push(id);
        }
        let p = self.truth(cx, body);
        cx.locals.truncate(mark);
        if crate::asking_binder_types() {
            for (b, id) in binders.iter().zip(&ids) {
                if b.ty.is_none() {
                    let ty = self.core.local_info(*id).ty.clone();
                    if let Some(t) = self.surface_type(&ty) {
                        crate::note_binder_type(&b.name, t);
                    }
                }
            }
        }
        let p = p?;
        let t = match q {
            Quantifier::Every => self.core.pis(&ids, p),
            Quantifier::Some | Quantifier::No => {
                let mut t = p;
                for id in ids.iter().rev() {
                    let ty = self.core.local_info(*id).ty.clone();
                    let f = self.core.lam(*id, t);
                    t = core::apps(core::cnst("Exists"), [ty, f]);
                }
                if q == Quantifier::No {
                    core::app(core::cnst("Not"), t)
                } else {
                    t
                }
            }
        };
        Ok((t, core::prop()))
    }

    /// A term or type as the spec would write it. Never shows kernel vocabulary: anything the
    /// surface cannot write is described in words.
    pub(crate) fn render(&mut self, e: &Ex) -> String {
        let e = self.core.zonk(e);
        self.render_in(&e)
    }

    fn render_in(&mut self, e: &Ex) -> String {
        if let Some(n) = nat_literal(e) {
            return n.to_string();
        }
        let (head, args) = core::spine(e);
        let prefix = format!("{}.", self.comp);
        match &*head {
            E::Sort(l) if l.is_zero().unwrap_or(false) => "@truth".into(),
            E::Sort(_) => "@type".into(),
            E::Meta(_) => "@unknown".into(),
            E::Local(id) => {
                let name = self.core.local_info(*id).name.clone();
                let args: Vec<&Ex> = if self.stubs.contains(id) {
                    args.iter().skip(1).collect()
                } else {
                    args.iter().collect()
                };
                self.call(&name, &args)
            }
            E::Const(n, _) => {
                let n = n.as_str();
                if n == "Nat" && args.is_empty() {
                    return "@number".into();
                }
                // value/add on a dimension, and setting projections, read as the surface writes them.
                if let Some(d) = self.dims.iter().find(|d| n.starts_with(&d.kname)).cloned() {
                    let rest = &n[d.kname.len()..];
                    // A unit of its own (`clock.Ticks`), written with no index.
                    if rest.is_empty() && d.unindexed && args.len() == 1 {
                        return d.name.clone();
                    }
                    if rest == ".value" && args.len() == 2 {
                        return self.render_in(&args[1]);
                    }
                    if rest == ".add" && args.len() == 3 {
                        return format!("{} + {}", self.render_in(&args[1]), self.render_in(&args[2]));
                    }
                }
                let short = n.strip_prefix(&prefix).unwrap_or(n).to_string();
                let short = short.rsplit('.').next().unwrap_or(&short).to_string();
                if self.settings.iter().any(|s| s.name == short) && args.len() == 1 {
                    return short;
                }
                let args: Vec<&Ex> = args.iter().collect();
                self.call(&short, &args)
            }
            _ => "@statement".into(),
        }
    }

    /// A type as the surface writes it (`Payment`, `Natural`, `Run(Self)`), where it can.
    pub(crate) fn surface_type(&mut self, ty: &Ex) -> Option<String> {
        let t = self.core.zonk(ty);
        let s = self.render_in(&t);
        let s = if s == "@number" { "Natural".to_string() } else { s };
        (!s.contains('@') && !s.contains('$') && s.starts_with(|c: char| c.is_ascii_uppercase())).then_some(s)
    }

    fn call(&mut self, f: &str, args: &[&Ex]) -> String {
        if args.is_empty() {
            f.to_string()
        } else {
            let parts: Vec<String> = args.iter().map(|a| self.render_in(a)).collect();
            format!("{f}({})", parts.join(", "))
        }
    }
}

fn nat_literal(e: &Ex) -> Option<allium_kernel::Natural> {
    match &**e {
        E::Nat(n) => Some(n.clone()),
        E::Const(n, _) if n.as_str() == "Nat.zero" => Some(allium_kernel::Natural::ZERO),
        E::App(f, a) if core::const_name(f) == Some("Nat.succ") => nat_literal(a).map(|n| n.succ()),
        _ => None,
    }
}

/// A rendered type as a phrase: "a number", "a truth value", or "`Money(ccy(a))`".
pub(crate) fn shown_type(s: &str) -> String {
    match s {
        "@truth" => "a truth value".into(),
        "@type" => "a type".into(),
        "@number" => "a number".into(),
        "@unknown" => "of a type not yet known".into(),
        "@statement" => "a value the surface cannot show".into(),
        _ => format!("`{s}`"),
    }
}

impl TypeKind {
    pub(crate) fn _is_number(&self) -> bool {
        matches!(self, TypeKind::Number)
    }
}
