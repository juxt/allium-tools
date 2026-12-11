//! Logs: what a composition keeps of them, and the provisional claim forms over their contents.
//!
//! A log's contents are its history of appends, which an observer can see (PRIN-9). The
//! composition ([`crate::compose::call`]) keeps each log's contents, and each process's messages
//! not yet sent, as sequence-valued state, written with internal names no spec can write:
//!
//! * the type `$List(E)`, a sequence of `E` (the prelude's `List`);
//! * `$nil`, `$snoc(l, x)` (`l` with `x` added at the end), `$tail(l)`, `$first(l)` (a maybe).
//!
//! The claim forms (PROVISIONAL, for the authority; allium-rnd
//! frontier/increments/provisional-names.md) are elaborated over such a sequence:
//!
//! * `x in log` and `x in log before y`: `List.mem`, over `List.before` for the prefix;
//! * `every pattern in log. P`, `some pattern in log. P`: `List.all` and `List.any` of the
//!   pattern's match;
//! * `sum(v for each [distinct] pattern in log [before y] [where c])`: `List.sum` (or
//!   `List.sum-distinct`) of `v` where the entry matches and `c` holds, and zero elsewhere.
//!
//! A pattern is a constructor applied to sub-patterns. A name not yet bound binds the field it
//! stands at; a bound name or any other expression must equal it. A match compiles to the sum's
//! recursor, so the explorer runs it as it runs every other definition.

use crate::core::{self, Ex, E};
use crate::elab::Elab;
use crate::error::ElabError;
use crate::expr::Cx;
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;
use allium_surface::ast::*;
use allium_surface::printer;

type R<T> = Result<T, ElabError>;

/// What continues a pattern's match once a field is matched: the body, under the equations and
/// fixed fields gathered so far.
type Continue<'e, 's> = dyn FnMut(&mut Elab<'s>, &mut Cx, &mut Vec<Ex>, &mut Vec<(u32, Ex)>) -> R<Ex> + 'e;

/// What a pattern's match builds at each entry.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// A truth value: where the entry matches, the constraints imply the body; elsewhere true.
    Every,
    /// A truth value: the entry matches, meets the constraints, and the body holds.
    Some,
    /// A number: the value where the entry matches and meets the constraints; elsewhere zero.
    Sum,
}

impl<'s> Elab<'s> {
    fn le(&self, cx: &Cx, span: Span, msg: impl Into<String>) -> ElabError {
        ElabError::at(span, Some(&cx.decl), msg)
    }

    /// `$List(E)`: the sequence type, for a log's contents.
    pub(crate) fn sequence_type(&mut self, cx: &mut Cx, t: &TypeExpr) -> Result<Ex, ()> {
        let [Expr { kind: ExprKind::Name(entry), span }] = t.args.as_slice() else {
            let decl = cx.decl.clone();
            self.err(t.span, &decl, "internal error: a sequence type names one entry type");
            return Err(());
        };
        let et = self.type_expr(cx, &TypeExpr::named(allium_surface::ast::Name { text: entry.clone(), span: *span }))?;
        Ok(core::app(core::cnst("List"), et))
    }

    /// The entry type of a sequence type, if it is one.
    fn entry_of(&mut self, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        (core::const_name(&head) == Some("List") && args.len() == 1).then(|| args[0].clone())
    }

    /// The internal operations on sequences: `$nil`, `$snoc(l, x)`, `$tail(l)`, `$first(l)`.
    pub(crate) fn sequence_op(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> R<(Ex, Ex)> {
        match (x, args) {
            ("$nil", []) => {
                let a = self.core.new_meta(core::type0(), "what an empty sequence holds");
                Ok((core::app(core::cnst("List.nil"), a.clone()), core::app(core::cnst("List"), a)))
            }
            ("$snoc", [l, v]) => {
                let (lt, lty) = self.expr(cx, l)?;
                let a = self.entry_of(&lty).ok_or_else(|| self.le(cx, l.span, "internal error: `$snoc` of something that is not a sequence"))?;
                let (vt, vty) = self.expr(cx, v)?;
                let vt = self.coerce(cx, vt, &vty, &a, v.span, v)?;
                Ok((core::apps(core::cnst("List.snoc"), [a, lt, vt]), lty))
            }
            ("$tail", [l]) => {
                let (lt, lty) = self.expr(cx, l)?;
                let a = self.entry_of(&lty).ok_or_else(|| self.le(cx, l.span, "internal error: `$tail` of something that is not a sequence"))?;
                Ok((core::apps(core::cnst("List.tail"), [a, lt]), lty))
            }
            ("$first", [l]) => {
                let (lt, lty) = self.expr(cx, l)?;
                let a = self.entry_of(&lty).ok_or_else(|| self.le(cx, l.span, "internal error: `$first` of something that is not a sequence"))?;
                Ok((core::apps(core::cnst("List.first"), [a.clone(), lt]), core::app(core::cnst("Maybe"), a)))
            }
            _ => Err(self.le(cx, e.span, format!("internal error: unknown sequence operation `{x}`"))),
        }
    }

    /// A log and the prefix `before y`: the sequence term and its entry type.
    fn log_prefix(&mut self, cx: &mut Cx, log: &Expr, before: Option<&Expr>) -> R<(Ex, Ex)> {
        let (lt, lty) = self.expr(cx, log)?;
        let Some(entry) = self.entry_of(&lty) else {
            return Err(self.le(cx, log.span, format!("`{}` is not a log", printer::expr(log))));
        };
        let Some(y) = before else { return Ok((lt, entry)) };
        let (yt, yty) = self.expr(cx, y)?;
        let yt = self.coerce(cx, yt, &yty, &entry, y.span, y).map_err(|_| {
            self.le(cx, y.span, format!("`before {}`: it is not a message of `{}`", printer::expr(y), printer::expr(log)))
        })?;
        let dec = self.decider(cx, &entry, y.span)?;
        Ok((core::apps(core::cnst("List.before"), [entry.clone(), dec, yt, lt]), entry))
    }

    /// A decision of equality for a type: its `T.decide` (a world assumption, reported).
    fn decider(&mut self, cx: &Cx, ty: &Ex, span: Span) -> R<Ex> {
        let decl = cx.decl.clone();
        self.decide_axiom(ty, span, &decl).ok_or_else(|| self.le(cx, span, "cannot decide equality of these values"))
    }

    /// PROVISIONAL `x in log [before y]`.
    pub(crate) fn log_in(&mut self, cx: &mut Cx, item: &Expr, log: &Expr, before: Option<&Expr>) -> R<(Ex, Ex)> {
        let (seq, entry) = self.log_prefix(cx, log, before)?;
        let (xt, xty) = self.expr(cx, item)?;
        let xt = self.coerce(cx, xt, &xty, &entry, item.span, item).map_err(|_| {
            self.le(cx, item.span, format!("`{}` is not a message `{}` carries", printer::expr(item), printer::expr(log)))
        })?;
        Ok((core::apps(core::cnst("List.mem"), [entry, xt, seq]), core::prop()))
    }

    /// PROVISIONAL `every pattern in log [before y]. body` (and `some`, `no`).
    pub(crate) fn log_quantified(&mut self, cx: &mut Cx, q: Quantifier, pattern: &Expr, log: &Expr, before: Option<&Expr>, body: &Expr) -> R<(Ex, Ex)> {
        let (seq, entry) = self.log_prefix(cx, log, before)?;
        let mode = if q == Quantifier::Every { Mode::Every } else { Mode::Some };
        let e = self.core.fresh_local("entry", entry.clone());
        let mark = cx.locals.len();
        let mut leaf = |this: &mut Elab<'s>, cx: &mut Cx| this.truth(cx, body);
        let m = self.pattern_match(cx, core::local(e), entry.clone(), pattern, mode, &mut Vec::new(), &mut leaf);
        cx.locals.truncate(mark);
        let pred = self.core.lam(e, m?);
        let t = match q {
            Quantifier::Every => core::apps(core::cnst("List.all"), [entry, pred, seq]),
            Quantifier::Some => core::apps(core::cnst("List.any"), [entry, pred, seq]),
            Quantifier::No => core::app(core::cnst("Not"), core::apps(core::cnst("List.any"), [entry, pred, seq])),
        };
        Ok((t, core::prop()))
    }

    /// PROVISIONAL `sum(value for each [distinct] pattern in log [before y] [where c])`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn log_sum(
        &mut self,
        cx: &mut Cx,
        e: &Expr,
        value: &Expr,
        distinct: bool,
        pattern: &Expr,
        log: &Expr,
        before: Option<&Expr>,
        filter: Option<&Expr>,
    ) -> R<(Ex, Ex)> {
        let (seq, entry) = self.log_prefix(cx, log, before)?;
        let en = self.core.fresh_local("entry", entry.clone());
        let mark = cx.locals.len();
        // The value's type, as found at the leaf, and the fields the pattern fixes to a value.
        let mut value_ty: Option<Ex> = None;
        let mut fixed: Vec<(u32, Ex)> = Vec::new();
        let mut pattern_locals: Vec<u32> = Vec::new();
        let mut leaf = |this: &mut Elab<'s>, cx: &mut Cx| -> R<Ex> {
            pattern_locals = cx.locals[mark..].iter().map(|(_, id)| *id).collect();
            let (v, vty) = this.expr(cx, value)?;
            let n = match this.dim_parts(&vty) {
                Some((k, ix)) => core::apps(core::cnst(&format!("{k}.value")), [ix, v]),
                None => this.coerce(cx, v, &vty, &core::cnst("Nat"), value.span, value).map_err(|_| {
                    this.le(cx, value.span, format!("`sum` adds up numbers or money; `{}` is neither", printer::expr(value)))
                })?,
            };
            value_ty = Some(vty);
            match filter {
                None => Ok(n),
                Some(f) => {
                    let p = this.truth(cx, f)?;
                    this.select(cx, &p, n, core::nat(0), f.span)
                }
            }
        };
        let m = self.pattern_match_fixed(cx, core::local(en), entry.clone(), pattern, Mode::Sum, &mut Vec::new(), &mut fixed, &mut leaf);
        cx.locals.truncate(mark);
        let m = m?;
        let f = self.core.lam(en, m);
        let total = if distinct {
            let dec = self.decider(cx, &entry, e.span)?;
            core::apps(core::cnst("List.sum-distinct"), [entry, dec, f, seq])
        } else {
            core::apps(core::cnst("List.sum"), [entry, f, seq])
        };
        // The result is money where the value is, at the index the pattern fixes.
        let vty = value_ty.unwrap_or_else(|| core::cnst("Nat"));
        let map = fixed.into_iter().collect();
        let vty = self.core.replace_locals(&self.core.zonk(&vty), &map);
        if let Some((k, ix)) = self.dim_parts(&vty) {
            if pattern_locals.iter().any(|id| crate::behaviour::mentions(&ix, *id)) {
                return Err(self.le(
                    cx,
                    value.span,
                    format!("`{}` is money in a currency the pattern does not fix; fix the field its currency depends on", printer::expr(value)),
                ));
            }
            return Ok((core::apps(core::cnst(&format!("{k}.of")), [ix, total]), vty));
        }
        Ok((total, core::cnst("Nat")))
    }

    /// The dimension constant and index of a dimension type.
    fn dim_parts(&mut self, ty: &Ex) -> Option<(String, Ex)> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        let n = core::const_name(&head)?;
        let d = self.dims.iter().find(|d| d.kname == n)?;
        (args.len() == 1).then(|| (d.kname.clone(), args[0].clone()))
    }

    /// `if p then x else y`, for a number: `p` built from equations of decidable values with
    /// `and`, `or` and `not`.
    fn select(&mut self, cx: &Cx, p: &Ex, x: Ex, y: Ex, span: Span) -> R<Ex> {
        let p = self.core.zonk(p);
        let (head, args) = core::spine(&p);
        match (core::const_name(&head), args.as_slice()) {
            (Some("True"), []) => Ok(x),
            (Some("False"), []) => Ok(y),
            (Some("Not"), [q]) => self.select(cx, q, y, x, span),
            (Some("And"), [a, b]) => {
                let inner = self.select(cx, b, x, y.clone(), span)?;
                self.select(cx, a, inner, y, span)
            }
            (Some("Or"), [a, b]) => {
                let inner = self.select(cx, b, x.clone(), y, span)?;
                self.select(cx, a, x, inner, span)
            }
            (Some("Eq"), [ty, a, b]) => {
                let dec = self.decider(cx, ty, span)?;
                let d = self.core.fresh_local("_", core::app(core::cnst("Decision"), p.clone()));
                let motive = self.core.lam(d, core::cnst("Nat"));
                let h = self.core.fresh_local("same", p.clone());
                let yes = self.core.lam(h, x);
                let n = self.core.fresh_local("other", core::app(core::cnst("Not"), p.clone()));
                let no = self.core.lam(n, y);
                Ok(core::apps(core::cnst_l("Decision.rec", 1), [p.clone(), motive, yes, no, core::apps(dec, [a.clone(), b.clone()])]))
            }
            _ => Err(self.le(cx, span, "a condition in `sum` must be built from equations (`=`, `<>`) with `and`, `or` and `not`")),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn pattern_match(
        &mut self,
        cx: &mut Cx,
        v: Ex,
        vty: Ex,
        pat: &Expr,
        mode: Mode,
        constraints: &mut Vec<Ex>,
        leaf: &mut dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex>,
    ) -> R<Ex> {
        self.pattern_match_fixed(cx, v, vty, pat, mode, constraints, &mut Vec::new(), leaf)
    }

    /// Match `v : vty` against `pat`. Where it matches, `leaf` builds the body with the
    /// pattern's names bound; `constraints` collects the equations bound names and expressions
    /// impose, and `fixed` the fields they fix to a value.
    #[allow(clippy::too_many_arguments)]
    fn pattern_match_fixed(
        &mut self,
        cx: &mut Cx,
        v: Ex,
        vty: Ex,
        pat: &Expr,
        mode: Mode,
        constraints: &mut Vec<Ex>,
        fixed: &mut Vec<(u32, Ex)>,
        leaf: &mut dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex>,
    ) -> R<Ex> {
        let (head, args): (&str, Vec<&Expr>) = match &pat.kind {
            ExprKind::Name(n) => (n.as_str(), Vec::new()),
            ExprKind::Apply { function, args } => match &function.kind {
                ExprKind::Name(n) => (n.as_str(), args.iter().map(|a| &a.value).collect()),
                _ => return Err(self.le(cx, pat.span, format!("`{}` is not a pattern", printer::expr(pat)))),
            },
            _ => return self.constrained(cx, v, vty, pat, mode, constraints, fixed, leaf),
        };
        // A name not yet bound binds the value here.
        if args.is_empty() && self.is_unbound(cx, head) {
            let E::Local(id) = &*v else {
                return Err(self.le(cx, pat.span, "internal error: a pattern name binds a value that is not a field"));
            };
            cx.locals.push((head.to_string(), *id));
            return self.finish_leaf(cx, mode, constraints, leaf);
        }
        // A constructor with fields, a maybe's `some`, or a generated kind of message: take the
        // value apart. A constructor with no fields, a bound name or any other expression: an
        // equation.
        let sum = if head == "some" {
            Some(("Maybe".to_string(), "Maybe.some".to_string()))
        } else if args.is_empty() {
            None
        } else {
            self.ctors.get(head).map(|c| (self.k(&c.sum), c.kname.clone()))
        };
        let Some((ind, ctor)) = sum else {
            return self.constrained(cx, v, vty, pat, mode, constraints, fixed, leaf);
        };
        let ind_name = Name::new(&ind);
        let Some(ConstantKind::Inductive(iv)) = self.core.env.get(&ind_name).map(|c| c.kind.clone()) else {
            return Err(self.le(cx, pat.span, format!("internal error: `{ind}` is not a sum")));
        };
        // The value's type must be the sum's (with its parameters, for a maybe).
        let wty = self.core.whnf(&vty);
        let (vhead, params) = core::spine(&wty);
        if core::const_name(&vhead) != Some(ind.as_str()) || params.len() != iv.nparams {
            let shown = self.render(&vty);
            return Err(self.le(cx, pat.span, format!("the pattern `{}` cannot match a value of type {shown}", printer::expr(pat))));
        }
        let result_ty = if mode == Mode::Sum { core::cnst("Nat") } else { core::prop() };
        let default = match mode {
            Mode::Every => core::cnst("True"),
            Mode::Some => core::cnst("False"),
            Mode::Sum => core::nat(0),
        };
        let any = self.core.fresh_local("_", vty.clone());
        let motive = self.core.lam(any, result_ty);
        let mut rec = core::apps(core::cnst_l(&format!("{ind}.rec"), 1), params.iter().cloned());
        rec = core::app(rec, motive);
        for c in iv.ctors.iter() {
            let mut cty = self.core.infer(&core::apps(core::cnst(c.as_str()), params.iter().cloned())).map_err(|m| self.le(cx, pat.span, m))?;
            let mut fields = Vec::new();
            while let E::Pi(y, dom, cod) = &*cty.clone() {
                let f = self.core.fresh_local(&self.core.local_info(*y).name.clone(), dom.clone());
                cty = self.core.subst(cod, *y, &core::local(f));
                fields.push(f);
            }
            let body = if c.as_str() == ctor {
                if fields.len() != args.len() {
                    return Err(self.le(cx, pat.span, format!("`{head}` carries {} value(s), found {}", fields.len(), args.len())));
                }
                let mark = cx.locals.len();
                let ncons = constraints.len();
                let r = self.fields_match(cx, &fields, &args, mode, constraints, fixed, leaf);
                cx.locals.truncate(mark);
                constraints.truncate(ncons);
                r?
            } else {
                default.clone()
            };
            rec = core::app(rec, self.core.lams(&fields, body));
        }
        Ok(core::app(rec, v))
    }

    #[allow(clippy::too_many_arguments)]
    fn fields_match(
        &mut self,
        cx: &mut Cx,
        fields: &[u32],
        args: &[&Expr],
        mode: Mode,
        constraints: &mut Vec<Ex>,
        fixed: &mut Vec<(u32, Ex)>,
        leaf: &mut dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex>,
    ) -> R<Ex> {
        let Some((f, rest_f)) = fields.split_first() else {
            return self.finish_leaf(cx, mode, constraints, leaf);
        };
        let (a, rest_a) = args.split_first().unwrap();
        let fty = self.core.local_info(*f).ty.clone();
        self.field_then(cx, *f, fty, a, mode, constraints, fixed, &mut |this, cx, constraints, fixed| {
            this.fields_match(cx, rest_f, rest_a, mode, constraints, fixed, leaf)
        })
    }

    /// Match one field, then continue with `k` in the scope its pattern binds.
    #[allow(clippy::too_many_arguments)]
    fn field_then(
        &mut self,
        cx: &mut Cx,
        f: u32,
        fty: Ex,
        pat: &Expr,
        mode: Mode,
        constraints: &mut Vec<Ex>,
        fixed: &mut Vec<(u32, Ex)>,
        k: &mut Continue<'_, 's>,
    ) -> R<Ex> {
        match &pat.kind {
            // A name not yet bound: the field itself.
            ExprKind::Name(n) if self.is_unbound(cx, n) => {
                cx.locals.push((n.clone(), f));
                k(self, cx, constraints, fixed)
            }
            // A nested constructor with fields: take the field apart, and continue inside.
            ExprKind::Apply { function, .. }
                if matches!(&function.kind, ExprKind::Name(c) if c == "some" || self.ctors.contains_key(c.as_str())) =>
            {
                let mut cs_snapshot = constraints.clone();
                let mut fx_snapshot = fixed.clone();
                let mut leaf = |this: &mut Elab<'s>, cx: &mut Cx| -> R<Ex> {
                    // The nested match's own equations were already folded in by `finish_leaf`
                    // of the nested call; continue with the outer ones.
                    k(this, cx, &mut cs_snapshot, &mut fx_snapshot)
                };
                self.pattern_match_fixed(cx, core::local(f), fty, pat, mode, &mut Vec::new(), fixed, &mut leaf)
            }
            // Anything else: the field must equal it.
            _ => {
                let (v, vty) = self.expr(cx, pat)?;
                let v = self.coerce(cx, v, &vty, &fty, pat.span, pat)?;
                constraints.push(core::apps(core::cnst("Eq"), [fty, core::local(f), v.clone()]));
                fixed.push((f, v));
                k(self, cx, constraints, fixed)
            }
        }
    }

    /// The whole value must equal the pattern (a constructor with no fields, a bound name, an
    /// expression).
    #[allow(clippy::too_many_arguments)]
    fn constrained(
        &mut self,
        cx: &mut Cx,
        v: Ex,
        vty: Ex,
        pat: &Expr,
        mode: Mode,
        constraints: &mut Vec<Ex>,
        _fixed: &mut Vec<(u32, Ex)>,
        leaf: &mut dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex>,
    ) -> R<Ex> {
        let (p, pty) = self.expr(cx, pat)?;
        let p = self.coerce(cx, p, &pty, &vty, pat.span, pat)?;
        constraints.push(core::apps(core::cnst("Eq"), [vty, v, p]));
        let r = self.finish_leaf(cx, mode, constraints, leaf);
        constraints.pop();
        r
    }

    /// The body where the entry matched: the leaf, under the constraints.
    fn finish_leaf(&mut self, cx: &mut Cx, mode: Mode, constraints: &[Ex], leaf: &mut dyn FnMut(&mut Elab<'s>, &mut Cx) -> R<Ex>) -> R<Ex> {
        let body = leaf(self, cx)?;
        Ok(match mode {
            Mode::Every => constraints.iter().rev().fold(body, |b, c| self.core.arrow(c.clone(), b)),
            Mode::Some => constraints.iter().rev().fold(body, |b, c| core::apps(core::cnst("And"), [c.clone(), b])),
            Mode::Sum => {
                let mut b = body;
                for c in constraints.iter().rev() {
                    b = self.select(cx, c, b, core::nat(0), Span::default())?;
                }
                b
            }
        })
    }
}

