//! Finite probability (decided 2026-12-13: probabilistic fairness in scope; names provisional).
//!
//! Randomness is a choice the program makes, drawn from a distribution over a finite type. The
//! kernel definitions are the prelude's (`Distribution`, `Rat` and their operations); this module
//! elaborates the surface onto them:
//!
//! | surface | kernel |
//! |---|---|
//! | `Distribution(T)`, `List(T)` | `Distribution T`, `List T` |
//! | `[a, b, c]` (`$list`) | `List.snoc` from `List.nil` |
//! | `uniform(xs)` | `Distribution.uniform` (each position equally likely) |
//! | `bernoulli(p)` | `Distribution.bernoulli` |
//! | `do x <- d ... v end` (`$bind`, `$pure`) | `Distribution.bind`, `Distribution.pure` |
//! | `probability(d, x)` | `Distribution.probability` with a decision of equality |
//! | `a / b` of two numbers | `Rat.make a b` |
//! | `=`, `<=`, `<` where a side is a probability | `Rat.eq`, `Rat.le`, `Rat.lt` (equal as fractions) |
//! | a draw in an action (`$possible(d, x)`, from the composition) | `Drawn (probability d x)` |
//!
//! Equality on an enumeration (a sum whose alternatives carry nothing, `type Alphanumeric = d0 |
//! ... | z`) is decided by a definition generated here and checked by the kernel
//! ([`Elab::enum_decider`]), so a probability over one computes in the kernel with no axiom.
//! Other types use their `T.decide` world assumption, as everywhere else, and the kernel cannot
//! compute through it (the explorer can).

use crate::core::{self, Ex};
use crate::elab::Elab;
use crate::error::ElabError;
use crate::expr::Cx;
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;
use allium_surface::ast::*;
use allium_surface::printer;

type R<T> = Result<T, ElabError>;

/// The surface names this module reads (when the spec does not declare them itself).
pub(crate) const OPERATIONS: &[&str] = &["uniform", "bernoulli", "probability", "$list", "$bind", "$pure", "$possible"];

impl<'s> Elab<'s> {
    fn pe(&self, cx: &Cx, span: Span, msg: impl Into<String>) -> ElabError {
        ElabError::at(span, Some(&cx.decl), msg)
    }

    /// Is `x` one of this module's operations here?
    pub(crate) fn is_probability_op(&self, cx: &Cx, x: &str) -> bool {
        OPERATIONS.contains(&x) && (x.starts_with('$') || (self.is_unbound(cx, x) && self.definition(x).is_none()))
    }

    /// The `T` of `Distribution(T)`, if `ty` is one.
    pub(crate) fn distribution_of(&mut self, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        (core::const_name(&head) == Some("Distribution") && args.len() == 1).then(|| args[0].clone())
    }

    /// The `T` of `List(T)`, if `ty` is one.
    fn list_of(&mut self, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        let (head, args) = core::spine(&w);
        (core::const_name(&head) == Some("List") && args.len() == 1).then(|| args[0].clone())
    }

    fn is_rat(&mut self, ty: &Ex) -> bool {
        let w = self.core.whnf(&self.core.zonk(ty));
        core::const_name(&w) == Some("Rat")
    }

    fn is_nat(&mut self, ty: &Ex) -> bool {
        let w = self.core.whnf(&self.core.zonk(ty));
        core::const_name(&w) == Some("Nat")
    }

    /// A value read as a probability: a rational, or a number (`1`) taken as one.
    fn rational(&mut self, cx: &mut Cx, e: &Expr) -> R<Ex> {
        let (t, ty) = self.expr(cx, e)?;
        if self.is_rat(&ty) {
            return Ok(t);
        }
        if self.is_nat(&ty) {
            return Ok(core::app(core::cnst("Rat.of-nat"), t));
        }
        let shown = self.render(&ty);
        Err(self.pe(cx, e.span, format!("`{}` is {}, not a probability (a fraction `a / b` of whole numbers)", printer::expr(e), crate::expr::shown_type(&shown))))
    }

    /// A decision of equality for `ty`: generated for an enumeration, else its world assumption.
    fn equality_for(&mut self, cx: &Cx, ty: &Ex, span: Span) -> R<Ex> {
        let ty = self.core.zonk(ty);
        if let Some(d) = self.enum_decider(&ty) {
            return Ok(d);
        }
        let decl = cx.decl.clone();
        self.decide_axiom(&ty, span, &decl).ok_or_else(|| self.pe(cx, span, "cannot decide equality of these values"))
    }

    /// One of this module's operations applied to its arguments.
    pub(crate) fn probability_op(&mut self, cx: &mut Cx, e: &Expr, x: &str, args: &[&Expr]) -> R<(Ex, Ex)> {
        let dist = |t: &Ex| core::app(core::cnst("Distribution"), t.clone());
        match (x, args) {
            ("$list", items) => {
                let a = self.core.new_meta(core::type0(), "what the list holds");
                let mut l = core::app(core::cnst("List.nil"), a.clone());
                for it in items {
                    let (t, ty) = self.expr(cx, it)?;
                    let t = self.coerce(cx, t, &ty, &a, it.span, it)?;
                    l = core::apps(core::cnst("List.snoc"), [a.clone(), l, t]);
                }
                Ok((l, core::app(core::cnst("List"), a)))
            }
            ("uniform", [xs]) => {
                let (t, ty) = self.expr(cx, xs)?;
                let Some(a) = self.list_of(&ty) else {
                    let shown = self.render(&ty);
                    return Err(self.pe(cx, xs.span, format!("`uniform` takes a list (each position equally likely); `{}` is {}", printer::expr(xs), crate::expr::shown_type(&shown))));
                };
                if matches!(&xs.kind, ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "$list") && args.is_empty()) {
                    return Err(self.pe(cx, xs.span, "`uniform([])` is no distribution: an empty list gives every value probability zero, and the weights sum to zero, not one"));
                }
                Ok((core::apps(core::cnst("Distribution.uniform"), [a.clone(), t]), dist(&a)))
            }
            ("bernoulli", [p]) => {
                let p = self.rational(cx, p)?;
                Ok((core::app(core::cnst("Distribution.bernoulli"), p), dist(&core::cnst("Bool"))))
            }
            ("probability", [d, v]) => {
                let (dt, dty) = self.expr(cx, d)?;
                let Some(a) = self.distribution_of(&dty) else {
                    let shown = self.render(&dty);
                    return Err(self.pe(cx, d.span, format!(
                        "`probability(d, x)` takes a distribution first (`uniform(xs)`, `bernoulli(p)`, a `do` block); `{}` is {}",
                        printer::expr(d),
                        crate::expr::shown_type(&shown)
                    )));
                };
                let (vt, vty) = self.expr(cx, v)?;
                let vt = self.coerce(cx, vt, &vty, &a, v.span, v)?;
                let dec = self.equality_for(cx, &a, e.span)?;
                let a = self.core.zonk(&a);
                Ok((core::apps(core::cnst("Distribution.probability"), [a, dec, dt, vt]), core::cnst("Rat")))
            }
            ("probability", _) => Err(self.pe(cx, e.span, "`probability(d, x)`: the probability that a value drawn from the distribution `d` is `x`")),
            // A draw in an action (the composition writes it): possible, and weighted.
            ("$possible", [d, v]) => {
                let (p, _) = self.probability_op(cx, e, "probability", &[d, v])?;
                Ok((core::app(core::cnst("Drawn"), p), core::prop()))
            }
            ("$pure", [v]) => {
                let (t, ty) = self.expr(cx, v)?;
                // The last line of a `do` block that is itself a distribution is drawn from as it is.
                if self.distribution_of(&ty).is_some() {
                    return Ok((t, ty));
                }
                let ty = self.core.zonk(&ty);
                Ok((core::apps(core::cnst("Distribution.pure"), [ty.clone(), t]), dist(&ty)))
            }
            ("$bind", [d, arm]) => {
                let (dt, dty) = self.expr(cx, d)?;
                let Some(a) = self.distribution_of(&dty) else {
                    let shown = self.render(&dty);
                    return Err(self.pe(cx, d.span, format!("`x <- {}` in a `do` block draws from a distribution; it is {}", printer::expr(d), crate::expr::shown_type(&shown))));
                };
                let ExprKind::ArmFn { pattern, body } = &arm.kind else {
                    return Err(self.pe(cx, arm.span, "internal error: a `do` block's step without its name"));
                };
                let ExprKind::Name(name) = &pattern.kind else {
                    return Err(self.pe(cx, pattern.span, "a `do` block draws into a name: `x <- step`"));
                };
                let id = self.core.fresh_local(name, a.clone());
                cx.locals.push((name.clone(), id));
                let r = self.expr(cx, body);
                cx.locals.pop();
                let (bt, bty) = r?;
                let Some(b) = self.distribution_of(&bty) else {
                    return Err(self.pe(cx, body.span, "internal error: the rest of a `do` block is not a distribution"));
                };
                let (a, b) = (self.core.zonk(&a), self.core.zonk(&b));
                let f = self.core.lam(id, bt);
                Ok((core::apps(core::cnst("Distribution.bind"), [a, b.clone(), dt, f]), dist(&b)))
            }
            _ => Err(self.pe(cx, e.span, format!("`{x}` is written {}", match x {
                "uniform" => "`uniform(xs)`",
                "bernoulli" => "`bernoulli(p)`",
                _ => "as the working forms give it",
            }))),
        }
    }

    /// `a / b` of two whole numbers: the fraction (a probability, a rate).
    pub(crate) fn fraction(&mut self, cx: &mut Cx, l: &Expr, r: &Expr) -> R<(Ex, Ex)> {
        if matches!(&r.kind, ExprKind::Number(n) if n.trim_start_matches('0').is_empty()) {
            return Err(self.pe(cx, r.span, format!("`{} / {}`: a fraction over zero is no number", printer::expr(l), printer::expr(r))));
        }
        let (a, aty) = self.expr(cx, l)?;
        let (b, bty) = self.expr(cx, r)?;
        let nat = core::cnst("Nat");
        let a = self.coerce(cx, a, &aty, &nat, l.span, l)?;
        let b = self.coerce(cx, b, &bty, &nat, r.span, r)?;
        Ok((core::apps(core::cnst("Rat.make"), [a, b]), core::cnst("Rat")))
    }

    /// A comparison where either side is a probability: equal as fractions, or ordered.
    /// `None` where neither side is one (the caller elaborates it as usual).
    pub(crate) fn rational_comparison_applies(&self, l: &Expr, r: &Expr) -> bool {
        mentions_probability(l) || mentions_probability(r)
    }

    pub(crate) fn rational_comparison(&mut self, cx: &mut Cx, op: BinaryOp, l: &Expr, r: &Expr) -> Option<R<(Ex, Ex)>> {
        if !self.rational_comparison_applies(l, r) {
            return None;
        }
        let a = match self.rational(cx, l) {
            Ok(a) => a,
            Err(e) => return Some(Err(e)),
        };
        let b = match self.rational(cx, r) {
            Ok(b) => b,
            Err(e) => return Some(Err(e)),
        };
        let k = |n: &str, x: &Ex, y: &Ex| core::apps(core::cnst(n), [x.clone(), y.clone()]);
        let t = match op {
            BinaryOp::Eq => k("Rat.eq", &a, &b),
            BinaryOp::NotEq => core::app(core::cnst("Not"), k("Rat.eq", &a, &b)),
            BinaryOp::Le => k("Rat.le", &a, &b),
            BinaryOp::Lt => k("Rat.lt", &a, &b),
            BinaryOp::Ge => k("Rat.le", &b, &a),
            BinaryOp::Gt => k("Rat.lt", &b, &a),
            _ => return None,
        };
        Some(Ok((t, core::prop())))
    }

    /// For an enumeration (an inductive type with no parameters whose constructors carry
    /// nothing): a decision of equality defined by cases and checked by the kernel, so that
    /// probabilities over it compute with no axiom. Two definitions are added once per type:
    /// `T.index` (each constructor's position) and `T.decide-by-cases`. Two different
    /// constructors are told apart by their positions: an equation between them would make two
    /// different numbers equal (`Nat.ne-of-lt`).
    pub(crate) fn enum_decider(&mut self, ty: &Ex) -> Option<Ex> {
        let w = self.core.whnf(ty);
        let t = core::const_name(&w)?.to_string();
        let decide = format!("{t}.decide-by-cases");
        if self.core.env.get(&Name::new(&decide)).is_some() {
            return Some(core::cnst(&decide));
        }
        let Some(ConstantKind::Inductive(iv)) = self.core.env.get(&Name::new(&t)).map(|c| c.kind.clone()) else { return None };
        if iv.nparams != 0 || iv.nindices != 0 || iv.ctors.is_empty() || iv.ctors.len() > 64 {
            return None;
        }
        // Every constructor carries nothing.
        for c in &iv.ctors {
            match self.core.env.get(c).map(|k| k.kind.clone()) {
                Some(ConstantKind::Constructor { nfields: 0, .. }) => {}
                _ => return None,
            }
        }
        let ctors: Vec<Ex> = iv.ctors.iter().map(|c| core::cnst(c.as_str())).collect();
        let n = ctors.len();
        let tt = core::cnst(&t);
        let rec = format!("{t}.rec");
        let nat = core::cnst("Nat");
        let span = Span::default();
        // T.index
        let index = format!("{t}.index");
        let x = self.core.fresh_local("x", tt.clone());
        let m = self.core.fresh_local("_", tt.clone());
        let motive_nat = self.core.lam(m, nat.clone());
        let mut rargs = vec![motive_nat];
        rargs.extend((0..n).map(|i| core::nat(i as u64)));
        rargs.push(core::local(x));
        let index_value = self.core.lam(x, core::apps(core::cnst_l(&rec, 1), rargs));
        let arrow = {
            let a = self.core.fresh_local("_", tt.clone());
            self.core.pi(a, nat.clone())
        };
        if !self.add_def(span, "a decision of equality by cases (generated)", &index, &arrow, &index_value) {
            return None;
        }
        // T.decide-by-cases
        let eq = |a: &Ex, b: &Ex| core::apps(core::cnst("Eq"), [tt.clone(), a.clone(), b.clone()]);
        let dec = |p: Ex| core::app(core::cnst("Decision"), p);
        let x = self.core.fresh_local("x", tt.clone());
        let y = self.core.fresh_local("y", tt.clone());
        let mut cases = Vec::new();
        for (i, ci) in ctors.iter().enumerate() {
            let mut leaves = Vec::new();
            for (j, cj) in ctors.iter().enumerate() {
                let p = eq(ci, cj);
                if i == j {
                    leaves.push(core::apps(core::cnst("yes"), [p, core::apps(core::cnst("Eq.refl"), [tt.clone(), ci.clone()])]));
                    continue;
                }
                let h = self.core.fresh_local("h", p.clone());
                let z = self.core.fresh_local("z", tt.clone());
                let at = |e: Ex| core::app(core::cnst(&index), e);
                let pz = self.core.lam(z, core::apps(core::cnst("Eq"), [nat.clone(), core::nat(i as u64), at(core::local(z))]));
                let moved = core::apps(core::cnst("Eq.subst"), [tt.clone(), pz, ci.clone(), cj.clone(), core::local(h), core::apps(core::cnst("Eq.refl"), [nat.clone(), core::nat(i as u64)])]);
                let lemma = if i < j { "Nat.ne-of-lt" } else { "Nat.ne-of-gt" };
                let refute = core::apps(core::cnst(lemma), [core::nat(i as u64), core::nat(j as u64), core::cnst("True.intro"), moved]);
                leaves.push(core::apps(core::cnst("no"), [p, self.core.lam(h, refute)]));
            }
            let yy = self.core.fresh_local("y", tt.clone());
            let inner_motive = self.core.lam(yy, dec(eq(ci, &core::local(yy))));
            let mut args = vec![inner_motive];
            args.extend(leaves);
            args.push(core::local(y));
            cases.push(core::apps(core::cnst_l(&rec, 1), args));
        }
        let xx = self.core.fresh_local("x", tt.clone());
        let outer_motive = self.core.lam(xx, dec(eq(&core::local(xx), &core::local(y))));
        let mut args = vec![outer_motive];
        args.extend(cases);
        args.push(core::local(x));
        let value = self.core.lams(&[x, y], core::apps(core::cnst_l(&rec, 1), args));
        let ty = core::app(core::cnst("Decider"), tt.clone());
        if !self.add_def(span, "a decision of equality by cases (generated)", &decide, &ty, &value) {
            return None;
        }
        Some(core::cnst(&decide))
    }
}

/// Does `e` mention a probability (so a comparison with it is between fractions)?
fn mentions_probability(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Div, .. } => true,
        ExprKind::Apply { function, .. } if matches!(&function.kind, ExprKind::Name(n) if n == "probability") => true,
        _ => e.children().into_iter().any(mentions_probability),
    }
}
