//! The behaviour: state, the `requires` contract, actions, hazards, the deployment and claims.
//!
//! Everything here is elaborated against stand-ins for the state record and its projections
//! (locals), because the record's field types are only fully known once every use has been
//! elaborated (the type of message `source` delivers is learnt from `delivered(t)` and
//! `key(t)`). [`crate::assemble`] then declares the record and swaps the stand-ins for the
//! generated constants.

use crate::core::{self, Ex};
use crate::elab::{Elab, NoteKind, StateInfo, StateKind};
use crate::expr::Cx;
use allium_surface::ast::*;
use allium_surface::printer;

/// Where an environment step comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The component's own action.
    Action,
    /// The behaviour a `requires` contract gives the environment (`deliver`).
    Contract { boundary: String, contract: String },
    /// A hazard raised by binding a boundary to a provider in `deploy`.
    Raised { binding: String },
    /// A hazard the spec declares.
    Hazard,
}

/// An action, or a step of the environment: a guarded transition from a state `s` to the
/// state given by `fields` (one new value per state component, in declaration order).
#[derive(Clone, Debug)]
pub struct Transition {
    pub name: String,
    pub origin: Origin,
    pub span: Span,
    pub cfg: u32,
    /// The parameters that name the step (`apply t`).
    pub params: Vec<u32>,
    /// Values the step chooses that do not name it: pattern variables, unconstrained
    /// measures, what a hazard keeps.
    pub hidden: Vec<u32>,
    pub s: u32,
    /// The guard conditions, as locals holding their proofs.
    pub hyps: Vec<u32>,
    pub fields: Vec<Ex>,
    /// How the step reads in the spec: `apply(t)`.
    pub signature: String,
    pub guard_text: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimRole {
    Rely,
    Guarantee,
}

#[derive(Clone, Debug)]
pub struct ClaimInfo {
    pub name: String,
    pub role: ClaimRole,
    pub span: Span,
    pub cfg: u32,
    pub s: u32,
    pub body: Ex,
    pub text: String,
    pub by: Vec<String>,
    pub tolerates: Vec<String>,
    pub assuming: Vec<Ex>,
    pub assuming_text: Vec<String>,
}

/// The hazard a provider raises when a boundary is bound to it.
pub(crate) struct ProviderInfo {
    pub hazard: &'static str,
}

pub(crate) fn provider(name: &str) -> Option<ProviderInfo> {
    match name {
        // At-least-once delivery: a delivered message may arrive again.
        "Kafka" => Some(ProviderInfo { hazard: "redelivery" }),
        _ => None,
    }
}

impl<'s> Elab<'s> {
    pub(crate) fn new_state_cx(&mut self, decl: &str) -> Cx {
        let mut cx = Cx::new(decl);
        cx.cfg = Some(self.cfg_local);
        cx.state = Some(self.core.fresh_local("s", core::local(self.state_stub)));
        cx
    }

    #[allow(clippy::too_many_arguments)]
    fn add_state(
        &mut self,
        name: &str,
        params: Vec<u32>,
        result: Ex,
        kind: StateKind,
        span: Span,
        from: Option<String>,
        internal: bool,
    ) {
        let field_ty = self.core.pis(&params, result.clone());
        let stub_ty = self.core.arrow(core::local(self.state_stub), field_ty);
        let stub = self.core.fresh_local(name, stub_ty);
        self.stubs.insert(stub);
        self.states.push(StateInfo {
            name: name.to_string(),
            params,
            result,
            kind,
            stub,
            span,
            from,
            internal,
        });
    }

    pub(crate) fn elaborate_state(&mut self) {
        for m in self.members() {
            match m {
                Member::Requires(r) => self.requires(r),
                Member::State(st) => self.state_decl(st),
                _ => {}
            }
        }
    }

    fn requires(&mut self, r: &Requires) {
        let decl = format!("requires `{}`", r.name.text);
        if r.contract.name.text != "MessageSource" || !r.contract.args.is_empty() {
            self.err(
                r.contract.span,
                &decl,
                format!(
                    "unknown contract `{}` (the library knows `MessageSource`)",
                    printer::type_expr(&r.contract)
                ),
            );
            return;
        }
        if !self.claim_name(&r.name, &decl) {
            return;
        }
        // The contract: messages reach the component as `delivered(m)`. The type of message is
        // learnt from how the spec uses `delivered`.
        let msg = self.core.new_meta(
            core::type0(),
            &format!("what `{}` delivers (nothing uses `delivered`)", r.name.text),
        );
        let m = self.core.fresh_local("m", msg.clone());
        self.add_state(
            "delivered",
            vec![m],
            core::prop(),
            StateKind::Predicate,
            r.span,
            Some(r.name.text.clone()),
            false,
        );
        // The contract's own record of what it has delivered, so that it delivers each message
        // once. Its name has a `.`, which the surface cannot write: the spec cannot refer to it.
        let m2 = self.core.fresh_local("m", msg);
        self.add_state(
            &format!("{}.{HISTORY}", r.name.text),
            vec![m2],
            core::prop(),
            StateKind::Predicate,
            r.span,
            Some(r.name.text.clone()),
            true,
        );
        self.note(
            NoteKind::Assumed,
            r.span,
            format!(
                "`{}` (a `MessageSource`) provides `delivered(m)`: m has reached the component and waits there \
                 until the component takes it (`not delivered(m)`). It delivers each message once, keeping its \
                 own record of what it has delivered (not visible to the spec)",
                r.name.text
            ),
        );
    }

    fn state_decl(&mut self, st: &State) {
        let decl = format!("state `{}`", st.name.text);
        if !self.claim_name(&st.name, &decl) {
            return;
        }
        let mut cx = Cx::new(&decl);
        let mut ids = Vec::new();
        for p in st.params.iter().flatten() {
            let Some(t) = &p.ty else {
                self.err(p.name.span, &decl, format!("the parameter `{}` needs a type", p.name.text));
                return;
            };
            let Ok(t) = self.type_expr(&mut cx, t) else { return };
            let id = self.core.fresh_local(&p.name.text, t);
            cx.locals.push((p.name.text.clone(), id));
            ids.push(id);
        }
        let (result, kind) = match &st.result {
            None => (core::prop(), StateKind::Predicate),
            Some(t) => {
                let Ok(r) = self.type_expr(&mut cx, t) else { return };
                let kind = if core::const_name(&r) == Some("Nat") {
                    StateKind::Number
                } else {
                    StateKind::Other
                };
                (r, kind)
            }
        };
        self.add_state(&st.name.text, ids, result, kind, st.span, None, false);
    }

    // ---- Actions ------------------------------------------------------------------------

    pub(crate) fn elaborate_actions(&mut self) -> Vec<Transition> {
        let mut out = Vec::new();
        for m in self.members() {
            if let Member::Action(a) = m {
                if let Some(t) = self.action(a) {
                    out.push(t);
                }
            }
        }
        out
    }

    fn action(&mut self, a: &Action) -> Option<Transition> {
        let decl = format!("action `{}`", a.name.text);
        if !self.claim_name(&a.name, &decl) {
            return None;
        }
        let mut cx = self.new_state_cx(&decl);
        let mut params = Vec::new();
        for p in &a.params {
            let ty = match &p.ty {
                Some(t) => self.type_expr(&mut cx, t).ok()?,
                None => self.core.new_meta(
                    core::type0(),
                    &format!("the type of parameter `{}` (nothing in the action fixes it)", p.name.text),
                ),
            };
            let id = self.core.fresh_local(&p.name.text, ty);
            cx.locals.push((p.name.text.clone(), id));
            params.push(id);
        }
        // The guard: each condition becomes a hypothesis the effects may use.
        cx.patterns = true;
        let mut ok = true;
        for (i, g) in a.guard.iter().enumerate() {
            match self.truth(&mut cx, g) {
                Ok(p) => {
                    let h = self.core.fresh_local(&format!("when{}", i + 1), p);
                    cx.hyps.push(h);
                }
                Err(e) => {
                    self.errors.push(e);
                    ok = false;
                }
            }
        }
        cx.patterns = false;
        if !ok {
            return None;
        }
        let fields = self.effects(&mut cx, &a.effects, a.span)?;
        Some(Transition {
            name: a.name.text.clone(),
            origin: Origin::Action,
            span: a.span,
            cfg: cx.cfg.unwrap(),
            params,
            hidden: cx.hidden.clone(),
            s: cx.state.unwrap(),
            hyps: cx.hyps.clone(),
            fields,
            signature: format!(
                "{}({})",
                a.name.text,
                a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>().join(", ")
            ),
            guard_text: a.guard.iter().map(printer::expr).collect(),
        })
    }

    /// The new value of every state component after the effects, all evaluated in the state
    /// before the step.
    fn effects(&mut self, cx: &mut Cx, effects: &[Effect], span: Span) -> Option<Vec<Ex>> {
        let s = cx.state.unwrap();
        let mut fields: Vec<Ex> = self
            .states
            .iter()
            .map(|st| core::app(core::local(st.stub), core::local(s)))
            .collect();
        let mut writes: Vec<Vec<String>> = vec![Vec::new(); self.states.len()];
        let mut written: Vec<Vec<Vec<Ex>>> = vec![Vec::new(); self.states.len()];
        let mut ok = true;
        for eff in effects {
            let (target, value, truth) = match eff {
                Effect::Becomes { target, value } => (target, Some(value), true),
                Effect::Bare(e) => match &e.kind {
                    ExprKind::Not(inner) => (&**inner, None, false),
                    _ => (e, None, true),
                },
            };
            let (name, args): (&str, Vec<&Expr>) = match &target.kind {
                ExprKind::Name(n) => (n, Vec::new()),
                ExprKind::Apply { function, args } => match &function.kind {
                    ExprKind::Name(n) => (n, args.iter().map(|a| &a.value).collect()),
                    _ => ("", Vec::new()),
                },
                _ => ("", Vec::new()),
            };
            let Some(i) = self.states.iter().position(|st| st.name == name) else {
                self.err(
                    target.span,
                    &cx.decl,
                    format!("`{}` is not state, so it cannot change", printer::expr(target)),
                );
                ok = false;
                continue;
            };
            let st = self.states[i].clone();
            // The component may take a delivered message (`not delivered(t)`), nothing more.
            if let Some(owner) = &st.from {
                if value.is_some() || truth || st.internal {
                    self.err(
                        target.span,
                        &cx.decl,
                        format!(
                            "`{}` belongs to `{owner}`; the component can only take a message from it (`not {}`)",
                            st.name,
                            printer::expr(target)
                        ),
                    );
                    ok = false;
                    continue;
                }
            }
            if args.len() != st.params.len() {
                self.err(
                    target.span,
                    &cx.decl,
                    format!("`{}` takes {} argument(s)", st.name, st.params.len()),
                );
                ok = false;
                continue;
            }
            let mut argv = Vec::new();
            let mut result = st.result.clone();
            for (a, p) in args.iter().zip(&st.params) {
                let r = self.expr(cx, a).and_then(|(v, vty)| {
                    let pty = self.core.local_info(*p).ty.clone();
                    self.coerce(cx, v, &vty, &pty, a.span, a)
                });
                match r {
                    Ok(v) => {
                        result = self.core.subst(&result, *p, &v);
                        argv.push(v);
                    }
                    Err(e) => {
                        self.errors.push(e);
                        ok = false;
                    }
                }
            }
            if argv.len() != args.len() {
                continue;
            }
            let new = match value {
                Some(v) => {
                    let r = self.expr(cx, v).and_then(|(val, vty)| {
                        self.coerce(cx, val, &vty, &result, v.span, v)
                    });
                    match r {
                        Ok(x) => Update::Value(x),
                        Err(e) => {
                            self.errors.push(e);
                            ok = false;
                            continue;
                        }
                    }
                }
                None => {
                    if st.kind != StateKind::Predicate {
                        self.err(
                            target.span,
                            &cx.decl,
                            format!(
                                "`{}` is not a truth value; write `{} becomes ...`",
                                st.name,
                                printer::expr(target)
                            ),
                        );
                        ok = false;
                        continue;
                    }
                    Update::Truth(truth)
                }
            };
            writes[i].push(printer::expr(target));
            written[i].push(argv.clone());
            match self.update(&st, &fields[i], &argv, new, target.span, &cx.decl) {
                Some(f) => fields[i] = f,
                None => ok = false,
            }
        }
        for (i, w) in writes.iter().enumerate() {
            if w.len() > 1 {
                let shown: Vec<String> = w.iter().map(|x| format!("`{x}`")).collect();
                // Where a `where` says every pair of written values differ, nothing is lost.
                let mut why = Vec::new();
                let mut all = true;
                let args = &written[i];
                for a in 0..args.len() {
                    for b in a + 1..args.len() {
                        let shown_by = match (args[a].as_slice(), args[b].as_slice()) {
                            ([x], [y]) => self.distinct_by_where(x, y),
                            _ => None,
                        };
                        match shown_by {
                            Some(g) if !why.contains(&g) => why.push(g),
                            Some(_) => {}
                            None => all = false,
                        }
                    }
                }
                let tail = if all {
                    format!(
                        "; they never name the same value: the `where` of {} says so",
                        why.iter().map(|g| format!("`{g}`")).collect::<Vec<_>>().join(", ")
                    )
                } else {
                    "; the changes apply in the order written, so where they name the same value the later \
                     one wins and the earlier is lost"
                        .to_string()
                };
                self.note(
                    NoteKind::Finding,
                    span,
                    format!(
                        "{} changes `{}` {} times ({}){tail}",
                        cx.decl,
                        self.states[i].name,
                        w.len(),
                        shown.join(", ")
                    ),
                );
            }
        }
        ok.then_some(fields)
    }

    /// The new function for one state component after one write.
    fn update(
        &mut self,
        st: &StateInfo,
        old: &Ex,
        args: &[Ex],
        new: Update,
        span: Span,
        decl: &str,
    ) -> Option<Ex> {
        match st.params.len() {
            0 => Some(match new {
                Update::Value(v) => v,
                Update::Truth(true) => core::cnst("True"),
                Update::Truth(false) => core::cnst("False"),
            }),
            1 => {
                let p = st.params[0];
                let pty = self.core.local_info(p).ty.clone();
                let pty = self.core.zonk(&pty);
                let y = self.core.fresh_local(&self.core.local_info(p).name.clone(), pty.clone());
                let a = args[0].clone();
                let old_y = core::app(old.clone(), core::local(y));
                let eq = core::apps(core::cnst("Eq"), [pty.clone(), core::local(y), a.clone()]);
                let body = match new {
                    Update::Truth(true) => core::apps(core::cnst("Or"), [old_y, eq]),
                    Update::Truth(false) => core::apps(
                        core::cnst("And"),
                        [old_y, core::app(core::cnst("Not"), eq)],
                    ),
                    Update::Value(v) => {
                        let decide = self.decide_axiom(&pty, span, decl)?;
                        // R[y]: the result type at y; a value of R[a] is cast to it along y = a.
                        let r_y = self.core.subst(&st.result, p, &core::local(y));
                        let d = self.core.fresh_local("_", core::app(core::cnst("Decision"), eq.clone()));
                        let motive = self.core.lam(d, r_y.clone());
                        let h = self.core.fresh_local("same", eq.clone());
                        let at_y = if mentions(&st.result, p) {
                            let z = self.core.fresh_local("z", pty.clone());
                            let fam_body = self.core.subst(&st.result, p, &core::local(z));
                            let family = self.core.lam(z, fam_body);
                            let sym = core::apps(
                                core::cnst("Eq.symm"),
                                [pty.clone(), core::local(y), a.clone(), core::local(h)],
                            );
                            core::apps(
                                core::cnst("Eq.cast"),
                                [pty.clone(), family, a.clone(), core::local(y), sym, v],
                            )
                        } else {
                            v
                        };
                        let yes = self.core.lam(h, at_y);
                        let n = self.core.fresh_local(
                            "other",
                            core::app(core::cnst("Not"), eq.clone()),
                        );
                        let no = self.core.lam(n, old_y);
                        let rec = core::cnst_l("Decision.rec", 1);
                        core::apps(
                            rec,
                            [
                                eq,
                                motive,
                                yes,
                                no,
                                core::apps(decide, [core::local(y), a]),
                            ],
                        )
                    }
                };
                Some(self.core.lam(y, body))
            }
            _ => {
                self.err(
                    span,
                    decl,
                    format!(
                        "changing `{}`, which has more than one parameter, is not yet supported",
                        st.name
                    ),
                );
                None
            }
        }
    }

    // ---- Hazards, the contract's own behaviour, and the deployment ------------------------

    pub(crate) fn elaborate_environment(&mut self) -> Vec<Transition> {
        let mut out = Vec::new();
        // The contract: a message is delivered (once, by itself).
        let delivered = self.states.iter().position(|s| s.from.is_some() && !s.internal);
        let history = self.states.iter().position(|s| s.from.is_some() && s.internal);
        if let (Some(i), Some(hi)) = (delivered, history) {
            let st = self.states[i].clone();
            let boundary = st.from.clone().unwrap();
            let origin = Origin::Contract {
                boundary: boundary.clone(),
                contract: "MessageSource".into(),
            };
            if let Some(t) = self.delivery_step(&st, i, hi, "deliver", origin, false) {
                out.push(t);
            }
            // The deployment: binding the boundary to an at-least-once provider raises redelivery.
            let spec = self.spec;
            for item in &spec.items {
                let Item::Deploy(d) = item else { continue };
                if d.name.text != self.comp {
                    continue;
                }
                for dm in &d.members {
                    let DeployMember::Binding(b) = dm else { continue };
                    if b.boundary.text != boundary {
                        continue;
                    }
                    let pname = match &b.provider.kind {
                        ExprKind::Apply { function, .. } => printer::expr(function),
                        _ => printer::expr(&b.provider),
                    };
                    let Some(p) = provider(&pname) else { continue };
                    let binding = format!("{} = {}", b.boundary.text, printer::expr(&b.provider));
                    if let Some(t) = self.delivery_step(
                        &st,
                        i,
                        hi,
                        p.hazard,
                        Origin::Raised { binding },
                        true,
                    ) {
                        out.push(t);
                    }
                }
            }
        }
        for m in self.members() {
            if let Member::Hazard(h) = m {
                if let Some(t) = self.hazard(h) {
                    out.push(t);
                }
            }
        }
        out
    }

    /// `deliver(m)`: m, never delivered before, reaches the component. `redelivery(m)`: m,
    /// delivered before and not waiting now, reaches the component again.
    fn delivery_step(
        &mut self,
        st: &StateInfo,
        i: usize,
        hi: usize,
        name: &str,
        origin: Origin,
        again: bool,
    ) -> Option<Transition> {
        let decl = format!("the environment step `{name}`");
        let mut cx = self.new_state_cx(&decl);
        let s = cx.state.unwrap();
        let hist = self.states[hi].clone();
        let mty = self.core.zonk(&self.core.local_info(st.params[0]).ty.clone());
        let m = self.core.fresh_local("m", mty);
        let now = core::apps(core::local(st.stub), [core::local(s), core::local(m)]);
        let before = core::apps(core::local(hist.stub), [core::local(s), core::local(m)]);
        let guards = if again {
            vec![before, core::app(core::cnst("Not"), now)]
        } else {
            vec![core::app(core::cnst("Not"), before)]
        };
        for (k, g) in guards.into_iter().enumerate() {
            let h = self.core.fresh_local(&format!("when{}", k + 1), g);
            cx.hyps.push(h);
        }
        let mut fields: Vec<Ex> = self
            .states
            .iter()
            .map(|x| core::app(core::local(x.stub), core::local(s)))
            .collect();
        fields[i] = self.update(st, &fields[i], &[core::local(m)], Update::Truth(true), st.span, &decl)?;
        if !again {
            fields[hi] = self.update(&hist, &fields[hi], &[core::local(m)], Update::Truth(true), st.span, &decl)?;
        }
        Some(Transition {
            name: name.to_string(),
            origin,
            span: st.span,
            cfg: cx.cfg.unwrap(),
            params: vec![m],
            hidden: vec![],
            s,
            hyps: cx.hyps,
            fields,
            signature: format!("{name}(m)"),
            guard_text: if again {
                vec!["m was delivered before".into(), "not delivered(m)".into()]
            } else {
                vec!["m was never delivered before".into()]
            },
        })
    }

    fn hazard(&mut self, h: &Hazard) -> Option<Transition> {
        let decl = format!("hazard `{}`", h.name.text);
        if !self.claim_name(&h.name, &decl) {
            return None;
        }
        if !h.params.is_empty() {
            self.err(h.span, &decl, "a hazard with parameters is not yet supported");
            return None;
        }
        let ExprKind::Apply { function, args } = &h.withdraws.kind else {
            self.err(h.withdraws.span, &decl, "expected `persistence(...)` after `withdraws`");
            return None;
        };
        if printer::expr(function) != "persistence" {
            self.err(
                h.withdraws.span,
                &decl,
                format!("a hazard that withdraws `{}` is not yet supported (only `persistence`)", printer::expr(function)),
            );
            return None;
        }
        let mut cx = self.new_state_cx(&decl);
        let s = cx.state.unwrap();
        let mut fields: Vec<Ex> = self
            .states
            .iter()
            .map(|x| core::app(core::local(x.stub), core::local(s)))
            .collect();
        let mut hidden = Vec::new();
        let mut lost = Vec::new();
        for a in args {
            let n = printer::expr(&a.value);
            let Some(i) = self.states.iter().position(|st| st.name == n) else {
                self.err(a.value.span, &decl, format!("`{n}` is not state"));
                return None;
            };
            let st = self.states[i].clone();
            if st.kind != StateKind::Predicate || st.params.len() != 1 {
                self.err(
                    a.value.span,
                    &decl,
                    format!("withdrawing the persistence of `{n}` is not yet supported (only of a truth value with one parameter)"),
                );
                return None;
            }
            // After the hazard, each record of `n` survives or is lost: the step chooses which.
            let pty = self.core.zonk(&self.core.local_info(st.params[0]).ty.clone());
            let keep_ty = self.core.arrow(pty.clone(), core::prop());
            let keep = self.core.fresh_local(&format!("kept-{n}"), keep_ty);
            let y = self.core.fresh_local("x", pty);
            let body = core::apps(
                core::cnst("And"),
                [
                    core::app(fields[i].clone(), core::local(y)),
                    core::app(core::local(keep), core::local(y)),
                ],
            );
            fields[i] = self.core.lam(y, body);
            hidden.push(keep);
            lost.push(n);
        }
        cx.hidden = hidden.clone();
        Some(Transition {
            name: h.name.text.clone(),
            origin: Origin::Hazard,
            span: h.span,
            cfg: cx.cfg.unwrap(),
            params: vec![],
            hidden,
            s,
            hyps: vec![],
            fields,
            signature: h.name.text.clone(),
            guard_text: vec![format!(
                "any record of {} may be lost",
                lost.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
            )],
        })
    }

    // ---- Claims ---------------------------------------------------------------------------

    pub(crate) fn elaborate_claims(&mut self) -> Vec<ClaimInfo> {
        let mut out = Vec::new();
        for m in self.members() {
            match m {
                Member::Claim(c) => {
                    if let Some(ci) = self.claim(c) {
                        out.push(ci);
                    }
                }
                Member::Placeholder(p) => self.note(
                    NoteKind::NotYetExpressible,
                    p.span,
                    format!("<placeholder: {}>", p.text),
                ),
                _ => {}
            }
        }
        let spec = self.spec;
        for item in &spec.items {
            match item {
                Item::Placeholder(p) => self.note(
                    NoteKind::NotYetExpressible,
                    p.span,
                    format!("<placeholder: {}>", p.text),
                ),
                Item::Deploy(d) => {
                    for dm in &d.members {
                        match dm {
                            DeployMember::Placeholder(p) => self.note(
                                NoteKind::NotYetExpressible,
                                p.span,
                                format!("<placeholder: {}>", p.text),
                            ),
                            DeployMember::Binding(b) => {
                                if let ExprKind::Apply { args, .. } = &b.provider.kind {
                                    for a in args {
                                        let shown = match &a.label {
                                            Some(l) => format!("{l}: {}", printer::expr(&a.value)),
                                            None => printer::expr(&a.value),
                                        };
                                        self.note(
                                            NoteKind::NotElaborated,
                                            a.value.span,
                                            format!(
                                                "`{shown}` in `{} = {}`: provider configuration is recorded, not elaborated",
                                                b.boundary.text,
                                                printer::expr(&b.provider)
                                            ),
                                        );
                                    }
                                }
                                let pname = match &b.provider.kind {
                                    ExprKind::Apply { function, .. } => printer::expr(function),
                                    _ => printer::expr(&b.provider),
                                };
                                if provider(&pname).is_none() {
                                    self.err(
                                        b.span,
                                        &format!("deploy `{}`", d.name.text),
                                        format!("unknown provider `{pname}` (the library knows `Kafka`)"),
                                    );
                                } else if !self.states.iter().any(|s| s.from.as_deref() == Some(b.boundary.text.as_str())) {
                                    self.err(
                                        b.boundary.span,
                                        &format!("deploy `{}`", d.name.text),
                                        format!("`{}` is not a boundary the component `requires`", b.boundary.text),
                                    );
                                }
                            }
                        }
                    }
                }
                Item::Component(_) => {}
            }
        }
        out
    }

    fn claim(&mut self, c: &Claim) -> Option<ClaimInfo> {
        let decl = format!("{} `{}`", c.kind.keyword(), c.name.text);
        if !self.claim_name(&c.name, &decl) {
            return None;
        }
        let text = printer::expr(&c.body);
        if c.kind == ClaimKind::Watch {
            self.note(
                NoteKind::NotElaborated,
                c.span,
                format!("watch `{}` : {text}: watches are recorded, not checked here", c.name.text),
            );
            return None;
        }
        if let Some(reason) = deferral(&c.body) {
            let kind = if reason.contains("statistical") {
                NoteKind::NotElaborated
            } else {
                NoteKind::Deferred
            };
            self.note(kind, c.span, format!("{decl} : {text}: {reason}"));
            return None;
        }
        let mut cx = self.new_state_cx(&decl);
        let body = match self.truth(&mut cx, &c.body) {
            Ok(b) => b,
            Err(e) => {
                self.errors.push(e);
                return None;
            }
        };
        let mut assuming = Vec::new();
        let mut assuming_text = Vec::new();
        for a in &c.assuming {
            let mut acx = Cx::new(&decl);
            acx.cfg = cx.cfg;
            match self.truth(&mut acx, a) {
                Ok(p) => {
                    assuming.push(p);
                    assuming_text.push(printer::expr(a));
                }
                Err(mut e) => {
                    if e.message.contains("no state is in view") {
                        e.message = format!(
                            "`assuming` may only mention settings for now: {}",
                            e.message
                        );
                    }
                    self.errors.push(e);
                    return None;
                }
            }
        }
        Some(ClaimInfo {
            name: c.name.text.clone(),
            role: if c.kind == ClaimKind::Rely {
                ClaimRole::Rely
            } else {
                ClaimRole::Guarantee
            },
            span: c.span,
            cfg: cx.cfg.unwrap(),
            s: cx.state.unwrap(),
            body,
            text,
            by: c.by.iter().map(|n| n.text.clone()).collect(),
            tolerates: c.tolerates.iter().map(|n| n.text.clone()).collect(),
            assuming,
            assuming_text,
        })
    }
}

/// The name, after `boundary.`, of a contract's record of what it has delivered.
pub(crate) const HISTORY: &str = "was-delivered";

pub(crate) enum Update {
    Value(Ex),
    Truth(bool),
}

fn mentions(e: &Ex, x: u32) -> bool {
    use crate::core::E;
    match &**e {
        E::Local(y) => *y == x,
        E::Sort(_) | E::Const(..) | E::Meta(_) => false,
        E::App(f, a) => mentions(f, x) || mentions(a, x),
        E::Lam(_, t, b) | E::Pi(_, t, b) => mentions(t, x) || mentions(b, x),
    }
}

/// Why a claim is not elaborated in this increment, if it is not.
fn deferral(e: &Expr) -> Option<String> {
    let mut found = None;
    walk(e, &mut |x| {
        let r = match &x.kind {
            ExprKind::Binary { op: BinaryOp::Within, .. } => {
                Some("`within N steps` is deferred (bounded response, not a state property)")
            }
            ExprKind::Binary { op: BinaryOp::Over, .. } => {
                Some("`over` a window is statistical (monitored), not elaborated")
            }
            ExprKind::At { .. } => Some("`@ initial` is deferred"),
            ExprKind::Apply { function, .. } => match &function.kind {
                ExprKind::Name(n) if n == "total" => {
                    Some("conservation is deferred (needs a finite sum over accounts)")
                }
                ExprKind::Name(n) if n == "p99" => {
                    Some("percentiles are statistical (monitored), not elaborated")
                }
                _ => None,
            },
            ExprKind::Placeholder(_) => Some("contains a placeholder"),
            _ => None,
        };
        if found.is_none() {
            found = r.map(str::to_string);
        }
    });
    found
}

fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Apply { function, args } => {
            walk(function, f);
            for a in args {
                walk(&a.value, f);
            }
        }
        ExprKind::Field { target, .. } => walk(target, f),
        ExprKind::At { expr, context } => {
            walk(expr, f);
            walk(context, f);
        }
        ExprKind::Not(x) => walk(x, f),
        ExprKind::Binary { left, right, .. } => {
            walk(left, f);
            walk(right, f);
        }
        ExprKind::Quantified { body, .. } => walk(body, f),
        _ => {}
    }
}
