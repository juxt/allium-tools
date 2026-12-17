//! The behaviour: state, actions, the environment's steps and claims.
//!
//! Everything here is elaborated against stand-ins for the state record and its projections
//! (locals), because the record's field types are only fully known once every use has been
//! elaborated (an action parameter's type is learnt from how the action uses it).
//! [`crate::system`] then declares the record and swaps the stand-ins for the generated
//! constants.
//!
//! A composed spec arrives flat ([`crate::compose`]): the environment's steps are the actions of
//! the providers, the stores' landings and the processes' restarts, each an ordinary action of
//! the flat component that the composition marks as the environment's.

use crate::core::{self, Ex};
use crate::compose::StepRole;
use crate::elab::{Elab, NoteKind, StateInfo, StateKind};
use crate::expr::Cx;
use allium_surface::ast::*;
use allium_surface::printer;

/// Where a step comes from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Origin {
    /// The component's own action.
    Action,
    /// The component's action, together with a provider's (described).
    With(String),
    /// A step of the environment: a provider's action, a store landing a write, a process
    /// restarting (described).
    Environment(String),
}

impl Origin {
    pub fn is_action(&self) -> bool {
        !matches!(self, Origin::Environment(_))
    }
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
    /// A generated step that reads as another with its argument wrapped:
    /// `db.write-lands-balance(a1)` reads `db.write-lands(balance(a1))`.
    pub label: Option<(String, String)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimRole {
    Guarantee,
    /// A team's own addition to a provider (a reopening): checked, never proved, never relied on.
    Asserted,
    /// The premise or goal of a liveness promise (2026-12-13): read by the search for a run
    /// ending in a loop, never checked or proved on its own.
    Liveness,
    /// A claim across two runs (PRIN-13, 2026-12-14): checked by the explorer on pairs of runs
    /// (self-composition), never on one run and never proved by the single-run proof search.
    TwoRun,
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
    /// A condition on settings stated in the body (`ack-point = on-applied implies ...`): the
    /// claim is made only where it holds.
    pub assuming: Vec<Ex>,
    pub assuming_text: Vec<String>,
    /// `(...) @ after X`: the claim is about the state just after each step `X`.
    pub after: Option<String>,
    /// A hidden state that witnesses the claim is exercised (a frame bound met with the answer
    /// given), where the claim has one.
    pub witness: Option<String>,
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
        internal: bool,
        start: Option<Ex>,
    ) {
        let role = self.info.and_then(|c| c.states.get(name)).cloned().unwrap_or_default();
        let internal = internal || role.internal;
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
            internal,
            ghost: role.ghost,
            start_from: role.start_from.clone(),
            start,
        });
    }

    /// A hidden truth value per binding of `params`: a frame bound's record of a miss.
    pub(crate) fn add_marker_state(&mut self, name: &str, params: Vec<u32>, span: Span) {
        self.add_state(name, params, core::prop(), StateKind::Predicate, span, true, None);
        let i = self.states.len() - 1;
        self.states[i].ghost = true;
    }

    /// Every step updates every frame-bound marker: it is set where the step moves the frame
    /// from at most the bound to past it while the answer does not hold (before the step).
    pub(crate) fn apply_markers(&mut self, steps: &mut [Transition]) {
        let markers = self.markers.clone();
        for t in steps.iter_mut() {
            for (j, st) in self.states.iter().enumerate() {
                if t.fields.len() <= j {
                    t.fields.push(core::app(core::local(st.stub), core::local(t.s)));
                }
            }
            let stubs: std::collections::HashMap<u32, Ex> =
                self.states.iter().zip(&t.fields).map(|(st, f)| (st.stub, f.clone())).collect();
            for m in &markers {
                let mut sub = std::collections::HashMap::new();
                sub.insert(m.s, core::local(t.s));
                let mut ys = Vec::new();
                for b in &m.binders {
                    let info = self.core.local_info(*b).clone();
                    let ty = self.core.zonk(&info.ty);
                    let y = self.core.fresh_local(&info.name, ty);
                    sub.insert(*b, core::local(y));
                    ys.push(y);
                }
                let answer = self.core.replace_locals(&self.core.zonk(&m.answer), &sub);
                let frame = self.core.replace_locals(&self.core.zonk(&m.frame), &sub);
                let bound = self.core.replace_locals(&self.core.zonk(&m.bound), &sub);
                let frame_after = replace_reads(&frame, t.s, &stubs);
                let passes = core::apps(
                    core::cnst("And"),
                    [
                        core::apps(core::cnst("Nat.le"), [frame, bound.clone()]),
                        core::apps(
                            core::cnst("And"),
                            [core::apps(core::cnst("Nat.lt"), [bound, frame_after]), core::app(core::cnst("Not"), answer)],
                        ),
                    ],
                );
                let stub = self.states[m.state].stub;
                let old = core::apps(core::app(core::local(stub), core::local(t.s)), ys.iter().map(|y| core::local(*y)));
                let body = core::apps(core::cnst("Or"), [old, passes]);
                t.fields[m.state] = self.core.lams(&ys, body);
                // The witness: the frame passes the bound with the answer given.
                let frame_m = self.core.replace_locals(&self.core.zonk(&m.frame), &sub);
                let bound_m = self.core.replace_locals(&self.core.zonk(&m.bound), &sub);
                let answer_m = self.core.replace_locals(&self.core.zonk(&m.answer), &sub);
                let after_m = replace_reads(&frame_m, t.s, &stubs);
                let met = core::apps(
                    core::cnst("And"),
                    [
                        core::apps(core::cnst("Nat.le"), [frame_m, bound_m.clone()]),
                        core::apps(core::cnst("And"), [core::apps(core::cnst("Nat.lt"), [bound_m, after_m]), answer_m]),
                    ],
                );
                let mstub = self.states[m.met].stub;
                let mold = core::apps(core::app(core::local(mstub), core::local(t.s)), ys.iter().map(|y| core::local(*y)));
                t.fields[m.met] = self.core.lams(&ys, core::apps(core::cnst("Or"), [mold, met]));
            }
        }
    }

    pub(crate) fn elaborate_state(&mut self) {
        for m in self.members() {
            match m {
                Member::Requires(r) => self.err(
                    r.span,
                    &format!("requires `{}`", r.name.text),
                    "a component that requires providers is read with its deployment and the providers' library files (allium-explore SPEC --library DIR)",
                ),
                Member::State(st) => self.state_decl(st),
                _ => {}
            }
        }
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
                } else if matches!(&*r, crate::core::E::Sort(_)) {
                    StateKind::Predicate
                } else {
                    StateKind::Other
                };
                (r, kind)
            }
        };
        // The start value, where the declaration gives one (2026-12-11).
        let start = match &st.start {
            None => None,
            Some(v) => {
                let r = if kind == StateKind::Predicate {
                    self.truth(&mut cx, v)
                } else {
                    self.expr(&mut cx, v).and_then(|(x, xty)| self.coerce(&cx, x, &xty, &result, v.span, v))
                };
                match r {
                    Ok(x) if self.all_solved(&cx, &x, v.span) => Some(self.core.zonk(&x)),
                    Ok(_) => return,
                    Err(e) => {
                        self.errors.push(e);
                        return;
                    }
                }
            }
        };
        self.add_state(&st.name.text, ids, result, kind, st.span, false, start);
    }

    // ---- Actions ------------------------------------------------------------------------

    /// The component's actions (`environment` false) or the environment's steps (true).
    pub(crate) fn elaborate_actions(&mut self, environment: bool) -> Vec<Transition> {
        let mut out = Vec::new();
        for m in self.members() {
            if let Member::Action(a) = m {
                let role = self.info.and_then(|c| c.steps.get(&a.name.text)).cloned();
                let is_env = role.as_ref().is_some_and(|r| r.is_environment());
                if is_env != environment {
                    continue;
                }
                if let Some(mut t) = self.action(a) {
                    t.origin = match &role {
                        None | Some(StepRole::Action { with: None }) => Origin::Action,
                        Some(StepRole::Action { with: Some(pa) }) => Origin::With(format!("together with {}", pa.describe())),
                        Some(StepRole::Provider(pa)) => Origin::Environment(pa.describe()),
                        Some(StepRole::Lands { action, field }) => Origin::Environment(format!("{} lands a write of `{field}`", action.describe())),
                        Some(StepRole::Restart { process, .. }) => Origin::Environment(format!("process `{process}` restarts")),
                    };
                    t.label = self.info.and_then(|c| c.labels.get(&a.name.text)).cloned();
                    out.push(t);
                }
            }
        }
        out
    }

    fn action(&mut self, a: &Action) -> Option<Transition> {
        let decl = if self.info.and_then(|c| c.steps.get(&a.name.text)).is_some_and(|r| r.is_environment()) {
            format!("`{}`", a.name.text)
        } else {
            format!("action `{}`", a.name.text)
        };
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
        let fields = self.effects(&mut cx, a.effect_list(), a.span)?;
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
            signature: if a.params.is_empty() {
                a.name.text.clone()
            } else {
                format!(
                    "{}({})",
                    a.name.text,
                    a.params.iter().map(|p| p.name.text.as_str()).collect::<Vec<_>>().join(", ")
                )
            },
            guard_text: a.guard.iter().map(printer::expr).collect(),
            label: None,
        })
    }

    /// The new value of every state component after the effects, read in order (decided
    /// 2026-12-16): each effect sees what the effects before it set. A composed spec arrives with
    /// that already done (every read in terms of the state before the step, see
    /// `compose::system`), so here only a spec read on its own needs it.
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
        let in_order = self.info.is_none();
        for eff in effects {
            // Each read of a state an earlier effect changed reads the value it left.
            let after: std::collections::HashMap<u32, Ex> = if in_order {
                (0..self.states.len()).filter(|i| !writes[*i].is_empty()).map(|i| (self.states[i].stub, fields[i].clone())).collect()
            } else {
                Default::default()
            };
            if !self.one_effect(cx, eff, &[], &mut fields, &mut writes, &mut written, &after) {
                ok = false;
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
                        "; they never name the same value: {} says so",
                        why.iter().map(|g| refinement_words(g)).collect::<Vec<_>>().join(", ")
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

    /// One effect, possibly under `every` binders (locals that range over every value), its
    /// reads of states earlier effects changed taken from `after` (a spec read on its own).
    #[allow(clippy::too_many_arguments)]
    fn one_effect(
        &mut self,
        cx: &mut Cx,
        eff: &Effect,
        binders: &[u32],
        fields: &mut [Ex],
        writes: &mut [Vec<String>],
        written: &mut [Vec<Vec<Ex>>],
        after: &std::collections::HashMap<u32, Ex>,
    ) -> bool {
        // What earlier effects set, for the checks made while reading this one (the count check).
        let prev = cx.after.replace((cx.state.unwrap(), after.clone()));
        let r = self.one_effect_in_order(cx, eff, binders, fields, writes, written, after);
        cx.after = prev;
        r
    }

    #[allow(clippy::too_many_arguments)]
    fn one_effect_in_order(
        &mut self,
        cx: &mut Cx,
        eff: &Effect,
        binders: &[u32],
        fields: &mut [Ex],
        writes: &mut [Vec<String>],
        written: &mut [Vec<Vec<Ex>>],
        after: &std::collections::HashMap<u32, Ex>,
    ) -> bool {
        let s = cx.state.unwrap();
        let later = |e: Ex| if after.is_empty() { e } else { replace_reads(&e, s, after) };
        let (target, value, truth) = match eff {
            Effect::Every { binders: bs, effect } => {
                let mark = cx.locals.len();
                let mut ids = binders.to_vec();
                for b in bs {
                    let ty = self.core.new_meta(
                        core::type0(),
                        &format!("the type of `{}` in `{}`", b.name.text, printer::effect(eff)),
                    );
                    let id = self.core.fresh_local(&b.name.text, ty);
                    cx.locals.push((b.name.text.clone(), id));
                    ids.push(id);
                }
                let r = self.one_effect(cx, effect, &ids, fields, writes, written, after);
                cx.locals.truncate(mark);
                if crate::asking_binder_types() {
                    for (b, id) in bs.iter().zip(&ids[binders.len()..]) {
                        let ty = self.core.local_info(*id).ty.clone();
                        if let Some(t) = self.surface_type(&ty) {
                            crate::note_binder_type(&b.name, t);
                        }
                    }
                }
                return r;
            }
            Effect::Becomes { target, value } | Effect::Assign { target, value } => (target, Some(value), true),
            // `()`: changes nothing.
            Effect::Nothing(_) => return true,
            Effect::Match(m) => {
                self.err(m.span, &cx.decl, "a `match` among an action's effects is read only through a composition (allium-explore with the providers' libraries)");
                return false;
            }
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
            return false;
        };
        let st = self.states[i].clone();
        if args.len() != st.params.len() {
            self.err(target.span, &cx.decl, format!("`{}` takes {} argument(s)", st.name, st.params.len()));
            return false;
        }
        // Each argument is a value, or one of the `every` binders (it ranges over all values).
        let mut slots = Vec::new();
        let mut result = st.result.clone();
        for (a, p) in args.iter().zip(&st.params) {
            let pty = self.core.local_info(*p).ty.clone();
            let bound = match &a.kind {
                ExprKind::Name(n) => cx.locals.iter().rev().find(|(x, _)| x == n).map(|(_, id)| *id).filter(|id| binders.contains(id)),
                _ => None,
            };
            if let Some(b) = bound {
                let bty = self.core.local_info(b).ty.clone();
                if !self.core.unify(&bty, &pty) {
                    self.err(a.span, &cx.decl, format!("`{}` ranges over another type than `{}`'s parameter", printer::expr(a), st.name));
                    return false;
                }
                result = self.core.subst(&result, *p, &core::local(b));
                slots.push(Slot::Every(b));
                continue;
            }
            let r = self.expr(cx, a).and_then(|(v, vty)| self.coerce(cx, v, &vty, &pty, a.span, a));
            match r {
                Ok(v) => {
                    let v = later(v);
                    result = self.core.subst(&result, *p, &v);
                    slots.push(Slot::Fixed(v));
                }
                Err(e) => {
                    self.errors.push(e);
                    return false;
                }
            }
        }
        // `waiting(t) := true`: a truth value set or cleared.
        let literal_truth = value.and_then(|v| match &v.kind {
            ExprKind::Name(n) if (n == "true" || n == "false") && st.kind == StateKind::Predicate && cx.locals.iter().all(|(x, _)| x != n) => Some(n == "true"),
            _ => None,
        });
        let new = match value {
            Some(_) if literal_truth.is_some() => Update::Truth(literal_truth.unwrap()),
            Some(v) => {
                let r = self.expr(cx, v).and_then(|(val, vty)| self.coerce(cx, val, &vty, &result, v.span, v));
                match r {
                    Ok(x) => Update::Value(later(x)),
                    Err(e) => {
                        self.errors.push(e);
                        return false;
                    }
                }
            }
            None => {
                if st.kind != StateKind::Predicate {
                    self.err(
                        target.span,
                        &cx.decl,
                        format!("`{}` is not a truth value; write `{} becomes ...`", st.name, printer::expr(target)),
                    );
                    return false;
                }
                Update::Truth(truth)
            }
        };
        if binders.is_empty() {
            writes[i].push(printer::expr(target));
            written[i].push(slots.iter().map(|x| match x { Slot::Fixed(v) => v.clone(), Slot::Every(b) => core::local(*b) }).collect());
        } else {
            // An effect on every value is not compared with the others.
            writes[i].push(printer::expr(target));
            written[i].push(Vec::new());
        }
        match self.update(&st, &fields[i], &slots, new, target.span, &cx.decl) {
            Some(f) => {
                fields[i] = f;
                true
            }
            None => false,
        }
    }

    /// The new function for one state component after one write. Each parameter is either
    /// fixed (`balance(from(t))`: only that value changes) or ranges over every value
    /// (`every a. balance(a) becomes 0`).
    fn update(&mut self, st: &StateInfo, old: &Ex, slots: &[Slot], new: Update, span: Span, decl: &str) -> Option<Ex> {
        if st.params.is_empty() {
            return Some(match new {
                Update::Value(v) => v,
                Update::Truth(true) => core::cnst("True"),
                Update::Truth(false) => core::cnst("False"),
            });
        }
        // Fresh variables, one per parameter, and the substitution taking each binder to its own.
        let mut ys = Vec::new();
        let mut eqs = Vec::new();
        let mut fixed = Vec::new();
        let mut new_v = match &new {
            Update::Value(v) => Some(v.clone()),
            _ => None,
        };
        for (k, (p, slot)) in st.params.iter().zip(slots).enumerate() {
            let pty = self.core.zonk(&self.core.local_info(*p).ty.clone());
            let pname = self.core.local_info(*p).name.clone();
            let y = self.core.fresh_local(&pname, pty.clone());
            ys.push(y);
            match slot {
                Slot::Every(b) => {
                    if let Some(v) = &new_v {
                        new_v = Some(self.core.subst(v, *b, &core::local(y)));
                    }
                }
                Slot::Fixed(a) => {
                    eqs.push(core::apps(core::cnst("Eq"), [pty.clone(), core::local(y), a.clone()]));
                    fixed.push((k, a.clone(), pty));
                }
            }
        }
        let old_y = core::apps(old.clone(), ys.iter().map(|y| core::local(*y)));
        let all_eq = crate::system::conj(&eqs);
        let body = match new {
            Update::Truth(t) if fixed.is_empty() => core::cnst(if t { "True" } else { "False" }),
            Update::Truth(true) => core::apps(core::cnst("Or"), [old_y, all_eq]),
            Update::Truth(false) => core::apps(core::cnst("And"), [old_y, core::app(core::cnst("Not"), all_eq)]),
            Update::Value(_) if fixed.is_empty() => new_v.unwrap(),
            Update::Value(_) => {
                let v = new_v.unwrap();
                // R[y]: the result type at the fresh variables.
                let mut r_y = st.result.clone();
                for (p, y) in st.params.iter().zip(&ys) {
                    r_y = self.core.subst(&r_y, *p, &core::local(*y));
                }
                let dependent: Vec<usize> = fixed.iter().map(|(k, _, _)| *k).filter(|k| mentions(&st.result, st.params[*k])).collect();
                // A value of R[a] is cast to R[y] along y = a, where R depends on that parameter.
                let mut at_y = v;
                if !dependent.is_empty() && (fixed.len() != 1 || st.params.len() != 1) {
                    self.err(
                        span,
                        decl,
                        format!(
                            "changing one value of `{}`, whose type depends on a parameter, is supported only with one parameter",
                            st.name
                        ),
                    );
                    return None;
                }
                // Nested decisions, innermost first: if every fixed parameter matches, the new
                // value; otherwise the old.
                let mut hs = Vec::new();
                for (k, a, pty) in &fixed {
                    let eq = core::apps(core::cnst("Eq"), [pty.clone(), core::local(ys[*k]), a.clone()]);
                    let h = self.core.fresh_local("same", eq);
                    hs.push(h);
                }
                if let [(k, a, pty)] = fixed.as_slice() {
                    if !dependent.is_empty() {
                        let p = st.params[*k];
                        let y = ys[*k];
                        let z = self.core.fresh_local("z", pty.clone());
                        let fam_body = self.core.subst(&st.result, p, &core::local(z));
                        let family = self.core.lam(z, fam_body);
                        let sym = core::apps(core::cnst("Eq.symm"), [pty.clone(), core::local(y), a.clone(), core::local(hs[0])]);
                        at_y = core::apps(core::cnst("Eq.cast"), [pty.clone(), family, a.clone(), core::local(y), sym, at_y]);
                    }
                }
                let mut body = at_y;
                for ((k, a, pty), h) in fixed.iter().zip(&hs).rev() {
                    let decide = self.decide_axiom(pty, span, decl)?;
                    let eq = core::apps(core::cnst("Eq"), [pty.clone(), core::local(ys[*k]), a.clone()]);
                    let d = self.core.fresh_local("_", core::app(core::cnst("Decision"), eq.clone()));
                    let motive = self.core.lam(d, r_y.clone());
                    let yes = self.core.lam(*h, body);
                    let n = self.core.fresh_local("other", core::app(core::cnst("Not"), eq.clone()));
                    let no = self.core.lam(n, old_y.clone());
                    let rec = core::cnst_l("Decision.rec", 1);
                    body = core::apps(rec, [eq, motive, yes, no, core::apps(decide, [core::local(ys[*k]), a.clone()])]);
                }
                body
            }
        };
        Some(self.core.lams(&ys, body))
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
                Item::Deploy(d) if self.info.is_none() => self.err(
                    d.span,
                    &d.name.as_ref().map(|n| format!("deploy `{}`", n.text)).unwrap_or_else(|| "the deployment".into()),
                    "a deployment is read together with the providers' library files (allium-explore SPEC --library DIR)",
                ),
                _ => {}
            }
        }
        out
    }

    fn claim(&mut self, c: &Claim) -> Option<ClaimInfo> {
        let decl = format!("{} `{}`", c.kind.keyword(), c.name.text);
        if !self.claim_name(&c.name, &decl) {
            return None;
        }
        let Some(body) = &c.body else {
            self.err(c.span, &decl, "this claim has no body");
            return None;
        };
        let text = self.info.and_then(|i| i.claim_texts.get(&c.name.text)).cloned().unwrap_or_else(|| printer::expr(body));
        if c.kind == ClaimKind::Watch {
            self.note(
                NoteKind::NotElaborated,
                c.span,
                format!("watch `{}` : {text}: watches are recorded, not checked here", c.name.text),
            );
            return None;
        }
        if let Some((kind, reason)) = self.deferral_through_definitions(body) {
            self.note(kind, c.span, format!("{decl} : {text}: {reason}"));
            return None;
        }
        let role = match self.info.and_then(|i| i.claims.get(&c.name.text)) {
            Some(crate::compose::ClaimOwner::Asserted { .. }) => ClaimRole::Asserted,
            Some(crate::compose::ClaimOwner::Liveness { .. }) => ClaimRole::Liveness,
            _ if self.info.is_some_and(|i| i.basis.two_run.contains_key(&c.name.text)) => ClaimRole::TwoRun,
            _ => ClaimRole::Guarantee,
        };
        // `(P) @ after X`: P just after every step X.
        let (body, after) = match &body.kind {
            ExprKind::At { expr, context } => match after_step(context) {
                Some(x) => {
                    if !self.members().iter().any(|m| matches!(m, Member::Action(a) if a.name.text == x)) {
                        self.err(context.span, &decl, format!("`@ after {x}`: there is no step `{x}`"));
                        return None;
                    }
                    (&**expr, Some(x))
                }
                None => (body, None),
            },
            _ => (body, None),
        };
        // A condition on settings stated first (`ack-point = on-applied implies ...`) says
        // where the claim is made.
        let mut assuming = Vec::new();
        let mut assuming_text = Vec::new();
        let mut body = body;
        if let ExprKind::Binary { op: BinaryOp::Implies, left, right } = &body.kind {
            let mut acx = Cx::new(&decl);
            acx.cfg = Some(self.cfg_local);
            let errs = self.errors.len();
            match self.truth(&mut acx, left) {
                Ok(p) => {
                    assuming.push(p);
                    assuming_text.push(printer::expr(left));
                    body = right;
                }
                Err(_) => self.errors.truncate(errs),
            }
        }
        let mut cx = self.new_state_cx(&decl);
        cx.claim = Some(c.name.text.clone());
        let body = match self.truth(&mut cx, body) {
            Ok(b) => b,
            Err(e) => {
                self.errors.push(e);
                return None;
            }
        };
        Some(ClaimInfo {
            name: c.name.text.clone(),
            role,
            span: c.span,
            cfg: cx.cfg.unwrap(),
            s: cx.state.unwrap(),
            body,
            text,
            by: c.by.iter().map(|n| n.text.clone()).collect(),
            assuming,
            assuming_text,
            after,
            witness: self.witnesses.get(&c.name.text).cloned(),
        })
    }
}

/// `after X` as a context: the step X.
pub(crate) fn after_step(context: &Expr) -> Option<String> {
    match &context.kind {
        ExprKind::Apply { function, args }
            if matches!(&function.kind, ExprKind::Name(n) if n == "after") && args.len() == 1 =>
        {
            match &args[0].value.kind {
                ExprKind::Name(n) => Some(n.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Replace each read `stub s` of a state component by its value after a step.
pub(crate) fn replace_reads(e: &Ex, s: u32, after: &std::collections::HashMap<u32, Ex>) -> Ex {
    use crate::core::E;
    use std::rc::Rc;
    match &**e {
        E::App(f, a) => {
            if let (E::Local(stub), E::Local(x)) = (&**f, &**a) {
                if *x == s {
                    if let Some(v) = after.get(stub) {
                        return v.clone();
                    }
                }
            }
            core::app(replace_reads(f, s, after), replace_reads(a, s, after))
        }
        E::Lam(x, t, b) => Rc::new(E::Lam(x.clone(), replace_reads(t, s, after), replace_reads(b, s, after))),
        E::Pi(x, t, b) => Rc::new(E::Pi(x.clone(), replace_reads(t, s, after), replace_reads(b, s, after))),
        _ => e.clone(),
    }
}

pub(crate) enum Update {
    Value(Ex),
    Truth(bool),
}

/// One parameter of a written state component: a value, or an `every` binder.
pub(crate) enum Slot {
    Fixed(Ex),
    Every(u32),
}

pub(crate) fn mentions(e: &Ex, x: u32) -> bool {
    use crate::core::E;
    match &**e {
        E::Local(y) => *y == x,
        E::Sort(_) | E::Const(..) | E::Meta(_) | E::BVar(_) | E::Nat(_) => false,
        E::App(f, a) => mentions(f, x) || mentions(a, x),
        E::Lam(_, t, b) | E::Pi(_, t, b) => mentions(t, x) || mentions(b, x),
    }
}

impl<'s> Elab<'s> {
    /// Why a claim is not elaborated, if it is not: in its body, or in a definition it uses.
    fn deferral_through_definitions(&self, e: &Expr) -> Option<(NoteKind, String)> {
        if let Some(d) = deferral(e) {
            return Some(d);
        }
        let mut seen: Vec<String> = Vec::new();
        let mut todo = vec![e.clone()];
        while let Some(x) = todo.pop() {
            let mut used = Vec::new();
            walk(&x, &mut |y| {
                if let ExprKind::Name(n) = &y.kind {
                    used.push(n.clone());
                }
            });
            for n in used {
                let Some(d) = self.definition(&n) else { continue };
                if seen.contains(&n) {
                    continue;
                }
                seen.push(n.clone());
                if let ResultType::Placeholder(_) = d.result {
                    return Some((NoteKind::NotYetExpressible, format!("uses `{n}`, whose result type is a placeholder")));
                }
                if let Some((k, why)) = deferral(&d.body) {
                    return Some((k, format!("uses `{n}`, which {why}")));
                }
                todo.push(d.body.clone());
            }
        }
        None
    }
}

/// Why a claim is not elaborated, if it is not.
fn deferral(e: &Expr) -> Option<(NoteKind, String)> {
    let mut found = None;
    walk(e, &mut |x| {
        let r = match &x.kind {
            ExprKind::Binary { op: BinaryOp::Within, .. } => Some((
                NoteKind::Deferred,
                "`within N steps` is not supported: there is no global time (PRIN-8), so a bound names its frame: \
                 `P before source.committed(me) passes source.offset(r)`",
            )),
            ExprKind::Binary { op: BinaryOp::Over, .. } => {
                Some((NoteKind::NotElaborated, "`over` a window is statistical (monitored), not elaborated"))
            }
            ExprKind::Apply { function, .. } => match &function.kind {
                ExprKind::Name(n) if n == "p99" => {
                    Some((NoteKind::NotElaborated, "percentiles are statistical (monitored), not elaborated"))
                }
                _ => None,
            },
            ExprKind::Placeholder(_) => Some((NoteKind::NotYetExpressible, "contains a placeholder")),
            _ => None,
        };
        if found.is_none() {
            found = r.map(|(k, t)| (k, t.to_string()));
        }
    });
    found
}

fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    for c in e.children() {
        walk(c, f);
    }
}

/// A given's refinement, by its fact's name, in the spec's words: `to.filter` is the filter on
/// `to`'s type, `key.where` the `where` of `key`.
pub(crate) fn refinement_words(fact: &str) -> String {
    if let Some(g) = fact.strip_suffix(".filter") {
        format!("the filter on the type of `{g}`")
    } else if let Some(g) = fact.strip_suffix(".assumption") {
        format!("the assumption `{g}` (asserted, not proved)")
    } else if let Some(g) = fact.strip_suffix(".identity") {
        format!("`{g}` as a business identity (by construction)")
    } else {
        format!("the `where` of `{}`", fact.strip_suffix(".where").unwrap_or(fact))
    }
}
