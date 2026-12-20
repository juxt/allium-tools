//! Assembly: the state record, the transitions, the system, the claims, their proof
//! obligations, and the generated proof that the obligations give each guarantee.
//!
//! Generated kernel declarations, for a component `C` (all in `C.`):
//!
//! | Declaration | What it is |
//! |---|---|
//! | `State`, `State.mk`, one projection per state component | the state record |
//! | `start` | the start state: nothing recorded, counts zero, other values as opened |
//! | `X.after` | the state after action or environment step `X`, given its guard |
//! | `Action`, `Environment` | the names of the actions and of the environment's steps |
//! | `fires`, `happens` | the transition relations (one constructor per action or step) |
//! | `relies`, `system` | the conjunction of the relies; the library `System` for a configuration |
//! | one predicate per claim | `lockstep cfg s` |
//! | `obligation.G.n` | each proof obligation of guarantee G |
//! | `G.in-claim`, `G.system` | where G does not tolerate some hazard: the environment steps its claim covers, and the system limited to them |
//! | `G.holds-if` | the generated proof: the obligations give `always (system cfg) G` (or `G.system`) |

use crate::behaviour::{ClaimInfo, ClaimRole, Origin, Transition};
use crate::core::{self, Ex};
use crate::elab::{Elab, NoteKind, StateKind};
use crate::error::ElabError;
use allium_kernel::{Decl, InductiveDecl, InductiveType, Name};
use std::collections::HashMap;

/// One proof obligation, stated in the kernel and described in the spec's words.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub claim: String,
    /// "action `apply(t)` preserves `lockstep`".
    pub headline: String,
    /// "when ...", "by ...", "assuming ...", "under rely ...".
    pub details: Vec<String>,
    /// The kernel definition holding the statement, a function of the configuration.
    pub kname: String,
    /// The step it is about, as an index into the actions then the environment's steps; none
    /// for "holds initially".
    pub step: Option<usize>,
}

#[derive(Clone, Debug)]
pub struct GuaranteeInfo {
    pub name: String,
    /// The guarantee and every guarantee it rests on through `by`, transitively.
    pub closure: Vec<String>,
    /// Obligations of every claim in the closure, in the order `holds_if` takes them.
    pub obligations: Vec<usize>,
    /// Claims in the closure with an `assuming` clause, in the order `holds_if` takes them.
    pub assumptions: Vec<(String, usize)>,
    pub holds_if: String,
    /// The system it is claimed for, a function of the settings: the whole system, or the
    /// system without the hazards it does not tolerate.
    pub system: String,
    /// The hazards it does not tolerate: its claim leaves out every run in which one occurs.
    pub excluded: Vec<String>,
}

impl<'s> Elab<'s> {
    /// Check that every type left to inference was worked out.
    pub(crate) fn check_solved(&mut self, actions: &[Transition], claims: &[ClaimInfo]) -> bool {
        let mut ok = true;
        let mut seen = std::collections::HashSet::new();
        let mut report = |this: &mut Elab, e: &Ex, span, decl: &str| {
            if let Some(m) = this.core.has_unsolved(e) {
                if seen.insert(m) {
                    let what = this.core.meta_info(m).what.clone();
                    this.errors
                        .push(ElabError::at(span, Some(decl), format!("cannot work out {what}")));
                }
                false
            } else {
                true
            }
        };
        for st in self.states.clone() {
            for p in &st.params {
                let ty = self.core.local_info(*p).ty.clone();
                ok &= report(self, &ty, st.span, &format!("state `{}`", st.name));
            }
        }
        for t in actions {
            let decl = format!("action `{}`", t.name);
            for id in t.params.iter().chain(&t.hidden).chain(&t.hyps) {
                let ty = self.core.local_info(*id).ty.clone();
                ok &= report(self, &ty, t.span, &decl);
            }
            for f in &t.fields {
                ok &= report(self, f, t.span, &decl);
            }
        }
        for c in claims {
            let role = if c.role == ClaimRole::Asserted { "asserted guarantee" } else { "guarantee" };
            ok &= report(self, &c.body.clone(), c.span, &format!("{role} `{}`", c.name));
        }
        ok
    }

    fn map_stubs(&self) -> HashMap<u32, Ex> {
        let mut m = HashMap::new();
        m.insert(self.state_stub, core::cnst(&self.k("State")));
        // `e @ initial` reads the start state.
        m.insert(self.initial_local, core::cnst(&self.k("start")));
        for st in &self.states {
            m.insert(st.stub, core::cnst(&self.k(&st.name)));
        }
        m
    }

    /// Swap stand-ins for declared constants in a term and in the types of the given locals.
    fn finish(&mut self, map: &HashMap<u32, Ex>, locals: &[u32]) {
        for id in locals {
            let ty = self.core.local_info(*id).ty.clone();
            let ty = self.core.replace_locals(&ty, map);
            self.core.set_local_type(*id, ty);
        }
    }

    pub(crate) fn declare_state(&mut self) -> Option<HashMap<u32, Ex>> {
        let span = self.component.span;
        let state = self.k("State");
        let mk = format!("{state}.mk");
        // Field types.
        let mut field_locals = Vec::new();
        for st in self.states.clone() {
            let fty = self.core.pis(&st.params, st.result.clone());
            let fty = self.core.zonk(&fty);
            field_locals.push(self.core.fresh_local(&st.name, fty));
        }
        let ctor_ty = self.core.pis(&field_locals, core::cnst(&state));
        let ind = InductiveDecl {
            params: vec![],
            types: vec![InductiveType {
                name: Name::new(&state),
                ty: allium_kernel::Term::type_(0),
                ctors: vec![(Name::new(&mk), self.core.to_kernel(&ctor_ty))],
            }],
        };
        if !self.add_decl(span, "the state record", Decl::Inductive(ind)) {
            return None;
        }
        self.aliases.insert("State".into(), state.clone());
        self.aliases.insert("State.mk".into(), mk.clone());
        // Projections.
        for (i, st) in self.states.clone().iter().enumerate() {
            let fty = self.core.local_info(field_locals[i]).ty.clone();
            let s = self.core.fresh_local("s", core::cnst(&state));
            let any = self.core.fresh_local("_", core::cnst(&state));
            let motive = self.core.lam(any, fty.clone());
            let minor = self
                .core
                .lams(&field_locals, core::local(field_locals[i]));
            let body = core::apps(
                core::cnst_l(&format!("{state}.rec"), 1),
                [motive, minor, core::local(s)],
            );
            let value = self.core.lam(s, body);
            let ty = self.core.arrow(core::cnst(&state), fty);
            let name = self.k(&st.name);
            if !self.add_def(st.span, &format!("state `{}`", st.name), &name, &ty, &value) {
                return None;
            }
            self.aliases.insert(st.name.clone(), name);
        }
        let map = self.map_stubs();
        // The start state.
        let mut fields: Vec<Ex> = Vec::new();
        for st in self.states.clone() {
            // A store's landed copy starts as the value itself.
            if let Some(src) = &st.start_from {
                if let Some(j) = self.states.iter().position(|x| &x.name == src) {
                    if j < fields.len() {
                        fields.push(fields[j].clone());
                        continue;
                    }
                }
            }
            if let Some(v) = &st.start {
                fields.push(self.core.lams(&st.params, v.clone()));
                continue;
            }
            let v = match st.kind {
                StateKind::Predicate => self.core.lams(&st.params, core::cnst("False")),
                StateKind::Number => self.core.lams(&st.params, core::nat(0)),
                StateKind::Other => {
                    let fty = self.core.pis(&st.params, st.result.clone());
                    let fty = self.core.zonk(&fty);
                    let name = format!("{}.opening", self.k(&st.name));
                    if !self.add_axiom(st.span, &format!("state `{}`", st.name), &name, &fty) {
                        return None;
                    }
                    self.aliases
                        .insert(format!("{}.opening", st.name), name.clone());
                    self.note(
                        NoteKind::Assumed,
                        st.span,
                        format!(
                            "the spec does not say what `{}` starts as; it starts at an unknown opening value",
                            st.name
                        ),
                    );
                    self.world
                        .push(format!("an opening value of {} (any)", st.name));
                    core::cnst(&name)
                }
            };
            fields.push(v);
        }
        let start = core::apps(core::cnst(&mk), fields);
        let start = self.core.replace_locals(&start, &map);
        let name = self.k("start");
        if !self.add_def(span, "the start state", &name, &core::cnst(&state), &start) {
            return None;
        }
        self.aliases.insert("start".into(), name);
        Some(map)
    }

    /// How many binders a step obligation of a claim with no assumptions and no `by` takes:
    /// the step's locals, then the claim before it.
    pub(crate) fn transition_arity(t: &Transition) -> usize {
        Self::transition_locals(t).len() + 1
    }

    fn transition_locals(t: &Transition) -> Vec<u32> {
        let mut v = t.params.clone();
        v.extend(&t.hidden);
        v.push(t.s);
        v.extend(&t.hyps);
        v
    }

    /// `X.after cfg params hidden s hyps`.
    pub(crate) fn after_term(&self, t: &Transition) -> Ex {
        let mut args = vec![core::local(self.cfg_local)];
        args.extend(Self::transition_locals(t).into_iter().map(core::local));
        core::apps(core::cnst(&format!("{}.after", self.k(&t.name))), args)
    }

    pub(crate) fn declare_transitions(
        &mut self,
        map: &HashMap<u32, Ex>,
        actions: &mut [Transition],
        env: &mut [Transition],
    ) -> bool {
        let state = core::cnst(&self.k("State"));
        let cfg = self.cfg_local;
        for t in actions.iter_mut().chain(env.iter_mut()) {
            let locals = Self::transition_locals(t);
            self.finish(map, &locals);
            t.fields = t
                .fields
                .iter()
                .map(|f| self.core.replace_locals(&self.core.zonk(f), map))
                .collect();
            let mk = core::apps(core::cnst(&self.k("State.mk")), t.fields.clone());
            let mut binders = vec![cfg];
            binders.extend(&locals);
            let value = self.core.lams(&binders, mk);
            let ty = self.core.pis(&binders, state.clone());
            let name = format!("{}.after", self.k(&t.name));
            let what = describe(t);
            if !self.add_def(t.span, &what, &name, &ty, &value) {
                return false;
            }
            self.aliases.insert(format!("{}.after", t.name), name);
        }
        // Names of actions and of environment steps, and the two transition relations.
        for (family, rel, list) in [
            ("Action", "fires", &*actions),
            ("Environment", "happens", &*env),
        ] {
            let fam = self.k(family);
            let mut ctors = Vec::new();
            for t in list {
                let ty = self.core.pis(&t.params, core::cnst(&fam));
                ctors.push((
                    Name::new(&format!("{fam}.{}", t.name)),
                    self.core.to_kernel(&ty),
                ));
            }
            let ind = InductiveDecl {
                params: vec![],
                types: vec![InductiveType {
                    name: Name::new(&fam),
                    ty: allium_kernel::Term::type_(0),
                    ctors,
                }],
            };
            if !self.add_decl(self.component.span, family, Decl::Inductive(ind)) {
                return false;
            }
            let reln = self.k(rel);
            let mut rctors = Vec::new();
            for t in list {
                let label = core::apps(
                    core::cnst(&format!("{fam}.{}", t.name)),
                    t.params.iter().map(|p| core::local(*p)),
                );
                let concl = core::apps(
                    core::cnst(&reln),
                    [core::local(cfg), label, core::local(t.s), self.after_term(t)],
                );
                let ty = self.core.pis(&Self::transition_locals(t), concl);
                rctors.push((
                    Name::new(&format!("{}.{rel}", self.k(&t.name))),
                    self.core.to_kernel_under(&ty, &[cfg]),
                ));
            }
            let a = self.core.fresh_local("_", core::cnst(&fam));
            let s1 = self.core.fresh_local("_", state.clone());
            let s2 = self.core.fresh_local("_", state.clone());
            let rel_ty = self.core.pis(&[a, s1, s2], core::prop());
            let ind = InductiveDecl {
                params: vec![(
                    Name::new("cfg"),
                    allium_kernel::Term::constant(self.k(&self.settings_name).as_str(), vec![]),
                )],
                types: vec![InductiveType {
                    name: Name::new(&reln),
                    ty: self.core.to_kernel(&rel_ty),
                    ctors: rctors,
                }],
            };
            if !self.add_decl(self.component.span, rel, Decl::Inductive(ind)) {
                return false;
            }
        }
        true
    }

    pub(crate) fn declare_claims(&mut self, map: &HashMap<u32, Ex>, claims: &mut [ClaimInfo]) -> bool {
        let state = core::cnst(&self.k("State"));
        let settings = core::cnst(&self.k(&self.settings_name));
        let cfg = self.cfg_local;
        for c in claims.iter_mut() {
            self.finish(map, &[c.s]);
            c.body = self.core.replace_locals(&self.core.zonk(&c.body), map);
            c.assuming = c
                .assuming
                .iter()
                .map(|a| self.core.replace_locals(&self.core.zonk(a), map))
                .collect();
            let value = self.core.lams(&[cfg, c.s], c.body.clone());
            let ty = self.core.arrow(state.clone(), core::prop());
            let ty = self.core.arrow(settings.clone(), ty);
            let name = self.k(&c.name);
            if !self.add_def(c.span, &format!("`{}`", c.name), &name, &ty, &value) {
                return false;
            }
            self.aliases.insert(c.name.clone(), name);
        }
        // The relies, together: each must hold after every environment step.
        let s = self.core.fresh_local("s", state.clone());
        let t = self.core.fresh_local("t", state.clone());
        let mut body: Option<Ex> = None;
        // No relies since the claim semantics of 2026-12-08: the environment is the providers,
        // whose actions are taken as their specs give them. Kept as `True` for the library's
        // `System`, which has a rely slot.
        for c in claims.iter().filter(|_| false).rev() {
            let at_t = core::apps(core::cnst(&self.k(&c.name)), [core::local(cfg), core::local(t)]);
            body = Some(match body {
                None => at_t,
                Some(b) => core::apps(core::cnst("And"), [at_t, b]),
            });
        }
        let body = body.unwrap_or_else(|| core::cnst("True"));
        let value = self.core.lams(&[cfg, s, t], body);
        let ty = self.core.pis(&[cfg, s, t], core::prop());
        if !self.add_def(self.component.span, "the relies", &self.k("relies"), &ty, &value) {
            return false;
        }
        // The system for a configuration.
        let sys = core::apps(
            core::cnst("make_system"),
            [
                state.clone(),
                core::cnst(&self.k("Action")),
                core::cnst(&self.k("Environment")),
                core::apps(core::cnst("starts_at"), [state.clone(), core::cnst(&self.k("start"))]),
                core::app(core::cnst(&self.k("fires")), core::local(cfg)),
                core::app(core::cnst(&self.k("happens")), core::local(cfg)),
                core::app(core::cnst(&self.k("relies")), core::local(cfg)),
            ],
        );
        let value = self.core.lam(cfg, sys);
        let ty = self.core.arrow(settings, core::cnst("System"));
        let ok = self.add_def(self.component.span, "the system", &self.k("system"), &ty, &value);
        self.aliases.insert("system".into(), self.k("system"));
        ok
    }

    // ---- Obligations --------------------------------------------------------------------

    fn claim_at(&self, c: &str, s: Ex) -> Ex {
        core::apps(core::cnst(&self.k(c)), [core::local(self.cfg_local), s])
    }

    /// Does claim `c` cover runs that take step `t`? Every run: what the environment may do is
    /// what its providers' actions allow (claim semantics, 2026-12-08).
    fn admits(_c: &ClaimInfo, _t: &Transition) -> bool {
        true
    }

    /// `by` must name a guarantee that exists.
    fn check_by(&mut self, guarantees: &[&ClaimInfo]) -> bool {
        let mut valid = true;
        for c in guarantees {
            let decl = format!("guarantee `{}`", c.name);
            for b in &c.by {
                if !guarantees.iter().any(|g| &g.name == b) {
                    self.err(c.span, &decl, format!("`by {b}`: `{b}` is not a guarantee this spec elaborates"));
                    valid = false;
                }
            }
        }
        valid
    }

    /// The obligations of every guarantee, and for each the generated `holds-if`.
    pub(crate) fn obligations(
        &mut self,
        actions: &[Transition],
        env: &[Transition],
        claims: &[ClaimInfo],
    ) -> (Vec<Obligation>, Vec<GuaranteeInfo>) {
        let has_relies = false;
        let rely_names: Vec<String> = Vec::new();
        // Claims about the state after one step (`@ after X`) and asserted claims have no
        // inductive obligations: the search checks them.
        let guarantees: Vec<&ClaimInfo> =
            claims.iter().filter(|c| c.role == ClaimRole::Guarantee && c.after.is_none()).collect();
        if !self.check_by(&guarantees) {
            return (Vec::new(), Vec::new());
        }
        let cfg = self.cfg_local;
        let state = core::cnst(&self.k("State"));
        let mut obligations = Vec::new();
        // Each claim's obligations by step: 0 initially, then the actions, then the environment.
        let mut index: HashMap<String, HashMap<usize, usize>> = HashMap::new();
        for c in &guarantees {
            let mut mine: HashMap<usize, usize> = HashMap::new();
            // Assumptions are hypotheses of every obligation.
            let asm: Vec<u32> = c
                .assuming
                .iter()
                .map(|a| self.core.fresh_local("assuming", a.clone()))
                .collect();
            let mut details_common = Vec::new();
            if !c.assuming_text.is_empty() {
                details_common.push(format!("claimed only where {}", c.assuming_text.join(", ")));
            }
            // Holds initially.
            {
                let stmt = self.claim_at(&c.name, core::cnst(&self.k("start")));
                let stmt = self.core.pis(&asm, stmt);
                let headline = format!("{} holds initially", crate::pending::claim_words(&c.name));
                let o = self.add_obligation(c, "initially", headline, details_common.clone(), stmt, None);
                mine.insert(0, obligations.len());
                obligations.push(o);
            }
            for (k, t) in actions.iter().chain(env).enumerate() {
                if !Self::admits(c, t) {
                    continue;
                }
                let mut binders = asm.clone();
                binders.extend(Self::transition_locals(t));
                let after = self.after_term(t);
                let mut details = Vec::new();
                if !t.guard_text.is_empty() {
                    details.push(format!("when {}", t.guard_text.join(", ")));
                }
                if t.origin != Origin::Action && has_relies {
                    let r = core::apps(
                        core::cnst(&self.k("relies")),
                        [core::local(cfg), core::local(t.s), after.clone()],
                    );
                    binders.push(self.core.fresh_local("rely", r));
                    details.push(format!("under rely {}", rely_names.join(", ")));
                }
                for b in &c.by {
                    let p = self.claim_at(b, core::local(t.s));
                    binders.push(self.core.fresh_local(b, p));
                }
                if !c.by.is_empty() {
                    details.push(format!(
                        "by {}",
                        c.by.iter().map(|b| crate::pending::claim_words(b)).collect::<Vec<_>>().join(", ")
                    ));
                }
                details.extend(details_common.iter().cloned());
                let before = self.claim_at(&c.name, core::local(t.s));
                binders.push(self.core.fresh_local(&c.name, before));
                let stmt = self.core.pis(&binders, self.claim_at(&c.name, after));
                let what = match &t.origin {
                    Origin::Action | Origin::With(_) => format!("action `{}`", t.signature),
                    Origin::Environment(_) => format!("environment step `{}`", t.signature),
                };
                let headline = format!("{what} preserves {}", crate::pending::claim_words(&c.name));
                let o = self.add_obligation(c, &t.signature, headline, details, stmt, Some(k));
                mine.insert(1 + k, obligations.len());
                obligations.push(o);
            }
            index.insert(c.name.clone(), mine);
        }
        // For each guarantee, the proof that its obligations (and those of what it rests on)
        // give it in every reachable state of the runs it is claimed for.
        let mut infos = Vec::new();
        for c in &guarantees {
            let closure = closure_of(&c.name, &guarantees);
            let steps: Vec<usize> = std::iter::once(0)
                .chain(
                    actions
                        .iter()
                        .chain(env)
                        .enumerate()
                        .filter(|(_, t)| Self::admits(c, t))
                        .map(|(k, _)| 1 + k),
                )
                .collect();
            let mut obls = Vec::new();
            let mut missing = false;
            for m in &closure {
                for k in &steps {
                    match index[m].get(k) {
                        Some(o) => obls.push(*o),
                        None => missing = true,
                    }
                }
            }
            if missing {
                // The tolerance check above makes this impossible; report it as a bug if not.
                self.err(
                    c.span,
                    &format!("guarantee `{}`", c.name),
                    "internal error: a guarantee it rests on has no obligation for a step it is claimed for \
                     (a bug in the elaborator, not in the spec)",
                );
                continue;
            }
            let mut asms = Vec::new();
            for m in &closure {
                let mc = guarantees.iter().find(|g| &g.name == m).unwrap();
                for i in 0..mc.assuming.len() {
                    asms.push((m.clone(), i));
                }
            }
            let excluded: Vec<String> = env
                .iter()
                .filter(|t| !Self::admits(c, t))
                .map(|t| t.name.clone())
                .collect();
            let Some((system, in_claim)) = self.system_for(c, env, &excluded) else {
                continue;
            };
            let name = format!("{}.holds-if", self.k(&c.name));
            let ok = self.holds_if(HoldsIf {
                name: &name,
                g: c,
                closure: &closure,
                steps: &steps,
                obls: &obls,
                asms: &asms,
                all: &obligations,
                actions,
                env,
                guarantees: &guarantees,
                state: &state,
                has_relies,
                system: &system,
                in_claim: in_claim.as_deref(),
            });
            if ok {
                self.aliases.insert(format!("{}.holds-if", c.name), name.clone());
                infos.push(GuaranteeInfo {
                    name: c.name.clone(),
                    closure,
                    obligations: obls,
                    assumptions: asms,
                    holds_if: name,
                    system,
                    excluded,
                });
            }
        }
        (obligations, infos)
    }

    /// The system a guarantee is claimed for: the whole system, or, where it does not tolerate
    /// some hazard, the system whose environment never takes that hazard. Gives the system (a
    /// function of the settings) and, in the second case, the predicate on environment steps
    /// that says which it takes.
    fn system_for(&mut self, g: &ClaimInfo, env: &[Transition], excluded: &[String]) -> Option<(String, Option<String>)> {
        if excluded.is_empty() {
            return Some((self.k("system"), None));
        }
        let fam = self.k("Environment");
        let settings = core::cnst(&self.k(&self.settings_name));
        let state = core::cnst(&self.k("State"));
        // in-claim e: true for the steps the claim covers, false for the hazards it leaves out.
        let any = self.core.fresh_local("_", core::cnst(&fam));
        let motive = self.core.lam(any, core::prop());
        let mut rec = core::apps(core::cnst_l(&format!("{fam}.rec"), 1), [motive]);
        for t in env {
            let fresh: Vec<u32> = t
                .params
                .iter()
                .map(|p| {
                    let info = self.core.local_info(*p).clone();
                    self.core.fresh_local(&info.name, info.ty)
                })
                .collect();
            let v = if excluded.contains(&t.name) { "False" } else { "True" };
            rec = core::app(rec, self.core.lams(&fresh, core::cnst(v)));
        }
        let e = self.core.fresh_local("e", core::cnst(&fam));
        let value = self.core.lam(e, core::app(rec, core::local(e)));
        let ty = self.core.arrow(core::cnst(&fam), core::prop());
        let in_claim = format!("{}.in-claim", self.k(&g.name));
        if !self.add_def(g.span, &format!("guarantee `{}`", g.name), &in_claim, &ty, &value) {
            return None;
        }
        // The system with its environment's steps limited to those.
        let cfg = self.cfg_local;
        let (e, s, t) = (
            self.core.fresh_local("e", core::cnst(&fam)),
            self.core.fresh_local("s", state.clone()),
            self.core.fresh_local("t", state.clone()),
        );
        let limited = core::apps(
            core::cnst("And"),
            [
                core::apps(
                    core::cnst(&self.k("happens")),
                    [core::local(cfg), core::local(e), core::local(s), core::local(t)],
                ),
                core::app(core::cnst(&in_claim), core::local(e)),
            ],
        );
        let happens = self.core.lams(&[e, s, t], limited);
        let sys = core::apps(
            core::cnst("make_system"),
            [
                state.clone(),
                core::cnst(&self.k("Action")),
                core::cnst(&fam),
                core::apps(core::cnst("starts_at"), [state.clone(), core::cnst(&self.k("start"))]),
                core::app(core::cnst(&self.k("fires")), core::local(cfg)),
                happens,
                core::app(core::cnst(&self.k("relies")), core::local(cfg)),
            ],
        );
        let value = self.core.lam(cfg, sys);
        let ty = self.core.arrow(settings, core::cnst("System"));
        let name = format!("{}.system", self.k(&g.name));
        if !self.add_def(g.span, &format!("guarantee `{}`", g.name), &name, &ty, &value) {
            return None;
        }
        self.aliases.insert(format!("{}.in-claim", g.name), in_claim.clone());
        self.aliases.insert(format!("{}.system", g.name), name.clone());
        Some((name, Some(in_claim)))
    }

    /// An obligation of claim `c`, named after the claim and the step that raises it (`stem`:
    /// `initially`, or the step's signature), never after its position, so a stored proof that
    /// mentions it survives edits elsewhere in the spec (night plan item 24, after Rattle's
    /// stable obligation names). Two steps that read the same in a name are told apart by a count.
    fn add_obligation(&mut self, c: &ClaimInfo, stem: &str, headline: String, details: Vec<String>, stmt: Ex, step: Option<usize>) -> Obligation {
        let base = format!("{}.obligation.{}.{}", self.comp, c.name, kernel_word(stem));
        let mut kname = base.clone();
        let mut n = 1;
        while self.core.env.get(&allium_kernel::Name::new(&kname)).is_some() {
            n += 1;
            kname = format!("{base}~{n}");
        }
        let settings = core::cnst(&self.k(&self.settings_name));
        let value = self.core.lam(self.cfg_local, stmt);
        let ty = self.core.arrow(settings, core::prop());
        self.add_def(c.span, &headline, &kname, &ty, &value);
        Obligation {
            claim: c.name.clone(),
            headline,
            details,
            kname,
            step,
        }
    }

    fn holds_if(&mut self, h: HoldsIf<'_>) -> bool {
        let HoldsIf { name, g, closure, steps, obls, asms, all, actions, env, guarantees, state, has_relies, system, in_claim } = h;
        let cfg = self.cfg_local;
        let cfg_e = core::local(cfg);
        let sys = core::app(core::cnst(system), cfg_e.clone());
        // Binders: the assumptions, then the obligations.
        let mut asm_locals: HashMap<(String, usize), u32> = HashMap::new();
        let mut binders = vec![cfg];
        for (c, i) in asms {
            let gc = guarantees.iter().find(|x| &x.name == c).unwrap();
            let id = self.core.fresh_local("assuming", gc.assuming[*i].clone());
            asm_locals.insert((c.clone(), *i), id);
            binders.push(id);
        }
        // The obligation of claim `c` for step `k` (0 = initially, then actions, then env).
        let mut obl_locals: HashMap<(String, usize), u32> = HashMap::new();
        let mut it = obls.iter();
        for c in closure {
            for k in steps {
                let o = *it.next().unwrap();
                let ty = core::app(core::cnst(&all[o].kname), cfg_e.clone());
                let id = self.core.fresh_local("obligation", ty);
                obl_locals.insert((c.clone(), *k), id);
                binders.push(id);
            }
        }
        let obl_of = |c: &str, k: usize| -> u32 { obl_locals[&(c.to_string(), k)] };
        let props_at = |this: &Elab<'s>, s: &Ex| -> Vec<Ex> {
            closure.iter().map(|c| this.claim_at(c, s.clone())).collect()
        };
        // inv s = the closure's claims, together.
        let xs = self.core.fresh_local("s", state.clone());
        let inv_body = conj(&props_at(self, &core::local(xs)));
        let inv = self.core.lam(xs, inv_body);
        let asm_args = |c: &str| -> Vec<Ex> {
            let gc = guarantees.iter().find(|x| x.name == c).unwrap();
            (0..gc.assuming.len())
                .map(|i| core::local(asm_locals[&(c.to_string(), i)]))
                .collect()
        };
        // Initially.
        let start = core::cnst(&self.k("start"));
        let init_props = props_at(self, &start);
        let init_proofs: Vec<Ex> = closure
            .iter()
            .map(|c| core::apps(core::local(obl_of(c, 0)), asm_args(c)))
            .collect();
        let init = core::apps(
            core::cnst("holds_at_start"),
            [state.clone(), start.clone(), inv.clone(), conj_intro(&init_props, &init_proofs)],
        );
        let in_claim_of = |e: Ex| -> Option<Ex> { in_claim.map(|ic| core::app(core::cnst(ic), e)) };
        // One minor premise per transition. An environment step the guarantee is not claimed
        // for is ruled out by `in-claim`, which is false for it.
        let minor = |this: &mut Elab<'s>, t: &Transition, k: usize, is_env: bool| -> Ex {
            let pre = props_at(this, &core::local(t.s));
            let post = props_at(this, &this.after_term(t));
            let label = core::apps(
                core::cnst(&format!("{}.{}", this.k("Environment"), t.name)),
                t.params.iter().map(|p| core::local(*p)),
            );
            let adm = if is_env {
                in_claim_of(label).map(|ty| this.core.fresh_local("in-claim", ty))
            } else {
                None
            };
            let h = this.core.fresh_local("before", conj(&pre));
            let r = if is_env {
                let rt = core::apps(
                    core::cnst(&this.k("relies")),
                    [cfg_e.clone(), core::local(t.s), this.after_term(t)],
                );
                Some(this.core.fresh_local("rely", rt))
            } else {
                None
            };
            let admitted = !is_env || steps.contains(&k);
            let body = if admitted {
                let proofs: Vec<Ex> = closure
                    .iter()
                    .map(|c| {
                        let gc = guarantees.iter().find(|x| &x.name == c).unwrap();
                        let mut args = asm_args(c);
                        args.extend(Self::transition_locals(t).into_iter().map(core::local));
                        if t.origin != Origin::Action && has_relies {
                            args.push(core::local(r.unwrap()));
                        }
                        for b in &gc.by {
                            let bi = closure.iter().position(|x| x == b).unwrap();
                            args.push(proj(&pre, bi, core::local(h)));
                        }
                        let ci = closure.iter().position(|x| x == c).unwrap();
                        args.push(proj(&pre, ci, core::local(h)));
                        core::apps(core::local(obl_of(c, k)), args)
                    })
                    .collect();
                conj_intro(&post, &proofs)
            } else {
                core::apps(core::cnst("impossible"), [conj(&post), core::local(adm.unwrap())])
            };
            let mut lam_binders = Self::transition_locals(t);
            lam_binders.extend(adm);
            lam_binders.push(h);
            lam_binders.extend(r);
            this.core.lams(&lam_binders, body)
        };
        // Actions.
        let fam_a = core::cnst(&self.k("Action"));
        let a = self.core.fresh_local("a", fam_a.clone());
        let s = self.core.fresh_local("s", state.clone());
        let t = self.core.fresh_local("t", state.clone());
        let fires = |a: u32, s: u32, t: u32, this: &Elab<'s>| {
            core::apps(
                core::cnst(&this.k("fires")),
                [cfg_e.clone(), core::local(a), core::local(s), core::local(t)],
            )
        };
        let h = self.core.fresh_local("h", core::app(inv.clone(), core::local(s)));
        let f = self.core.fresh_local("f", fires(a, s, t, self));
        let (ma, ms, mt) = (
            self.core.fresh_local("a", fam_a.clone()),
            self.core.fresh_local("s", state.clone()),
            self.core.fresh_local("t", state.clone()),
        );
        let mf = self.core.fresh_local("_", fires(ma, ms, mt, self));
        let mbody = self.core.arrow(
            core::app(inv.clone(), core::local(ms)),
            core::app(inv.clone(), core::local(mt)),
        );
        let motive = self.core.lams(&[ma, ms, mt, mf], mbody);
        // A relation with no cases (no actions) eliminates into any sort, so its recursor takes
        // the motive's level.
        let rec_name = format!("{}.rec", self.k("fires"));
        let polymorphic = self.core.env.get(&Name::new(&rec_name)).is_some_and(|i| !i.level_params.is_empty());
        let fires_rec = if polymorphic { core::cnst_l(&rec_name, 0) } else { core::cnst(&rec_name) };
        let mut rec = core::apps(fires_rec, [cfg_e.clone(), motive]);
        for (i, tr) in actions.iter().enumerate() {
            let m = minor(self, tr, 1 + i, false);
            rec = core::app(rec, m);
        }
        let rec = core::apps(
            rec,
            [core::local(a), core::local(s), core::local(t), core::local(f), core::local(h)],
        );
        let acts = self.core.lams(&[a, s, t, h, f], rec);
        // Environment steps.
        let fam_e = core::cnst(&self.k("Environment"));
        let relies = |s: u32, t: u32, this: &Elab<'s>| {
            core::apps(
                core::cnst(&this.k("relies")),
                [cfg_e.clone(), core::local(s), core::local(t)],
            )
        };
        let happens = |e: u32, s: u32, t: u32, this: &Elab<'s>| {
            core::apps(
                core::cnst(&this.k("happens")),
                [cfg_e.clone(), core::local(e), core::local(s), core::local(t)],
            )
        };
        let e = self.core.fresh_local("e", fam_e.clone());
        let s = self.core.fresh_local("s", state.clone());
        let t = self.core.fresh_local("t", state.clone());
        let h = self.core.fresh_local("h", core::app(inv.clone(), core::local(s)));
        // The step taken: `happens`, and, for a limited system, that the claim covers it.
        let o_ty = match in_claim_of(core::local(e)) {
            None => happens(e, s, t, self),
            Some(ic) => core::apps(core::cnst("And"), [happens(e, s, t, self), ic]),
        };
        let o = self.core.fresh_local("o", o_ty);
        let r = self.core.fresh_local("r", relies(s, t, self));
        let (me, ms, mt) = (
            self.core.fresh_local("e", fam_e.clone()),
            self.core.fresh_local("s", state.clone()),
            self.core.fresh_local("t", state.clone()),
        );
        let mo = self.core.fresh_local("_", happens(me, ms, mt, self));
        let inner = self.core.arrow(relies(ms, mt, self), core::app(inv.clone(), core::local(mt)));
        let mut mbody = self.core.arrow(core::app(inv.clone(), core::local(ms)), inner);
        if let Some(ic) = in_claim_of(core::local(me)) {
            mbody = self.core.arrow(ic, mbody);
        }
        let motive = self.core.lams(&[me, ms, mt, mo], mbody);
        // A recursor that may eliminate into any sort (no environment step, or one: a queue's
        // `room` alone, 2026-12-12) takes the motive's level; ask the kernel which this one is.
        let rec_name = format!("{}.rec", self.k("happens"));
        let polymorphic = self.core.env.get(&Name::new(&rec_name)).is_some_and(|i| !i.level_params.is_empty());
        let happens_rec = if polymorphic { core::cnst_l(&rec_name, 0) } else { core::cnst(&rec_name) };
        let mut rec = core::apps(happens_rec, [cfg_e.clone(), motive]);
        for (i, tr) in env.iter().enumerate() {
            let m = minor(self, tr, 1 + actions.len() + i, true);
            rec = core::app(rec, m);
        }
        let rec = match in_claim_of(core::local(e)) {
            None => core::apps(
                rec,
                [core::local(e), core::local(s), core::local(t), core::local(o), core::local(h), core::local(r)],
            ),
            Some(ic) => {
                let hp = happens(e, s, t, self);
                let left = core::apps(core::cnst("And.left"), [hp.clone(), ic.clone(), core::local(o)]);
                let right = core::apps(core::cnst("And.right"), [hp, ic, core::local(o)]);
                core::apps(
                    rec,
                    [core::local(e), core::local(s), core::local(t), left, right, core::local(h), core::local(r)],
                )
            }
        };
        let envs = self.core.lams(&[e, s, t, h, o, r], rec);
        // Put together with the library's rules.
        let keep = core::apps(core::cnst("preserved_by_cases"), [sys.clone(), inv.clone(), acts, envs]);
        let gs = self.core.fresh_local("s", state.clone());
        let gh = self.core.fresh_local("h", core::app(inv.clone(), core::local(gs)));
        let gi = closure.iter().position(|x| x == &g.name).unwrap();
        let strong_body = proj(&props_at(self, &core::local(gs)), gi, core::local(gh));
        let strong = self.core.lams(&[gs, gh], strong_body);
        let g_pred = core::app(core::cnst(&self.k(&g.name)), cfg_e.clone());
        // For a proof's `holds` (2026-12-12): its `init` and `step`, as the verification library's
        // `Invariant` takes them, from the same obligations.
        let is_proof = self.info.is_some_and(|c| c.proofs.iter().any(|p| p.holds == g.name));
        if is_proof {
            let a = core::apps(core::cnst("holds_initially"), [sys.clone(), inv.clone()]);
            let b = core::apps(core::cnst("preserved_by_every_step"), [sys.clone(), inv.clone()]);
            let both = core::apps(core::cnst("And"), [a.clone(), b.clone()]);
            let pair = core::apps(core::cnst("And.intro"), [a, b, init.clone(), keep.clone()]);
            let ty = self.core.pis(&binders, both);
            let value = self.core.lams(&binders, pair);
            if !self.add_def(g.span, &format!("guarantee `{}`", g.name), &format!("{name}.parts"), &ty, &value) {
                return false;
            }
        }
        let proof = core::apps(
            core::cnst("supporting_invariant_rule"),
            [sys.clone(), inv.clone(), g_pred.clone(), init, keep, strong],
        );
        let value = self.core.lams(&binders, proof);
        let concl = core::apps(core::cnst("always"), [sys, g_pred]);
        let ty = self.core.pis(&binders, concl);
        self.add_def(g.span, &format!("guarantee `{}`", g.name), name, &ty, &value)
    }
}

/// What `holds_if` needs to build one guarantee's generated proof.
struct HoldsIf<'a> {
    name: &'a str,
    g: &'a ClaimInfo,
    closure: &'a [String],
    /// The steps the guarantee is claimed for: 0 initially, then actions and environment steps.
    steps: &'a [usize],
    obls: &'a [usize],
    asms: &'a [(String, usize)],
    all: &'a [Obligation],
    actions: &'a [Transition],
    env: &'a [Transition],
    guarantees: &'a [&'a ClaimInfo],
    state: &'a Ex,
    has_relies: bool,
    system: &'a str,
    in_claim: Option<&'a str>,
}

/// `a`, `a and b`, `a, b and c`.
pub fn and_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [a] => a.clone(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
    }
}

fn closure_of(g: &str, guarantees: &[&ClaimInfo]) -> Vec<String> {
    let mut out = vec![g.to_string()];
    let mut i = 0;
    while i < out.len() {
        let c = guarantees.iter().find(|x| x.name == out[i]).unwrap();
        for b in &c.by {
            if !out.contains(b) {
                out.push(b.clone());
            }
        }
        i += 1;
    }
    out
}

/// `p0 ∧ (p1 ∧ (... ∧ pn))`.
pub(crate) fn conj(ps: &[Ex]) -> Ex {
    match ps {
        [] => core::cnst("True"),
        [p] => p.clone(),
        [p, rest @ ..] => core::apps(core::cnst("And"), [p.clone(), conj(rest)]),
    }
}

fn conj_intro(ps: &[Ex], proofs: &[Ex]) -> Ex {
    match (ps, proofs) {
        ([], _) => core::cnst("True.intro"),
        ([_], [p]) => p.clone(),
        ([p, rest @ ..], [q, qs @ ..]) => core::apps(
            core::cnst("And.intro"),
            [p.clone(), conj(rest), q.clone(), conj_intro(rest, qs)],
        ),
        _ => unreachable!("one proof per proposition"),
    }
}

fn proj(ps: &[Ex], i: usize, h: Ex) -> Ex {
    match ps {
        [_] => h,
        [p, rest @ ..] => {
            if i == 0 {
                core::apps(core::cnst("And.left"), [p.clone(), conj(rest), h])
            } else {
                proj(
                    rest,
                    i - 1,
                    core::apps(core::cnst("And.right"), [p.clone(), conj(rest), h]),
                )
            }
        }
        [] => unreachable!(),
    }
}

pub(crate) fn describe(t: &Transition) -> String {
    match t.origin {
        Origin::Action | Origin::With(_) => format!("action `{}`", t.name),
        Origin::Environment(_) => format!("environment step `{}`", t.name),
    }
}

/// Text as one word of a kernel name: the kernel's format ends a name at white space, a
/// parenthesis or `;`, and a dump reads `name: ...`, so each run of those and `:` becomes one `-`.
pub(crate) fn kernel_word(text: &str) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        if ch.is_whitespace() || matches!(ch, '(' | ')' | ';' | ':') {
            if !out.ends_with('-') {
                out.push('-');
            }
        } else {
            out.push(ch);
        }
    }
    out.trim_matches('-').to_string()
}
