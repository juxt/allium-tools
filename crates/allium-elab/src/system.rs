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
//! | `G.holds_if` | the generated proof: the obligations give `always (system cfg) G` |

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
            let role = if c.role == ClaimRole::Rely { "rely" } else { "guarantee" };
            ok &= report(self, &c.body.clone(), c.span, &format!("{role} `{}`", c.name));
        }
        ok
    }

    fn map_stubs(&self) -> HashMap<u32, Ex> {
        let mut m = HashMap::new();
        m.insert(self.state_stub, core::cnst(&self.k("State")));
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
        let mut fields = Vec::new();
        for st in self.states.clone() {
            let v = match st.kind {
                StateKind::Predicate => self.core.lams(&st.params, core::cnst("False")),
                StateKind::Number => self.core.lams(&st.params, core::cnst("Nat.zero")),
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
                    allium_kernel::Term::constant(self.k("Settings").as_str(), vec![]),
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
        let settings = core::cnst(&self.k("Settings"));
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
        for c in claims.iter().filter(|c| c.role == ClaimRole::Rely).rev() {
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

    /// The obligations of every guarantee, and for each the generated `holds_if`.
    pub(crate) fn obligations(
        &mut self,
        actions: &[Transition],
        env: &[Transition],
        claims: &[ClaimInfo],
    ) -> (Vec<Obligation>, Vec<GuaranteeInfo>) {
        let has_relies = claims.iter().any(|c| c.role == ClaimRole::Rely);
        let rely_names: Vec<String> = claims
            .iter()
            .filter(|c| c.role == ClaimRole::Rely)
            .map(|c| format!("`{}`", c.name))
            .collect();
        let guarantees: Vec<&ClaimInfo> =
            claims.iter().filter(|c| c.role == ClaimRole::Guarantee).collect();
        let hazards: Vec<String> = env
            .iter()
            .filter(|t| t.origin != Origin::Action)
            .map(|t| t.name.clone())
            .collect();
        // `by` and `tolerates` must name what exists.
        let mut valid = true;
        for c in &guarantees {
            for b in &c.by {
                if !guarantees.iter().any(|g| &g.name == b) {
                    self.err(
                        c.span,
                        &format!("guarantee `{}`", c.name),
                        format!("`by {b}`: `{b}` is not a guarantee this increment elaborates"),
                    );
                    valid = false;
                }
            }
            for h in &c.tolerates {
                if !hazards.contains(h) {
                    self.err(
                        c.span,
                        &format!("guarantee `{}`", c.name),
                        format!("`tolerates {h}`: there is no hazard `{h}`"),
                    );
                    valid = false;
                }
            }
        }
        if !valid {
            return (Vec::new(), Vec::new());
        }
        let cfg = self.cfg_local;
        let state = core::cnst(&self.k("State"));
        let mut obligations = Vec::new();
        let mut index: HashMap<String, Vec<usize>> = HashMap::new();
        for c in &guarantees {
            let mut mine = Vec::new();
            // Assumptions are hypotheses of every obligation.
            let asm: Vec<u32> = c
                .assuming
                .iter()
                .map(|a| self.core.fresh_local("assuming", a.clone()))
                .collect();
            let mut details_common = Vec::new();
            if !c.assuming_text.is_empty() {
                details_common.push(format!("assuming {}", c.assuming_text.join(", ")));
            }
            // Holds initially.
            {
                let stmt = self.claim_at(&c.name, core::cnst(&self.k("start")));
                let stmt = self.core.pis(&asm, stmt);
                let headline = format!("`{}` holds initially", c.name);
                mine.push(self.add_obligation(c, headline, details_common.clone(), stmt));
            }
            for t in actions.iter().chain(env) {
                let mut binders = asm.clone();
                binders.extend(Self::transition_locals(t));
                let after = self.after_term(t);
                let mut details = Vec::new();
                if t.origin == Origin::Hazard {
                    details.extend(t.guard_text.iter().cloned());
                } else if !t.guard_text.is_empty() {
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
                        c.by.iter().map(|b| format!("`{b}`")).collect::<Vec<_>>().join(", ")
                    ));
                }
                details.extend(details_common.iter().cloned());
                let before = self.claim_at(&c.name, core::local(t.s));
                binders.push(self.core.fresh_local(&c.name, before));
                let stmt = self.core.pis(&binders, self.claim_at(&c.name, after));
                let what = match &t.origin {
                    Origin::Action => format!("action `{}`", t.signature),
                    Origin::Contract { boundary, contract } => format!(
                        "environment step `{}` (from `{boundary} : {contract}`)",
                        t.signature
                    ),
                    Origin::Raised { binding } => format!(
                        "environment step `{}` (raised by `{binding}`)",
                        t.signature
                    ),
                    Origin::Hazard => {
                        if c.tolerates.contains(&t.name) {
                            format!("hazard `{}` (tolerated)", t.name)
                        } else {
                            format!("hazard `{}` (not in `tolerates`)", t.name)
                        }
                    }
                };
                let headline = format!("{what} preserves `{}`", c.name);
                mine.push(self.add_obligation(c, headline, details, stmt));
            }
            obligations.extend(mine);
        }
        // Each guarantee's obligations, by position: initially, then actions, then steps.
        let per = 1 + actions.len() + env.len();
        for (i, c) in guarantees.iter().enumerate() {
            index.insert(c.name.clone(), (i * per..(i + 1) * per).collect());
        }
        // For each guarantee, the proof that its obligations (and those of what it rests on)
        // give it in every reachable state.
        let mut infos = Vec::new();
        for c in &guarantees {
            let closure = closure_of(&c.name, &guarantees);
            let mut obls = Vec::new();
            for m in &closure {
                obls.extend(index[m].iter().copied());
            }
            let mut asms = Vec::new();
            for m in &closure {
                let mc = guarantees.iter().find(|g| &g.name == m).unwrap();
                for i in 0..mc.assuming.len() {
                    asms.push((m.clone(), i));
                }
            }
            let name = format!("{}.holds_if", self.k(&c.name));
            if self.holds_if(&name, c, &closure, &obls, &asms, &obligations, actions, env, &guarantees, &state, has_relies) {
                self.aliases.insert(format!("{}.holds_if", c.name), name.clone());
                infos.push(GuaranteeInfo {
                    name: c.name.clone(),
                    closure,
                    obligations: obls,
                    assumptions: asms,
                    holds_if: name,
                });
            }
        }
        (obligations, infos)
    }

    fn add_obligation(&mut self, c: &ClaimInfo, headline: String, details: Vec<String>, stmt: Ex) -> Obligation {
        let n = self
            .core
            .env
            .names()
            .iter()
            .filter(|x| x.as_str().starts_with(&format!("{}.obligation.{}.", self.comp, c.name)))
            .count();
        let kname = format!("{}.obligation.{}.{}", self.comp, c.name, n + 1);
        let settings = core::cnst(&self.k("Settings"));
        let value = self.core.lam(self.cfg_local, stmt);
        let ty = self.core.arrow(settings, core::prop());
        self.add_def(c.span, &headline, &kname, &ty, &value);
        Obligation {
            claim: c.name.clone(),
            headline,
            details,
            kname,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn holds_if(
        &mut self,
        name: &str,
        g: &ClaimInfo,
        closure: &[String],
        obls: &[usize],
        asms: &[(String, usize)],
        all: &[Obligation],
        actions: &[Transition],
        env: &[Transition],
        guarantees: &[&ClaimInfo],
        state: &Ex,
        has_relies: bool,
    ) -> bool {
        let cfg = self.cfg_local;
        let cfg_e = core::local(cfg);
        let sys = core::app(core::cnst(&self.k("system")), cfg_e.clone());
        // Binders: the assumptions, then the obligations.
        let mut asm_locals: HashMap<(String, usize), u32> = HashMap::new();
        let mut binders = vec![cfg];
        for (c, i) in asms {
            let gc = guarantees.iter().find(|x| &x.name == c).unwrap();
            let id = self.core.fresh_local("assuming", gc.assuming[*i].clone());
            asm_locals.insert((c.clone(), *i), id);
            binders.push(id);
        }
        let mut obl_locals: HashMap<usize, u32> = HashMap::new();
        for o in obls {
            let ty = core::app(core::cnst(&all[*o].kname), cfg_e.clone());
            let id = self.core.fresh_local("obligation", ty);
            obl_locals.insert(*o, id);
            binders.push(id);
        }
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
        // The obligation of claim `c` for transition `k` (0 = initially, then actions, then env).
        let obl_of = |c: &str, k: usize| -> u32 {
            let ci = closure.iter().position(|x| x == c).unwrap();
            let per = 1 + actions.len() + env.len();
            obl_locals[&obls[ci * per + k]]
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
        // One minor premise per transition.
        let minor = |this: &mut Elab<'s>, t: &Transition, k: usize, with_rely: bool| -> Ex {
            let pre = props_at(this, &core::local(t.s));
            let post = props_at(this, &this.after_term(t));
            let h = this.core.fresh_local("before", conj(&pre));
            let r = if with_rely {
                let rt = core::apps(
                    core::cnst(&this.k("relies")),
                    [cfg_e.clone(), core::local(t.s), this.after_term(t)],
                );
                Some(this.core.fresh_local("rely", rt))
            } else {
                None
            };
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
            let body = conj_intro(&post, &proofs);
            let mut lam_binders = Self::transition_locals(t);
            lam_binders.push(h);
            if let Some(r) = r {
                lam_binders.push(r);
            }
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
        let mut rec = core::apps(core::cnst(&format!("{}.rec", self.k("fires"))), [cfg_e.clone(), motive]);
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
        let o = self.core.fresh_local("o", happens(e, s, t, self));
        let r = self.core.fresh_local("r", relies(s, t, self));
        let (me, ms, mt) = (
            self.core.fresh_local("e", fam_e.clone()),
            self.core.fresh_local("s", state.clone()),
            self.core.fresh_local("t", state.clone()),
        );
        let mo = self.core.fresh_local("_", happens(me, ms, mt, self));
        let inner = self.core.arrow(relies(ms, mt, self), core::app(inv.clone(), core::local(mt)));
        let mbody = self.core.arrow(core::app(inv.clone(), core::local(ms)), inner);
        let motive = self.core.lams(&[me, ms, mt, mo], mbody);
        let mut rec = core::apps(core::cnst(&format!("{}.rec", self.k("happens"))), [cfg_e.clone(), motive]);
        for (i, tr) in env.iter().enumerate() {
            let m = minor(self, tr, 1 + actions.len() + i, true);
            rec = core::app(rec, m);
        }
        let rec = core::apps(
            rec,
            [
                core::local(e),
                core::local(s),
                core::local(t),
                core::local(o),
                core::local(h),
                core::local(r),
            ],
        );
        let envs = self.core.lams(&[e, s, t, h, o, r], rec);
        // Put together with the library's rules.
        let keep = core::apps(core::cnst("preserved_by_cases"), [sys.clone(), inv.clone(), acts, envs]);
        let gs = self.core.fresh_local("s", state.clone());
        let gh = self.core.fresh_local("h", core::app(inv.clone(), core::local(gs)));
        let gi = closure.iter().position(|x| x == &g.name).unwrap();
        let strong_body = proj(&props_at(self, &core::local(gs)), gi, core::local(gh));
        let strong = self.core.lams(&[gs, gh], strong_body);
        let g_pred = core::app(core::cnst(&self.k(&g.name)), cfg_e.clone());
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
        Origin::Action => format!("action `{}`", t.name),
        Origin::Hazard => format!("hazard `{}`", t.name),
        _ => format!("environment step `{}`", t.name),
    }
}
