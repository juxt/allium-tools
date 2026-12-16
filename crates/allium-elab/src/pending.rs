//! Proof first (allium-rnd DECISIONS.md, 2026-12-11, "verdict strategy and scopes as values"): a
//! claim about a published log, proved for every size through a stronger claim the tool states.
//!
//! A claim such as `lockstep` reads a log's contents. It is rarely inductive as it stands: the
//! design has often already committed to messages the log has not yet taken (a process's unsent
//! messages, an outbox's waiting messages), and the step that appends one of them would break a
//! claim that knew nothing of them. So for each claim reading a log, and each queue of messages
//! pending for that log, the tool states a stronger claim:
//!
//! > the claim holds of the log as it stands extended by any prefix of the pending messages.
//!
//! It implies the claim (the empty prefix: `List.queue-now`), and it is kept by the log's own
//! steps whatever the claim says (`List.queue-append`, `List.queue-drop` in the prelude, checked
//! by the kernel). What remains are the component's own steps, which add messages to the queue or
//! change what the claim reads; each is split into cases by which prefix the log may take, and
//! each case goes to the proof search ([`crate::search`]) with the claim before the step at hand.
//!
//! Where the component has other claims of its own (private, in no contract it satisfies), a
//! second stronger claim uses them as proof steps (2026-12-11: "a private guarantee used as a
//! lemma"): its obligations may assume them, stronger in the same way, before each step, and
//! their obligations are proved alongside.
//!
//! The names here (`lockstep$pending:payments-out.unsent`) are internal; the ledger describes a
//! stronger claim in words ([`claim_words`]).

use crate::behaviour::{ClaimInfo, ClaimRole, Origin, Transition};
use crate::compose::ClaimOwner;
use crate::core::{self, Ex, E};
use allium_prover::build::{self, Arg};
use crate::elab::Elab;
use crate::system::Obligation;
use crate::Elaborated;

/// Marks a stronger claim's name: `CLAIM$pending:QUEUE`.
pub(crate) const MARK: &str = "$pending:";
/// Marks the stronger claim that uses the component's other claims as proof steps.
pub(crate) const STEPS: &str = "$steps";

/// Begins the reason an obligation of a stronger claim stays open when the step's shape, not
/// the argument, is what defeats it: no proof step can help there.
pub const SHAPE: &str = "the shape of the step: ";

/// A route to a claim through a stronger claim.
#[derive(Clone, Debug)]
pub struct PendingRoute {
    /// The claim it proves.
    pub claim: String,
    /// The stronger claim, among the elaborated guarantees.
    pub invariant: String,
    pub log: String,
    /// The state holding the log's contents, and the queue of messages pending for it.
    pub contents: String,
    pub queue: String,
    /// The claims used as proof steps, by their own names.
    pub steps: Vec<String>,
    /// The stronger claims of those steps (what the invariant's obligations assume).
    pub by: Vec<String>,
    /// How many `assuming` conditions the claim has.
    pub assuming: usize,
}

/// A claim's name as an obligation's headline shows it: "`lockstep`", or for a stronger claim
/// "`lockstep` with any part of `payments-out.unsent` appended".
pub fn claim_words(name: &str) -> String {
    match name.split_once(MARK) {
        None => format!("`{name}`"),
        Some((c, rest)) => {
            let q = rest.trim_end_matches(STEPS);
            format!("`{c}` with any part of `{q}` appended")
        }
    }
}

/// The claim a stronger claim strengthens, by name.
pub fn strengthens(name: &str) -> Option<&str> {
    name.split_once(MARK).map(|(c, _)| c)
}

fn mentions_const(e: &Ex, name: &str) -> bool {
    match &**e {
        E::Const(n, _) => n.as_str() == name,
        E::App(f, a) => mentions_const(f, name) || mentions_const(a, name),
        E::Lam(_, t, b) | E::Pi(_, t, b) => mentions_const(t, name) || mentions_const(b, name),
        _ => false,
    }
}

impl<'s> Elab<'s> {
    /// The stronger claims for the claims about logs, and the routes they give.
    pub(crate) fn pending_claims(&mut self, claims: &[ClaimInfo]) -> (Vec<ClaimInfo>, Vec<PendingRoute>) {
        let Some(info) = self.info else { return (Vec::new(), Vec::new()) };
        let names: Vec<String> = self.states.iter().map(|s| s.name.clone()).collect();
        let mut extra = Vec::new();
        let mut routes = Vec::new();
        // A proof's `holds` is checked as written (it states its own strengthening); it is neither
        // strengthened nor used as a proof step.
        let proof_claim = |n: &str| matches!(info.claims.get(n), Some(ClaimOwner::Proof { .. }));
        for c in claims.iter().filter(|c| c.role == ClaimRole::Guarantee && c.after.is_none() && c.by.is_empty() && !proof_claim(&c.name)) {
            for log in &info.logs {
                if !names.contains(&log.contents) || !mentions_const(&c.body, &self.k(&log.contents)) {
                    continue;
                }
                for q in log.queues.iter().filter(|q| names.contains(q)) {
                    let inv = format!("{}{MARK}{q}", c.name);
                    if let Some(ci) = self.declare_pending(c, &log.contents, q, &inv, Vec::new()) {
                        extra.push(ci);
                        routes.push(PendingRoute {
                            claim: c.name.clone(),
                            invariant: inv,
                            log: log.name.clone(),
                            contents: log.contents.clone(),
                            queue: q.clone(),
                            steps: Vec::new(),
                            by: Vec::new(),
                            assuming: c.assuming.len(),
                        });
                    }
                }
            }
        }
        // The component's own claims (private where it satisfies a contract), as proof steps.
        let own = |n: &str| matches!(info.claims.get(n), Some(ClaimOwner::Component));
        let base = routes.clone();
        for r in &base {
            let steps: Vec<&PendingRoute> = base
                .iter()
                .filter(|s| s.claim != r.claim && s.contents == r.contents && s.queue == r.queue && own(&s.claim))
                .collect();
            if steps.is_empty() {
                continue;
            }
            let c = claims.iter().find(|c| c.name == r.claim).unwrap();
            let inv = format!("{}{STEPS}", r.invariant);
            let by: Vec<String> = steps.iter().map(|s| s.invariant.clone()).collect();
            if let Some(ci) = self.declare_pending(c, &r.contents, &r.queue, &inv, by.clone()) {
                extra.push(ci);
                routes.push(PendingRoute {
                    invariant: inv,
                    steps: steps.iter().map(|s| s.claim.clone()).collect(),
                    by,
                    ..r.clone()
                });
            }
        }
        (extra, routes)
    }

    /// `name cfg s := every v. prefix(v, queue(s)) implies c(cfg, s with contents ++ v)`.
    fn declare_pending(&mut self, c: &ClaimInfo, contents: &str, queue: &str, name: &str, by: Vec<String>) -> Option<ClaimInfo> {
        let state = core::cnst(&self.k("State"));
        let settings = core::cnst(&self.k("Settings"));
        let s = self.core.fresh_local("s", state.clone());
        let proj = |this: &Self, n: &str| core::app(core::cnst(&this.k(n)), core::local(s));
        let cs = proj(self, contents);
        let m = entry_type(&mut self.core, &cs)?;
        let v = self.core.fresh_local("v", core::app(core::cnst("List"), m.clone()));
        let fields: Vec<Ex> = self
            .states
            .iter()
            .map(|st| {
                if st.name == contents {
                    core::apps(core::cnst("List.concat"), [m.clone(), proj(self, contents), core::local(v)])
                } else {
                    proj(self, &st.name)
                }
            })
            .collect();
        let mk = core::apps(core::cnst(&self.k("State.mk")), fields);
        let concl = core::apps(core::cnst(&self.k(&c.name)), [core::local(self.cfg_local), mk]);
        let pre = core::apps(core::cnst("List.prefix"), [m, core::local(v), proj(self, queue)]);
        let hv = self.core.fresh_local("pending", pre);
        let body = self.core.pis(&[v, hv], concl);
        let value = self.core.lams(&[self.cfg_local, s], body.clone());
        let ty = self.core.arrow(state, core::prop());
        let ty = self.core.arrow(settings, ty);
        let kname = self.k(name);
        if !self.add_def(c.span, &format!("the stronger claim for `{}`", c.name), &kname, &ty, &value) {
            return None;
        }
        self.aliases.insert(name.to_string(), kname);
        Some(ClaimInfo {
            name: name.to_string(),
            role: ClaimRole::Guarantee,
            span: c.span,
            cfg: c.cfg,
            s,
            body,
            text: c.text.clone(),
            by,
            assuming: c.assuming.clone(),
            assuming_text: c.assuming_text.clone(),
            after: None,
            witness: None,
        })
    }
}

/// `M`, where `l : List M`.
fn entry_type(core: &mut crate::core::Core, l: &Ex) -> Option<Ex> {
    let ty = core.infer(l).ok()?;
    let ty = core.whnf(&ty);
    let (head, args) = core::spine(&ty);
    (core::const_name(&head) == Some("List") && args.len() == 1).then(|| args[0].clone())
}

/// What a step does to the log and to one of its queues.
enum Shape {
    /// Neither changes.
    Unchanged,
    /// The log takes the queue's first message `m`, by the guard `first(queue) = some(m)`.
    Append { m: Ex, guard: Ex },
    /// The queue is emptied; the log is unchanged.
    Drop,
    /// Messages are added at the end of the queue; the log is unchanged.
    Extend { added: Vec<Ex> },
    /// Anything else, with why the stronger claim does not carry over by the rules above.
    Other(String),
}

impl Elaborated {
    fn kn(&self, n: &str) -> String {
        format!("{}.{n}", self.component)
    }

    /// The route whose stronger claim is `invariant`.
    pub fn route_of(&self, invariant: &str) -> Option<&PendingRoute> {
        self.routes.iter().find(|r| r.invariant == invariant)
    }

    /// The facts about the world the search may use (for proofs that satisfy `Invariant`).
    pub(crate) fn world_facts_pub(&mut self) -> Vec<(Ex, Ex)> {
        self.world_facts()
    }

    /// The facts about the world the search may use: the givens' conditions (`key.where`).
    fn world_facts(&mut self) -> Vec<(Ex, Ex)> {
        let mut out = Vec::new();
        let mut names: Vec<String> = self.aliases.iter().filter(|(k, _)| k.ends_with(".where") || k.ends_with(".filter") || k.ends_with(".identity")).map(|(_, v)| v.clone()).collect();
        names.sort();
        for n in names {
            if let Some(info) = self.core.env.get(&allium_kernel::Name::new(&n)) {
                let ty = info.ty.clone();
                let ty = self.core.from_kernel(&ty);
                out.push((core::cnst(&n), ty));
            }
        }
        out
    }

    /// Prove one obligation of a stronger claim, for the configuration `cfg` with `opens` left
    /// open. The proof, or why the obligation stays open.
    pub(crate) fn prove_pending(&mut self, ob: &Obligation, cfg: &Ex, opens: &[u32]) -> Result<Ex, String> {
        let route = self.route_of(&ob.claim).cloned().ok_or("internal error: no route for a stronger claim")?;
        let transition: Option<Transition> = ob.step.map(|k| self.actions.iter().chain(&self.environment).nth(k).cloned().unwrap());
        // The obligation's binders: the open settings (`cfg` mentions them), the assumptions,
        // then for a step its locals, the proof steps before it and the stronger claim before it.
        let mut n = opens.len() + route.assuming;
        if let Some(t) = &transition {
            n += t.params.len() + t.hidden.len() + 1 + t.hyps.len() + route.by.len() + 1;
        }
        let mut binders = opens.to_vec();
        let mut goal = core::app(core::cnst(&ob.kname), cfg.clone());
        for _ in opens.len()..n {
            let w = self.core.whnf(&goal);
            let E::Pi(x, dom, cod) = &*w else {
                return Err("internal error: an obligation of a stronger claim has fewer binders than expected".into());
            };
            let name = self.core.local_info(*x).name.clone();
            let id = self.core.fresh_local(&name, dom.clone());
            binders.push(id);
            goal = self.core.subst(cod, *x, &core::local(id));
        }
        let cfg_here = cfg.clone();
        let asm: Vec<u32> = binders[opens.len()..opens.len() + route.assuming].to_vec();
        let mut common: Vec<(Ex, Ex)> = self.world_facts();
        for a in &asm {
            common.push((core::local(*a), self.core.local_info(*a).ty.clone()));
        }
        // The state the stronger claim is stated at: the start, or the state after the step.
        let after = match &transition {
            None => core::cnst(&self.kn("start")),
            Some(_) => {
                let (_, args) = core::spine(&goal);
                args.get(1).cloned().ok_or("internal error: the conclusion of an obligation is not the stronger claim")?
            }
        };
        let proof = match &transition {
            None => self.pending_initially(&route, &cfg_here, &after, &common)?,
            Some(t) => {
                let base = opens.len() + route.assuming;
                let s = binders[base + t.params.len() + t.hidden.len()];
                let guards: Vec<u32> = binders[base + t.params.len() + t.hidden.len() + 1..][..t.hyps.len()].to_vec();
                let by_hyps: Vec<u32> = binders[n - 1 - route.by.len()..n - 1].to_vec();
                let h = binders[n - 1];
                for g in &guards {
                    common.push((core::local(*g), self.core.local_info(*g).ty.clone()));
                }
                self.pending_step(&route, t, &cfg_here, s, &after, h, &by_hyps, &guards, &common)?
            }
        };
        Ok(self.core.lams(&binders, proof))
    }

    fn proj(&self, n: &str, s: &Ex) -> Ex {
        core::app(core::cnst(&self.kn(n)), s.clone())
    }

    /// `fun l => claim(cfg, State.mk(fields with contents := l))`.
    fn claim_over(&mut self, claim: &str, cfg: &Ex, fields: &[Ex], ic: usize, m: &Ex) -> Ex {
        let l = self.core.fresh_local("l", core::app(core::cnst("List"), m.clone()));
        let mut fs = fields.to_vec();
        fs[ic] = core::local(l);
        let mk = core::apps(core::cnst(&self.kn("State.mk")), fs);
        let body = core::apps(core::cnst(&self.kn(claim)), [cfg.clone(), mk]);
        self.core.lam(l, body)
    }

    fn index_of(&self, state: &str) -> Result<usize, String> {
        self.state.iter().position(|x| x == state).ok_or_else(|| format!("internal error: no state `{state}`"))
    }

    fn pending_initially(&mut self, route: &PendingRoute, cfg: &Ex, start: &Ex, common: &[(Ex, Ex)]) -> Result<Ex, String> {
        let ic = self.index_of(&route.contents)?;
        let c0 = self.proj(&route.contents, start);
        let q0 = self.proj(&route.queue, start);
        let m = entry_type(&mut self.core, &c0).ok_or("internal error: a log's contents are not a sequence")?;
        let nil = core::app(core::cnst("List.nil"), m.clone());
        if !self.core.defeq(&q0, &nil) {
            return Err(format!("`{}` does not start empty", route.queue));
        }
        let fields: Vec<Ex> = self.state.clone().iter().map(|n| self.proj(n, start)).collect();
        let at = self.claim_over(&route.claim, cfg, &fields, ic, &m);
        let target = core::app(at.clone(), core::apps(core::cnst("List.concat"), [m.clone(), c0.clone(), nil.clone()]));
        let pf = self
            .attempt(common, &target, &crate::search::Options::argument()).proof
            .ok_or_else(|| format!("the search found no proof that `{}` holds at the start", route.claim))?;
        // every v. v = [] implies the claim with v appended.
        let list = core::app(core::cnst("List"), m.clone());
        let v = self.core.fresh_local("v", list.clone());
        let hv = self.core.fresh_local("pending", core::apps(core::cnst("Eq"), [list.clone(), core::local(v), nil.clone()]));
        let z = self.core.fresh_local("z", list.clone());
        let motive = self.core.lam(z, core::app(at, core::apps(core::cnst("List.concat"), [m.clone(), c0, core::local(z)])));
        let hv_is = self.core.local_info(hv).ty.clone();
        let back = build::ok("an empty queue", build::eq_symm(&mut self.core, &list, &core::local(v), &nil, (&core::local(hv), &hv_is)));
        let back_is = build::eq(&list, &nil, &core::local(v));
        let body = build::ok("an empty queue", build::eq_subst(&mut self.core, &list, &motive, &nil, &core::local(v), (&back, &back_is), (&pf, &target)));
        Ok(self.core.lams(&[v, hv], body))
    }

    fn shape(&mut self, route: &PendingRoute, m: &Ex, s: &Ex, after_fields: &[Ex], guards: &[u32]) -> Result<Shape, String> {
        let (ic, iq) = (self.index_of(&route.contents)?, self.index_of(&route.queue)?);
        let (c, q) = (self.proj(&route.contents, s), self.proj(&route.queue, s));
        let (c2, q2) = (after_fields[ic].clone(), after_fields[iq].clone());
        let c_same = self.core.defeq(&c2, &c);
        let q_same = self.core.defeq(&q2, &q);
        if c_same && q_same {
            return Ok(Shape::Unchanged);
        }
        let nil = core::app(core::cnst("List.nil"), m.clone());
        let tail = core::apps(core::cnst("List.tail"), [m.clone(), q.clone()]);
        // The log takes one message.
        let taken = {
            let w = self.core.whnf(&c2);
            let (head, args) = core::spine(&w);
            (core::const_name(&head) == Some("List.snoc") && args.len() == 3 && self.core.defeq(&args[1], &c)).then(|| args[2].clone())
        };
        if let Some(x) = taken {
            let first = core::apps(core::cnst("Eq"), [
                core::app(core::cnst("Maybe"), m.clone()),
                core::apps(core::cnst("List.first"), [m.clone(), q.clone()]),
                core::apps(core::cnst("Maybe.some"), [m.clone(), x.clone()]),
            ]);
            let guard = guards.iter().find(|g| {
                let ty = self.core.local_info(**g).ty.clone();
                self.core.defeq(&ty, &first)
            });
            return Ok(match guard {
                Some(g) if self.core.defeq(&q2, &tail) => Shape::Append { m: x, guard: core::local(*g) },
                Some(_) if q_same => Shape::Other(format!(
                    "the log takes the first message of `{}` and it stays there, so it may be taken again (an outbox relays at least once): the stronger claim does not carry over unless the claim tolerates the repeat",
                    route.queue
                )),
                _ => Shape::Other(format!(
                    "the log takes a message that is not the first of `{}` (one from another queue for the same log): the stronger claim over `{}` alone does not carry over",
                    route.queue, route.queue
                )),
            });
        }
        if !c_same {
            return Ok(Shape::Other("the step changes the log other than by appending one message".into()));
        }
        if self.core.defeq(&q2, &nil) {
            return Ok(Shape::Drop);
        }
        // Messages added at the end of the queue.
        let mut added = Vec::new();
        let mut cur = q2.clone();
        for _ in 0..8 {
            if self.core.defeq(&cur, &q) {
                added.reverse();
                return Ok(if added.is_empty() { Shape::Unchanged } else { Shape::Extend { added } });
            }
            let w = self.core.whnf(&cur);
            let (head, args) = core::spine(&w);
            if core::const_name(&head) != Some("List.snoc") || args.len() != 3 {
                break;
            }
            added.push(args[2].clone());
            cur = args[1].clone();
        }
        if self.core.defeq(&q2, &tail) {
            return Ok(Shape::Other(format!(
                "`{}` loses its first message while the log does not take it (marked relayed after an earlier relay): the stronger claim does not carry over without knowing the log already holds it",
                route.queue
            )));
        }
        Ok(Shape::Other(format!("the step changes `{}` other than by adding messages at its end, emptying it, or the log taking its first message", route.queue)))
    }

    #[allow(clippy::too_many_arguments)]
    fn pending_step(
        &mut self,
        route: &PendingRoute,
        t: &Transition,
        cfg: &Ex,
        s: u32,
        after: &Ex,
        h: u32,
        by_hyps: &[u32],
        guards: &[u32],
        common: &[(Ex, Ex)],
    ) -> Result<Ex, String> {
        let ic = self.index_of(&route.contents)?;
        let se = core::local(s);
        let c = self.proj(&route.contents, &se);
        let q = self.proj(&route.queue, &se);
        let m = entry_type(&mut self.core, &c).ok_or("internal error: a log's contents are not a sequence")?;
        let list = core::app(core::cnst("List"), m.clone());
        let wa = self.core.whnf(after);
        let (_, after_fields) = core::spine(&wa);
        if after_fields.len() != self.state.len() {
            return Err("internal error: the state after a step is not a state record".into());
        }
        let fields_s: Vec<Ex> = self.state.clone().iter().map(|n| self.proj(n, &se)).collect();
        let p = self.claim_over(&route.claim, cfg, &fields_s, ic, &m);
        let qf = self.claim_over(&route.claim, cfg, &after_fields, ic, &m);
        let concat = |v: &Ex| core::apps(core::cnst("List.concat"), [m.clone(), c.clone(), v.clone()]);
        // The step's own words, for what stays open.
        let what = match &t.origin {
            Origin::Action | Origin::With(_) => format!("action `{}`", t.signature),
            Origin::Environment(_) => format!("environment step `{}`", t.signature),
        };
        // A proof that the step keeps the claim for any log, and what it proves.
        let frame = |this: &mut Self| -> Result<Arg, String> {
            let l = this.core.fresh_local("l", list.clone());
            let imp = this.core.arrow(core::app(p.clone(), core::local(l)), core::app(qf.clone(), core::local(l)));
            let goal = this.core.pi(l, imp);
            let pf = this
                .attempt(common, &goal, &crate::search::Options::argument()).proof
                .ok_or_else(|| format!("{what} changes something `{}` reads besides the log: the search found no proof it keeps the claim", route.claim))?;
            Ok(Arg::Proof(pf, goal))
        };
        // The claim before the step, and each proof step, over the log with prefix `v` appended.
        let before_at = |this: &mut Self, v: &Ex, hv: &Ex| -> Vec<(Ex, Ex)> {
            let mut out = Vec::new();
            out.push((core::apps(core::local(h), [v.clone(), hv.clone()]), core::app(p.clone(), concat(v))));
            for (b, inv) in by_hyps.iter().zip(&route.by) {
                let claim = strengthens(inv).unwrap_or(inv).to_string();
                let pb = this.claim_over(&claim, cfg, &fields_s, ic, &m);
                out.push((core::apps(core::local(*b), [v.clone(), hv.clone()]), core::app(pb, concat(v))));
            }
            out
        };
        match self.shape(route, &m, &se, &after_fields, guards)? {
            Shape::Append { m: x, guard } => {
                let fr = frame(self)?;
                let args = [Arg::Value(m.clone()), Arg::Value(p), Arg::Value(qf), Arg::Value(c.clone()), Arg::Value(q.clone()), Arg::Value(x), Arg::Value(guard), Arg::Value(core::local(h)), fr];
                Ok(build::ok("the log takes a pending message", build::fact(&mut self.core, "List.queue-append", &args)))
            }
            Shape::Drop => {
                let fr = frame(self)?;
                let args = [Arg::Value(m.clone()), Arg::Value(p), Arg::Value(qf), Arg::Value(c.clone()), Arg::Value(q.clone()), Arg::Value(core::local(h)), fr];
                Ok(build::ok("the queue emptied", build::fact(&mut self.core, "List.queue-drop", &args)))
            }
            Shape::Unchanged => {
                let v = self.core.fresh_local("v", list.clone());
                let hv = self.core.fresh_local("pending", core::apps(core::cnst("List.prefix"), [m.clone(), core::local(v), q.clone()]));
                let mut hyps = common.to_vec();
                hyps.extend(before_at(self, &core::local(v), &core::local(hv)));
                let goal = core::app(qf.clone(), concat(&core::local(v)));
                let pf = self
                    .attempt(&hyps, &goal, &crate::search::Options::argument()).proof
                    .ok_or_else(|| format!("{what} changes what `{}` reads: the search found no proof it keeps the claim, whichever part of `{}` the log takes", route.claim, route.queue))?;
                Ok(self.core.lams(&[v, hv], pf))
            }
            Shape::Extend { added } => {
                // w0 = queue, wj = snoc(w(j-1), xj).
                let mut ws = vec![q.clone()];
                for x in &added {
                    let prev = ws.last().unwrap().clone();
                    ws.push(core::apps(core::cnst("List.snoc"), [m.clone(), prev, x.clone()]));
                }
                // The claim before the step, over everything pending before it.
                let refl = core::apps(core::cnst("List.prefix-refl"), [m.clone(), q.clone()]);
                let at_all = before_at(self, &q, &refl);
                // Case j: the log takes everything pending, up to the j-th message the step adds.
                let mut cases = Vec::new();
                for (j, w) in ws.iter().enumerate().skip(1) {
                    let mut hyps = common.to_vec();
                    hyps.extend(at_all.iter().cloned());
                    let goal = core::app(qf.clone(), concat(w));
                    let pf = self.attempt(&hyps, &goal, &crate::search::Options::argument()).proof.ok_or_else(|| {
                        format!(
                            "{what} adds {} to `{}`; in the case where the log takes {}: the search found no proof",
                            shown_list(added.len()),
                            route.queue,
                            if j == added.len() { "everything pending, these included".to_string() } else { format!("everything pending and the first {j} of these") }
                        )
                    })?;
                    cases.push((pf, goal));
                }
                // Case 0: the log takes only messages pending before the step.
                let v = self.core.fresh_local("v", list.clone());
                let hv0 = self.core.fresh_local("pending", core::apps(core::cnst("List.prefix"), [m.clone(), core::local(v), q.clone()]));
                let mut hyps = common.to_vec();
                hyps.extend(before_at(self, &core::local(v), &core::local(hv0)));
                let goal_v = core::app(qf.clone(), concat(&core::local(v)));
                let pf0 = self.attempt(&hyps, &goal_v, &crate::search::Options::argument()).proof.ok_or_else(|| {
                    format!(
                        "{what} changes what `{}` reads; in the case where the log takes only messages pending before it: the search found no proof",
                        route.claim
                    )
                })?;
                let mut proof = self.core.lam(hv0, pf0);
                let mut proof_ty = self.core.pi(hv0, goal_v.clone());
                // Build up: from a proof for prefixes of w(j-1), one for prefixes of wj.
                for (j, (pf, pf_ty)) in cases.into_iter().enumerate() {
                    let wj = ws[j + 1].clone();
                    let wprev = ws[j].clone();
                    let eq_ty = core::apps(core::cnst("Eq"), [list.clone(), core::local(v), wj.clone()]);
                    let pre_ty = core::apps(core::cnst("List.prefix"), [m.clone(), core::local(v), wprev.clone()]);
                    let hv = self.core.fresh_local("pending", core::apps(core::cnst("Or"), [eq_ty.clone(), pre_ty.clone()]));
                    let e = self.core.fresh_local("e", eq_ty.clone());
                    let z = self.core.fresh_local("z", list.clone());
                    let motive = self.core.lam(z, core::app(qf.clone(), concat(&core::local(z))));
                    let back = build::ok("a prefix of the queue", build::eq_symm(&mut self.core, &list, &core::local(v), &wj, (&core::local(e), &eq_ty)));
                    let back_is = build::eq(&list, &wj, &core::local(v));
                    let at_v = build::ok("a prefix of the queue", build::eq_subst(&mut self.core, &list, &motive, &wj, &core::local(v), (&back, &back_is), (&pf, &pf_ty)));
                    let left = self.core.lam(e, at_v);
                    let pv = self.core.fresh_local("p", pre_ty.clone());
                    let earlier = build::ok("a shorter prefix of the queue", build::app_proof(&mut self.core, &proof, &proof_ty, Arg::Proof(core::local(pv), pre_ty.clone())));
                    let right = self.core.lam(pv, earlier);
                    let hv_is = self.core.local_info(hv).ty.clone();
                    let (left_is, right_is) = (self.core.pi(e, goal_v.clone()), self.core.pi(pv, goal_v.clone()));
                    let body = build::or_elim(&mut self.core, &eq_ty, &pre_ty, &goal_v, (&core::local(hv), &hv_is), (&left, &left_is), (&right, &right_is));
                    let body = build::ok("cases on a prefix of the queue", body);
                    proof = self.core.lam(hv, body);
                    proof_ty = self.core.pi(hv, goal_v.clone());
                }
                Ok(self.core.lam(v, proof))
            }
            Shape::Other(why) => {
                let why = format!("{SHAPE}{why}");
                // Still try the whole obligation, with the claim before the step at hand.
                let mut hyps = common.to_vec();
                hyps.push((core::local(h), self.core.local_info(h).ty.clone()));
                for b in by_hyps {
                    hyps.push((core::local(*b), self.core.local_info(*b).ty.clone()));
                }
                let goal = core::apps(core::cnst(&self.kn(&route.invariant)), [cfg.clone(), after.clone()]);
                self.attempt(&hyps, &goal, &crate::search::Options::plain(12)).proof.ok_or(why)
            }
        }
    }
}

fn shown_list(n: usize) -> String {
    match n {
        1 => "one message".into(),
        k => format!("{k} messages"),
    }
}
