//! Proofs as blocks that satisfy the library contract `Invariant` (allium-rnd DECISIONS.md,
//! 2026-12-12, "proofs satisfy the `Invariant` contract; open pieces supplied as blocks";
//! provisional, with `proof`, `do ... end` and `auto`).
//!
//! ```text
//! proof replies-match-store satisfies Invariant(PaymentIntake, same-key-same-answer)
//!   holds(s)
//!     every t, a. (s.replies ++ s.replies.unsent) |> contains(answered(t, a))
//!       implies s.answer(key(t)) = some(a)
//!   end
//! end
//!
//! same-key-same-answer by replies-match-store
//! ```
//!
//! **What the contract means.** `Invariant(sys, promise)` is the verification library's
//! `Invariant` (allium-kernel library/verification.kf): a claim `holds` over the system's states
//! with proofs of `init` (`holds_initially`), `step` (`preserved_by_every_step`) and `complete`
//! (`implies sys holds promise`). The surface contract (library/invariant.allium) names what is
//! open (`holds`) and what is guaranteed; a block supplying anything else is an error that lists
//! what the contract asks for.
//!
//! **What `System` and `sys.State` are, per design cell** (the least machinery, recorded for the
//! authority): `PaymentIntake` in `Invariant(PaymentIntake, ...)` is, in each design cell, the
//! elaborated system of that cell (the component with the providers the cell binds, flattened;
//! `C.system cfg`), and `sys.State` its state record. A proof is checked once per cell.
//!
//! **How it is checked.** `holds` becomes a private claim of the flattened component, owned by the
//! proof ([`crate::compose::ClaimOwner::Proof`]): its obligations are exactly `init` and `step`
//! split by event, and the search can look for a counterexample to induction as for any claim.
//! `complete` is one more obligation. Unsupplied obligations go to automation (the search, with
//! its moves for proofs, and the rule for a log taking a pending message, below). When all are
//! proved, `C.proof.NAME` is `Invariant.mk` of them, checked by the kernel; a promise linked
//! `by` it holds through `Invariant.gives`. The link is type-checked: the proof must satisfy
//! `Invariant(that component, that promise)`, compared by the kernel's definitional equality.
//!
//! **`s.replies ++ s.replies.unsent`** (adaptation, recorded): inside `holds(s)`, `s.x` reads `x`
//! in the state `s`; `replies.unsent` is what the component has appended to `replies` and the
//! log has not yet taken (the process's unsent messages, `payments-out.unsent`, or an outbox's
//! waiting messages, `out.waiting`, by the cell); `++` is sequence concatenation. Both sides are
//! views of one log, so the composition reads `replies ++ replies.unsent` as the view of the
//! log's contents followed by its queue.

use crate::compose::call::LogInstance;
use crate::core::{self, Ex, E};
use crate::obligations::{log_step, LogStep};
use allium_prover::build::{self, Arg};
use crate::error::ElabError;
use crate::proofs::{Discharge, ProofFile, Verdict};
use crate::record::{fingerprint, Entry, Kind};
use allium_prover::script::{self, Used};
use crate::system::{GuaranteeInfo, Obligation};
use crate::Elaborated;
use std::collections::HashMap;
use allium_surface::ast::*;
use allium_surface::printer;
use std::sync::OnceLock;

/// The library contract, as Allium source.
pub const LIBRARY: &str = include_str!("../library/invariant.allium");

/// What a contract leaves open and what it guarantees, by name, each with how many parameters
/// its block may take (a guarantee's block names its binders, or none).
#[derive(Clone, Debug)]
pub struct Shape {
    pub contract: String,
    pub opens: Vec<(String, usize)>,
    pub guarantees: Vec<(String, usize)>,
}

impl Shape {
    /// "`holds(s)` (a definition) and proofs of `init`, `step` and `complete`".
    pub fn asks_for(&self) -> String {
        let opens: Vec<String> = self.opens.iter().map(|(n, k)| if *k == 0 { format!("`{n}`") } else { format!("`{n}({})`", vec!["_"; *k].join(", ")) }).collect();
        let gs: Vec<String> = self.guarantees.iter().map(|(n, _)| format!("`{n}`")).collect();
        let mut parts = Vec::new();
        if !opens.is_empty() {
            parts.push(format!("{} (left open: a definition to supply)", crate::system::and_list(&opens)));
        }
        if !gs.is_empty() {
            parts.push(format!("proofs of {} (each `auto` unless supplied)", crate::system::and_list(&gs)));
        }
        if parts.is_empty() {
            "nothing".into()
        } else {
            parts.join("; ")
        }
    }

    fn arity(&self, n: &str) -> Option<usize> {
        self.opens.iter().chain(&self.guarantees).find(|(m, _)| m == n).map(|(_, k)| *k)
    }
}

/// The binders a guarantee's body quantifies over first: `every s, e. ...` has two.
fn binders_of(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::Quantified { binders, .. } => binders.len(),
        _ => 0,
    }
}

/// The shape of a contract as written: its open definitions and its guarantees.
pub fn shape_of(c: &Component) -> Shape {
    let mut opens = Vec::new();
    let mut guarantees = Vec::new();
    for m in &c.members {
        match m {
            Member::Open(o) => opens.push((o.name.text.clone(), o.params.len())),
            Member::Claim(k) if matches!(k.kind, ClaimKind::Guarantee | ClaimKind::Guarantees) => {
                guarantees.push((k.name.text.clone(), k.body.as_ref().map(binders_of).unwrap_or(0)))
            }
            _ => {}
        }
    }
    Shape { contract: c.name.text.clone(), opens, guarantees }
}

/// The library contract `Invariant`, read once.
pub fn invariant_shape() -> &'static Shape {
    static S: OnceLock<Shape> = OnceLock::new();
    S.get_or_init(|| {
        let spec = allium_surface::parse(LIBRARY).unwrap_or_else(|e| panic!("library/invariant.allium does not parse: {e:?}"));
        let c = spec
            .items
            .iter()
            .find_map(|i| match i {
                Item::Component(c) if c.kind == ComponentKind::Contract && c.name.text == "Invariant" => Some(c),
                _ => None,
            })
            .expect("library/invariant.allium declares `contract Invariant`");
        shape_of(c)
    })
}

/// A proof as one design cell reads it.
#[derive(Clone, Debug)]
pub struct ProofSpec {
    pub name: String,
    pub component: String,
    /// The promise it is for (`same-key-same-answer`).
    pub promise: String,
    /// `Invariant(PaymentIntake, same-key-same-answer)`, as written.
    pub contract_text: String,
    /// The claim `holds` becomes in the flattened component (named after the proof).
    pub holds: String,
    /// `holds` as written.
    pub holds_text: String,
    /// The supplied proofs of the guarantees (`init`, `step`, `complete`): parameter names and
    /// body. One not supplied is `auto`.
    pub supplied: Vec<(String, Vec<String>, Expr)>,
    pub span: Span,
}

impl ProofSpec {
    pub fn supplied(&self, g: &str) -> Option<&(String, Vec<String>, Expr)> {
        self.supplied.iter().find(|(n, _, _)| n == g)
    }
}

/// `promise by proof`.
#[derive(Clone, Debug)]
pub struct LinkSpec {
    pub promise: String,
    pub proof: String,
    pub span: Span,
}

fn is_auto(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == "auto")
}

/// `s.x` read as `x` (inside `holds(s)`, the state is the one `s` names).
pub fn strip_state(e: &Expr, s: &str) -> Expr {
    if let ExprKind::Field { target, field } = &e.kind {
        if matches!(&target.kind, ExprKind::Name(n) if n == s) {
            return Expr { kind: ExprKind::Name(field.clone()), span: e.span };
        }
    }
    e.map_children(&mut |c| strip_state(c, s))
}

/// What a supplied proof may be: `auto`, or `match` by cases with a proof in each arm. The
/// error, where it is not.
pub fn proof_form_error(e: &Expr) -> Option<String> {
    if is_auto(e) {
        return None;
    }
    match &e.kind {
        ExprKind::Match { arms, .. } => arms.iter().find_map(|a| proof_form_error(&a.body)),
        _ => Some(format!(
            "`{}` is not a proof: a proof is `auto`, or `match` by cases with a proof in each arm",
            printer::expr(e)
        )),
    }
}

/// The checks of a proof's blocks against the contract it satisfies, independent of any cell:
/// each block supplies a name the contract leaves open or guarantees, once, with the right
/// number of parameters; `holds` is supplied; a guarantee's body is a proof.
pub fn block_errors(shape: &Shape, blocks: &[Supply], decl: &str) -> Vec<(Span, String)> {
    let mut out = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for b in blocks {
        let n = b.name.text.as_str();
        let Some(k) = shape.arity(n) else {
            out.push((b.span, format!("`{n}` is not something `{}` leaves open or guarantees; it asks for {}", shape.contract, shape.asks_for())));
            continue;
        };
        if seen.contains(&n) {
            out.push((b.span, format!("`{n}` is supplied twice in {decl}")));
            continue;
        }
        seen.push(n);
        let is_open = shape.opens.iter().any(|(m, _)| m == n);
        // A guarantee's block may also take no parameters.
        if (is_open || !b.params.is_empty()) && b.params.len() != k {
            out.push((b.span, format!("`{n}` takes {k} parameter(s) in `{}` ({}), not {}", shape.contract, if is_open { "the definition's" } else { "the binders of the guarantee, or none" }, b.params.len())));
            continue;
        }
        if !is_open {
            if let Some(why) = proof_form_error(&b.body) {
                out.push((b.body.span, format!("{why} (the block `{n}` in {decl})")));
            }
        }
    }
    for (o, _) in &shape.opens {
        if !seen.contains(&o.as_str()) {
            out.push((Span::default(), format!("{decl} must supply `{o}`: what the invariant is, the creative part, is not left to automation (`{o}(s) ... end`)")));
        }
    }
    out
}

/// The view a claim names for a log parameter's queue: `replies.unsent`.
pub fn is_queue_field(field: &str) -> bool {
    field == "unsent"
}

/// Where a log's contents and one of its queues sit in the state, for the rule below.
pub(crate) fn log_pairs(logs: &[LogInstance]) -> Vec<(String, String)> {
    logs.iter().flat_map(|l| l.queues.iter().map(move |q| (l.contents.clone(), q.clone()))).collect()
}

// ---- Checking a proof in one cell ----------------------------------------------------------

/// How one obligation of a proof was discharged: the rule applications its proof took, in order
/// (the rule for a log taking the first message pending for it, which needs no search, is one
/// application: `holds` reads the log and its queue only as the one sequence `contents ++ queue`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct How {
    pub script: Vec<Used>,
}

impl How {
    /// What it used, as the ledger shows it.
    pub fn used(&self) -> Vec<String> {
        script::summary(&self.script)
    }
}

impl Elaborated {
    pub(crate) fn kname(&self, n: &str) -> String {
        format!("{}.{n}", self.component)
    }

    /// The proofs of this cell.
    pub fn proof_specs(&self) -> Vec<ProofSpec> {
        self.composition.as_ref().map(|c| c.proofs.clone()).unwrap_or_default()
    }

    /// The proof a promise is linked to, if any.
    pub fn link_of(&self, promise: &str) -> Option<ProofSpec> {
        let c = self.composition.as_ref()?;
        let l = c.links.iter().find(|l| l.promise == promise)?;
        c.proofs.iter().find(|p| p.name == l.proof).cloned()
    }

    /// Is `claim` the `holds` of a proof?
    pub fn is_proof_claim(&self, claim: &str) -> bool {
        self.composition.as_ref().is_some_and(|c| c.proofs.iter().any(|p| p.holds == claim))
    }

    /// The rule for a log taking the first message pending for it: where the step appends the
    /// first message `m` of `queue` to `contents` (guard `first(queue) = some(m)`), removes it from
    /// `queue` and changes nothing else, and `holds` reads the two only as `contents ++ queue`,
    /// the claim before the step is the claim after it, along `List.concat-take`. `None` where the
    /// step is not of that shape (the kernel has the last word: the term is checked).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn take_rule(&mut self, claim: &str, cfg: &Ex, s: u32, after: &Ex, h: u32, guards: &[u32], pairs: &[(String, String)], only: Option<&[String]>) -> Option<(Ex, String, String)> {
        if !crate::search::move_fact_fits(&self.core, script::TAKES, only) {
            return None;
        }
        let se = core::local(s);
        let wa = self.core.whnf(after);
        let (_, fields) = core::spine(&wa);
        if fields.len() != self.state.len() {
            return None;
        }
        let proj = |this: &Self, n: &str| core::app(core::cnst(&this.kname(n)), se.clone());
        for (contents, queue) in pairs {
            let (Some(ic), Some(iq)) = (self.state.iter().position(|x| x == contents), self.state.iter().position(|x| x == queue)) else { continue };
            let (c, q) = (proj(self, contents), proj(self, queue));
            // Everything else unchanged.
            let same = (0..fields.len()).filter(|i| *i != ic && *i != iq).all(|i| {
                let before = proj(self, &self.state[i].clone());
                self.core.defeq(&fields[i], &before)
            });
            if !same {
                continue;
            }
            let Some(entry) = crate::obligations::entry_type(&mut self.core, &c) else { continue };
            let LogStep::Takes { entry: m_ty, message: m, guard: g } = log_step(&mut self.core, queue, (&c, &q), (&fields[ic], &fields[iq]), &entry, guards) else { continue };
            let g = &g;
            let tail = core::apps(core::cnst("List.tail"), [m_ty.clone(), q.clone()]);
            // H l = holds(cfg, the state with contents := l and queue := []).
            let list = core::app(core::cnst("List"), m_ty.clone());
            let l = self.core.fresh_local("l", list.clone());
            let mut fs: Vec<Ex> = self.state.clone().iter().map(|n| proj(self, n)).collect();
            fs[ic] = core::local(l);
            fs[iq] = core::app(core::cnst("List.nil"), m_ty.clone());
            let mk = core::apps(core::cnst(&self.kname("State.mk")), fs);
            let body = core::apps(core::cnst(&self.kname(claim)), [cfg.clone(), mk]);
            let motive = self.core.lam(l, body);
            let before = core::apps(core::cnst("List.concat"), [m_ty.clone(), c.clone(), q.clone()]);
            let after_l = core::apps(core::cnst("List.concat"), [m_ty.clone(), core::apps(core::cnst("List.snoc"), [m_ty.clone(), c.clone(), m.clone()]), tail.clone()]);
            // The claim must read the two only through `contents ++ queue`, before and after.
            let h_ty = self.core.local_info(h).ty.clone();
            let want_before = core::app(motive.clone(), before.clone());
            if !self.core.defeq(&h_ty, &want_before) {
                continue;
            }
            let eq = build::fact(&mut self.core, "List.concat-take", &[Arg::Value(m_ty.clone()), Arg::Value(c.clone()), Arg::Value(q.clone()), Arg::Value(m.clone()), Arg::Value(core::local(*g))]);
            let eq = build::ok("the log takes a pending message", eq);
            let eq_is = build::statement(&mut self.core, &eq, || build::eq(&list, &before, &after_l));
            let pf = build::eq_subst(&mut self.core, &list, &motive, &before, &after_l, (&eq, &eq_is), (&core::local(h), &h_ty));
            let pf = build::ok("the log takes a pending message", pf);
            return Some((pf, contents.clone(), queue.clone()));
        }
        None
    }

    /// Discharge one obligation of a proof's `holds` (`init`, or `step` for one event): the
    /// rule for a log taking a pending message, else the search with the moves for proofs, every
    /// fact restricted to `only` where set (replay). The proof (a function of the open settings),
    /// and how.
    pub(crate) fn prove_holds(&mut self, ob: &Obligation, cfg: &Ex, opens: &[u32], only: Option<&[String]>) -> Result<(Ex, How), String> {
        let stmt = core::app(core::cnst(&ob.kname), cfg.clone());
        let target = self.core.pis(opens, stmt.clone());
        // The rule first, for a step.
        if let Some(k) = ob.step {
            let t = self.actions.iter().chain(&self.environment).nth(k).cloned().unwrap();
            let n = crate::elab::Elab::transition_arity(&t);
            let mut binders = opens.to_vec();
            let mut goal = stmt.clone();
            let mut ok = true;
            for _ in 0..n {
                let w = self.core.whnf(&goal);
                let E::Pi(x, dom, cod) = &*w else {
                    ok = false;
                    break;
                };
                let (id, rest) = self.core.open(x, dom, cod);
                binders.push(id);
                goal = rest;
            }
            if ok {
                // binders after opens: params, hidden, s, guards..., then the claim before.
                let base = opens.len();
                let s = binders[base + t.params.len() + t.hidden.len()];
                let guards: Vec<u32> = binders[base + t.params.len() + t.hidden.len() + 1..binders.len() - 1].to_vec();
                let h = *binders.last().unwrap();
                let (_, args) = core::spine(&goal);
                let pairs = self.composition.as_ref().map(|c| log_pairs(&c.logs)).unwrap_or_default();
                if let Some(after) = args.get(1).cloned() {
                    let taken = self.take_rule(&ob.claim, cfg, s, &after, h, &guards, &pairs, only);
                    self.record_analysis(match &taken {
                        Some((_, c, q)) => format!("{}: the log takes the first message of `{q}` into `{c}`, and nothing else changes; remains: nothing (the claim reads them as `{c} ++ {q}`)", ob.headline),
                        None => format!("{}: not a log taking a pending message; remains: the whole obligation", ob.headline),
                    });
                    if let Some((pf, contents, queue)) = taken {
                        return Ok((self.core.lams(&binders, pf), How { script: vec![Used::Take { contents, queue }] }));
                    }
                }
            }
        }
        let trace = self.engine.trace.for_search(|v| ob.headline.contains(v));
        let out = self.prove_by_search(&target, only, trace);
        if out.proof.is_none() && self.engine.trace.open {
            let w = self.core.whnf(&target);
            eprintln!("OPEN {}\n  {}", ob.headline, crate::search::shown_term(&self.core, &w));
        }
        match out.proof {
            Some(p) => Ok((p, How { script: out.used })),
            None => {
                if let Some(open) = &out.open {
                    let reads = open.reads(&mut self.core);
                    self.open_reads.insert(ob.headline.clone(), reads);
                }
                Err(self.why_open("the search found no proof", &out, Some(ob)))
            }
        }
    }

    /// The two passes of the search for an obligation of a proof: with the moves for proofs, then,
    /// only where that fails, with the extended moves too (2026-12-15), so that every proof found
    /// before is found the same way. Every fact either applies, by any move, is restricted to
    /// `only` where set (replay). The extended pass is traced as `trace` says.
    fn prove_by_search(&mut self, target: &Ex, only: Option<&[String]>, trace: crate::search::Trace) -> crate::search::Outcome {
        let lemmas: Vec<String> = crate::search::PROOF_LEMMAS.iter().map(|s| s.to_string()).collect();
        let facts = self.world_facts_pub();
        let first = self.attempt(&facts, target, &crate::search::Options::proof(&lemmas).only(only));
        if first.proof.is_some() {
            return first;
        }
        let facts = [facts, crate::search::forward_facts(&mut self.core, only)].concat();
        self.attempt(&facts, target, &crate::search::Options { trace, ..crate::search::Options::proof(&lemmas).extended().only(only) })
    }

    /// Discharge `complete`: every state where `holds` is true is one where the promise is.
    pub(crate) fn prove_complete(&mut self, target: &Ex, only: Option<&[String]>) -> Result<(Ex, How), String> {
        let trace = self.engine.trace.for_search(|v| v == "complete");
        let out = self.prove_by_search(target, only, trace);
        match out.proof {
            Some(p) => Ok((p, How { script: out.used })),
            None => Err(self.why_open("the search found no proof that `holds` gives the promise", &out, None)),
        }
    }
}

/// Is `e` the name of the event parameter (`match e`)?
pub fn matches_events(scrutinee: &Expr, event: &str) -> bool {
    matches!(&scrutinee.kind, ExprKind::Name(n) if n == event)
}

/// The arms of a `step` block that name events: each arm's pattern, read as the name of an
/// action or a provider's step (`settle(t)`, `intake.restarts`, `_`).
pub fn arm_event(pattern: &Expr) -> Option<String> {
    match &pattern.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Apply { function, .. } => arm_event(function),
        ExprKind::Field { .. } => Some(printer::expr(pattern)),
        _ => None,
    }
}

/// Does the step `name` (`settle [none, true]`, `payments-out.append`) fall under the arm `arm`?
pub fn arm_covers(arm: &str, name: &str) -> bool {
    arm == "_" || name == arm || name.starts_with(&format!("{arm} ["))
}

/// One run of automation for an obligation: every fact it may apply restricted to those given, or
/// none restricted.
pub(crate) type Attempter<'a> = dyn FnMut(&mut Elaborated, Option<&[String]>) -> Result<(Ex, How), String> + 'a;

/// What a verdict through a proof rested on.
#[derive(Clone, Debug)]
pub struct InvariantUsed {
    pub proof: String,
    /// `Invariant(PaymentIntake, same-key-same-answer)`.
    pub contract: String,
    /// `holds` as written.
    pub holds: String,
    /// Each obligation's headline, with what discharged it (`None` where it stayed open).
    pub used: Vec<(String, Option<Vec<String>>)>,
    /// The obligations of `step` left open (for the counterexample to induction), by the
    /// step's name as the search shows it.
    pub open_steps: Vec<String>,
    /// The fields of the state what was left to prove reads, in those obligations (for the
    /// counterexample to induction: numbers worth changing besides those the step's guard reads).
    pub open_reads: Vec<String>,
    /// The kernel's proof of `Invariant`, where every obligation closed.
    pub value: Option<String>,
}

/// The headline of `complete`.
pub fn complete_headline(proof: &str, promise: &str) -> String {
    format!("`{proof}` gives `{promise}` (`complete`)")
}

impl Elaborated {
    /// The value of a definition, fingerprinted for the proof record (`gone` where it is no longer
    /// a definition).
    fn definition_print(&self, name: &str) -> String {
        match self.core.env.get(&allium_kernel::Name::new(name)).map(|i| &i.kind) {
            Some(allium_kernel::env::ConstantKind::Definition { value, .. }) => fingerprint(&allium_kernel::format::print_term(value, &[])),
            _ => "gone".into(),
        }
    }

    /// The statement of a fact, fingerprinted for the proof record.
    fn fact_print(&self, name: &str) -> String {
        match self.core.env.get(&allium_kernel::Name::new(name)) {
            Some(info) => fingerprint(&allium_kernel::format::print_term(&info.ty, &[])),
            None => "gone".into(),
        }
    }

    /// Discharge the obligation `obligation` of `proof` as `name : target`, as the proof record
    /// says (src/record.rs): the recorded term rechecked by the kernel, else the recorded script
    /// replayed by search restricted to its facts, else automation with every fact; every
    /// difference reported. What discharged it, or why it stays open.
    pub(crate) fn recorded(&mut self, proof: &str, obligation: &str, name: &str, target: &Ex, run: &mut Attempter<'_>) -> Result<How, String> {
        if !self.record.enabled {
            let (p, how) = run(self, None)?;
            self.add_def(name, target, &p)?;
            return Ok(how);
        }
        let Some(e) = self.record.entry(proof, obligation).cloned() else {
            let (p, how) = run(self, None)?;
            self.add_def(name, target, &p)?;
            let en = self.entry_of(proof, obligation, name, &how);
            self.record.put(en);
            self.record.note(proof, obligation, Kind::New);
            return Ok(how);
        };
        let mut changed = Vec::new();
        for (f, h) in &e.facts {
            if &self.fact_print(f) != h {
                self.record.note(proof, obligation, Kind::FactChanged { fact: f.clone() });
                changed.push(f.clone());
            }
        }
        let mut unfolded_changed = Vec::new();
        for (d, h) in &e.unfolded {
            if &self.definition_print(d) != h {
                self.record.note(proof, obligation, Kind::DefinitionChanged { definition: d.clone() });
                unfolded_changed.push(d.clone());
            }
        }
        let recorded = How { script: e.script.clone() };
        // The cached term, where no fact it rests on changed: the kernel alone.
        let why = match (&e.term, changed.is_empty() && unfolded_changed.is_empty()) {
            (_, false) if changed.is_empty() => format!("a definition the kernel unfolded to check it changed ({})", unfolded_changed.join(", ")),
            (_, false) => format!("a fact it applied changed ({})", changed.join(", ")),
            (None, true) => "no kernel term was recorded".to_string(),
            (Some(t), true) => match self.recheck_term(name, target, t) {
                Ok(()) => return self.replayed(proof, obligation, recorded, &e, run),
                Err(()) => "the kernel no longer accepts the recorded term".to_string(),
            },
        };
        // The script, replayed by search with every fact restricted to the recorded ones.
        let facts: Vec<String> = e.facts.iter().map(|(f, _)| f.clone()).collect();
        if let Ok((p, how)) = run(self, Some(&facts)) {
            if self.add_def(name, target, &p).is_ok() {
                if script::same_applications(&how.script, &e.script) {
                    self.record.note(proof, obligation, Kind::Searched { why });
                    if changed.is_empty() {
                        // The script stands; only the cache is renewed.
                        let en = self.entry_of(proof, obligation, name, &how);
                        self.record.put(en);
                    }
                } else {
                    self.record.note(proof, obligation, Kind::Differs { now: how.used() });
                }
                return Ok(how);
            }
        }
        // Automation with every fact.
        match run(self, None) {
            Ok((p, how)) if self.record.accept => {
                self.add_def(name, target, &p)?;
                self.record.note(proof, obligation, Kind::NoLongerChecks { recorded: recorded.used(), now: Some(how.used()), accepted: true });
                let en = self.entry_of(proof, obligation, name, &how);
                self.record.put(en);
                Ok(how)
            }
            Ok((_, how)) => {
                self.record.note(proof, obligation, Kind::NoLongerChecks { recorded: recorded.used(), now: Some(how.used()), accepted: false });
                Err(format!(
                    "the recorded proof (using {}) no longer checks; automation now finds a different one (using {}): left open until it is reviewed and accepted (--accept-proofs)",
                    recorded.used().join("; "),
                    how.used().join("; ")
                ))
            }
            Err(_) => {
                self.record.note(proof, obligation, Kind::NoLongerChecks { recorded: recorded.used(), now: None, accepted: false });
                Err(format!("the recorded proof (using {}) no longer checks, and automation finds none", recorded.used().join("; ")))
            }
        }
    }

    /// The recorded term accepted by the kernel: replayed, with no search unless asked to compare
    /// with automation now.
    fn replayed(&mut self, proof: &str, obligation: &str, recorded: How, e: &Entry, run: &mut Attempter<'_>) -> Result<How, String> {
        if self.record.recheck {
            let now = run(self, None).ok().map(|(_, h)| h);
            if !now.as_ref().is_some_and(|h| script::same_applications(&h.script, &e.script)) {
                self.record.note(proof, obligation, Kind::Differs { now: now.map(|h| h.used()).unwrap_or_else(|| vec!["no proof".into()]) });
                return Ok(recorded);
            }
        }
        self.record.note(proof, obligation, Kind::Same);
        Ok(recorded)
    }

    /// Hand the recorded term to the kernel as `name : target`; the environment is unchanged where
    /// it refuses (a stale cache, not an engine bug).
    fn recheck_term(&mut self, name: &str, target: &Ex, text: &str) -> Result<(), ()> {
        let value = crate::record::codec::decode(text).map_err(|_| ())?;
        self.gated_term(name, target, value).map(|_| ()).map_err(|_| ())
    }

    /// The record's entry for a proof just added as `name`: its script, the facts it applied
    /// (by its script, and any other fact the search may apply that its term mentions), each
    /// fingerprinted, and its kernel term.
    fn entry_of(&self, proof: &str, obligation: &str, name: &str, how: &How) -> Entry {
        let term = self.core.env.get(&allium_kernel::Name::new(name)).and_then(|i| match &i.kind {
            allium_kernel::env::ConstantKind::Definition { value, .. } => Some(value.clone()),
            _ => None,
        });
        let mut names = script::facts_of(&how.script);
        if let Some(t) = &term {
            for f in crate::search::every_fact() {
                if !names.iter().any(|n| n == f) && mentions_const(t, f) {
                    names.push(f.to_string());
                }
            }
        }
        let facts = names.into_iter().map(|f| (f.clone(), self.fact_print(&f))).collect();
        // The spec's own definitions the kernel unfolded to check it (the prelude's change only
        // with the tool, which the record's users rebuild against anyway).
        let prefix = format!("{}.", self.component);
        let unfolded = self
            .core
            .env
            .unfolded_by(&allium_kernel::Name::new(name))
            .map(|ds| ds.iter().filter(|d| d.as_str().starts_with(&prefix)).map(|d| (d.to_string(), self.definition_print(d.as_str()))).collect())
            .unwrap_or_default();
        let term = term.map(|t| crate::record::codec::encode(&t));
        Entry { proof: proof.into(), cell: self.record.cell.clone(), obligation: obligation.into(), script: how.script.clone(), facts, unfolded, term }
    }

    /// `promise by proof`, type-checked: the proof satisfies `Invariant(C, P)`; the link needs
    /// `Invariant(C, promise)`. The two types are compared by the kernel's definitional equality.
    pub fn link_errors(&mut self) -> Vec<ElabError> {
        let Some(c) = self.composition.clone() else { return Vec::new() };
        let mut out = Vec::new();
        for l in &c.links {
            let Some(p) = c.proofs.iter().find(|p| p.name == l.proof) else { continue };
            let decl = format!("`{} by {}`", l.promise, l.proof);
            let (Some(gl), Some(gp)) = (self.guarantees.iter().find(|g| g.name == l.promise).cloned(), self.guarantees.iter().find(|g| g.name == p.promise).cloned()) else {
                out.push(ElabError::at(l.span, Some(&decl), format!("`{}` or `{}` is not a guarantee the elaborator could state", l.promise, p.promise)));
                continue;
            };
            let cfg = core::local(self.cfg_local);
            let ty = |this: &Self, g: &GuaranteeInfo| -> Ex {
                core::apps(core::cnst("Invariant"), [core::app(core::cnst(&g.system), cfg.clone()), core::app(core::cnst(&this.kname(&g.name)), cfg.clone())])
            };
            let (want, have) = (ty(self, &gl), ty(self, &gp));
            if !self.core.defeq(&want, &have) {
                out.push(ElabError::at(
                    l.span,
                    Some(&decl),
                    format!(
                        "type error: `{}` satisfies `{}`, so it is a proof of `{}`; `{}` needs a proof that satisfies `Invariant({}, {})`",
                        l.proof, p.contract_text, p.promise, l.promise, p.component, l.promise
                    ),
                ));
            }
        }
        out
    }

    /// The verdict for a promise linked to a proof: every obligation of `Invariant` proved by the
    /// kernel (`init` and `step` as the obligations of the proof's `holds`, then `complete`), the
    /// proof's value built and checked, and the promise from `Invariant.gives`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn verdict_by_invariant(
        &mut self,
        g: &str,
        info: &GuaranteeInfo,
        p: &ProofSpec,
        file: &ProofFile,
        cfg: &Ex,
        opens: &[u32],
        covers: &str,
        tag: usize,
        done: &mut HashMap<usize, (String, Discharge)>,
        started: std::time::Instant,
    ) -> Result<Verdict, String> {
        let mut used = InvariantUsed {
            proof: p.name.clone(),
            contract: p.contract_text.clone(),
            holds: p.holds_text.clone(),
            used: Vec::new(),
            open_steps: Vec::new(),
            open_reads: Vec::new(),
            value: None,
        };
        let no = |why: String, used: InvariantUsed| Verdict {
            guarantee: g.to_string(),
            covers: covers.to_string(),
            obligations: vec![(format!("`{}` satisfies `{}`", p.name, p.contract_text), Discharge::Open(why))],
            declarations: Vec::new(),
            checked: None,
            rests_on: Vec::new(),
            trusted: Vec::new(),
            route: None,
            time: started.elapsed(),
            tried: Vec::new(),
            invariant: Some(used),
        };
        let Some(hinfo) = self.guarantees.iter().find(|x| x.name == p.holds).cloned() else {
            return Ok(no(format!("`holds` of `{}` did not elaborate", p.name), used));
        };
        // A supplied `step` block: its arms must cover every event of this cell.
        let uncovered = self.step_block_gaps(p);
        let mut a = self.discharge(&hinfo, file, cfg, opens, tag, done);
        for (i, o) in hinfo.obligations.iter().enumerate() {
            let ob = self.obligations[*o].clone();
            let how = self.proof_hows.get(o).map(|h| h.used());
            if let Some(why) = uncovered.iter().find(|(k, _)| ob.step == Some(*k)).map(|(_, w)| w.clone()) {
                a.report[i].1 = Discharge::Open(why);
                a.complete = false;
            }
            if matches!(a.report[i].1, Discharge::Open(_)) {
                if let Some(k) = ob.step {
                    let t = self.actions.iter().chain(&self.environment).nth(k).unwrap();
                    used.open_steps.push(t.name.clone());
                }
                for f in self.open_reads.get(&ob.headline).into_iter().flatten() {
                    if !used.open_reads.contains(f) {
                        used.open_reads.push(f.clone());
                    }
                }
                used.used.push((ob.headline.clone(), None));
            } else {
                used.used.push((ob.headline.clone(), how));
            }
        }
        // `complete`.
        let sys = core::app(core::cnst(&info.system), cfg.clone());
        let gpred = core::app(core::cnst(&self.kname(g)), cfg.clone());
        let state = core::cnst(&self.kname("State"));
        let s = self.core.fresh_local("s", state);
        let hpred = core::app(core::cnst(&self.kname(&p.holds)), cfg.clone());
        let inv = self.core.lam(s, core::app(hpred, core::local(s)));
        let ctarget = self.core.pis(opens, core::apps(core::cnst("implies"), [sys.clone(), inv.clone(), gpred.clone()]));
        let headline = complete_headline(&p.name, g);
        let cname = format!("{}.proof.{tag}.{}.complete", self.component, p.name);
        let complete = match self.recorded(&p.name, &headline, &cname, &ctarget, &mut |this: &mut Elaborated, only: Option<&[String]>| this.prove_complete(&ctarget, only)) {
            Ok(how) => {
                used.used.push((headline.clone(), Some(how.used())));
                a.report.push((headline.clone(), Discharge::Search));
                a.decls.push((headline.clone(), cname.clone()));
                true
            }
            Err(why) => {
                used.used.push((headline.clone(), None));
                a.report.push((headline.clone(), Discharge::Open(why)));
                false
            }
        };
        let mut checked = None;
        let mut rests_on = Vec::new();
        let mut trusted = Vec::new();
        if a.complete && complete {
            // The proof's value: `Invariant.mk` of the three, checked by the kernel.
            let mut args = vec![cfg.clone()];
            args.extend(a.asm_proofs.iter().cloned());
            args.extend(a.proofs.iter().cloned());
            let args: Vec<Arg> = args.into_iter().map(Arg::Value).collect();
            let parts = build::ok("the parts of `holds`", build::fact(&mut self.core, &format!("{}.parts", hinfo.holds_if), &args));
            let ia = core::apps(core::cnst("holds_initially"), [sys.clone(), inv.clone()]);
            let ib = core::apps(core::cnst("preserved_by_every_step"), [sys.clone(), inv.clone()]);
            let parts_is = build::statement(&mut self.core, &parts, || core::apps(core::cnst("And"), [ia.clone(), ib.clone()]));
            let init = build::ok("`init`", build::and_left(&mut self.core, &ia, &ib, (&parts, &parts_is)));
            let keep = build::ok("`step`", build::and_right(&mut self.core, &ia, &ib, (&parts, &parts_is)));
            let comp = core::apps(core::cnst(&cname), opens.iter().map(|x| core::local(*x)));
            let value = build::fact(&mut self.core, "Invariant.mk", &[Arg::Value(sys.clone()), Arg::Value(gpred.clone()), Arg::Value(inv.clone()), Arg::Value(init), Arg::Value(keep), Arg::Value(comp)]);
            let value = build::ok("the proof's value", value);
            let ity = core::apps(core::cnst("Invariant"), [sys.clone(), gpred.clone()]);
            let pname = format!("{}.proof.{tag}.{}", self.component, p.name);
            let (pty, pval) = (self.core.pis(opens, ity), self.core.lams(opens, value));
            self.add_def(&pname, &pty, &pval)?;
            used.value = Some(pname.clone());
            // The promise, from `Invariant.gives`.
            let vname = format!("{}.{g}.verdict.{tag}.by.{}", self.component, p.name);
            let given = core::apps(core::cnst(&pname), opens.iter().map(|x| core::local(*x)));
            let proof = build::fact(&mut self.core, "Invariant.gives", &[Arg::Value(sys.clone()), Arg::Value(gpred.clone()), Arg::Value(given)]);
            let proof = build::ok("the promise from its proof", proof);
            let vty = self.core.pis(opens, core::apps(core::cnst("always"), [sys, gpred]));
            let vval = self.core.lams(opens, proof);
            self.add_def(&vname, &vty, &vval)?;
            let prefix = format!("{}.", self.component);
            rests_on = self
                .core
                .env
                .axioms_of(&allium_kernel::Name::new(&vname))
                .map_err(|e| e.to_string())?
                .into_iter()
                .map(|n| n.as_str().strip_prefix(&prefix).unwrap_or(n.as_str()).to_string())
                .collect();
            trusted = self.trusted_of(&vname)?;
            checked = Some(vname);
        }
        Ok(Verdict {
            guarantee: g.to_string(),
            covers: covers.to_string(),
            declarations: a.declarations(),
            obligations: a.report,
            checked,
            rests_on,
            trusted,
            route: None,
            time: started.elapsed(),
            tried: Vec::new(),
            invariant: Some(used),
        })
    }

    /// A supplied `step` block (`step(s, e) match e ... end end`): the events of this cell its
    /// arms do not cover, each with why, by the step's index. Arms naming no event of this cell
    /// are allowed (another cell may have it).
    fn step_block_gaps(&self, p: &ProofSpec) -> Vec<(usize, String)> {
        let Some((_, params, body)) = p.supplied("step") else { return Vec::new() };
        let event = params.get(1).cloned().unwrap_or_default();
        let ExprKind::Match { scrutinee, arms } = &body.kind else { return Vec::new() };
        if !matches_events(scrutinee, &event) {
            return self
                .actions
                .iter()
                .chain(&self.environment)
                .enumerate()
                .map(|(k, _)| (k, format!("the `step` block matches on `{}`; a proof by cases on anything but the event is not yet supported", printer::expr(scrutinee))))
                .collect();
        }
        let mut out = Vec::new();
        for (k, t) in self.actions.iter().chain(&self.environment).enumerate() {
            let arm = arms.iter().find(|a| arm_event(&a.pattern).is_some_and(|n| arm_covers(&n, &t.name)));
            match arm {
                None => out.push((k, format!("no arm of the `step` block's `match {event}` covers `{}` (add one, or `_ -> auto`)", t.signature))),
                Some(a) if !is_auto(&a.body) => out.push((k, format!("the arm for `{}` is a proof by cases inside an arm, not yet supported (write `auto`)", t.signature))),
                Some(_) => {}
            }
        }
        out
    }
}

/// Does the kernel term `t` mention the constant `name`?
fn mentions_const(t: &allium_kernel::Term, name: &str) -> bool {
    use allium_kernel::term::TermKind;
    match t.kind() {
        TermKind::Const(m, _) => m.as_str() == name,
        TermKind::App(f, a) => mentions_const(f, name) || mentions_const(a, name),
        TermKind::Lam(_, ty, b) | TermKind::Pi(_, ty, b) => mentions_const(ty, name) || mentions_const(b, name),
        TermKind::Let(_, ty, v, b) => mentions_const(ty, name) || mentions_const(v, name) || mentions_const(b, name),
        _ => false,
    }
}
