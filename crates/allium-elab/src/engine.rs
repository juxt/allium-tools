//! The boundary between the elaborator and the proof engine, and the engine's dump.
//!
//! Every proof search the elaborator runs goes through [`Elaborated::attempt`], and every proof
//! it hands to the kernel through `Elaborated::add_def` (src/proofs.rs). Both can be recorded in
//! a [`Dump`]: the regression corpus of the proof engine (allium-rnd
//! frontier/increments/proof-engine-architecture.md, section 4 and step 0 of section 5) is the dump
//! of every specimen, pinned byte for byte. A record names no local by its id: free locals are
//! printed by name and order of first appearance, so the dump does not depend on how many locals
//! the elaborator happened to create before.

use crate::core::{self, Core, Ex};
use crate::record::fingerprint;
use crate::search::{self, Options, Outcome, Trace};
use crate::Elaborated;
use std::collections::HashMap;

/// How the elaborator runs the proof engine, for tests, measurements and debugging. The default
/// changes nothing: no dump, the facts in their usual order, nothing traced.
#[derive(Clone, Debug, Default)]
pub struct EngineSettings {
    /// Where every search and every declaration of a proof is recorded, if anywhere.
    pub dump: Option<Dump>,
    /// Hand each search its hypotheses and facts in reverse order (the order-sensitivity
    /// measurement; never set outside it).
    pub reverse_facts: bool,
    /// What to print while proving, for developers.
    pub trace: TraceRequest,
    /// A test hook: every proof the search finds is replaced by `True.intro`, which proves only
    /// `True`. The gate must refuse each one, and nothing may be reported proved through them.
    #[doc(hidden)]
    pub wrong_proofs: bool,
    /// Every search's budgets (goals, depth, cases along a path, costly moves) as a percentage
    /// of their usual amounts, each at least 1 (0 is taken as 100). Not a tool instruction
    /// (working answer 6): a developer's and the tests' way to see whether an obligation the
    /// budget left open closes with more.
    pub budget_percent: u32,
}

/// What a developer asks to see of the search, for the obligations of proofs that satisfy
/// `Invariant` (the explorer's command line reads it from `ALLIUM_TRACE_SEARCH`,
/// `ALLIUM_TRACE_FACTS`, `ALLIUM_TRACE_DEAD_HYPS` and `ALLIUM_DEBUG_PROOF`; the library reads
/// no environment).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceRequest {
    /// Trace the extended search of every obligation whose headline contains this
    /// (`complete` for the obligations `complete`).
    pub search: Option<String>,
    /// With a traced search, every fact tried against a goal.
    pub facts: bool,
    /// With a traced search, the hypotheses at each dead end.
    pub dead_hyps: bool,
    /// Print the goal of every obligation of a proof's `holds` the search leaves open.
    pub open: bool,
}

impl TraceRequest {
    /// The trace for one search: on where `picks` accepts what [`TraceRequest::search`] names.
    pub fn for_search(&self, picks: impl Fn(&str) -> bool) -> Trace {
        Trace { goals: self.search.as_deref().is_some_and(picks), facts: self.facts, dead_hyps: self.dead_hyps }
    }
}

/// The records of every proof search and every proof declaration, in the order they ran.
#[derive(Clone, Debug, Default)]
pub struct Dump {
    pub records: Vec<String>,
    /// What the log-and-queue analysis found for each step it read, and what it left to prove
    /// (pinned by the corpus tests; not part of [`Dump::text`]).
    pub analyses: Vec<String>,
}

impl Dump {
    pub fn text(&self) -> String {
        let mut out = String::new();
        for r in &self.records {
            out.push_str(r);
            if !r.ends_with('\n') {
                out.push('\n');
            }
        }
        out
    }
}

/// Terms in the kernel's text format, with the free locals they share named by their name and
/// the order they first appear in (`s#1`, `t#2`): the same terms print the same whatever the
/// ids of their locals.
pub(crate) fn printed(core: &Core, terms: &[&Ex]) -> Vec<String> {
    let zonked: Vec<Ex> = terms.iter().map(|t| core.zonk(t)).collect();
    let mut free = Vec::new();
    for t in &zonked {
        core::free_locals_of(t, &mut free);
    }
    let map: HashMap<u32, Ex> = free
        .iter()
        .enumerate()
        .map(|(k, x)| {
            let name = &core.local_info(*x).name;
            let name = if name.is_empty() { "_" } else { name.as_str() };
            (*x, core::cnst(&format!("{name}#{}", k + 1)))
        })
        .collect();
    zonked
        .iter()
        .map(|t| allium_kernel::format::print_term(&core.to_kernel(&core.replace_locals(t, &map)), &[]))
        .collect()
}

/// A proof term as the dump keeps it: its fingerprint and size, not the term (they are large).
pub(crate) fn term_digest(text: &str) -> String {
    format!("{} ({} chars)", fingerprint(text), text.len())
}

/// The most hypotheses an open obligation's message shows of what was left to prove.
const SHOWN_GIVENS: usize = 8;

impl Elaborated {
    /// Why a search left an obligation open, after `lead` ("the search found no proof"): whether
    /// the budget ran out (which) or no rule applied, and what was left to prove where it got
    /// furthest, in the spec's words, naming the step (if any) and the claim of `ob`.
    pub(crate) fn why_open(&mut self, lead: &str, out: &Outcome, ob: Option<&crate::system::Obligation>) -> String {
        let Some(open) = &out.open else { return lead.to_string() };
        let mut text = format!("{lead}: {}", open.why());
        if let Some(left) = open.left(&mut self.core, SHOWN_GIVENS) {
            let place = match ob {
                Some(ob) => {
                    let claim = crate::pending::claim_words(&ob.claim);
                    match ob.step.and_then(|k| self.actions.iter().chain(&self.environment).nth(k)) {
                        Some(t) => format!(" after the step `{}`, for {claim}", t.name),
                        None => format!(" for {claim}"),
                    }
                }
                None => String::new(),
            };
            text.push_str(&format!("; left to prove{place}: {left}"));
        }
        text
    }

    /// Run the proof search as [`Elaborated::attempt`] does; where it finds no proof, why, after
    /// `lead` (which names the step and the claim).
    pub(crate) fn search_or_why(&mut self, given: &[(Ex, Ex)], goal: &Ex, opts: &Options, lead: impl FnOnce() -> String) -> Result<Ex, String> {
        let out = self.attempt(given, goal, opts);
        match out.proof {
            Some(p) => Ok(p),
            None => {
                let lead = lead();
                Err(self.why_open(&lead, &out, None))
            }
        }
    }

    /// Run the proof search on `goal` from the hypotheses `given` (each a proof and its
    /// statement), as `opts` says. A proof it finds still goes to the kernel.
    pub(crate) fn attempt(&mut self, given: &[(Ex, Ex)], goal: &Ex, opts: &Options) -> Outcome {
        let mut given = given.to_vec();
        let mut opts = opts.clone();
        if !matches!(self.engine.budget_percent, 0 | 100) {
            let pc = u64::from(self.engine.budget_percent);
            let scaled = |n: u64| (n * pc / 100).max(1);
            opts.steps = scaled(opts.steps);
            opts.allowance = scaled(opts.allowance);
            opts.depth = scaled(u64::from(opts.depth)) as u32;
            opts.splits = scaled(u64::from(opts.splits)) as u32;
        }
        if self.engine.reverse_facts {
            given.reverse();
            if let Some(ls) = opts.proof_moves.as_mut() {
                ls.reverse();
            }
        }
        let mut out = search::run(&mut self.core, &given, goal, &opts);
        *self.budgets.entry(out.budget.clone()).or_insert(0) += 1;
        if self.engine.wrong_proofs && out.proof.is_some() {
            out.proof = Some(core::cnst("True.intro"));
        }
        if self.engine.dump.is_some() {
            let text = search_record(&self.core, &given, goal, &opts, &out);
            if let Some(d) = self.engine.dump.as_mut() {
                d.records.push(text);
            }
        }
        out
    }

    /// Record what the log-and-queue analysis found for an obligation.
    pub(crate) fn record_analysis(&mut self, line: String) {
        if let Some(d) = self.engine.dump.as_mut() {
            d.analyses.push(line);
        }
    }

    /// Record a declaration of a proof handed to the kernel, and whether it was accepted.
    pub(crate) fn record_declaration(&mut self, name: &str, ty: &allium_kernel::Term, value: &allium_kernel::Term, accepted: bool) {
        let Some(d) = self.engine.dump.as_mut() else { return };
        let ty = allium_kernel::format::print_term(ty, &[]);
        let value = allium_kernel::format::print_term(value, &[]);
        d.records.push(format!(
            "declare {name}: {}; type {}; value {}\n",
            if accepted { "accepted" } else { "REJECTED" },
            term_digest(&ty),
            term_digest(&value)
        ));
    }
}

/// One search as the dump records it.
fn search_record(core: &Core, given: &[(Ex, Ex)], goal: &Ex, opts: &Options, out: &Outcome) -> String {
    let mut terms: Vec<&Ex> = given.iter().map(|(_, t)| t).collect();
    terms.push(goal);
    let shown = printed(core, &terms);
    let (goal, hyps) = shown.split_last().expect("the goal is printed");
    let moves = match &opts.proof_moves {
        None => "plain".to_string(),
        Some(ls) => format!("proof [{}]", ls.join(", ")),
    };
    let mut text = format!(
        "search: depth {}, {} goals, {} costly, moves {moves}{}{}\n",
        opts.depth,
        opts.steps,
        opts.allowance,
        if opts.extended { ", extended" } else { "" },
        match &opts.only {
            Some(fs) => format!(", only [{}]", fs.join(", ")),
            None => String::new(),
        }
    );
    for h in hyps {
        text.push_str(&format!("  given {h}\n"));
    }
    text.push_str(&format!("  goal {goal}\n"));
    match &out.proof {
        Some(p) => {
            let p = printed(core, &[p]).remove(0);
            text.push_str(&format!("  proved: {} goals, {} costly; proof {}\n", out.goals, out.costly, term_digest(&p)));
            for t in out.trail() {
                text.push_str(&format!("  used {t}\n"));
            }
        }
        None => {
            let why = out.open.as_ref().map(|o| o.why()).unwrap_or_default();
            text.push_str(&format!("  open: {} goals, {} costly; {why}\n", out.goals, out.costly));
        }
    }
    text
}
