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
use crate::Elaborated;
use std::collections::HashMap;

/// How the elaborator runs the proof engine, for tests and measurements. The default changes
/// nothing: no dump, the facts in their usual order.
#[derive(Clone, Debug, Default)]
pub struct EngineSettings {
    /// Where every search and every declaration of a proof is recorded, if anywhere.
    pub dump: Option<Dump>,
    /// Hand each search its hypotheses and facts in reverse order (the order-sensitivity
    /// measurement; never set outside it).
    pub reverse_facts: bool,
}

/// The records of every proof search and every proof declaration, in the order they ran.
#[derive(Clone, Debug, Default)]
pub struct Dump {
    pub records: Vec<String>,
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

/// What one search was given and found.
pub(crate) struct SearchRecord<'a> {
    pub given: &'a [(Ex, Ex)],
    pub goal: &'a Ex,
    pub depth: u32,
    pub steps: u64,
    pub allowance: u64,
    pub proof: Option<&'a Ex>,
}

impl Elaborated {
    /// Run the proof search on `goal` from the hypotheses `given` (each a proof and its
    /// statement), at most `depth` deep, trying at most `steps` goals and `allowance` costly moves,
    /// with the moves the core is set to. The result still goes to the kernel.
    pub(crate) fn attempt(&mut self, given: &[(Ex, Ex)], goal: &Ex, depth: u32, steps: u64, allowance: u64) -> Option<Ex> {
        let mut given = given.to_vec();
        let saved_moves = self.core.proof_moves.clone();
        if self.engine.reverse_facts {
            given.reverse();
            if let Some(ls) = &saved_moves {
                let mut ls = ls.clone();
                ls.reverse();
                self.core.set_proof_moves(Some(ls));
            }
        }
        let proof = self.core.auto_with(&given, goal, depth, steps, allowance);
        if self.engine.dump.is_some() {
            let rec = SearchRecord { given: &given, goal, depth, steps, allowance, proof: proof.as_ref() };
            let text = self.search_record(&rec);
            if let Some(d) = self.engine.dump.as_mut() {
                d.records.push(text);
            }
        }
        if self.engine.reverse_facts && saved_moves.is_some() {
            self.core.set_proof_moves(saved_moves);
        }
        proof
    }

    fn search_record(&self, r: &SearchRecord) -> String {
        let core = &self.core;
        let mut terms: Vec<&Ex> = r.given.iter().map(|(_, t)| t).collect();
        terms.push(r.goal);
        let shown = printed(core, &terms);
        let (goal, hyps) = shown.split_last().expect("the goal is printed");
        let moves = match &core.proof_moves {
            None => "plain".to_string(),
            Some(ls) => format!("proof [{}]", ls.join(", ")),
        };
        let mut out = format!(
            "search: depth {}, {} goals, {} costly, moves {moves}{}\n",
            r.depth,
            r.steps,
            r.allowance,
            if core.extended { ", extended" } else { "" }
        );
        for h in hyps {
            out.push_str(&format!("  given {h}\n"));
        }
        out.push_str(&format!("  goal {goal}\n"));
        let used = r.steps - core.search_steps;
        let costly = r.allowance - core.search_costly;
        match r.proof {
            Some(p) => {
                let p = printed(core, &[p]).remove(0);
                out.push_str(&format!("  proved: {used} goals, {costly} costly; proof {}\n", term_digest(&p)));
                for t in &core.trail {
                    out.push_str(&format!("  used {t}\n"));
                }
            }
            None => {
                let why = if core.search_steps == 0 { "the goals ran out" } else { "no move closed it" };
                out.push_str(&format!("  open: {used} goals, {costly} costly; {why}\n"));
            }
        }
        out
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
