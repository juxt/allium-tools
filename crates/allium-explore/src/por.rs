//! Partial-order reduction for the search of an instance: from each state, fire only a subset
//! of the enabled transitions that is enough to find every violation the full search finds,
//! within the same step bound.
//!
//! **The technique.** Strong stubborn sets (Valmari, "Stubborn sets for reduced state space
//! generation", 1991; the formulation of Godefroid's persistent sets, LNCS 1032, 1996) with
//! Peled's invisibility condition and a cycle proviso (Peled, "All from one, one for all: on model
//! checking using representatives", CAV 1993; Clarke, Grumberg and Peled, *Model Checking*,
//! ch. 10, conditions C0-C3). A transition is one step with one choice of its arguments. A set T
//! of transitions is stubborn in a state s when
//!
//! * (D1) every transition that is enabled in s and in T has all the transitions it depends on
//!   in T, enabled or not;
//! * (D2) every transition in T that is disabled in s has a necessary enabling set in T: all
//!   the transitions that write something its first failing guard reads;
//! * T has a transition enabled in s.
//!
//! Then no run of transitions outside T can enable or interfere with a transition of T, so any
//! run from s to a violation can be reordered to start with a transition of T, or extended by
//! one in front. A reduced expansion fires only the enabled transitions of T, and is used only
//! when none of them is *visible*: none writes a location a claim being checked reads (Peled's
//! C2), and none is a step an `@ after` claim is checked after.
//!
//! **Dependence** is computed conservatively from footprints ([`crate::footprint`]): two
//! transitions are dependent when one writes a location the other reads or writes (their guards
//! included). State slots, store models, a log's contents, queued appends, the consumer
//! position and everything a restart resets are all fields of the state, so a restart is
//! dependent with every step that touches what it resets.
//!
//! **The step bound.** A reduction may put a step in front of a run that did not need it (the
//! key transition above), so a violation the full search finds at depth n may lie deeper in the
//! reduced graph. Under a step bound that would lose violations near the bound. So the bound is
//! applied to *counted* steps: a step counts unless it was fired by a reduced expansion (where it
//! is invisible, and possibly one of the extra steps). A run of the reduced search may therefore
//! be longer than the bound, never shorter in what it covers: for every run of at most `steps`
//! steps to a violation, the reduced search finds a violation with at most `steps` counted steps
//! (proof sketch in [`crate::explore`]). Uncounted steps in a row are bounded ([`RUN`]); a
//! state reached by that many is expanded in full, and so is any state with a successor already
//! seen (the cycle proviso), so the search terminates and no transition is ignored forever.
//!
//! The reduced search is a best-first search on (counted steps, uncounted steps in a row), so
//! the first violation it meets has the fewest counted steps; its actual length may exceed the
//! shortest, and the ledger says when it might.
//!
//! **What it buys, measured (2026-12-11).** On the payment intake almost every state has an
//! enabled step that touches what the claims read or what a restart resets (the log's queued
//! appends, the store's entries), so few states have a smaller stubborn set (about 2% at scope
//! A), and the uncounted steps reach states beyond the bound. With the claims searched in groups
//! by what they read (so that each group sees only its own reads), the reduced search keeps every
//! verdict but explores more states than the plain one, about twelve times the time at scope A.
//! It is therefore off by default (`--por` turns it on): sound, kept for specs whose steps are
//! more independent. A step bound and partial-order reduction pull against each other; the
//! accounting above is what keeps the bound honest, and it is what costs.

use crate::footprint::{concrete, overlap, Loc, StepFootprint};
use crate::exec::{Machine, V};
use std::cell::OnceCell;
use std::rc::Rc;

/// Most steps in a row a reduced expansion may fire before a state is expanded in full.
pub const RUN: u32 = 1;

/// Every transition of one exploration (one instance, one settings value, one pass), with its
/// footprint in the instance.
pub struct Transitions {
    /// Per step: the index of its first transition (its choices follow in order), or `None`
    /// where the step is left out of the pass.
    pub first: Vec<Option<u32>>,
    reads: Vec<Vec<Loc>>,
    writes: Vec<Vec<Loc>>,
    hyps: Vec<Vec<Vec<Loc>>>,
    pub visible: Vec<bool>,
    deps: Vec<OnceCell<Rc<[u32]>>>,
    nes: Vec<Vec<OnceCell<Rc<[u32]>>>>,
    /// Per field: the transitions that write it.
    writers: Vec<Vec<u32>>,
    /// Per field: the transitions that read or write it.
    touchers: Vec<Vec<u32>>,
    /// Scratch for the closure: a stamp per transition.
    stamp: Vec<u32>,
    gen: u32,
    /// Per transition: the call of [`Transitions::stubborn`] in which its own closure failed (reached a visible
    /// enabled transition, or the limit). A closure that reaches it fails too: it takes in all of that one's.
    failed_in: Vec<u32>,
    call: u32,
}

impl Transitions {
    /// `choices[si]`: the arguments of each choice of step `si` (the settings first), or `None`
    /// for a step left out. `visible_locs`: what the claims checked read. `visible_steps`: steps
    /// a claim is checked just after.
    pub fn new(
        mach: &mut Machine,
        n_fields: usize,
        footprints: &[StepFootprint],
        choices: &[Option<Vec<Vec<V>>>],
        visible_locs: &[Loc],
        visible_steps: &[bool],
    ) -> Transitions {
        let mut first = Vec::new();
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        let mut hyps = Vec::new();
        let mut visible = Vec::new();
        for (si, cs) in choices.iter().enumerate() {
            let Some(cs) = cs else {
                first.push(None);
                continue;
            };
            first.push(Some(reads.len() as u32));
            let fp = &footprints[si];
            for args in cs {
                let hs: Vec<Vec<Loc>> = fp.hyps.iter().map(|h| concrete(mach, h, args)).collect();
                let mut r = concrete(mach, &fp.reads, args);
                for h in &hs {
                    for l in h {
                        if !r.contains(l) {
                            r.push(l.clone());
                        }
                    }
                }
                let w = concrete(mach, &fp.writes, args);
                visible.push(visible_steps[si] || overlap(&w, visible_locs));
                reads.push(r);
                writes.push(w);
                hyps.push(hs);
            }
        }
        let n = reads.len();
        let mut writers = vec![Vec::new(); n_fields];
        let mut touchers = vec![Vec::new(); n_fields];
        for t in 0..n {
            let mut fs: Vec<u16> = writes[t].iter().map(|l| l.field).collect();
            fs.sort_unstable();
            fs.dedup();
            for f in &fs {
                writers[*f as usize].push(t as u32);
            }
            fs.extend(reads[t].iter().map(|l| l.field));
            fs.sort_unstable();
            fs.dedup();
            for f in fs {
                touchers[f as usize].push(t as u32);
            }
        }
        Transitions {
            first,
            deps: (0..n).map(|_| OnceCell::new()).collect(),
            nes: hyps.iter().map(|h| (0..h.len()).map(|_| OnceCell::new()).collect()).collect(),
            reads,
            writes,
            hyps,
            visible,
            writers,
            touchers,
            stamp: vec![0; n],
            gen: 0,
            failed_in: vec![0; n],
            call: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.reads.len()
    }

    pub fn is_empty(&self) -> bool {
        self.reads.is_empty()
    }

    /// Are the two dependent: does either write what the other reads or writes?
    pub fn dependent(&self, a: usize, b: usize) -> bool {
        overlap(&self.writes[a], &self.reads[b]) || overlap(&self.writes[a], &self.writes[b]) || overlap(&self.writes[b], &self.reads[a])
    }

    fn deps(&self, t: usize) -> Rc<[u32]> {
        self.deps[t]
            .get_or_init(|| {
                let mut cand: Vec<u32> = Vec::new();
                for l in &self.writes[t] {
                    cand.extend(&self.touchers[l.field as usize]);
                }
                for l in &self.reads[t] {
                    cand.extend(&self.writers[l.field as usize]);
                }
                cand.sort_unstable();
                cand.dedup();
                cand.retain(|u| *u as usize != t && self.dependent(t, *u as usize));
                cand.into()
            })
            .clone()
    }

    /// A necessary enabling set for `t` while its guard `h` fails: every transition that writes
    /// something the guard reads.
    fn nes(&self, t: usize, h: usize) -> Rc<[u32]> {
        let Some(cell) = self.nes[t].get(h) else {
            // Not a guard (never expected): every transition.
            return (0..self.len() as u32).collect::<Vec<_>>().into();
        };
        cell.get_or_init(|| {
            let mut cand: Vec<u32> = Vec::new();
            for l in &self.hyps[t][h] {
                cand.extend(&self.writers[l.field as usize]);
            }
            cand.sort_unstable();
            cand.dedup();
            cand.retain(|u| *u as usize != t && overlap(&self.writes[*u as usize], &self.hyps[t][h]));
            cand.into()
        })
        .clone()
    }

    /// The enabled transitions of a smallest stubborn set found whose enabled transitions are all
    /// invisible, or `None` where every such set holds every enabled transition (expand in full).
    /// `failed[t]`: for a disabled transition, its first failing guard; `None` for an enabled one.
    pub fn stubborn(&mut self, failed: &[Option<u16>]) -> Option<Vec<u32>> {
        let n_enabled = failed.iter().filter(|f| f.is_none()).count();
        if n_enabled <= 1 {
            return None;
        }
        self.call = self.call.wrapping_add(1);
        if self.call == 0 {
            self.failed_in.iter_mut().for_each(|s| *s = 0);
            self.call = 1;
        }
        let mut best: Option<Vec<u32>> = None;
        for seed in 0..self.len() {
            if failed[seed].is_some() || self.visible[seed] {
                continue;
            }
            let limit = best.as_ref().map_or(n_enabled, |b| b.len());
            match self.closure(seed, failed, limit) {
                Some(set) => {
                    let one = set.len() == 1;
                    best = Some(set);
                    if one {
                        break;
                    }
                }
                // The limit only falls, so a closure that failed stays failed for the rest of this call: any later
                // closure that reaches this seed contains its closure, and fails as well (2026-12-21, reach on 14).
                None => self.failed_in[seed] = self.call,
            }
        }
        best.filter(|b| b.len() < n_enabled)
    }

    /// The stubborn set grown from `seed`: its enabled transitions, or `None` where it takes in a
    /// visible enabled transition or reaches `limit` enabled ones.
    fn closure(&mut self, seed: usize, failed: &[Option<u16>], limit: usize) -> Option<Vec<u32>> {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            self.stamp.iter_mut().for_each(|s| *s = 0);
            self.gen = 1;
        }
        let gen = self.gen;
        let mut stack = vec![seed as u32];
        self.stamp[seed] = gen;
        let mut enabled = Vec::new();
        while let Some(t) = stack.pop() {
            let t = t as usize;
            if t != seed && self.failed_in[t] == self.call {
                return None;
            }
            let next: Rc<[u32]> = match failed[t] {
                None => {
                    if self.visible[t] {
                        return None;
                    }
                    enabled.push(t as u32);
                    if enabled.len() >= limit {
                        return None;
                    }
                    self.deps(t)
                }
                Some(h) => self.nes(t, h as usize),
            };
            for u in next.iter() {
                if self.stamp[*u as usize] != gen {
                    self.stamp[*u as usize] = gen;
                    stack.push(*u);
                }
            }
        }
        Some(enabled)
    }
}
