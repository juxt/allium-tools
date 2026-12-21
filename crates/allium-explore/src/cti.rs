//! A counterexample to induction for a proof's `holds` (2026-12-15): a state where `holds` is
//! true and an open step makes it false, whether or not a run within the scope reaches it.
//!
//! The search of the scope finds a counterexample to induction only among reachable states, and
//! a window, a counter or a timeout often puts the step that breaks `holds` beyond the scope's
//! depth or numbers (specimen 04: `server.forget` needs `window` requests taken since the key was
//! recorded). This search starts from the reachable states where `holds` is true and changes the
//! numbers the open step's guard reads (one at a time, over a range wide enough for the step's
//! own constants), then checks, by running the model, that `holds` is true in the changed state,
//! that the step fires there, and that `holds` is false after it. Every counterexample it reports
//! has been checked that way in one instance; none is guessed. It reports the run that reaches
//! the state it started from, and each number it changed, so the reader can judge whether the
//! state could be reached (a counterexample to induction need not be reachable: it shows
//! `holds` is not inductive, not that the promise fails).

use crate::exec::{Data, Entry, Machine, Purpose, R, V};
use crate::explore::firings;
use crate::footprint::Analyser;
use crate::instance::{install, instances, Scope};
use crate::model::Model;
use crate::render;
use crate::state::Codec;
use allium_kernel::{Term, TermKind};
use std::rc::Rc;
use std::time::Instant;

/// A counterexample to induction, checked by running the model.
#[derive(Clone, Debug)]
pub struct Cti {
    pub step: String,
    pub settings: String,
    pub instance: String,
    /// The run that reaches the state the search started from, one line per step.
    pub run: Vec<String>,
    /// What the search changed in that state, field by field (`server.taken 1→9`).
    pub changed: Vec<String>,
    /// Whether the number it changed is one only what the prover left to prove reads, not the
    /// open step's guard.
    pub changed_for_residual: bool,
    /// What the open step changes in the changed state.
    pub step_changes: Vec<String>,
}

/// The most guard-firings the search tries before it stops (it reports how many it tried), in all
/// and in one instance (so that every instance gets a share: in the first few a debit may be
/// impossible).
pub const MAX_TRIES: usize = 400_000;
pub const MAX_TRIES_PER_INSTANCE: usize = 10_000;

/// The outcome of the search.
#[derive(Clone, Debug)]
pub enum Outcome {
    Found(Box<Cti>),
    /// None found: how many states were tried, and the range of numbers.
    None { seeds: usize, tried: usize, range: u64 },
}

/// The largest number literal in a kernel term.
fn largest_literal(t: &Term) -> u64 {
    match t.kind() {
        TermKind::NatLit(n) => n.to_u64().unwrap_or(0),
        TermKind::App(f, a) => largest_literal(f).max(largest_literal(a)),
        TermKind::Lam(_, a, b) | TermKind::Pi(_, a, b) => largest_literal(a).max(largest_literal(b)),
        TermKind::Let(_, a, b, c) => largest_literal(a).max(largest_literal(b)).max(largest_literal(c)),
        _ => 0,
    }
}

/// Search for a counterexample to induction of claim `holds` at any of the steps `open`, changing
/// the numbers the steps' guards read, then the fields `residual` names (those what the prover
/// left to prove reads, by name: `server.taken`).
pub fn search(m: &Model, scope: &Scope, holds: usize, open: &[usize], residual: &[String]) -> R<Outcome> {
    let deadline = Instant::now() + scope.time_cap;
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, _) = instances(m, &mut mach, scope);
    // The guard conditions of the open steps: the fields they read.
    let analyser = Analyser::new(&m.prog, m.state_mk, m.fields.len());
    let mut guard_fields: Vec<usize> = Vec::new();
    let mut largest = 0u64;
    for k in open {
        let s = &m.steps[*k];
        if let Entry::Ctor { ty, .. } = &m.prog.entries[s.ctor as usize] {
            let fp = analyser.step(ty, 1 + s.n_params + s.n_hidden, s.n_hyps);
            for h in &fp.hyps {
                for l in h {
                    if !guard_fields.contains(&l.field) {
                        guard_fields.push(l.field);
                    }
                }
            }
            largest = largest.max(largest_literal(ty));
        }
    }
    // Then the fields what was left to prove reads (the prover's hand-off).
    let from_guards = guard_fields.len();
    for name in residual {
        if let Some(fi) = m.fields.iter().position(|f| f == name) {
            if !guard_fields.contains(&fi) {
                guard_fields.push(fi);
            }
        }
    }
    // Wide enough to pass the step's own constants (a window of 8 after a record at 1).
    let range = (largest + scope.numbers) * 2 + 2;
    let mut seeds = 0usize;
    let mut tried = 0usize;
    for inst in &insts {
        if Instant::now() > deadline || tried >= MAX_TRIES {
            break;
        }
        install(m, &mut mach, inst);
        let field_tys = {
            let code = m.prog.type_code(m.state_mk).unwrap();
            let mut t = mach.eval_in(&code, &[]);
            let mut tys = Vec::new();
            while let V::Pi(d, clo) = t {
                tys.push((*d).clone());
                t = mach.inst(&clo, V::stuck("a field"));
            }
            tys
        };
        let mut codec = Codec::new(&mut mach, m.state_mk, &field_tys);
        let inst_text = render::instance(m, inst);
        mach.reset_definitions();
        let settings_ty = mach.constant(m.settings_ty);
        let cfgs = mach.values_of(&settings_ty, Purpose::Choice)?;
        for cfg in cfgs {
            let cfg_d = mach.to_data_untyped(&cfg)?;
            if let Data::Ctor(_, args) = &cfg_d {
                if m.pinned.iter().chain(&m.restricted).any(|(i, k)| !matches!(args.get(*i), Some(Data::Ctor(c, _)) if c == k)) {
                    continue;
                }
            }
            let settings_text = render::settings(m, &cfg_d);
            let budget = scope.budget.resolve(m);
            let room = scope.states_within(codec.width());
            let (step_choices, g) = crate::liveness::reachable(m, &mut mach, &mut codec, &cfg, scope.steps, room, budget.as_ref(), deadline)?;
            let f = mach.constant(m.claims[holds].cid);
            let claim = mach.apply(f, cfg.clone());
            let holds_in = |mach: &mut Machine, s: &V| -> R<bool> {
                let p = mach.apply(claim.clone(), s.clone());
                mach.decide(&p)
            };
            let tried_before = tried;
            for id in 0..g.rows.len() as u32 {
                if Instant::now() > deadline || tried >= MAX_TRIES || tried - tried_before >= MAX_TRIES_PER_INSTANCE {
                    break;
                }
                let row = g.rows.row(id).to_vec();
                let (sv, fields) = codec.decode(&row);
                if !holds_in(&mut mach, &sv)? {
                    continue;
                }
                seeds += 1;
                // The state as reached, then each guard-read number changed.
                let mut candidates: Vec<(Vec<V>, Option<usize>)> = vec![(fields.clone(), None)];
                for fi in &guard_fields {
                    if let V::Nat(n0) = fields[*fi] {
                        for v in 0..=range {
                            if v != n0 {
                                let mut fs = fields.clone();
                                fs[*fi] = V::Nat(v);
                                candidates.push((fs, Some(*fi)));
                            }
                        }
                    }
                }
                for (fs, changed) in candidates {
                    let s2 = V::Head(m.state_mk, Rc::new(fs.clone()));
                    if changed.is_some() && !holds_in(&mut mach, &s2)? {
                        continue;
                    }
                    for k in open {
                        let s = &m.steps[*k];
                        tried += 1;
                        let outs = firings(&mut mach, &step_choices[*k], s.n_hyps, &s2)?;
                        for (ci, out) in outs.into_iter().enumerate() {
                            let Ok(after) = out else { continue };
                            if holds_in(&mut mach, &after)? {
                                continue;
                            }
                            // Found: the run to the seed, what was changed, the step.
                            let mut path = Vec::new();
                            let mut at = id;
                            while at != 0 {
                                path.push(at);
                                at = g.parent[at as usize].0;
                            }
                            path.reverse();
                            let mut run = Vec::new();
                            let mut prev = codec.data(g.rows.row(0));
                            for p in &path {
                                let (_, si, ci) = g.parent[*p as usize];
                                let args = step_choices[si as usize][ci as usize].params_data.clone().unwrap_or_default();
                                let cur = codec.data(g.rows.row(*p));
                                let changes = render::diff(m, &prev, &cur, false);
                                run.push(format!("{} {}", render::label(m, si as usize, &args), if changes.is_empty() { "nothing changes".to_string() } else { changes.join(", ") }));
                                prev = cur;
                            }
                            let before = codec.data(&row);
                            let mut changed_d = before.clone();
                            if let Some(fi) = changed {
                                changed_d[fi] = mach.to_data_untyped(&fs[fi])?;
                            }
                            let changed_text = render::diff(m, &before, &changed_d, false);
                            let after_row = codec.encode(&mut mach, &after, None)?;
                            let after_d: Vec<Data> = codec.data(&after_row);
                            let args = step_choices[*k][ci].params_data.clone().unwrap_or_default();
                            let step_changes = render::diff(m, &changed_d, &after_d, false);
                            return Ok(Outcome::Found(Box::new(Cti {
                                step: render::label(m, *k, &args),
                                settings: settings_text,
                                instance: inst_text,
                                run,
                                changed: changed_text,
                                changed_for_residual: changed.is_some_and(|fi| guard_fields.iter().position(|g| *g == fi).is_some_and(|i| i >= from_guards)),
                                step_changes,
                            })));
                        }
                    }
                }
            }
        }
    }
    Ok(Outcome::None { seeds, tried, range })
}
