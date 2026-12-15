//! The memo of steps and claims: each step's outcome, and each claim's truth, remembered by the
//! atoms at the row positions it depends on (on by default since 2026-12-14).
//!
//! A step's outcome from a state (which guard condition fails first, or the state after) depends
//! only on the row positions its footprint reads and writes ([`crate::footprint`], the analysis
//! partial-order reduction relies on too). So the outcome is remembered per step and choice of
//! its arguments, keyed by the atoms at those positions, and a state that agrees there gets the
//! remembered outcome without running the kernel terms. A claim's truth is remembered the same
//! way, keyed by the atoms at the positions it reads. This compiles the transition relation
//! lazily into lookup tables over the compact state, the caching layer LTSmin puts behind its
//! dependency matrix (PINS). Measured on the reference specimen 04 (allium-rnd
//! `frontier/increments/explorer-speed-spike.md`): over 99.8% of lookups are answered from
//! memory, and the search runs about 20 times faster with an identical ledger.
//!
//! The memo lives for one exploration (one instance, one choice of settings) and is shared by
//! the safety search, the search for loops and the search of pairs of runs.
//!
//! **What it rests on.** That footprints are complete: nothing outside a step's footprint
//! changes what it does, or is changed by it. Two checks guard that:
//! * Always: when a step is run (a miss), the state after is compared with the state before
//!   outside the footprint; a difference is a hard error naming the step and the field.
//! * In check mode ([`MemoMode::Check`], `--memo-check`): every remembered step and claim is run
//!   again by the machine and compared; a disagreement is a hard error naming the step or claim.
//!   The regression suite and the race specimens run in this mode too (`tests/memo.rs`).

use crate::exec::{Machine, R, V};
use crate::explore::{firings, Choice};
use crate::footprint::{concrete, Loc, StepFootprint, SymLoc};
use crate::fx::FxHashMap;
use crate::model::Model;
use crate::state::{Codec, Row};
use std::collections::BTreeSet;
use std::rc::Rc;

/// Whether steps and claims are remembered, and whether every remembered outcome is checked.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MemoMode {
    /// Every step and claim run by the machine (`--no-memo`): the reference for the other two.
    Off,
    /// Remembered (the default).
    #[default]
    On,
    /// Remembered, and every remembered outcome run again and compared (`--memo-check`).
    Check,
}

impl MemoMode {
    /// The mode, with `ALLIUM_MEMO_CHECK` set in the environment raising `On` to `Check`: so a
    /// whole test suite can be run with every remembered outcome checked.
    pub fn effective(self) -> MemoMode {
        if self == MemoMode::On && std::env::var_os("ALLIUM_MEMO_CHECK").is_some() {
            MemoMode::Check
        } else {
            self
        }
    }
}

/// How often the memo answered, summed over explorations.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoStats {
    pub step_hits: u64,
    pub step_misses: u64,
    pub claim_hits: u64,
    pub claim_misses: u64,
}

impl MemoStats {
    pub fn add(&mut self, o: &MemoStats) {
        self.step_hits += o.step_hits;
        self.step_misses += o.step_misses;
        self.claim_hits += o.claim_hits;
        self.claim_misses += o.claim_misses;
    }

    pub fn is_empty(&self) -> bool {
        *self == MemoStats::default()
    }
}

/// The outcome of one step and choice from a state.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Outcome {
    /// The first guard condition that fails.
    Fails(u16),
    /// The atoms at the step's positions in the state after.
    After(Box<[u32]>),
}

/// What a step gives from a state: the state after as the machine computed it, or as a row
/// (remembered, or computed and encoded by the memo).
#[derive(Clone)]
pub(crate) enum Post {
    Value(V),
    Row(Row),
}

impl Post {
    /// The row of the state after.
    pub(crate) fn row(&self, mach: &mut Machine, codec: &mut Codec, before: (&Row, &[V])) -> R<Row> {
        match self {
            Post::Value(v) => codec.encode(mach, v, Some(before)),
            Post::Row(r) => Ok(r.clone()),
        }
    }

    /// The machine's value of the state after.
    pub(crate) fn value(&self, codec: &Codec) -> V {
        match self {
            Post::Value(v) => v.clone(),
            Post::Row(r) => codec.decode(r).0,
        }
    }
}

/// The claim as a whole (the safety search), as against one value of its leading binders (the
/// search for loops reads a promise's premise and goal per value).
pub(crate) const WHOLE: u32 = u32::MAX;

/// A claim's key: the value of its leading binders (or [`WHOLE`]), and the atoms it reads.
type ClaimKey = (u32, Box<[u32]>);

/// Remembered outcomes of every step and choice, and every claim, of one exploration.
pub(crate) struct Memo {
    /// Per step, per choice: the row positions the outcome depends on (what its guard and its
    /// state after read, and what it writes), sorted.
    deps: Vec<Vec<Rc<[u32]>>>,
    tables: Vec<Vec<FxHashMap<Box<[u32]>, Outcome>>>,
    /// Per claim: the row positions it reads; its truth per value of its leading binders (or
    /// [`WHOLE`]), keyed by the atoms there.
    claim_deps: Vec<Rc<[u32]>>,
    claim_tables: Vec<FxHashMap<ClaimKey, bool>>,
    check: bool,
    /// Per row position: the field it belongs to (for the error naming it).
    position_field: Vec<usize>,
    field_names: Vec<String>,
    claim_names: Vec<String>,
    scratch: Vec<u32>,
    pub(crate) stats: MemoStats,
}

impl Memo {
    /// The memo for one exploration under the settings `cfg`: `choices[si]` are step `si`'s
    /// choices, in the order every search lists them; `claim_reads[i]` is what claim `i` reads,
    /// before the settings are applied.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(m: &Model, mach: &mut Machine, codec: &Codec, footprints: &[StepFootprint], choices: &[R<Vec<Choice>>], claim_reads: &[Vec<SymLoc>], cfg: &V, check: bool) -> Memo {
        let paths = codec.slot_paths();
        let positions = |locs: &[Loc], out: &mut BTreeSet<u32>| {
            for l in locs {
                for (p, (field, keys)) in paths.iter().enumerate() {
                    if *field == l.field as usize && l.keys.iter().zip(keys).all(|(k, x)| k.as_ref().is_none_or(|k| k == x)) {
                        out.insert(p as u32);
                    }
                }
            }
        };
        let mut deps = Vec::new();
        for (fp, cs) in footprints.iter().zip(choices) {
            let mut per: Vec<Rc<[u32]>> = Vec::new();
            // A step whose choices cannot be listed is reported where it is first tried.
            if let Ok(cs) = cs {
                for c in cs {
                    let mut set = BTreeSet::new();
                    for h in &fp.hyps {
                        positions(&concrete(mach, h, &c.args), &mut set);
                    }
                    positions(&concrete(mach, &fp.reads, &c.args), &mut set);
                    positions(&concrete(mach, &fp.writes, &c.args), &mut set);
                    per.push(set.into_iter().collect::<Vec<_>>().into());
                }
            }
            deps.push(per);
        }
        let claim_deps: Vec<Rc<[u32]>> = claim_reads
            .iter()
            .map(|r| {
                let mut set = BTreeSet::new();
                positions(&concrete(mach, r, std::slice::from_ref(cfg)), &mut set);
                set.into_iter().collect::<Vec<_>>().into()
            })
            .collect();
        Memo {
            tables: deps.iter().map(|per| per.iter().map(|_| FxHashMap::default()).collect()).collect(),
            deps,
            claim_tables: claim_deps.iter().map(|_| FxHashMap::default()).collect(),
            claim_deps,
            check,
            position_field: paths.iter().map(|(f, _)| *f).collect(),
            field_names: m.fields.clone(),
            claim_names: m.claims.iter().map(|c| c.name.clone()).collect(),
            scratch: Vec::new(),
            stats: MemoStats::default(),
        }
    }
}

/// Does claim `claim` (at the `tuple`-th value of its leading binders, or [`WHOLE`]) hold in the
/// state `row`? `compute` decides it with the machine; through the codec's memo where there is
/// one. The inner result is the claim's (the machine may fail to decide it); the outer error is
/// the memo's own, a remembered truth the machine disagrees with (check mode).
pub(crate) fn claim_holds(mach: &mut Machine, codec: &mut Codec, claim: usize, tuple: u32, row: &[u32], compute: &mut dyn FnMut(&mut Machine) -> R<bool>) -> R<R<bool>> {
    let Some(memo) = codec.memo.as_mut() else { return Ok(compute(mach)) };
    let key: Box<[u32]> = memo.claim_deps[claim].iter().map(|p| row[*p as usize]).collect();
    let known = memo.claim_tables[claim].get(&(tuple, key.clone())).copied();
    if let (Some(b), false) = (known, memo.check) {
        memo.stats.claim_hits += 1;
        return Ok(Ok(b));
    }
    let b = match compute(mach) {
        Ok(b) => b,
        Err(e) => return Ok(Err(e)),
    };
    let memo = codec.memo.as_mut().expect("the memo, still there");
    match known {
        Some(k) => {
            memo.stats.claim_hits += 1;
            if k != b {
                return Err(format!(
                    "the memo's remembered truth of claim `{}` disagrees with the machine: its footprint misses something it reads (an explorer bug)",
                    memo.claim_names[claim]
                ));
            }
        }
        None => {
            memo.stats.claim_misses += 1;
            memo.claim_tables[claim].insert((tuple, key), b);
        }
    }
    Ok(Ok(b))
}

/// Every choice of step `si` from the state `row` (decoded as `sv`, `fields`): the state after,
/// or the first guard condition that fails. Through the codec's memo where there is one.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fire(mach: &mut Machine, codec: &mut Codec, si: usize, choices: &[Choice], n_hyps: usize, row: &Row, sv: &V, fields: &[V]) -> R<Vec<Result<Post, u16>>> {
    let Some(mut memo) = codec.memo.take() else {
        return Ok(firings(mach, choices, n_hyps, sv)?.into_iter().map(|r| r.map(Post::Value)).collect());
    };
    let out = fire_remembered(&mut memo, mach, codec, si, choices, n_hyps, row, sv, fields);
    codec.memo = Some(memo);
    out
}

#[allow(clippy::too_many_arguments)]
fn fire_remembered(memo: &mut Memo, mach: &mut Machine, codec: &mut Codec, si: usize, choices: &[Choice], n_hyps: usize, row: &Row, sv: &V, fields: &[V]) -> R<Vec<Result<Post, u16>>> {
    let mut out = Vec::with_capacity(choices.len());
    for ci in 0..choices.len() {
        let deps = memo.deps[si][ci].clone();
        memo.scratch.clear();
        memo.scratch.extend(deps.iter().map(|p| row[*p as usize]));
        let known = memo.tables[si][ci].get(&memo.scratch[..]).cloned();
        let outcome = match known {
            Some(o) if !memo.check => {
                memo.stats.step_hits += 1;
                o
            }
            _ => {
                let computed = match firings(mach, &choices[ci..=ci], n_hyps, sv)?.pop().expect("one choice") {
                    Err(h) => Outcome::Fails(h),
                    Ok(post) => {
                        let after = codec.encode(mach, &post, Some((row, fields)))?;
                        // Nothing outside the footprint may change (checked on every miss).
                        let mut rest = after.to_vec();
                        for p in deps.iter() {
                            rest[*p as usize] = row[*p as usize];
                        }
                        if let Some(p) = (0..rest.len()).find(|p| rest[*p] != row[*p]) {
                            let field = memo.position_field.get(p).and_then(|f| memo.field_names.get(*f)).map_or("?", String::as_str);
                            return Err(format!(
                                "it changes `{field}`, outside the footprint the memo of steps relies on (an explorer bug: the footprint is incomplete)"
                            ));
                        }
                        Outcome::After(deps.iter().map(|p| after[*p as usize]).collect())
                    }
                };
                match known {
                    Some(o) => {
                        memo.stats.step_hits += 1;
                        if o != computed {
                            return Err(format!(
                                "the memo's remembered outcome of choice {ci} disagrees with the machine: its footprint misses something it reads (an explorer bug)"
                            ));
                        }
                    }
                    None => {
                        memo.stats.step_misses += 1;
                        memo.tables[si][ci].insert(memo.scratch.clone().into(), computed.clone());
                    }
                }
                computed
            }
        };
        out.push(match outcome {
            Outcome::Fails(h) => Err(h),
            Outcome::After(atoms) => {
                let mut after = row.to_vec();
                for (p, a) in deps.iter().zip(atoms.iter()) {
                    after[*p as usize] = *a;
                }
                Ok(Post::Row(after.into()))
            }
        });
    }
    Ok(out)
}
