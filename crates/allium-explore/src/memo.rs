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
//! **When it is not used** (2026-12-15). Remembering costs a footprint per choice, a key and a
//! table entry per miss. Where states rarely agree at a step's positions (race-gallery 01: about
//! 2,300 choices per state, fewer than half of the lookups answered), that cost exceeded running
//! the step, and the search was 20% slower with the memo than without. So a choice is
//! remembered only from its second firing in an exploration, and a step whose remembered choices
//! are answered from memory less than one time in three, after [`ADAPT`] lookups, is run
//! directly for the rest of the exploration and in the thread's later explorations. How a step
//! runs never changes what it does; the run details count the steps run directly.
//!
//! **What it rests on.** That footprints are complete: nothing outside a step's footprint
//! changes what it does, or is changed by it. Two checks guard that:
//! * Always: when a step is run (a miss), the state after is compared with the state before
//!   outside the footprint; a difference is a hard error naming the step and the field.
//! * In check mode ([`MemoMode::Check`], `--memo-check`): every remembered step and claim is run
//!   again by the machine and compared; a disagreement is a hard error naming the step or claim.
//!   The regression suite and the race specimens run in this mode too (`tests/memo.rs`).

use crate::exec::{Data, Machine, R, V};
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
    /// Steps run by the machine without the memo: a choice's first firing in an exploration,
    /// and every firing of a step the memo was turned off for.
    pub step_direct: u64,
    /// Steps the memo was turned off for in an exploration (its hit rate stayed low), summed
    /// over explorations.
    pub steps_off: u64,
}

impl MemoStats {
    pub fn add(&mut self, o: &MemoStats) {
        self.step_hits += o.step_hits;
        self.step_misses += o.step_misses;
        self.claim_hits += o.claim_hits;
        self.claim_misses += o.claim_misses;
        self.step_direct += o.step_direct;
        self.steps_off += o.steps_off;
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
    /// The atoms at the step's positions in the state after (shared with every answer given
    /// from it).
    After(Rc<[u32]>),
}

/// What a step gives from a state: the state after as the machine computed it, or as a row
/// (remembered, or computed and encoded by the memo).
#[derive(Clone)]
pub(crate) enum Post {
    Value(V),
    Row(Row),
    /// The state before with the atoms `atoms` at the positions `deps` (a remembered outcome,
    /// made into a row only where one is kept).
    Delta(Rc<[u32]>, Rc<[u32]>),
}

impl Post {
    /// The row of the state after, from the state `before` (its row, decoded only if needed).
    pub(crate) fn row(&self, mach: &mut Machine, codec: &mut Codec, before: &[u32], dec: &mut Decoded) -> R<Row> {
        match self {
            Post::Value(v) => {
                let fields = &dec.get(codec, before).1;
                codec.encode(mach, v, Some((before, fields)))
            }
            Post::Row(r) => Ok(r.clone()),
            Post::Delta(deps, atoms) => Ok(row_after(before, deps, atoms)),
        }
    }

    /// The row of the state after, written into `out` (no row is allocated for a remembered
    /// outcome).
    pub(crate) fn write(&self, mach: &mut Machine, codec: &mut Codec, before: &[u32], dec: &mut Decoded, out: &mut Vec<u32>) -> R<()> {
        out.clear();
        match self {
            Post::Value(_) => out.extend_from_slice(&self.row(mach, codec, before, dec)?),
            Post::Row(r) => out.extend_from_slice(r),
            Post::Delta(deps, atoms) => {
                out.extend_from_slice(before);
                for (p, a) in deps.iter().zip(atoms.iter()) {
                    out[*p as usize] = *a;
                }
            }
        }
        Ok(())
    }

    /// The machine's value of the state after, from the state `before`.
    pub(crate) fn value(&self, codec: &Codec, before: &[u32]) -> V {
        match self {
            Post::Value(v) => v.clone(),
            Post::Row(r) => codec.decode(r).0,
            Post::Delta(deps, atoms) => codec.decode(&row_after(before, deps, atoms)).0,
        }
    }
}

/// A state's machine value and its fields, made from its row only when something must run
/// (with the memo answering almost every step and claim, most states are never decoded).
#[derive(Default)]
pub(crate) struct Decoded {
    val: Option<(V, Vec<V>)>,
}

impl Decoded {
    /// The value of `row`: the same row every time for one `Decoded`.
    pub(crate) fn get(&mut self, codec: &Codec, row: &[u32]) -> &(V, Vec<V>) {
        self.val.get_or_insert_with(|| codec.decode(row))
    }

    /// Forget the value, for the next state.
    pub(crate) fn clear(&mut self) {
        self.val = None;
    }
}

/// The claim as a whole (the safety search), as against one value of its leading binders (the
/// search for loops reads a promise's premise and goal per value).
pub(crate) const WHOLE: u32 = u32::MAX;

/// Whether the claim as a whole is exercised in a state (it holds for a reason other than an
/// empty premise; the safety search shows the first such run).
pub(crate) const EXERCISED: u32 = u32::MAX - 1;

/// A claim's key: the value of its leading binders (or [`WHOLE`]), then the atoms it reads.
type ClaimKey = Box<[u32]>;

/// Remembered outcomes of every step and choice, and every claim, of one exploration.
pub(crate) struct Memo {
    /// Per step, per choice: the row positions the outcome depends on (what its guard and its
    /// state after read, and what it writes), sorted; worked out when the choice is first
    /// fired (most choices of a large step never are, or fail at once).
    deps: Vec<Vec<Option<Rc<[u32]>>>>,
    /// Per step, per choice: fired once already (a choice is remembered from its second
    /// firing on, so one fired once costs no footprint and no entry).
    fired: Vec<Vec<bool>>,
    /// Per step: lookups of a choice remembered before (its first lookup cannot be answered),
    /// and how many were answered; and whether the memo is off for it (see [`ADAPT`]).
    step_use: Vec<(u64, u64)>,
    step_off: Vec<bool>,
    footprints: Vec<StepFootprint>,
    /// Per field: its positions in a row, each with the keys that lead to it.
    field_paths: Vec<Vec<(u32, Vec<Data>)>>,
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
    /// `off`: steps already found not worth remembering (by this thread, in an exploration
    /// before), run directly from the start.
    pub(crate) fn new(m: &Model, mach: &mut Machine, codec: &Codec, footprints: &[StepFootprint], choices: &[R<Vec<Choice>>], claim_reads: &[Vec<SymLoc>], cfg: &V, check: bool, off: &[bool]) -> Memo {
        let paths = codec.slot_paths();
        let mut field_paths: Vec<Vec<(u32, Vec<Data>)>> = vec![Vec::new(); m.fields.len()];
        for (p, (field, keys)) in paths.iter().enumerate() {
            if let Some(f) = field_paths.get_mut(*field) {
                f.push((p as u32, keys.clone()));
            }
        }
        // A step whose choices cannot be listed is reported where it is first tried.
        let deps: Vec<Vec<Option<Rc<[u32]>>>> = choices.iter().map(|cs| vec![None; cs.as_ref().map_or(0, Vec::len)]).collect();
        let claim_deps: Vec<Rc<[u32]>> = claim_reads
            .iter()
            .map(|r| {
                let mut set = BTreeSet::new();
                positions(&field_paths, &concrete(mach, r, std::slice::from_ref(cfg)), &mut set);
                set.into_iter().collect::<Vec<_>>().into()
            })
            .collect();
        Memo {
            tables: deps.iter().map(|per| per.iter().map(|_| FxHashMap::default()).collect()).collect(),
            fired: deps.iter().map(|per| vec![false; per.len()]).collect(),
            step_use: vec![(0, 0); deps.len()],
            step_off: (0..deps.len()).map(|si| off.get(si).copied().unwrap_or(false)).collect(),
            deps,
            footprints: footprints.to_vec(),
            field_paths,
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

/// When the memo stops remembering a step: after this many lookups of its choices already
/// remembered, if fewer than one in [`ADAPT_RATIO`] was answered from memory. The thread then
/// runs the step directly in its later explorations too. A miss costs the footprint check,
/// the key and the entry on top of running the step, so a step whose states rarely repeat at its
/// positions (race-gallery 01: 45% of lookups answered, and the search slower with the memo than
/// without) is cheaper run directly. Whether a step is remembered never changes what it does.
const ADAPT: u64 = 1024;
const ADAPT_RATIO: u64 = 3;

/// The row positions the locations `locs` name (a location with fewer keys names every entry
/// under them).
fn positions(field_paths: &[Vec<(u32, Vec<Data>)>], locs: &[Loc], out: &mut BTreeSet<u32>) {
    for l in locs {
        let Some(paths) = field_paths.get(l.field as usize) else { continue };
        for (p, keys) in paths {
            if l.keys.iter().zip(keys).all(|(k, x)| k.as_ref().is_none_or(|k| k == x)) {
                out.insert(*p);
            }
        }
    }
}

impl Memo {
    /// Mark in `off` the steps this exploration turned the memo off for.
    pub(crate) fn learn(&self, off: &mut [bool]) {
        for (o, s) in off.iter_mut().zip(&self.step_off) {
            *o |= *s;
        }
    }

    /// The positions choice `ci` of step `si` depends on, worked out on first use.
    fn deps(&mut self, mach: &mut Machine, si: usize, ci: usize, choice: &Choice) -> Rc<[u32]> {
        if let Some(d) = &self.deps[si][ci] {
            return d.clone();
        }
        let fp = &self.footprints[si];
        let mut set = BTreeSet::new();
        for h in &fp.hyps {
            positions(&self.field_paths, &concrete(mach, h, &choice.args), &mut set);
        }
        positions(&self.field_paths, &concrete(mach, &fp.reads, &choice.args), &mut set);
        positions(&self.field_paths, &concrete(mach, &fp.writes, &choice.args), &mut set);
        let d: Rc<[u32]> = set.into_iter().collect::<Vec<_>>().into();
        self.deps[si][ci] = Some(d.clone());
        d
    }
}

/// Does claim `claim` (at the `tuple`-th value of its leading binders, or [`WHOLE`]) hold in the
/// state `row`? `compute` decides it with the machine; through the codec's memo where there is
/// one. The inner result is the claim's (the machine may fail to decide it); the outer error is
/// the memo's own, a remembered truth the machine disagrees with (check mode).
pub(crate) fn claim_holds(mach: &mut Machine, codec: &mut Codec, claim: usize, tuple: u32, row: &[u32], compute: &mut dyn FnMut(&mut Machine, &Codec) -> R<bool>) -> R<R<bool>> {
    let Some(memo) = codec.memo.as_mut() else { return Ok(compute(mach, codec)) };
    memo.scratch.clear();
    memo.scratch.push(tuple);
    memo.scratch.extend(memo.claim_deps[claim].iter().map(|p| row[*p as usize]));
    let known = memo.claim_tables[claim].get(&memo.scratch[..]).copied();
    if let (Some(b), false) = (known, memo.check) {
        memo.stats.claim_hits += 1;
        return Ok(Ok(b));
    }
    let key: ClaimKey = memo.scratch.as_slice().into();
    let b = match compute(mach, codec) {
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
            memo.claim_tables[claim].insert(key, b);
        }
    }
    Ok(Ok(b))
}

/// Every choice of step `si` from the state `row` (decoded as `sv`, `fields`): the state after,
/// or the first guard condition that fails. Through the codec's memo where there is one.
/// The outcomes are written to `out` (cleared first), a buffer the caller keeps from one state
/// to the next.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fire(mach: &mut Machine, codec: &mut Codec, si: usize, choices: &[Choice], n_hyps: usize, row: &[u32], dec: &mut Decoded, out: &mut Vec<Result<Post, u16>>) -> R<()> {
    out.clear();
    let Some(mut memo) = codec.memo.take() else {
        let sv = &dec.get(codec, row).0;
        out.extend(firings(mach, choices, n_hyps, sv)?.into_iter().map(|r| r.map(Post::Value)));
        return Ok(());
    };
    let r = fire_remembered(&mut memo, mach, codec, si, choices, n_hyps, row, dec, out);
    codec.memo = Some(memo);
    r
}

/// The row after a remembered outcome: `row` with `atoms` at the positions `deps`.
fn row_after(row: &[u32], deps: &[u32], atoms: &[u32]) -> Row {
    let mut after: Row = Rc::from(row);
    let w = Rc::get_mut(&mut after).expect("a row just made");
    for (p, a) in deps.iter().zip(atoms.iter()) {
        w[*p as usize] = *a;
    }
    after
}

#[allow(clippy::too_many_arguments)]
fn fire_remembered(memo: &mut Memo, mach: &mut Machine, codec: &mut Codec, si: usize, choices: &[Choice], n_hyps: usize, row: &[u32], dec: &mut Decoded, out: &mut Vec<Result<Post, u16>>) -> R<()> {
    for ci in 0..choices.len() {
        // A choice that fails at the same condition in every state, once known.
        if let Some(Some(h)) = choices[ci].fixed.get() {
            out.push(Err(*h));
            continue;
        }
        // Run directly: the memo is off for this step, or this is the choice's first firing.
        if memo.step_off[si] || !std::mem::replace(&mut memo.fired[si][ci], true) {
            memo.stats.step_direct += 1;
            let sv = &dec.get(codec, row).0;
            out.push(firings(mach, &choices[ci..=ci], n_hyps, sv)?.pop().expect("one choice").map(Post::Value));
            continue;
        }
        let (lookups, hits) = &mut memo.step_use[si];
        if memo.deps[si][ci].is_some() {
            *lookups += 1;
        }
        if *lookups >= ADAPT && *hits * ADAPT_RATIO < *lookups {
            memo.step_off[si] = true;
            memo.stats.steps_off += 1;
            memo.tables[si] = Vec::new();
            memo.stats.step_direct += 1;
            let sv = &dec.get(codec, row).0;
            out.push(firings(mach, &choices[ci..=ci], n_hyps, sv)?.pop().expect("one choice").map(Post::Value));
            continue;
        }
        let deps = memo.deps(mach, si, ci, &choices[ci]);
        memo.scratch.clear();
        memo.scratch.extend(deps.iter().map(|p| row[*p as usize]));
        // Answered from memory, without copying the remembered outcome.
        if !memo.check {
            if let Some(o) = memo.tables[si][ci].get(&memo.scratch[..]) {
                memo.stats.step_hits += 1;
                memo.step_use[si].1 += 1;
                out.push(match o {
                    Outcome::Fails(h) => Err(*h),
                    Outcome::After(atoms) => Ok(Post::Delta(deps.clone(), atoms.clone())),
                });
                continue;
            }
        }
        let known = memo.tables[si][ci].get(&memo.scratch[..]).cloned();
        let outcome = match known {
            Some(o) if !memo.check => {
                memo.stats.step_hits += 1;
                memo.step_use[si].1 += 1;
                o
            }
            _ => {
                let (sv, fields) = dec.get(codec, row);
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
                        memo.step_use[si].1 += 1;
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
            Outcome::After(atoms) => Ok(Post::Delta(deps, atoms)),
        });
    }
    Ok(())
}
