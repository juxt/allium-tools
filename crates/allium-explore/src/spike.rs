//! Speed spike (2026-12-14): measurements and one prototype, every one off by default.
//!
//! Nothing here changes a verdict while [`Spike`] is left at its default. The options exist to
//! measure where the explorer's time goes and what each established speed-up would buy
//! (allium-rnd `frontier/increments/explorer-speed-spike.md`):
//!
//! * [`Spike::memo`]: the prototype. A step's outcome from a state (which guard condition fails
//!   first, or the state after) depends only on the row positions its footprint reads and
//!   writes ([`crate::footprint`], the analysis partial-order reduction already relies on). So
//!   the outcome is remembered per step and choice, keyed by the atoms at those positions, and
//!   a state that agrees there gets the remembered outcome without running the kernel terms:
//!   the transition relation is compiled lazily into lookup tables over the compact state, as
//!   LTSmin's PINS caching layer does with its dependency matrix. The memo lives for one
//!   exploration (one instance, one choice of settings), so it is shared by the safety search,
//!   the search for loops and the search of pairs of runs.
//! * [`Spike::memo_check`]: with the memo, also run every remembered step and stop with an
//!   error where the two disagree (a test of the footprints, not only of the memo).
//! * [`Spike::fault_budget`]: the safety search counts the steps whose names match
//!   [`Spike::fault_kinds`] along each run and refuses a run past the budget. A restriction of
//!   the search, for measuring only: it changes what is covered.
//! * [`Spike::census`]: group the instances by the givens anything run reads, and report.
//! * [`Spike::shard`]: explore only instances `i` with `i % n == k`, to time parallel runs as
//!   separate processes.
//! * [`Spike::stats`]: per exploration, the time of each search and the memo's hits, on stderr.

use crate::exec::{Cid, Data, Entry, Machine, R, V};
use crate::explore::{firings, Choice};
use crate::footprint::{concrete, Loc, StepFootprint, SymLoc};
use crate::fx::FxHashMap;
use crate::instance::Instance;
use crate::model::Model;
use crate::state::{Codec, Row};
use allium_kernel::{Term, TermKind};
use std::collections::BTreeSet;
use std::rc::Rc;

/// The spike's options; the default is the explorer as it is.
#[derive(Clone, Debug, Default)]
pub struct Spike {
    pub memo: bool,
    pub memo_check: bool,
    pub fault_budget: Option<u32>,
    /// Words naming fault steps (`crashes`, `tears`): a step is a fault where its name has
    /// `.word` in it.
    pub fault_kinds: Vec<String>,
    pub census: bool,
    pub shard: Option<(usize, usize)>,
    pub stats: bool,
}

impl Spike {
    /// Is this step a fault, for the budget?
    pub fn is_fault(&self, name: &str) -> bool {
        self.fault_kinds.iter().any(|k| name.contains(&format!(".{k}")))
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

/// Remembered outcomes of every step and choice of one exploration.
pub(crate) struct Memo {
    /// Per step, per choice: the row positions the outcome depends on (what its guard and its
    /// state after read, and what it writes), sorted.
    deps: Vec<Vec<Rc<[u32]>>>,
    tables: Vec<Vec<FxHashMap<Box<[u32]>, Outcome>>>,
    check: bool,
    scratch: Vec<u32>,
    pub hits: u64,
    pub misses: u64,
    /// Positions per transition, summed, and the row's width (how local the steps are).
    pub dep_positions: u64,
    pub transitions: u64,
    pub width: usize,
    /// Per claim: the row positions it reads ([`crate::footprint::Analyser::claim`]); its truth
    /// in a state, per value of its leading binders (0 where it has none), keyed by the atoms
    /// there.
    claim_deps: Vec<Rc<[u32]>>,
    claim_tables: Vec<FxHashMap<(u32, Box<[u32]>), bool>>,
    pub claim_hits: u64,
    pub claim_misses: u64,
}

impl Memo {
    /// The memo for one exploration: `choices[si]` are step `si`'s choices under its settings,
    /// in the order every search lists them.
    /// `claim_reads[i]`: what claim `i` reads, before the settings `cfg` are applied.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn new(mach: &mut Machine, codec: &Codec, footprints: &[StepFootprint], choices: &[R<Vec<Choice>>], claim_reads: &[Vec<SymLoc>], cfg: &V, check: bool) -> Memo {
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
        let mut tables = Vec::new();
        let (mut dep_positions, mut transitions) = (0, 0);
        for (fp, cs) in footprints.iter().zip(choices) {
            let mut per = Vec::new();
            if let Ok(cs) = cs {
                for c in cs {
                    let mut set = BTreeSet::new();
                    for h in &fp.hyps {
                        positions(&concrete(mach, h, &c.args), &mut set);
                    }
                    positions(&concrete(mach, &fp.reads, &c.args), &mut set);
                    positions(&concrete(mach, &fp.writes, &c.args), &mut set);
                    dep_positions += set.len() as u64;
                    transitions += 1;
                    per.push(set.into_iter().collect::<Vec<_>>().into());
                }
            }
            tables.push(per.iter().map(|_| FxHashMap::default()).collect());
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
            deps,
            tables,
            check,
            scratch: Vec::new(),
            hits: 0,
            misses: 0,
            dep_positions,
            transitions,
            width: paths.len(),
            claim_tables: claim_deps.iter().map(|_| FxHashMap::default()).collect(),
            claim_deps,
            claim_hits: 0,
            claim_misses: 0,
        }
    }
}

/// Does claim `claim` (at the `tuple`-th value of its leading binders) hold in the state `row`?
/// `compute` decides it with the machine; through the codec's memo where there is one, keyed by
/// the atoms at the positions the claim reads.
pub(crate) fn claim_holds(mach: &mut Machine, codec: &mut Codec, claim: usize, tuple: usize, row: &[u32], compute: &mut dyn FnMut(&mut Machine) -> R<bool>) -> R<bool> {
    let Some(memo) = codec.memo.as_mut() else { return compute(mach) };
    let key: Box<[u32]> = memo.claim_deps[claim].iter().map(|p| row[*p as usize]).collect();
    let known = memo.claim_tables[claim].get(&(tuple as u32, key.clone())).copied();
    let check = memo.check;
    match known {
        Some(b) if !check => {
            memo.claim_hits += 1;
            Ok(b)
        }
        _ => {
            let b = compute(mach)?;
            let memo = codec.memo.as_mut().expect("the memo, still there");
            match known {
                Some(k) => {
                    memo.claim_hits += 1;
                    if k != b {
                        return Err(format!("the memo disagrees with the machine on claim {claim} (a spike bug)"));
                    }
                }
                None => {
                    memo.claim_misses += 1;
                    memo.claim_tables[claim].insert((tuple as u32, key), b);
                }
            }
            Ok(b)
        }
    }
}

/// What the memo remembers of claims, if there is one: (hits, misses).
pub(crate) fn claim_counts(codec: &Codec) -> Option<(u64, u64)> {
    codec.memo.as_ref().map(|m| (m.claim_hits, m.claim_misses))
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
                memo.hits += 1;
                o
            }
            _ => {
                let computed = match firings(mach, &choices[ci..=ci], n_hyps, sv)?.pop().expect("one choice") {
                    Err(h) => Outcome::Fails(h),
                    Ok(post) => {
                        let after = codec.encode(mach, &post, Some((row, fields)))?;
                        // Nothing outside the footprint may change.
                        let mut rest = after.to_vec();
                        for p in deps.iter() {
                            rest[*p as usize] = row[*p as usize];
                        }
                        if rest[..] != row[..rest.len()] {
                            return Err(format!("the memo's footprint of step {si} misses a position it changes (a spike bug)"));
                        }
                        Outcome::After(deps.iter().map(|p| after[*p as usize]).collect())
                    }
                };
                match known {
                    Some(o) => {
                        memo.hits += 1;
                        if o != computed {
                            return Err(format!("the memo disagrees with the machine on step {si}, choice {ci} (a spike bug)"));
                        }
                    }
                    None => {
                        memo.misses += 1;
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

/// The givens anything run reads: those named, through definitions, by the steps, the claims,
/// the start state, the relies and the state's own type.
pub fn read_givens(m: &Model) -> BTreeSet<Cid> {
    let prog = &m.prog;
    let mut seen: BTreeSet<Cid> = BTreeSet::new();
    let mut todo: Vec<Cid> = m.steps.iter().map(|s| s.ctor).chain(m.claims.iter().map(|c| c.cid)).collect();
    todo.push(m.state_mk);
    for n in ["start", "relies"] {
        if let Some(c) = prog.id(&format!("{}.{n}", m.component)) {
            todo.push(c);
        }
    }
    fn consts(t: &Term, prog: &crate::exec::Program, out: &mut Vec<Cid>) {
        match t.kind() {
            TermKind::Const(n, _) => {
                if let Some(c) = prog.ids.get(n) {
                    out.push(*c);
                }
            }
            TermKind::App(f, a) => {
                consts(f, prog, out);
                consts(a, prog, out);
            }
            TermKind::Lam(_, d, b) | TermKind::Pi(_, d, b) => {
                consts(d, prog, out);
                consts(b, prog, out);
            }
            TermKind::Let(_, ty, v, b) => {
                consts(ty, prog, out);
                consts(v, prog, out);
                consts(b, prog, out);
            }
            _ => {}
        }
    }
    while let Some(c) = todo.pop() {
        if !seen.insert(c) {
            continue;
        }
        match &prog.entries[c as usize] {
            Entry::Def { term, .. } => consts(term, prog, &mut todo),
            Entry::Ctor { ty, .. } | Entry::Ind { ty, .. } | Entry::Axiom { ty } => consts(ty, prog, &mut todo),
            Entry::Rec { .. } => {}
        }
    }
    m.interpreted.iter().map(|a| a.cid).filter(|c| seen.contains(c)).collect()
}

/// The instances grouped by their sizes and the givens read: how many distinct ones remain.
pub fn census(m: &Model, insts: &[Instance]) -> String {
    let read = read_givens(m);
    let unread: Vec<&str> = m.interpreted.iter().filter(|a| !read.contains(&a.cid)).map(|a| a.name.as_str()).collect();
    let mut groups: FxHashMap<(Vec<u32>, Vec<Data>), usize> = FxHashMap::default();
    for inst in insts {
        let kept: Vec<Data> = m.interpreted.iter().zip(&inst.values).filter(|(a, _)| read.contains(&a.cid)).map(|(_, v)| v.clone()).collect();
        *groups.entry((inst.sizes.clone(), kept)).or_default() += 1;
    }
    format!("spike census: {} instances; givens never read: {:?}; {} distinct by sizes and givens read", insts.len(), unread, groups.len())
}
