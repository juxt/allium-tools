//! Instances: every interpretation of the world within a scope, up to renaming.
//!
//! An instance fixes a size for every open type (each from 1 up to the scope's size), and a
//! value for every `given` and every opening value, drawn from the finite carriers and from
//! numbers up to the scope's bound. Interpretations are built in the order the elaborator
//! declared them (a given's type may mention earlier givens: `amount(t) : Money(ccy(from(t)))`),
//! and a `where` refinement is checked as soon as everything it mentions is fixed.
//!
//! **Symmetry reduction.** The spec cannot name an element of an open type, so renaming the
//! elements of any carrier maps runs to runs and verdicts to verdicts. Of every class of
//! instances that differ only by such a renaming, only the least (in a fixed order on
//! interpretations) is explored.
//!
//! **Givens nothing reads** ([`unread_classes`], 2026-12-14). A given that no step, claim, start
//! state, rely or state type names (through any definition) cannot change a run: the machine
//! never evaluates it. Instances that differ only in such givens are explored once, and the
//! result stands for each of them, shown with its own instance. Nothing else is merged: two
//! instances that differ in a given that is read, even one only compared, are both explored.

use crate::exec::{Cid, Data, Entry, Machine, Purpose, V};
use crate::model::Model;
use allium_kernel::{Term, TermKind};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::time::Duration;

/// Engine configuration, kept apart from the spec.
#[derive(Clone, Debug)]
pub struct Scope {
    /// Largest size of each open type, by name; others take `default_size`.
    pub sizes: BTreeMap<String, u32>,
    pub default_size: u32,
    /// Every number an instance or a step chooses (amounts in minor units, opening balances,
    /// windows, undeclared measures) is at most this.
    pub numbers: u64,
    /// Runs are explored up to this many steps.
    pub steps: u32,
    /// The memory one exploration (one instance, one choice of settings) may take for the states it keeps, in
    /// bytes (decided 2026-12-20, O1: no fixed state cap; a resource budget instead). Read as a number of states
    /// for each exploration from the width of its states ([`Scope::states_within`]).
    pub memory_budget: usize,
    /// The time budget: a wall-clock limit for the whole search.
    pub time_cap: Duration,
    /// The time the re-checks without each assumption may take together (R1); `None` gives them
    /// what the search itself took, at least 2 s (`--recheck-time SECS`).
    pub recheck_time: Option<Duration>,
    /// `--only CLAIM,...`: the search checks only these claims (search reach, 2026-12-21: a claim's
    /// visible steps are fewer, so partial-order reduction prunes more). Every other claim's search
    /// verdict reads "unknown within", with why.
    pub only: Option<Vec<String>>,
    /// How often each provider's own actions may happen in one run ([`crate::budget`]); none by
    /// default (unbounded). Part of what the search covers.
    pub budget: crate::budget::Asked,
    /// Explore one instance per class of renamings (on by default; off only to check it).
    pub symmetry: bool,
    /// Within an instance, explore one state per class of renamings by the instance's
    /// automorphisms ([`crate::symmetry`]; on by default; off only to check it).
    pub state_symmetry: bool,
    /// Partial-order reduction ([`crate::por`]). Off by default (2026-12-11, for the authority):
    /// on the payment intake it is sound but costs more than it saves (see `crate::por`).
    pub por: bool,
    /// Random runs to make after the search, each up to `random_depth` steps ([`crate::explore`]):
    /// reported separately, never as a bounded verdict. None by default.
    pub random_runs: u64,
    pub random_depth: u32,
    /// The memo of steps and claims ([`crate::memo`]): on by default; `--memo-check` also runs
    /// every remembered outcome again and compares, `--no-memo` runs every step.
    pub memo: crate::memo::MemoMode,
    /// Explore once the instances that differ only in givens nothing run reads
    /// ([`unread_classes`]; on by default, off only to check it).
    pub merge_unread: bool,
    /// The safety search walks the graph of reachable states built for the search for loops and
    /// of pairs of runs, where nothing tells the two apart ([`crate::explore`]; on by default,
    /// off only to check it).
    pub walk_graph: bool,
    /// Stop an exploration once every claim it checks has a violation (R1's re-check without an
    /// assumption: a hunt for one breaking run). Off by default; set only where no claim checked
    /// needs the whole graph (no runs ending in a loop, no pairs of runs, no probabilities).
    pub stop_when_found: bool,
    /// Threads exploring instances at once (`--jobs`); `None` is one per core, up to
    /// [`MAX_JOBS`]. The ledger is the same whatever the number.
    pub jobs: Option<usize>,
    /// What remains of the speed spike's measurements ([`crate::spike`]); all off by default.
    pub spike: crate::spike::Spike,
}

/// The most threads used where `--jobs` is not given.
pub const MAX_JOBS: usize = 32;

/// The default scope: 2 of each open type, numbers up to 1, runs up to 6 steps. Chosen on
/// evidence (2026-12-11): the smallest uniform scope that reproduces every verdict and every
/// shortest counterexample of the reference ledger (`scripts/reference.sh`); one of each type
/// reproduces 21 of its 50 verdicts, 5 steps misses the 6-step double application. The default
/// must name no type of a particular spec, so it is uniform.
impl Default for Scope {
    fn default() -> Scope {
        Scope {
            sizes: BTreeMap::new(),
            default_size: 2,
            numbers: 1,
            steps: 6,
            memory_budget: DEFAULT_MEMORY_BUDGET,
            time_cap: Duration::from_secs(300),
            recheck_time: None,
            only: None,
            budget: crate::budget::Asked::default(),
            symmetry: true,
            state_symmetry: true,
            por: false,
            random_runs: 0,
            random_depth: 0,
            memo: crate::memo::MemoMode::On,
            merge_unread: true,
            walk_graph: true,
            stop_when_found: false,
            jobs: None,
            spike: crate::spike::Spike::default(),
        }
    }
}

/// The default memory budget of one exploration: 2 GiB (2026-12-21). Well inside the machine's guard for heavy runs
/// (three at once, each started with half the memory free, stopped below a fifth free): a test run of four threads,
/// each exploring four instances at once, is 32 GiB at worst, and the searches in the suite take far less.
pub const DEFAULT_MEMORY_BUDGET: usize = 2 << 30;

/// Bytes an exploration keeps for each state besides its row of atoms (4 bytes each): its slots in the index of
/// states, its node (parent, step, depth, renaming) and the growth of both. An estimate of the explorer's own tables;
/// the memo and the codec's atoms come on top.
pub const BYTES_PER_STATE: usize = 96;

impl Scope {
    /// The states one exploration may keep within the memory budget, for states of `width` atoms.
    pub fn states_within(&self, width: usize) -> usize {
        (self.memory_budget / (width * 4 + BYTES_PER_STATE)).max(1)
    }

    /// The memory budget in words (`2 GiB`, `512 MiB`).
    pub fn memory_text(&self) -> String {
        let b = self.memory_budget;
        if b >= 1 << 30 && b % (1 << 30) == 0 {
            format!("{} GiB", b >> 30)
        } else if b >= 1 << 20 {
            format!("{} MiB", b.div_ceil(1 << 20))
        } else {
            format!("{b} bytes")
        }
    }

    pub fn size_of(&self, ty: &str) -> u32 {
        self.sizes.get(ty).copied().unwrap_or(self.default_size)
    }

    /// Do the two scopes bound the same search (sizes, numbers, runs, budget)? Caps and
    /// reductions are left out: they change how the search runs, not what it covers.
    pub fn same_bound(&self, other: &Scope) -> bool {
        (&self.sizes, self.default_size, self.numbers, self.steps, &self.budget) == (&other.sizes, other.default_size, other.numbers, other.steps, &other.budget)
    }

    /// The scope as the command-line options that ask for it.
    pub fn options(&self) -> Vec<String> {
        let mut out = vec![format!("--size {}", self.default_size)];
        out.extend(self.sizes.iter().map(|(t, n)| format!("--size {t}={n}")));
        out.push(format!("--numbers {}", self.numbers));
        out.push(format!("--steps {}", self.steps));
        out.extend(self.budget.options());
        // The search's limits, where they are not the default: they change what a run can find.
        let d = Scope::default();
        if self.memory_budget != d.memory_budget {
            out.push(format!("--memory-budget {}", self.memory_budget.div_ceil(1 << 20)));
        }
        if self.time_cap != d.time_cap {
            out.push(format!("--time-cap {}", self.time_cap.as_secs()));
        }
        // The reductions, where one is off: they change how the search runs, not what it covers.
        if !self.symmetry || !self.state_symmetry {
            out.push("--no-symmetry".into());
        }
        if self.por {
            out.push("--por".into());
        }
        if self.random_runs > 0 {
            out.push(format!("--random-runs {} --depth {}", self.random_runs, self.random_depth));
        }
        // How the search runs, where asked for: never what it finds.
        match self.memo {
            crate::memo::MemoMode::On => {}
            crate::memo::MemoMode::Off => out.push("--no-memo".into()),
            crate::memo::MemoMode::Check => out.push("--memo-check".into()),
        }
        if let Some(n) = self.jobs {
            out.push(format!("--jobs {n}"));
        }
        out
    }

    /// Threads to explore with: `--jobs`, or one per core up to [`MAX_JOBS`].
    pub fn jobs(&self) -> usize {
        self.jobs.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()).min(MAX_JOBS)).max(1)
    }

    pub fn describe(&self, m: &Model) -> String {
        let sizes: Vec<String> = m
            .carriers
            .iter()
            .map(|c| format!("{} {}", self.size_of(&c.name), c.name))
            .collect();
        let budget = self.budget.describe().map(|line| format!("; {line}")).unwrap_or_default();
        format!(
            "every instance up to {}; numbers up to {}; runs up to {} steps{budget}",
            sizes.join(", "),
            self.numbers,
            self.steps
        )
    }
}

/// One instance: carrier sizes and the interpretation of every interpreted axiom.
#[derive(Clone, Debug)]
pub struct Instance {
    pub sizes: Vec<u32>,
    pub values: Vec<Data>,
}

/// Install an instance in the machine.
pub fn install(m: &Model, mach: &mut Machine, inst: &Instance) {
    mach.reset_definitions();
    mach.carrier_sizes = inst.sizes.clone();
    for (i, c) in m.carriers.iter().enumerate() {
        mach.axioms[c.cid as usize] = Some(V::Carrier(i as u16));
    }
    for r in &m.refinements {
        mach.axioms[r.cid as usize] = Some(V::Proof);
    }
    for d in &m.deciders {
        mach.deciders[*d as usize] = true;
    }
    for (a, v) in m.interpreted.iter().zip(&inst.values) {
        mach.axioms[a.cid as usize] = Some(mach.from_data(v));
    }
    if let Some(n) = m.numbers {
        mach.axioms[n as usize] = Some(V::Nat(mach.nat_bound));
    }
}

/// What enumeration found, besides the instances.
#[derive(Default, Debug)]
pub struct Census {
    pub interpretations: usize,
    pub rejected_by_where: usize,
    /// Candidates discarded, by the condition that discarded them (`to.filter`, `key.where`).
    pub refused: BTreeMap<String, usize>,
    pub canonical: usize,
    pub errors: Vec<String>,
}

/// Every instance within the scope, up to renaming, in a fixed order: smaller sizes first.
pub fn instances(m: &Model, mach: &mut Machine, scope: &Scope) -> (Vec<Instance>, Census) {
    instances_skipping(m, mach, scope, &[])
}

/// [`instances`], with the refinements named in `skip` left unchecked: what a condition rules out
/// is what it alone discards (for saying which condition forbids a scope's count).
pub fn instances_skipping(m: &Model, mach: &mut Machine, scope: &Scope, skip: &[String]) -> (Vec<Instance>, Census) {
    let mut census = Census::default();
    let mut out = Vec::new();
    let maxes: Vec<u32> = m.carriers.iter().map(|c| scope.size_of(&c.name)).collect();
    let mut vectors: Vec<Vec<u32>> = vec![vec![]];
    for mx in &maxes {
        let mut next = Vec::new();
        for v in &vectors {
            for s in 1..=*mx {
                let mut w = v.clone();
                w.push(s);
                next.push(w);
            }
        }
        vectors = next;
    }
    vectors.sort_by_key(|v| (v.iter().sum::<u32>(), v.clone()));
    for sizes in vectors {
        let base = Instance { sizes: sizes.clone(), values: Vec::new() };
        install(m, mach, &base);
        let mut values = Vec::new();
        let mut checked: Vec<bool> = m.refinements.iter().map(|r| skip.contains(&r.name)).collect();
        enumerate(m, mach, &sizes, scope.symmetry, 0, &mut values, &mut checked, &mut out, &mut census);
    }
    (out, census)
}

#[allow(clippy::too_many_arguments)]
fn enumerate(
    m: &Model,
    mach: &mut Machine,
    sizes: &[u32],
    symmetry: bool,
    i: usize,
    values: &mut Vec<Data>,
    checked: &mut Vec<bool>,
    out: &mut Vec<Instance>,
    census: &mut Census,
) {
    if i == m.interpreted.len() {
        census.interpretations += 1;
        let inst = Instance { sizes: sizes.to_vec(), values: values.clone() };
        if !symmetry || is_canonical(m, &inst) {
            census.canonical += 1;
            out.push(inst);
        }
        return;
    }
    let a = &m.interpreted[i];
    let code = m.prog.type_code(a.cid).unwrap();
    mach.reset_definitions();
    let ty = mach.eval_in(&code, &[]);
    let choices = match mach.values_of(&ty, Purpose::Choice) {
        Ok(c) => c,
        Err(e) => {
            census.errors.push(format!("cannot list the values of `{}`: {e}", a.name));
            return;
        }
    };
    for v in choices {
        let d = match mach.to_data_untyped(&v) {
            Ok(d) => d,
            Err(e) => {
                census.errors.push(format!("`{}`: {e}", a.name));
                continue;
            }
        };
        mach.axioms[a.cid as usize] = Some(v);
        mach.reset_definitions();
        // Check every refinement whose constants are now all fixed.
        let fixed = |cid: u32| -> bool {
            m.interpreted[..=i].iter().any(|x| x.cid == cid)
                || !m.interpreted.iter().any(|x| x.cid == cid)
        };
        let mut newly = Vec::new();
        let mut ok = true;
        for (r, refn) in m.refinements.iter().enumerate() {
            if checked[r] || !refn.deps.iter().all(|c| fixed(*c)) {
                continue;
            }
            let code = m.prog.type_code(refn.cid).unwrap();
            let p = mach.eval_in(&code, &[]);
            match mach.decide(&p) {
                Ok(true) => {
                    checked[r] = true;
                    newly.push(r);
                }
                Ok(false) => {
                    *census.refused.entry(refn.name.clone()).or_default() += 1;
                    ok = false;
                    break;
                }
                Err(e) => {
                    census.errors.push(format!("cannot check `{}`: {e}", refn.name));
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            values.push(d);
            enumerate(m, mach, sizes, symmetry, i + 1, values, checked, out, census);
            values.pop();
        } else {
            census.rejected_by_where += 1;
        }
        for r in newly {
            checked[r] = false;
        }
    }
    mach.axioms[a.cid as usize] = None;
}

fn permutations(n: u32) -> Vec<Vec<u32>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for pos in 0..=p.len() {
            let mut q = p.clone();
            q.insert(pos, n - 1);
            out.push(q);
        }
    }
    out
}

pub fn rename(d: &Data, perm: &[Vec<u32>]) -> Data {
    match d {
        Data::Elem(c, i) => Data::Elem(*c, perm[*c as usize][*i as usize]),
        Data::Ctor(k, args) => Data::Ctor(*k, args.iter().map(|a| rename(a, perm)).collect()),
        Data::Fun(pairs) => {
            let mut v: Vec<(Data, Data)> = pairs.iter().map(|(k, x)| (rename(k, perm), rename(x, perm))).collect();
            v.sort();
            Data::Fun(v)
        }
        other => other.clone(),
    }
}

/// Is this instance the least of its renamings?
fn is_canonical(_m: &Model, inst: &Instance) -> bool {
    let per: Vec<Vec<Vec<u32>>> = inst.sizes.iter().map(|n| permutations(*n)).collect();
    let mut idx = vec![0usize; per.len()];
    loop {
        let perm: Vec<Vec<u32>> = per.iter().zip(&idx).map(|(ps, i)| ps[*i].clone()).collect();
        let renamed: Vec<Data> = inst.values.iter().map(|d| rename(d, &perm)).collect();
        if renamed < inst.values {
            return false;
        }
        let mut j = 0;
        loop {
            if j == per.len() {
                return true;
            }
            idx[j] += 1;
            if idx[j] < per[j].len() {
                break;
            }
            idx[j] = 0;
            j += 1;
        }
    }
}

/// How degenerate an instance is, for choosing which of several equally short runs to show:
/// the number of elements two of whose attributes coincide (`from(t1) = to(t1)`), plus the
/// number of zeros among the values it chooses. A presentation preference only: it never
/// prefers a longer run, and no verdict depends on it.
pub fn coincidences(inst: &Instance) -> u32 {
    fn zeros(d: &Data) -> u32 {
        match d {
            Data::Nat(0) => 1,
            Data::Ctor(_, a) => a.iter().map(zeros).sum(),
            Data::Fun(p) => p.iter().map(|(_, v)| zeros(v)).sum(),
            _ => 0,
        }
    }
    let mut n: u32 = inst.values.iter().map(zeros).sum();
    let mut attrs: BTreeMap<Data, Vec<&Data>> = BTreeMap::new();
    for v in &inst.values {
        if let Data::Fun(pairs) = v {
            for (k, x) in pairs {
                attrs.entry(k.clone()).or_default().push(x);
            }
        }
    }
    for xs in attrs.values() {
        for i in 0..xs.len() {
            for j in i + 1..xs.len() {
                if xs[i] == xs[j] && matches!(xs[i], Data::Elem(..)) {
                    n += 1;
                }
            }
        }
    }
    n
}

/// The givens anything run reads: those named, through definitions, by the steps, the claims,
/// the start state, the relies and the state's own type, and those that name an entity in traces
/// (a business identity, `p1 (key k1)`).
pub fn read_givens(m: &Model) -> BTreeSet<Cid> {
    let prog = &m.prog;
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
    let mut seen: BTreeSet<Cid> = BTreeSet::new();
    while let Some(c) = todo.pop() {
        if !seen.insert(c) {
            continue;
        }
        match &prog.entries[c as usize] {
            Entry::Def { term, .. } => consts(term, prog, &mut todo),
            Entry::Ctor { ty, .. } | Entry::Ind { ty, .. } | Entry::Axiom { ty } => consts(ty, prog, &mut todo),
            Entry::Rec { rules, .. } => {
                for (_, t) in rules {
                    consts(t, prog, &mut todo);
                }
            }
        }
    }
    let shown: BTreeSet<&str> = m.refinements.iter().filter_map(|r| r.name.strip_suffix(".identity")).collect();
    m.interpreted.iter().filter(|a| seen.contains(&a.cid) || shown.contains(a.name.as_str())).map(|a| a.cid).collect()
}

/// Instances grouped by what can change a run: for each instance, the first instance of its
/// class (itself where it is the first), and the givens set aside, as traces show them.
pub struct UnreadClasses {
    pub first_of: Vec<usize>,
    pub unread: Vec<String>,
}

impl UnreadClasses {
    /// Every instance its own class: nothing merged.
    pub fn none(n: usize) -> UnreadClasses {
        UnreadClasses { first_of: (0..n).collect(), unread: Vec::new() }
    }

    /// Instances whose results are another's.
    pub fn merged(&self) -> usize {
        self.first_of.iter().enumerate().filter(|(i, f)| i != *f).count()
    }
}

/// Instances that differ only in givens nothing run reads ([`read_givens`]) behave identically:
/// each class is explored once. Two instances are in one class when they have the same sizes,
/// the same value of every given that is read, and, where states are reduced by symmetry
/// (`symmetry`), the same automorphisms under every value of the settings `cfgs` (an unread
/// given can still tell elements apart, and so change which states are merged).
pub fn unread_classes(m: &Model, insts: &[Instance], cfgs: &[Data], symmetry: bool) -> UnreadClasses {
    let read = read_givens(m);
    let unread: Vec<String> = m.interpreted.iter().filter(|a| !read.contains(&a.cid)).map(|a| a.shown.clone()).collect();
    if unread.is_empty() {
        return UnreadClasses::none(insts.len());
    }
    type Key = (Vec<u32>, Vec<Data>, Vec<Vec<crate::symmetry::Perm>>);
    let mut first: HashMap<Key, usize> = HashMap::new();
    let first_of = insts
        .iter()
        .enumerate()
        .map(|(i, inst)| {
            let kept: Vec<Data> = m.interpreted.iter().zip(&inst.values).filter(|(a, _)| read.contains(&a.cid)).map(|(_, v)| v.clone()).collect();
            let autos = if symmetry { cfgs.iter().map(|c| crate::symmetry::automorphisms(inst, c).0).collect() } else { Vec::new() };
            *first.entry((inst.sizes.clone(), kept, autos)).or_insert(i)
        })
        .collect();
    UnreadClasses { first_of, unread }
}
