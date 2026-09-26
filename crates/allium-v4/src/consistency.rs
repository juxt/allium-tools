//! v4 consistency — single-history dependency-graph consistency checking, Elle/Adya style.
//!
//! A consistency model is a property of ONE observed history: is that history's TRANSACTION dependency graph
//! acyclic over the relevant edge families? This is a single-history safety property (cycle detection over a
//! finite observed graph), NOT a hyperproperty comparing runs — the honest line the whole consistency
//! direction rests on (see `allium-rnd/frontier/consistency-substrate-findings.md`).
//!
//! Substrate (#49): the [`History`] model — transactions grouping operations (the transaction grouping the
//! substrate investigation found to be the one load-bearing addition), each operation a read or write of a
//! KEY at a VERSION. That triple is exactly {footprints (the key), read-from + version order (the version an
//! op wrote/observed)} — the three primitives, made concrete for a monitor.
//!
//! Engine (#50): build the Adya Direct Serialization Graph edges (ww / wr / rw) over committed transactions,
//! detect a cycle, and decide per [`Model`]. Increment 1 covers serializability and read-committed (plus the
//! G1a dirty-read check). Causal, snapshot isolation and linearizability need session order, a global commit
//! order and real-time interval endpoints respectively — increment 2, per the findings.
//!
//! This engine is standalone (fed a `History`); wiring it to `allium monitor` over a real trace and to a
//! `watch <aspect> <model>` claim is a later increment.

use crate::expr::{BinOp, Expr, UnOp};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap};

fn default_true() -> bool {
    true
}

/// One operation in a transaction: a read or write of a key at a version. A write INSTALLS `version` of
/// `key`; a read OBSERVED `version` of `key` (read-from and version order folded into one index). Version 0
/// denotes the initial state of a key (no writer). JSON: `{"write": {"key": "x", "version": 1}}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Op {
    Write { key: String, version: u64 },
    Read { key: String, version: u64 },
}

/// A transaction: an atomic group of operations (the transaction grouping), with a commit flag — Adya's DSG
/// ranges over committed transactions, and an aborted writer observed by a committed reader is a dirty read.
/// `session` carries the process/session an increment-2 model (causal) orders within; `start`/`end` carry the
/// real-time interval endpoints strict-serializability / linearizability need.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Txn {
    pub id: String,
    #[serde(default = "default_true")]
    pub committed: bool,
    #[serde(default)]
    pub session: Option<String>,
    #[serde(default)]
    pub start: Option<u64>,
    #[serde(default)]
    pub end: Option<u64>,
    pub ops: Vec<Op>,
}

impl Txn {
    /// A committed transaction with the given ops (the common case in tests and traces).
    pub fn committed(id: &str, ops: Vec<Op>) -> Txn {
        Txn { id: id.to_string(), committed: true, session: None, start: None, end: None, ops }
    }
    /// An aborted transaction (its writes must not be observed by a committed reader — G1a).
    pub fn aborted(id: &str, ops: Vec<Op>) -> Txn {
        Txn { id: id.to_string(), committed: false, session: None, start: None, end: None, ops }
    }
    /// Attach a session/process id (for causal / session models).
    pub fn in_session(mut self, s: &str) -> Txn {
        self.session = Some(s.to_string());
        self
    }
    /// Attach a real-time interval [start, end] (for strict serializability / linearizability).
    pub fn over(mut self, start: u64, end: u64) -> Txn {
        self.start = Some(start);
        self.end = Some(end);
        self
    }
}

/// An observed history: the transactions in one run.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct History {
    pub txns: Vec<Txn>,
}

/// A consistency model = which dependency edges must not form a cycle (Adya), plus any model-specific
/// side-condition (dirty reads, shadowed reads).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Model {
    /// PL-2 / read-committed: ww ∪ wr is acyclic (no G1c), and there are no dirty reads (G1a).
    ReadCommitted,
    /// Causal consistency: (session-order ∪ ww ∪ wr) is acyclic — version order respects the causal past —
    /// AND no shadowed read (a read never misses a causally-earlier, newer write to the key it read). Allows
    /// write skew (no general anti-dependency edge), so it is strictly weaker than serializability.
    Causal,
    /// PL-3 / conflict-serializable: the DSG (ww ∪ wr ∪ rw) is acyclic.
    Serializable,
    /// Snapshot isolation: each transaction reads a consistent snapshot as of its start, and no two concurrent
    /// transactions write the same key (first-committer-wins). Allows WRITE SKEW (disjoint writes off stale
    /// reads) but rules out dirty reads, lost updates and non-repeatable reads. Needs `start`/`end` endpoints.
    SnapshotIsolation,
    /// Strict serializability: serializable AND the real-time order is respected (if one transaction ended
    /// before another began, it precedes it). Needs the `start`/`end` interval endpoints.
    StrictSerializable,
}

impl Model {
    /// Parse a model name (as used on the CLI / in a `watch <aspect> <model>` claim).
    pub fn parse(s: &str) -> Option<Model> {
        match s {
            "read-committed" | "read_committed" => Some(Model::ReadCommitted),
            "causal" => Some(Model::Causal),
            "snapshot-isolation" | "snapshot_isolation" | "si" => Some(Model::SnapshotIsolation),
            "serializable" => Some(Model::Serializable),
            "strict-serializable" | "strict_serializable" | "linearizable" => Some(Model::StrictSerializable),
            _ => None,
        }
    }
    /// The canonical (kebab-case) name.
    pub fn name(&self) -> &'static str {
        match self {
            Model::ReadCommitted => "read-committed",
            Model::Causal => "causal",
            Model::SnapshotIsolation => "snapshot-isolation",
            Model::Serializable => "serializable",
            Model::StrictSerializable => "strict-serializable",
        }
    }
}

/// The verdict for a history against a model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum Verdict {
    /// The model holds on this history.
    Holds,
    /// A dependency cycle (committed transaction ids, in cycle order) witnessing the violation.
    Cycle(Vec<String>),
    /// A committed transaction read a version written by an ABORTED transaction (Adya G1a).
    DirtyRead { reader: String, writer: String, key: String },
    /// A read observed a version older than a causally-earlier write to the same key (causal violation).
    ShadowedRead { reader: String, key: String, read_version: u64, newer_version: u64 },
    /// Snapshot-isolation: a read did not observe the version that was latest as of the reader's start — it did
    /// not read from a consistent snapshot.
    NonSnapshotRead { reader: String, key: String, read_version: u64, snapshot_version: u64 },
    /// Snapshot-isolation: two concurrent transactions (overlapping [start, end]) both wrote the same key,
    /// violating first-committer-wins (a lost update SI must prevent).
    ConcurrentWrite { t1: String, t2: String, key: String },
    /// Spec-relative (#58): a read observed a VALUE that no committed or aborted write ever produced (and that
    /// is not the declared initial). Under the spec's datatype this value cannot exist — a datatype-level
    /// corruption the generic register model cannot see, because it trusts supplied version numbers.
    ImpossibleRead { reader: String, key: String, value: String },
    /// Spec-relative (#58): for a COUNTER key, the final observed value does not equal the initial plus the sum
    /// of every committed action's delta — money that was credited/debited has vanished or appeared. This is a
    /// lost update seen through the datatype's own arithmetic, order-independent.
    NotConserved { key: String, expected: String, observed: String },
}

/// Build the transaction dependency graph for `model`: returns (committed-txn ids, adjacency), or an early
/// [`Verdict`] for a non-cycle anomaly (a dirty read).
fn dependency_graph(h: &History, model: Model) -> (Vec<String>, Vec<BTreeSet<usize>>, Option<Verdict>) {
    let committed: Vec<&Txn> = h.txns.iter().filter(|t| t.committed).collect();
    let ids: Vec<String> = committed.iter().map(|t| t.id.clone()).collect();
    let n = committed.len();

    // (key, version) -> index of the committed transaction that installed it; and the set of versions
    // written per key (for version order).
    let mut writer: HashMap<(String, u64), usize> = HashMap::new();
    let mut versions: HashMap<String, BTreeSet<u64>> = HashMap::new();
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            if let Op::Write { key, version } = op {
                writer.insert((key.clone(), *version), i);
                versions.entry(key.clone()).or_default().insert(*version);
            }
        }
    }

    // G1a: a committed transaction observed a version written by an aborted transaction.
    let mut aborted_writer: HashMap<(String, u64), String> = HashMap::new();
    for t in h.txns.iter().filter(|t| !t.committed) {
        for op in &t.ops {
            if let Op::Write { key, version } = op {
                aborted_writer.insert((key.clone(), *version), t.id.clone());
            }
        }
    }
    for t in &committed {
        for op in &t.ops {
            if let Op::Read { key, version } = op {
                if let Some(w) = aborted_writer.get(&(key.clone(), *version)) {
                    return (ids, vec![], Some(Verdict::DirtyRead { reader: t.id.clone(), writer: w.clone(), key: key.clone() }));
                }
            }
        }
    }

    let include_rw = matches!(model, Model::Serializable | Model::StrictSerializable);
    let include_so = matches!(model, Model::Causal);
    let include_rt = matches!(model, Model::StrictSerializable);
    let mut edges: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            match op {
                // ww: this version precedes every later version of the same key.
                Op::Write { key, version } => {
                    if let Some(vs) = versions.get(key) {
                        for &v2 in vs.range((version + 1)..) {
                            if let Some(&j) = writer.get(&(key.clone(), v2)) {
                                if j != i {
                                    edges[i].insert(j);
                                }
                            }
                        }
                    }
                }
                Op::Read { key, version } => {
                    // wr: the writer of the observed version precedes this reader.
                    if *version > 0 {
                        if let Some(&w) = writer.get(&(key.clone(), *version)) {
                            if w != i {
                                edges[w].insert(i);
                            }
                        }
                    }
                    // rw (anti-dependency): this reader precedes any transaction that overwrote the version
                    // it read. This is the edge that separates serializability from read-committed and SI.
                    if include_rw {
                        if let Some(vs) = versions.get(key) {
                            for &v2 in vs.range((version + 1)..) {
                                if let Some(&j) = writer.get(&(key.clone(), v2)) {
                                    if j != i {
                                        edges[i].insert(j);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // session order (SO): committed transactions in the same session, in observed order.
    if include_so {
        for a in 0..n {
            for b in (a + 1)..n {
                if committed[a].session.is_some() && committed[a].session == committed[b].session {
                    edges[a].insert(b);
                }
            }
        }
    }
    // real-time order: a ended (in real time) before b began.
    if include_rt {
        for a in 0..n {
            for b in 0..n {
                if a != b {
                    if let (Some(ae), Some(bs)) = (committed[a].end, committed[b].start) {
                        if ae < bs {
                            edges[a].insert(b);
                        }
                    }
                }
            }
        }
    }
    (ids, edges, None)
}

/// Happens-before closure over the causal edges (session order ∪ read-from): `reach[a][b]` iff committed
/// transaction `a` causally precedes `b`.
fn hb_closure(h: &History) -> Vec<Vec<bool>> {
    let committed: Vec<&Txn> = h.txns.iter().filter(|t| t.committed).collect();
    let n = committed.len();
    let mut writer: HashMap<(String, u64), usize> = HashMap::new();
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            if let Op::Write { key, version } = op {
                writer.insert((key.clone(), *version), i);
            }
        }
    }
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for a in 0..n {
        for b in (a + 1)..n {
            if committed[a].session.is_some() && committed[a].session == committed[b].session {
                adj[a].insert(b);
            }
        }
    }
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            if let Op::Read { key, version } = op {
                if *version > 0 {
                    if let Some(&w) = writer.get(&(key.clone(), *version)) {
                        if w != i {
                            adj[w].insert(i);
                        }
                    }
                }
            }
        }
    }
    let mut reach = vec![vec![false; n]; n];
    for s in 0..n {
        let mut stack = vec![s];
        while let Some(u) = stack.pop() {
            for &v in &adj[u] {
                if !reach[s][v] {
                    reach[s][v] = true;
                    stack.push(v);
                }
            }
        }
    }
    reach
}

/// Causal side-condition: a read that observed a version OLDER than a causally-earlier write to the same key
/// (a shadowed read — e.g. a read-your-writes violation). Acyclicity alone would miss it, so a green causal
/// verdict requires this check too.
fn causal_shadowed_read(h: &History) -> Option<Verdict> {
    let committed: Vec<&Txn> = h.txns.iter().filter(|t| t.committed).collect();
    let reach = hb_closure(h);
    let mut writes: HashMap<String, Vec<(u64, usize)>> = HashMap::new();
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            if let Op::Write { key, version } = op {
                writes.entry(key.clone()).or_default().push((*version, i));
            }
        }
    }
    for (i, t) in committed.iter().enumerate() {
        for op in &t.ops {
            if let Op::Read { key, version } = op {
                if let Some(ws) = writes.get(key) {
                    for &(v2, w) in ws {
                        if v2 > *version && w != i && reach[w][i] {
                            return Some(Verdict::ShadowedRead {
                                reader: t.id.clone(),
                                key: key.clone(),
                                read_version: *version,
                                newer_version: v2,
                            });
                        }
                    }
                }
            }
        }
    }
    None
}

/// Find a cycle in the directed graph, returned as the index sequence (a stack suffix), or `None` if acyclic.
fn find_cycle(edges: &[BTreeSet<usize>]) -> Option<Vec<usize>> {
    fn dfs(u: usize, edges: &[BTreeSet<usize>], color: &mut [u8], stack: &mut Vec<usize>) -> Option<Vec<usize>> {
        color[u] = 1; // gray: on the current DFS stack
        stack.push(u);
        for &v in &edges[u] {
            if color[v] == 1 {
                let pos = stack.iter().position(|&x| x == v).unwrap();
                return Some(stack[pos..].to_vec());
            } else if color[v] == 0 {
                if let Some(c) = dfs(v, edges, color, stack) {
                    return Some(c);
                }
            }
        }
        stack.pop();
        color[u] = 2; // black: done
        None
    }
    let mut color = vec![0u8; edges.len()];
    let mut stack = Vec::new();
    for u in 0..edges.len() {
        if color[u] == 0 {
            if let Some(c) = dfs(u, edges, &mut color, &mut stack) {
                return Some(c);
            }
        }
    }
    None
}

/// Snapshot isolation, operationally (Adya PL-SI): each committed transaction reads the version of each key
/// that was latest COMMITTED strictly before its start (a consistent snapshot), and no two concurrent
/// committed transactions (overlapping [start, end]) write the same key (first-committer-wins). Returns the
/// first violation, or `None` if SI holds. Needs `start`/`end`; absent endpoints default to 0 (all concurrent).
fn si_check(h: &History) -> Option<Verdict> {
    let committed: Vec<&Txn> = h.txns.iter().filter(|t| t.committed).collect();
    // writers of each key: (version, commit-end)
    let mut wk: HashMap<String, Vec<(u64, u64)>> = HashMap::new();
    for t in &committed {
        for op in &t.ops {
            if let Op::Write { key, version } = op {
                wk.entry(key.clone()).or_default().push((*version, t.end.unwrap_or(0)));
            }
        }
    }
    // 1. snapshot reads: each read observes the version latest-committed strictly before the reader's start
    for t in &committed {
        let snap = t.start.unwrap_or(0);
        for op in &t.ops {
            if let Op::Read { key, version } = op {
                let expected = wk
                    .get(key)
                    .and_then(|ws| ws.iter().filter(|w| w.1 < snap).max_by_key(|w| w.1).map(|w| w.0))
                    .unwrap_or(0);
                if *version != expected {
                    return Some(Verdict::NonSnapshotRead {
                        reader: t.id.clone(),
                        key: key.clone(),
                        read_version: *version,
                        snapshot_version: expected,
                    });
                }
            }
        }
    }
    // 2. first-committer-wins: no two concurrent committed transactions write the same key
    let keys: BTreeSet<String> = wk.keys().cloned().collect();
    for key in &keys {
        let writers: Vec<&&Txn> = committed
            .iter()
            .filter(|t| t.ops.iter().any(|op| matches!(op, Op::Write { key: k, .. } if k == key)))
            .collect();
        for a in 0..writers.len() {
            for b in (a + 1)..writers.len() {
                let (sa, ea) = (writers[a].start.unwrap_or(0), writers[a].end.unwrap_or(0));
                let (sb, eb) = (writers[b].start.unwrap_or(0), writers[b].end.unwrap_or(0));
                if sa < eb && sb < ea {
                    return Some(Verdict::ConcurrentWrite {
                        t1: writers[a].id.clone(),
                        t2: writers[b].id.clone(),
                        key: key.clone(),
                    });
                }
            }
        }
    }
    None
}

/// Check whether `h` satisfies consistency `model`. Single-history, cycle-detection over the finite observed
/// dependency graph — the monitor-modality shape.
pub fn check(h: &History, model: Model) -> Verdict {
    if model == Model::SnapshotIsolation {
        return si_check(h).unwrap_or(Verdict::Holds);
    }
    let (ids, edges, early) = dependency_graph(h, model);
    if let Some(v) = early {
        return v;
    }
    if let Some(cyc) = find_cycle(&edges) {
        return Verdict::Cycle(cyc.into_iter().map(|i| ids[i].clone()).collect());
    }
    // Causal needs a side-condition beyond acyclicity: no shadowed read.
    if model == Model::Causal {
        if let Some(v) = causal_shadowed_read(h) {
            return v;
        }
    }
    Verdict::Holds
}

// ---------------------------------------------------------------------------
// Spec-relative consistency (#58): check a history against the SPEC's datatype, not generic registers.
//
// The generic engine above trusts a supplied `version` per op. Real systems don't emit versions — they emit
// operations on typed state and observe VALUES. This layer recovers the version graph from observed values
// using the datatype the spec declares, so histories read in natural terms and one datatype-native anomaly
// (an impossible value — a read no write can explain) becomes visible, which the register model cannot see.
//
// Datatype recovery, per key (Elle's traceability, specialised to the banking datatypes):
//   * COUNTER (an action writes `balance(x) = old(balance(x)) ± e`): version order IS numeric value order —
//     a monotone-recoverable order, sound without any guessing.
//   * REGISTER (an action writes `state(x) = e`, no `old`): last-writer-wins; version order is the observed
//     install order. Both assume writes install DISTINCT values per key (Elle's unique-value traceability).

/// A value-based operation: a read/write of a key carrying the observed VALUE (not a version).
#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ValOp {
    Write { key: String, value: String },
    Read { key: String, value: String },
    /// A spec-relative action invocation, `{"do": {"action": "credit", "args": {"a": "acc1", "amount": "50"}}}`.
    /// The checker derives the counter key and the numeric delta from the spec's action definition.
    Do { action: String, args: HashMap<String, String> },
}

/// A value-based transaction (mirrors [`Txn`] but with [`ValOp`]s).
#[derive(Debug, Clone, Deserialize)]
pub struct ValTxn {
    pub id: String,
    #[serde(default = "default_true")]
    pub committed: bool,
    #[serde(default)]
    pub session: Option<String>,
    #[serde(default)]
    pub start: Option<u64>,
    #[serde(default)]
    pub end: Option<u64>,
    pub ops: Vec<ValOp>,
}

/// A value-based history, with optional declared initial value per key.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct ValHistory {
    #[serde(default)]
    pub init: HashMap<String, String>,
    pub txns: Vec<ValTxn>,
}

/// The datatype the spec gives a key, which fixes how version order is recovered from values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Datatype {
    Register,
    Counter,
}

fn app_head_name(e: &Expr) -> Option<String> {
    match e {
        Expr::App { head, .. } => match head.as_ref() {
            Expr::Name(n) => Some(n.clone()),
            _ => None,
        },
        Expr::Field { name, .. } => Some(name.clone()),
        _ => None,
    }
}

/// Does `e` read `old(name(...))` — the mark of an accumulator (counter) rather than a plain overwrite?
fn mentions_old_of(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Unary { op: UnOp::Old, e } => {
            let hit = match e.as_ref() {
                Expr::Name(n) => n == name, // a nullary observable: old(house)
                _ => app_head_name(e).as_deref() == Some(name),
            };
            hit || mentions_old_of(e, name)
        }
        Expr::Unary { e, .. } => mentions_old_of(e, name),
        Expr::Binary { lhs, rhs, .. } => mentions_old_of(lhs, name) || mentions_old_of(rhs, name),
        Expr::App { args, .. } => args.iter().any(|a| mentions_old_of(a, name)),
        Expr::Field { base, .. } => mentions_old_of(base, name),
        Expr::Cond { cond, then_, els } => {
            mentions_old_of(cond, name) || mentions_old_of(then_, name) || mentions_old_of(els, name)
        }
        _ => false,
    }
}

fn mark_counters(e: &Expr, dt: &mut HashMap<String, Datatype>) {
    match e {
        Expr::Binary { op: BinOp::And, lhs, rhs } => {
            mark_counters(lhs, dt);
            mark_counters(rhs, dt);
        }
        Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
            let name = match lhs.as_ref() {
                Expr::Name(n) => Some(n.clone()), // nullary observable written by bare name
                _ => app_head_name(lhs),
            };
            if let Some(name) = name {
                if mentions_old_of(rhs, &name) {
                    dt.insert(name, Datatype::Counter);
                }
            }
        }
        _ => {}
    }
}

/// Classify every state observable in a spec module as a register or a counter.
pub fn classify_datatypes(module: &crate::ast::Module, src: &str) -> HashMap<String, Datatype> {
    use crate::ast::ItemKind;
    let mut dt: HashMap<String, Datatype> = HashMap::new();
    for d in &module.decls {
        for it in &d.items {
            if it.kind == ItemKind::State {
                if let Some(n) = &it.name {
                    dt.insert(n.clone(), Datatype::Register);
                }
            }
        }
    }
    for d in &module.decls {
        for it in &d.items {
            if it.kind == ItemKind::Action {
                if let Some(ens) = it.ensures_expr(src) {
                    mark_counters(&ens, &mut dt);
                }
            }
        }
    }
    dt
}

/// A counter-mutating write of an action: `obs(keyparam) = old(obs(keyparam)) (sign) delta`, or, for a nullary
/// shared counter, `obs = old(obs) (sign) delta` (then `keyparam` is `None`).
struct CounterAction {
    obs: String,
    keyparam: Option<String>,
    delta: Expr,
    sign: f64,
}

/// If a single conjunct is a counter-accumulator write, its counter and signed delta.
fn counter_of_conjunct(e: &Expr, params: &[String]) -> Option<CounterAction> {
    let Expr::Binary { op: BinOp::Eq, lhs, rhs } = e else { return None };
    // per-entity `obs(x)` with x an action parameter, or a nullary observable written by bare name
    let (obs, keyparam) = match lhs.as_ref() {
        Expr::Name(n) => (n.clone(), None),
        Expr::App { args, .. } if args.len() == 1 => match &args[0] {
            Expr::Name(n) if params.contains(n) => (app_head_name(lhs)?, Some(n.clone())),
            _ => return None,
        },
        _ => return None,
    };
    if !mentions_old_of(rhs, &obs) {
        return None;
    }
    let (delta, sign) = match rhs.as_ref() {
        Expr::Binary { op: BinOp::Add, lhs: l, rhs: r } => {
            if mentions_old_of(l, &obs) {
                ((**r).clone(), 1.0)
            } else if mentions_old_of(r, &obs) {
                ((**l).clone(), 1.0)
            } else {
                return None;
            }
        }
        Expr::Binary { op: BinOp::Sub, lhs: l, rhs: r } if mentions_old_of(l, &obs) => ((**r).clone(), -1.0),
        _ => return None,
    };
    Some(CounterAction { obs, keyparam, delta, sign })
}

/// From an action's `ensures`, EVERY counter it mutates (an action can move several — a member's own
/// exposure and a shared house total in the same step).
fn counter_actions_of(ens: &Expr, params: &[String]) -> Vec<CounterAction> {
    fn conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let Expr::Binary { op: BinOp::And, lhs, rhs } = e {
            conjuncts(lhs, out);
            conjuncts(rhs, out);
        } else {
            out.push(e);
        }
    }
    let mut cs = Vec::new();
    conjuncts(ens, &mut cs);
    cs.into_iter().filter_map(|c| counter_of_conjunct(c, params)).collect()
}

/// Evaluate a delta expression against an action's string-valued arguments.
fn eval_delta(e: &Expr, args: &HashMap<String, String>) -> Option<f64> {
    match e {
        Expr::Int(n) => Some(*n as f64),
        Expr::Dec(a, b) => Some(*a as f64 / *b as f64),
        Expr::Name(n) => args.get(n).and_then(|s| s.parse::<f64>().ok()),
        Expr::Binary { op: BinOp::Add, lhs, rhs } => Some(eval_delta(lhs, args)? + eval_delta(rhs, args)?),
        Expr::Binary { op: BinOp::Sub, lhs, rhs } => Some(eval_delta(lhs, args)? - eval_delta(rhs, args)?),
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => Some(eval_delta(lhs, args)? * eval_delta(rhs, args)?),
        _ => None,
    }
}

/// Map each action name to every counter it mutates.
fn counter_actions(module: &crate::ast::Module, src: &str) -> HashMap<String, Vec<CounterAction>> {
    use crate::ast::ItemKind;
    let mut m = HashMap::new();
    for d in &module.decls {
        for it in &d.items {
            if it.kind == ItemKind::Action {
                if let (Some(name), Some(ens)) = (&it.name, it.ensures_expr(src)) {
                    let cas = counter_actions_of(&ens, &it.params);
                    if !cas.is_empty() {
                        m.insert(name.clone(), cas);
                    }
                }
            }
        }
    }
    m
}

/// Conservation over an action-based history: for each counter key, the last observed read must equal the
/// initial plus the sum of every COMMITTED action's delta. A lost update makes money vanish, breaking this.
fn check_conservation(module: &crate::ast::Module, src: &str, vh: &ValHistory) -> Option<Verdict> {
    let cacts = counter_actions(module, src);
    let mut sum: HashMap<String, f64> = HashMap::new();
    let mut last_read: HashMap<String, String> = HashMap::new();
    let mut any_do = false;
    for t in &vh.txns {
        for op in &t.ops {
            match op {
                ValOp::Do { action, args } => {
                    any_do = true;
                    if let Some(cas) = cacts.get(action) {
                        for ca in cas {
                            // resolve the counter's key: `obs(entity)` per-entity, or bare `obs` if nullary
                            let key = match &ca.keyparam {
                                Some(kp) => match args.get(kp) {
                                    Some(ent) => format!("{}({})", ca.obs, ent),
                                    None => continue,
                                },
                                None => ca.obs.clone(),
                            };
                            let acc = sum.entry(key).or_insert(0.0);
                            if t.committed {
                                if let Some(d) = eval_delta(&ca.delta, args) {
                                    *acc += ca.sign * d;
                                }
                            }
                        }
                    }
                }
                ValOp::Read { key, value } => {
                    last_read.insert(key.clone(), value.clone());
                }
                ValOp::Write { .. } => {}
            }
        }
    }
    if !any_do {
        return None;
    }
    // deterministic order so the reported key is stable when several are non-conserved
    let mut keys: Vec<&String> = sum.keys().collect();
    keys.sort();
    for key in keys {
        let init = vh.init.get(key).and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
        let expected = init + sum[key];
        if let Some(obs) = last_read.get(key) {
            let observed = obs.parse::<f64>().unwrap_or(f64::NAN);
            if (observed - expected).abs() > 1e-9 {
                return Some(Verdict::NotConserved {
                    key: key.clone(),
                    expected: format!("{expected}"),
                    observed: obs.clone(),
                });
            }
        }
    }
    Some(Verdict::Holds)
}

/// Recover a version-based [`History`] from a value-based one using the datatype per key. Returns an early
/// [`Verdict::ImpossibleRead`] if a read observes a value no write and no declared initial can explain.
pub fn recover(dt: &HashMap<String, Datatype>, vh: &ValHistory) -> Result<History, Verdict> {
    // per key: the set of written values (committed or aborted), in observed install order
    let mut order: HashMap<String, Vec<String>> = HashMap::new();
    for t in &vh.txns {
        for op in &t.ops {
            if let ValOp::Write { key, value } = op {
                let v = order.entry(key.clone()).or_default();
                if !v.contains(value) {
                    v.push(value.clone());
                }
            }
        }
    }
    let _ = &order; // (Do ops carry no version; conservation handles action histories)
    // value -> version per key: numeric rank for a counter (sound order), observed-install order for a register
    let mut ver: HashMap<String, HashMap<String, u64>> = HashMap::new();
    for (key, vals) in &order {
        let mut ranked: Vec<&String> = vals.iter().collect();
        if matches!(dt.get(key), Some(Datatype::Counter)) {
            ranked.sort_by(|a, b| {
                a.parse::<f64>().unwrap_or(f64::NAN).partial_cmp(&b.parse::<f64>().unwrap_or(f64::NAN)).unwrap_or(std::cmp::Ordering::Equal)
            });
        }
        let m = ver.entry(key.clone()).or_default();
        for (i, v) in ranked.iter().enumerate() {
            m.insert((*v).clone(), (i + 1) as u64);
        }
    }
    // translate ops; a read matching the declared initial is version 0, an unexplained read is impossible
    let mut txns = Vec::new();
    for t in &vh.txns {
        let mut ops = Vec::new();
        for op in &t.ops {
            match op {
                ValOp::Write { key, value } => {
                    let version = *ver.get(key).and_then(|m| m.get(value)).unwrap_or(&0);
                    ops.push(Op::Write { key: key.clone(), version });
                }
                ValOp::Read { key, value } => {
                    let version = match ver.get(key).and_then(|m| m.get(value)) {
                        Some(&v) => v,
                        None if vh.init.get(key) == Some(value) => 0,
                        None => {
                            return Err(Verdict::ImpossibleRead {
                                reader: t.id.clone(),
                                key: key.clone(),
                                value: value.clone(),
                            })
                        }
                    };
                    ops.push(Op::Read { key: key.clone(), version });
                }
                ValOp::Do { .. } => {} // action ops are handled by the conservation pass, not the graph
            }
        }
        txns.push(Txn { id: t.id.clone(), committed: t.committed, session: t.session.clone(), start: t.start, end: t.end, ops });
    }
    Ok(History { txns })
}

/// Check a value-based history against `model`, relative to the datatype the spec declares for each key.
pub fn check_spec(module: &crate::ast::Module, src: &str, vh: &ValHistory, model: Model) -> Verdict {
    // Action-based histories (`do` ops) are checked for conservation — the datatype's own arithmetic.
    if let Some(v) = check_conservation(module, src, vh) {
        return v;
    }
    let dt = classify_datatypes(module, src);
    match recover(&dt, vh) {
        Ok(h) => check(&h, model),
        Err(v) => v,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn w(key: &str, v: u64) -> Op {
        Op::Write { key: key.to_string(), version: v }
    }
    fn r(key: &str, v: u64) -> Op {
        Op::Read { key: key.to_string(), version: v }
    }

    #[test]
    fn clean_read_from_is_serializable() {
        // T1 writes x=1; T2 reads it. A single wr edge T1 -> T2, acyclic.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1)]),
                Txn::committed("T2", vec![r("x", 1)]),
            ],
        };
        assert_eq!(check(&h, Model::Serializable), Verdict::Holds);
        assert_eq!(check(&h, Model::ReadCommitted), Verdict::Holds);
    }

    #[test]
    fn write_skew_is_read_committed_but_not_serializable() {
        // Classic write skew: each reads both keys (initial versions), each writes a DIFFERENT key.
        // No shared write and no read-from, so ww/wr are empty (read-committed holds); but the two rw
        // anti-dependencies form a cycle, so serializability fails.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![r("x", 0), r("y", 0), w("x", 1)]),
                Txn::committed("T2", vec![r("x", 0), r("y", 0), w("y", 1)]),
            ],
        };
        assert_eq!(check(&h, Model::ReadCommitted), Verdict::Holds, "no ww/wr cycle");
        match check(&h, Model::Serializable) {
            Verdict::Cycle(c) => assert_eq!(c.len(), 2, "a 2-transaction rw cycle: {c:?}"),
            other => panic!("expected a serializability cycle, got {other:?}"),
        }
    }

    #[test]
    fn circular_information_flow_is_not_read_committed() {
        // G1c: T1 writes x and reads T2's y; T2 writes y and reads T1's x. Two wr edges form a cycle in
        // ww ∪ wr alone, so even read-committed fails.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1), r("y", 1)]),
                Txn::committed("T2", vec![w("y", 1), r("x", 1)]),
            ],
        };
        assert!(matches!(check(&h, Model::ReadCommitted), Verdict::Cycle(_)), "wr cycle breaks read-committed");
        assert!(matches!(check(&h, Model::Serializable), Verdict::Cycle(_)));
    }

    #[test]
    fn dirty_read_from_aborted_transaction() {
        // T1 aborts after writing x=1; committed T2 read that uncommitted version — a dirty read (G1a).
        let h = History {
            txns: vec![
                Txn::aborted("T1", vec![w("x", 1)]),
                Txn::committed("T2", vec![r("x", 1)]),
            ],
        };
        assert_eq!(
            check(&h, Model::ReadCommitted),
            Verdict::DirtyRead { reader: "T2".into(), writer: "T1".into(), key: "x".into() }
        );
    }

    #[test]
    fn strict_serializable_rejects_a_stale_read_that_serializability_allows() {
        // T1 writes x=1 over real-time [0,1]; T2 reads the initial x=0 over [2,3]. T1 finished before T2
        // began, so real-time demands T2 see T1's write. A serial order (T2 then T1) satisfies plain
        // serializability, but not strict serializability.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1)]).over(0, 1),
                Txn::committed("T2", vec![r("x", 0)]).over(2, 3),
            ],
        };
        assert_eq!(check(&h, Model::Serializable), Verdict::Holds);
        assert!(matches!(check(&h, Model::StrictSerializable), Verdict::Cycle(_)), "real-time is violated");
    }

    #[test]
    fn causal_holds_on_write_skew_which_serializability_rejects() {
        // Write skew is legal under causal (no session order, no read-from, no shadowed read) but breaks
        // serializability — so causal is strictly weaker, as it should be.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![r("x", 0), r("y", 0), w("x", 1)]),
                Txn::committed("T2", vec![r("x", 0), r("y", 0), w("y", 1)]),
            ],
        };
        assert_eq!(check(&h, Model::Causal), Verdict::Holds);
        assert!(matches!(check(&h, Model::Serializable), Verdict::Cycle(_)));
    }

    #[test]
    fn causal_rejects_a_shadowed_read() {
        // Same session S: T1 writes x=1, then T2 (later in S) reads the stale initial x=0 — it missed its
        // own session's earlier write. A read-your-writes / causal violation acyclicity alone would miss.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1)]).in_session("S"),
                Txn::committed("T2", vec![r("x", 0)]).in_session("S"),
            ],
        };
        assert_eq!(
            check(&h, Model::Causal),
            Verdict::ShadowedRead { reader: "T2".into(), key: "x".into(), read_version: 0, newer_version: 1 }
        );
    }

    #[test]
    fn ww_version_order_cycle_would_be_caught() {
        // A ww cycle: two keys, each pair of writes ordered oppositely across two transactions.
        // T1 installs x@1 then y@2 (older); T2 installs y@1 (before T1's y@2) then x@2 (after T1's x@1).
        // x: T1@1 -> T2@2 ; y: T2@1 -> T1@2. Cycle T1 -> T2 -> T1 in ww.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1), w("y", 2)]),
                Txn::committed("T2", vec![w("y", 1), w("x", 2)]),
            ],
        };
        assert!(matches!(check(&h, Model::ReadCommitted), Verdict::Cycle(_)), "ww cycle breaks even read-committed");
    }

    // --- spec-relative (#58) ---

    const ACCOUNT: &str = "-- allium: 4\ncomponent Ledger\n  entity Account\n  observable state balance(Account) : Number\n  observable state owner(Account) : Account\n  action credit(a : Account)\n    ensures balance(a) = old(balance(a)) + 1\n  action reassign(a : Account, o : Account)\n    ensures owner(a) = o\nend\n";

    fn account_module() -> crate::ast::Module {
        crate::parser::parse(ACCOUNT).module
    }

    #[test]
    fn datatype_classification_counter_vs_register() {
        let m = account_module();
        let dt = classify_datatypes(&m, ACCOUNT);
        assert_eq!(dt.get("balance"), Some(&Datatype::Counter), "balance += is a counter");
        assert_eq!(dt.get("owner"), Some(&Datatype::Register), "owner = o is a register (LWW)");
    }

    #[test]
    fn counter_version_order_recovered_from_values() {
        // balance values 100 -> 150 -> 175: numeric order is the version order, no versions supplied.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"a":"100"},"txns":[
                {"id":"T1","ops":[{"read":{"key":"a","value":"100"}},{"write":{"key":"a","value":"150"}}]},
                {"id":"T2","ops":[{"read":{"key":"a","value":"150"}},{"write":{"key":"a","value":"175"}}]}
            ]}"#,
        )
        .unwrap();
        let m = account_module();
        assert_eq!(check_spec(&m, ACCOUNT, &vh, Model::Serializable), Verdict::Holds);
    }

    #[test]
    fn impossible_value_read_is_caught() {
        // No write ever produced 999 and it is not the initial — a value from nowhere.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"a":"100"},"txns":[
                {"id":"T1","ops":[{"write":{"key":"a","value":"150"}}]},
                {"id":"T2","ops":[{"read":{"key":"a","value":"999"}}]}
            ]}"#,
        )
        .unwrap();
        let m = account_module();
        assert_eq!(
            check_spec(&m, ACCOUNT, &vh, Model::Serializable),
            Verdict::ImpossibleRead { reader: "T2".into(), key: "a".into(), value: "999".into() }
        );
    }

    #[test]
    fn dirty_read_of_an_aborted_value_in_spec_terms() {
        // T1 aborts after producing 150; T2 (committed) reads 150 — a dirty read, recovered from the value.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"a":"100"},"txns":[
                {"id":"T1","committed":false,"ops":[{"write":{"key":"a","value":"150"}}]},
                {"id":"T2","ops":[{"read":{"key":"a","value":"150"}}]}
            ]}"#,
        )
        .unwrap();
        let m = account_module();
        assert_eq!(
            check_spec(&m, ACCOUNT, &vh, Model::ReadCommitted),
            Verdict::DirtyRead { reader: "T2".into(), writer: "T1".into(), key: "a".into() }
        );
    }

    // --- snapshot isolation (the classic separations) ---

    #[test]
    fn snapshot_isolation_allows_write_skew() {
        // T1 reads y (initial), writes x; T2 reads x (initial), writes y; concurrent, DISJOINT write keys.
        // The anomaly serializability rejects, but SI permits — its defining allowance.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![r("y", 0), w("x", 1)]).over(0, 10),
                Txn::committed("T2", vec![r("x", 0), w("y", 1)]).over(1, 11),
            ],
        };
        assert_eq!(check(&h, Model::SnapshotIsolation), Verdict::Holds);
        assert!(matches!(check(&h, Model::Serializable), Verdict::Cycle(_)), "serializability still rejects write skew");
    }

    #[test]
    fn snapshot_isolation_rejects_concurrent_write() {
        // Two concurrent transactions write the same key — first-committer-wins is violated (lost update).
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![r("x", 0), w("x", 1)]).over(0, 10),
                Txn::committed("T2", vec![r("x", 0), w("x", 2)]).over(1, 11),
            ],
        };
        assert_eq!(
            check(&h, Model::SnapshotIsolation),
            Verdict::ConcurrentWrite { t1: "T1".into(), t2: "T2".into(), key: "x".into() }
        );
    }

    #[test]
    fn snapshot_isolation_rejects_non_snapshot_read() {
        // T1 commits x@1 at t=5; T2 starts at t=1 but reads x@1 — a value not in its snapshot (expected 0).
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1)]).over(0, 5),
                Txn::committed("T2", vec![r("x", 1)]).over(1, 8),
            ],
        };
        assert_eq!(
            check(&h, Model::SnapshotIsolation),
            Verdict::NonSnapshotRead { reader: "T2".into(), key: "x".into(), read_version: 1, snapshot_version: 0 }
        );
    }

    #[test]
    fn snapshot_isolation_holds_on_sequential_reads() {
        // T1 commits x@1 by t=5; T2 starts at t=6 and correctly reads x@1 from its snapshot.
        let h = History {
            txns: vec![
                Txn::committed("T1", vec![w("x", 1)]).over(0, 5),
                Txn::committed("T2", vec![r("x", 1)]).over(6, 10),
            ],
        };
        assert_eq!(check(&h, Model::SnapshotIsolation), Verdict::Holds);
    }

    const AMTS: &str = "-- allium: 4\ncomponent Ledger\n  entity Account\n  observable state balance(Account) : Number\n  action credit(a : Account, amount : Number)\n    ensures balance(a) = old(balance(a)) + amount\n  action debit(a : Account, amount : Number)\n    ensures balance(a) = old(balance(a)) - amount\nend\n";

    #[test]
    fn conserved_action_history_holds() {
        // init 100, +50, +30, final read 180 = 100 + 80.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"balance(acc1)":"100"},"txns":[
                {"id":"T1","ops":[{"do":{"action":"credit","args":{"a":"acc1","amount":"50"}}}]},
                {"id":"T2","ops":[{"do":{"action":"credit","args":{"a":"acc1","amount":"30"}}},{"read":{"key":"balance(acc1)","value":"180"}}]}
            ]}"#,
        )
        .unwrap();
        let m = crate::parser::parse(AMTS).module;
        assert_eq!(check_spec(&m, AMTS, &vh, Model::Serializable), Verdict::Holds);
    }

    // A nullary shared counter (`house = old(house) + notional`, no entity arg) plus a per-member counter in
    // the SAME action. Both must be conservation-tracked — the gap the capital-markets check surfaced (#59).
    const MARGIN: &str = "-- allium: 4\ncomponent MarginBook\n  entity Member\n  observable state exposure(Member) : Number\n  observable state house : Number\n  action trade(m : Member, notional : Number)\n    ensures exposure(m) = old(exposure(m)) + notional and house = old(house) + notional\nend\n";

    #[test]
    fn nullary_shared_counter_conservation_is_tracked() {
        // two committed trades of 100 must take `house` 0 -> 200; a lost update leaves it at 100.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"house":"0"},"txns":[
                {"id":"T1","ops":[{"do":{"action":"trade","args":{"m":"M1","notional":"100"}}}]},
                {"id":"T2","ops":[{"do":{"action":"trade","args":{"m":"M2","notional":"100"}}},{"read":{"key":"house","value":"100"}}]}
            ]}"#,
        )
        .unwrap();
        let m = crate::parser::parse(MARGIN).module;
        assert_eq!(
            check_spec(&m, MARGIN, &vh, Model::Serializable),
            Verdict::NotConserved { key: "house".into(), expected: "200".into(), observed: "100".into() }
        );
    }

    #[test]
    fn lost_update_breaks_conservation() {
        // Two committed +50 credits from 100 should reach 200, but the final read is 150 — one credit lost.
        let vh: ValHistory = serde_json::from_str(
            r#"{"init":{"balance(acc1)":"100"},"txns":[
                {"id":"T1","ops":[{"do":{"action":"credit","args":{"a":"acc1","amount":"50"}}}]},
                {"id":"T2","ops":[{"do":{"action":"credit","args":{"a":"acc1","amount":"50"}}},{"read":{"key":"balance(acc1)","value":"150"}}]}
            ]}"#,
        )
        .unwrap();
        let m = crate::parser::parse(AMTS).module;
        assert_eq!(
            check_spec(&m, AMTS, &vh, Model::Serializable),
            Verdict::NotConserved { key: "balance(acc1)".into(), expected: "200".into(), observed: "150".into() }
        );
    }
}
