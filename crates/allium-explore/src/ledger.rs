//! The verdict ledger: one entry per claim, combining the elaborator's proofs (every size) with
//! the explorer (every instance within the scope), over the whole design space.
//!
//! The design space is every point of the deployment's alternatives (`db = VolatileStore |
//! DurableStore | TransactionalStore`), each flattened into its own component
//! ([`allium_elab::compose`]), times every value of the settings the deployment leaves open.
//! Settings the deployment fixes (`acks: all`) are explored at that value only.
//!
//! For each claim and each cell the strongest verdict available is recorded:
//! `placeholder:holds` (a proof the kernel checked, for every size), `placeholder:fails` (a run,
//! shortest first), `placeholder:no-violation-within` (the whole scope searched),
//! `placeholder:unknown-within` (the search was cut short or could not run the claim), or
//! `placeholder:not-claimed` (the claim's condition on settings excludes the cell). Each verdict
//! says what it depends on (the provider guarantees a proof used, and the providers' specs) and,
//! for a failure, which environment steps the run takes (what it fails under). Claims the
//! elaborator did not elaborate are entries too (`placeholder:not-elaborated`), and so are the
//! tool's own failures and limits.
//!
//! **Feedback model** (decision of 2026-12-11: no tiers, no streaming). The run searches the
//! scope it was given, by default a small one, and states it by what it covers, with the options
//! that ask for it. Every claim is first tried for a proof for every size (the elaborator's search,
//! through the stronger claims of [`allium_elab::pending`] where the claim reads a log, and any
//! stored proofs), every proof checked by the kernel on every run; the search then runs in full in
//! every cell, proved or not, and a proved claim it refutes is reported as a soundness bug (proof
//! first, allium-rnd DECISIONS.md 2026-12-11). Every cell left with neither a proof
//! nor a counterexample carries [`ToRaise`]: the proof attempt's open obligations, a wider scope
//! to ask for (one more of each type the claim quantifies over, two more steps where runs reached
//! the step bound), and what the search shows the claim needs. The JSON form carries the same.

use crate::explore::{explore, CellOutcome, Exploration, Proved, Trace};
use crate::instance::Scope;
use crate::json::J;
use crate::model::Model;
use allium_elab::compose::{compose, ClaimOwner, Composition, LibraryFile};
use allium_elab::proofs::{read_proof_file, Discharge, ProofFile, Verdict as ProofVerdict};
use allium_elab::{ClaimRole, Elaborated, NoteKind};
use allium_kernel::TrustedAdmission;
use allium_surface::ast::{Item, Member, Spec};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::time::{Duration, Instant};

/// The verdict words, each stating the verdict's kind (PRIN-11, 2026-12-12): proved for every
/// size, failed with a run, no violation within a named scope. What each rests on is listed
/// with it ([`CellVerdict::rests_on`]). The spellings are provisional.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Holds,
    Fails,
    /// A liveness promise fails in the model: a run ending in a loop (SCOPE-2 as amended).
    FailsLoop,
    /// The search could not close a loop: states did not repeat within the bound (2026-12-13).
    Inconclusive,
    NoViolationWithin,
    Vacuous,
    NotClaimed,
    UnknownWithin,
    NotElaborated,
    /// The kernel checked a proof of the claim's negation (2026-12-13: a claim decided by
    /// computation, about the program's own choices, refuted).
    Refuted,
    /// The kernel checked a proof of the claim built by computation (2026-12-13): no size enters.
    ProvedComputed,
    /// The kernel checked a proof, but the proof rests on something weaker than a proof: a named
    /// assumption, a placeholder, a declared simplification, or a guarantee that is only checked
    /// (PRIN-11 as amended 2026-12-16: weakness is contagious). Each is listed with its own
    /// strength ([`CellVerdict::assuming`]); the claim is no stronger than the weakest.
    HoldsAssuming,
    /// An exact probability, the same under every scheduler, within the scope (2026-12-13).
    ProbabilityExactly,
    /// The least and greatest probability over schedulers, within the scope (2026-12-13).
    ProbabilityBetween,
}

impl Word {
    pub fn text(self) -> &'static str {
        match self {
            Word::Holds => "proved for every size",
            Word::Fails => "fails",
            Word::FailsLoop => "fails (model): a run ending in a loop",
            Word::Inconclusive => "inconclusive",
            Word::NoViolationWithin => "no violation within",
            Word::Vacuous => "vacuous",
            Word::NotClaimed => "not claimed here",
            Word::UnknownWithin => "unknown within",
            Word::NotElaborated => "not elaborated",
            Word::Refuted => "refuted by proof",
            Word::ProvedComputed => "proved by computation",
            Word::HoldsAssuming => "proved, assuming",
            Word::ProbabilityExactly => "probability exactly",
            Word::ProbabilityBetween => "probability between (over schedulers)",
        }
    }

    /// Is this a verdict of the search that a narrower scope could change, short of a failure?
    /// A failure found is a run of the system, and a proof or an exact probability is not a
    /// search ([`crate::budget`]).
    pub fn bounded_by_search(self) -> bool {
        matches!(self, Word::NoViolationWithin | Word::Vacuous | Word::UnknownWithin | Word::Inconclusive)
    }

    /// What the verdict rests on, as one token for a machine reader: a proof for every size, a
    /// run that fails, a search of the whole scope, or nothing settled.
    pub fn trust(self) -> &'static str {
        match self {
            Word::Holds => "proof",
            Word::Fails => "counterexample",
            Word::FailsLoop => "counterexample-loop",
            Word::NoViolationWithin => "search-within-scope",
            Word::Vacuous | Word::UnknownWithin | Word::Inconclusive => "none",
            Word::NotClaimed => "not-claimed",
            Word::NotElaborated => "not-elaborated",
            Word::Refuted | Word::ProvedComputed => "proof",
            Word::HoldsAssuming => "proof-assuming",
            Word::ProbabilityExactly | Word::ProbabilityBetween => "exact-computation-within-scope",
        }
    }
}

/// How a verdict entered (decided 2026-12-19, item 22): proved, checked by the proof kernel;
/// explored, found by this run's own search within its stated scope; or trusted, taken from
/// outside the run (a cache, a stored result, a library's evidence), with the permission that let
/// it in. A run is clean when nothing in it was trusted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entered {
    Proved,
    Explored,
    Trusted(TrustedAdmission),
}

impl Entered {
    /// One word for a report or a machine reader: `proved`, `explored` or `trusted`.
    pub fn word(&self) -> &'static str {
        match self {
            Entered::Proved => "proved",
            Entered::Explored => "explored",
            Entered::Trusted(_) => "trusted",
        }
    }
}

/// How a verdict entered. A proof resting on a constant the kernel took on trust is trusted; a
/// proof resting on an assumption is proved, its assumptions listed with it.
fn entered(v: &CellVerdict) -> Option<Entered> {
    if let Some((_, by)) = v.kernel_trusted.first() {
        return Some(Entered::Trusted(by.clone()));
    }
    match v.word {
        Word::Holds | Word::HoldsAssuming | Word::ProvedComputed | Word::Refuted => Some(Entered::Proved),
        Word::NotClaimed | Word::NotElaborated => None,
        Word::Fails | Word::FailsLoop | Word::Inconclusive | Word::NoViolationWithin | Word::Vacuous | Word::UnknownWithin | Word::ProbabilityExactly | Word::ProbabilityBetween => Some(Entered::Explored),
    }
}

/// How a proof could settle a cell that has neither a proof nor a counterexample.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofRoute {
    /// The proof attempt with the fewest obligations open (`with`), and those obligations.
    Open { with: String, obligations: Vec<String> },
    /// No proof attempt covers the cell.
    NoAttempt,
    /// No proof applies to this kind of claim, and why.
    NotAvailable(String),
}

/// What would raise confidence in a cell left with neither a proof nor a counterexample: a proof,
/// a wider scope (asked for explicitly), and what the tool can tell from this search that the
/// claim needs. Nothing here is a guess: each part comes from the proof attempts, the claim's
/// binders, or what the search recorded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ToRaise {
    pub proof: ProofRoute,
    /// Options for a search that would cover more (`--size Transfer=3 --steps 8`), or more room
    /// for a search that was cut short (`--memory-budget 4096`); empty where no search can settle
    /// the claim.
    pub search: Vec<String>,
    /// What the search went short of (`wider` for more instances or longer runs, `room` for the
    /// caps).
    pub search_kind: &'static str,
    /// What the tool can tell the claim needs, from this search.
    pub known: Vec<String>,
}

impl ToRaise {
    /// One line: "a proof (obligations open: ...), or a wider scope (for example `...`)".
    pub fn line(&self) -> String {
        let proof = match &self.proof {
            ProofRoute::Open { obligations, .. } => {
                let shown: Vec<&str> = obligations.iter().take(4).map(String::as_str).collect();
                let more = if obligations.len() > 4 { format!("; and {} more", obligations.len() - 4) } else { String::new() };
                Some(format!("a proof (obligations open: {}{more})", shown.join("; ")))
            }
            ProofRoute::NoAttempt => Some("a proof (none is given for this cell)".to_string()),
            ProofRoute::NotAvailable(_) => None,
        };
        let search = match (self.search.is_empty(), self.search_kind) {
            (true, _) => None,
            (false, "room") => Some(format!("a search given more room (`{}`)", self.search.join(" "))),
            (false, _) => Some(format!("a wider scope (for example `{}`)", self.search.join(" "))),
        };
        match (proof, search) {
            (Some(p), Some(s)) => format!("{p}, or {s}"),
            (Some(p), None) => format!("{p}; no scope can settle it"),
            (None, Some(s)) => match &self.proof {
                ProofRoute::NotAvailable(why) => format!("{s}; no proof applies ({why})"),
                _ => s,
            },
            (None, None) => "nothing the tool can offer yet".to_string(),
        }
    }
}

/// A proof file, by name, with its text.
#[derive(Clone, Debug)]
pub struct ProofSource {
    pub name: String,
    pub text: String,
}

/// A library file, by name, with its text.
#[derive(Clone, Debug)]
pub struct LibrarySource {
    pub name: String,
    pub text: String,
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub scope: Scope,
    pub proofs: Vec<ProofSource>,
    /// Library files given directly (`--library`): every name they declare is visible.
    pub libraries: Vec<LibrarySource>,
    /// The libraries a project's lock file provides, for the spec's `import` lines.
    pub imports: Option<allium_pkg::Loaded>,
    /// The proof record (2026-12-12; allium-elab src/record.rs): `None` keeps none.
    pub record: Option<RecordOptions>,
    /// Leave out the re-check of each claim without each assumption it rests on (R1), for runs
    /// that compare how the search runs and must not depend on the re-check's time limit.
    pub no_recheck: bool,
    /// Proof searches that found nothing before (2026-12-19), as the file beside the spec holds
    /// them (`spec.allium.failed-proofs`); `None` keeps none and skips none.
    pub failed_proofs: Option<String>,
}

/// The build's identity: the tool's version and a SHA-256 of its own executable (which holds the
/// kernel, the prover and the elaborator), hashed once. Any change to the program misses every
/// recorded failed search (2026-12-19, the Rattle review: "a verdict is only as good as the checker
/// that gave it"). Where the executable cannot be read, no cache is used at all.
pub fn build_identity() -> Option<String> {
    static F: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    F.get_or_init(|| {
        let bytes = std::env::current_exe().and_then(std::fs::read).ok().filter(|b| !b.is_empty())?;
        Some(format!("allium-explore {} {}", env!("CARGO_PKG_VERSION"), allium_elab::record::sha256_hex(&bytes)))
    })
    .clone()
}

/// The part of a failed search's key that every input of the run fixes: the spec, every library,
/// the proof files, the engine's settings and the build. A SHA-256, never a short checksum: a key
/// that lets a search be skipped must not collide.
fn failed_key(src: &str, opts: &Options, engine: &allium_elab::engine::EngineSettings, build: &str) -> String {
    let mut text = String::from(src);
    for l in opts.imports.iter().flat_map(|i| &i.libraries) {
        text.push_str(&format!("\u{0}{}\u{0}{}\u{0}{}", l.name, l.version, l.text));
    }
    for l in &opts.libraries {
        text.push_str(&format!("\u{0}{:?}", l));
    }
    for p in &opts.proofs {
        text.push_str(&format!("\u{0}{}\u{0}{}", p.name, p.text));
    }
    text.push_str(&format!("\u{0}{engine:?}\u{0}{build}"));
    allium_elab::record::sha256_hex(text.as_bytes())
}

/// The budgets and caps a run's results were found within (night plan item 40, H9): the search's
/// caps, and each proof search's budgets with how many searches ran with them, so a result found
/// within a budget never reads as full coverage.
fn stated_budgets(scope: &Scope, budgets: &BTreeMap<String, u64>, reused: &BTreeMap<String, u64>) -> Vec<String> {
    let mut out = vec![format!(
        "the search: a memory budget of {} for each exploration and a time budget of {} s for the whole search{}",
        scope.memory_text(),
        scope.time_cap.as_secs_f64(),
        if scope.random_runs > 0 { format!("; {} random runs, each up to {} steps", scope.random_runs, scope.random_depth) } else { String::new() }
    )];
    for (b, n) in budgets {
        out.push(format!("proof search: {b} ({n} search{})", if *n == 1 { "" } else { "es" }));
    }
    for (b, n) in reused {
        out.push(format!("proof search taken from the failed-proofs file, as stored with it: {b} ({n} search{})", if *n == 1 { "" } else { "es" }));
    }
    out
}

/// A failed search's message, on one line of the file.
fn escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\n', "\\n").replace('\t', "\\t")
}

fn unescape(s: &str) -> String {
    let mut out = String::new();
    let mut cs = s.chars();
    while let Some(c) = cs.next() {
        if c == '\\' {
            match cs.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(x) => out.push(x),
                None => {}
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// The proof record a run reads and updates.
#[derive(Clone, Debug, Default)]
pub struct RecordOptions {
    /// The spec's file name, for the record's header (`PaymentIntakeOnLibrary.allium`).
    pub spec_name: String,
    /// The record as read; empty where there is none yet.
    pub text: String,
    /// `--accept-proofs`: where a recorded proof no longer replays, take the one automation finds.
    pub accept: bool,
    /// Run automation with every fact even where a recorded proof replays, and report any
    /// difference.
    pub recheck: bool,
}

/// The proof record as one run carries it from cell to cell.
struct RecordRun {
    entries: Vec<allium_elab::record::Entry>,
    notes: Vec<String>,
    changed: bool,
}

impl RecordRun {
    /// The record as read; one that cannot be read is regenerated, and the tool says so.
    fn read(opts: &Options, tool: &mut Vec<String>) -> RecordRun {
        let entries = match &opts.record {
            Some(r) => allium_elab::record::Book::parse(&r.text).unwrap_or_else(|m| {
                tool.push(format!("the proof record {}.proofs could not be read ({m}); it is regenerated", r.spec_name));
                Vec::new()
            }),
            None => Vec::new(),
        };
        RecordRun { entries, notes: Vec::new(), changed: false }
    }

    /// Hand the record to a cell's elaboration before it proves.
    fn enter(&self, opts: &Options, e: &mut Elaborated, tag: &str) {
        if let Some(r) = &opts.record {
            e.record = allium_elab::record::Book { enabled: true, accept: r.accept, recheck: r.recheck, entries: self.entries.clone(), cell: tag.to_string(), notes: Vec::new(), changed: false };
        }
    }

    /// Take the record back from a cell's elaboration after it proved.
    fn leave(&mut self, opts: &Options, e: &Elaborated) {
        if opts.record.is_some() {
            self.entries = e.record.entries.clone();
            self.changed |= e.record.changed;
            self.notes.extend(record_lines(&e.record.notes));
        }
    }
}

/// One cell of the design space: the provider chosen at each binding with alternatives, and an
/// alternative for each setting the deployment leaves open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub bindings: Vec<String>,
    pub alts: Vec<String>,
}

impl Cell {
    pub fn values(&self) -> Vec<String> {
        self.bindings.iter().chain(&self.alts).cloned().collect()
    }
}

#[derive(Clone, Debug)]
pub struct CellVerdict {
    pub cell: Cell,
    pub word: Word,
    pub bound: String,
    /// What the verdict depends on: provider guarantees a proof used, the providers' specs,
    /// the world, the proofs.
    pub depends_on: Vec<String>,
    /// Everything the verdict rests on (PRIN-11): placeholders its run, search or proof involves
    /// (read as no effect, never as code), the provider models it takes or covers, declared
    /// simplifications, conditions on givens, models left out, and the scope.
    pub rests_on: Vec<String>,
    /// For a proof that rests on something weaker (PRIN-11 as amended 2026-12-16): each such
    /// piece with its own strength, in words. Empty for a proof that rests on proofs alone.
    pub assuming: Vec<String>,
    /// Each assumption this verdict rests on, with the run that breaks the claim when the
    /// assumption is dropped (decided 2026-12-18, R1), or why none is shown.
    pub breaking: Vec<Breaking>,
    /// The guarantees of other components a proof used (through `by`): the verdict is no stronger
    /// than theirs in the same cell.
    pub uses: Vec<String>,
    /// For a failure: the environment's steps the run takes.
    pub fails_under: Vec<String>,
    /// What the proof side established for this cell.
    pub proof: String,
    /// What the search established for this cell.
    pub search: String,
    pub trace: Option<Trace>,
    pub exercised: Option<Trace>,
    /// How far a bounded response's count got in the deepest run explored, and its bound
    /// (decided 2026-12-19, Q8).
    pub reach: Option<(u64, u64)>,
    pub warnings: Vec<String>,
    /// For a cell with neither a proof nor a counterexample: what would raise confidence.
    pub to_raise: Option<ToRaise>,
    /// A violation found by a random run (`--random-runs`): a real run, but never a verdict
    /// within the scope.
    pub random: Option<Trace>,
    /// A violation partial-order reduction found in a run longer than the bound: a real run, but
    /// never a verdict within the scope.
    pub beyond: Option<Trace>,
    /// What the kernel-checked proof behind the verdict rests on that the kernel took without
    /// checking, each with why (`trusted_of`). Empty for a verdict with no proof.
    pub kernel_trusted: Vec<(String, TrustedAdmission)>,
    /// How the verdict entered (decided 2026-12-19, item 22): proved, explored or trusted;
    /// `None` where nothing was established (not claimed, not elaborated). Set once the verdicts
    /// are final ([`Ledger::record_entries`]).
    pub entered: Option<Entered>,
}

#[derive(Clone, Debug)]
pub struct ClaimEntry {
    /// `guarantee`, `provider guarantee`, `asserted`, or what the elaborator did with it.
    pub kind: String,
    /// For a guarantee of the component: the contract that publishes it, or none where it is
    /// private (in no contract the component satisfies; 2026-12-11).
    pub contract: Option<String>,
    /// A guarantee of a component that satisfies contracts, in none of them: private.
    pub private: bool,
    /// Whose claim it is, in words.
    pub owner: String,
    pub name: String,
    pub text: String,
    pub cells: Vec<CellVerdict>,
    /// For a claim with one verdict for the whole design (not elaborated).
    pub word: Option<Word>,
    pub lines: Vec<String>,
}

/// Whether, and how, a cell's claim was exercised (see [`Ledger::vacuity`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Vacuity {
    Exercised,
    /// Left out of the search (`--only`): nothing is said of whether it was triggered.
    NotSearched,
    Constant,
    Law(u64),
    Vacuous,
}

#[derive(Clone, Debug)]
pub struct StepLine {
    pub step: String,
    pub origin: String,
    /// Occurrences per cell; `None` where the design has no such step.
    pub fired: Vec<(Cell, Option<u64>)>,
}

/// Exit status: a claim fails (or a team's assertion about a provider is contradicted).
pub const EXIT_FAILS: u8 = 3;
/// Exit status: nothing fails, but a claim the run was asked to settle is unknown within the scope
/// or inconclusive, or the search was cut short.
pub const EXIT_UNSETTLED: u8 = 4;

/// A team's assertion about a provider, checked against the provider's own behaviour.
#[derive(Clone, Debug)]
pub struct ExtensionClaim {
    pub name: String,
    pub text: String,
    /// `Fails`: contradicted, with the run that shows it.
    pub word: Word,
    /// The provider's own guarantees that speak of the step that contradicts it.
    pub contradicts: Vec<String>,
    pub trace: Option<Trace>,
    pub search: String,
}

/// A component that extends a provider (`component TrustedCache extends VolatileStore`), and
/// what its assertions came to.
#[derive(Clone, Debug)]
pub struct ExtensionCheck {
    pub component: String,
    /// What it extends, in words: `VolatileStore (library store, version 1)`.
    pub extends: String,
    pub provider: String,
    pub claims: Vec<ExtensionClaim>,
    pub notes: Vec<String>,
    /// The scope the provider's model was explored within.
    pub scope: String,
}

#[derive(Clone, Debug)]
pub struct Ledger {
    pub component: String,
    /// The guarantees of contracts that a library's own component satisfies, where the spec holds
    /// an instance of it (decided 2026-12-20, E1). One that fails is the library's own check
    /// failing at use: the run leads with it.
    pub library_claims: Vec<allium_elab::compose::LibraryClaim>,
    pub scope: String,
    /// The scope as command-line options (`--size 2 --numbers 1 --steps 6`), and whether it is
    /// the default.
    pub scope_options: Vec<String>,
    pub scope_is_default: bool,
    /// Bindings with alternatives, each with its alternatives.
    pub bindings: Vec<(String, Vec<String>)>,
    /// Settings the deployment leaves open.
    pub settings: Vec<(String, Vec<String>)>,
    /// Settings the deployment fixes, in words.
    pub fixed: Vec<String>,
    /// Arguments a call leaves out that the language declares inferred (today only an `Order`),
    /// in words (S-12: no silent arguments).
    pub inferred: Vec<String>,
    /// Per design: the providers bound.
    pub providers: Vec<(String, Vec<String>)>,
    /// The claims in the table, in order.
    pub columns: Vec<String>,
    pub cells: Vec<Cell>,
    pub entries: Vec<ClaimEntry>,
    pub steps: Vec<StepLine>,
    pub findings: Vec<String>,
    pub assumed: Vec<String>,
    pub tool: Vec<String>,
    pub performance: Vec<String>,
    /// How the search ran, never what it found: threads, instances merged, the memo's hit rates.
    pub run_details: Vec<String>,
    /// Wall-clock time by phase: composing and elaborating, checking proofs, searching.
    pub timing: Vec<(&'static str, Duration)>,
    pub symmetry: String,
    /// What partial-order reduction and symmetry within instances did, in words.
    pub reductions: Vec<String>,
    /// Components that extend a provider, each checked on its own (2026-12-11).
    pub extensions: Vec<ExtensionCheck>,
    /// Where the scope came from: the spec's named scope or one derived from the spec, and what
    /// was derived (2026-12-11).
    pub scope_lines: Vec<String>,
    /// Givens whose type is built by filtering, with the candidates the search discarded.
    pub filtered: Vec<String>,
    /// The options the run was asked for with, where a scope or cell was named.
    pub asked: Option<String>,
    /// What this run found against the proof record (2026-12-12): new entries, replays,
    /// differences.
    pub record_notes: Vec<String>,
    /// The proof record to write, where this run added to it or replaced an entry.
    pub record_text: Option<String>,
    /// The failed proof searches to keep beside the spec (only this run's inputs' entries), where
    /// asked for.
    pub failed_proofs_text: Option<String>,
    /// Steps never taken in some cell, each with the claims it could affect (METHOD-6, RI-10):
    /// a provider's behaviour its model allows that no run shows, or a component's action or
    /// arm never taken.
    pub never_taken: Vec<String>,
    /// Inputs a receiver ignored (PRIN-10): where, and how often.
    pub ignored: Vec<String>,
    /// What the whole run rests on (2026-12-14: one list for the run, before the per-verdict
    /// detail): library versions run, failure domains, and what fails alone.
    pub run_rests_on: Vec<String>,
    /// Per design, that the assumptions can all hold together, shown by a world in which they do
    /// (decided 2026-12-18, cold review Q6; wording of the evening tail). Before any verdict.
    pub worlds: Vec<String>,
    /// Claims across two runs (2026-12-14): how the pairs were searched, per design.
    pub pairs: Vec<String>,
    /// Pairs of runs a claim's condition does not cover, and what happens in them (PRIN-11,
    /// "not promised"), rendered.
    pub not_promised: Vec<String>,
    /// The budgets and caps every result of the run was found within (night plan item 40, H9:
    /// every stored result states its budgets and caps), in words.
    pub budgets: Vec<String>,
    /// What the run took from outside itself, by why, each with the claims or obligations
    /// concerned (decided 2026-12-19, item 22). Empty for a clean run.
    pub trusted: Vec<String>,
    /// Proof-search results taken from the failed-proofs file this run, by obligation.
    pub reused: Vec<(String, TrustedAdmission)>,
}

struct ProofRun {
    source: String,
    fixed: Vec<(String, String)>,
    verdicts: Vec<ProofVerdict>,
}

struct Design {
    choice: Vec<(String, String)>,
    model: Model,
    runs: Vec<ProofRun>,
    /// Claims decided by computation in the kernel (2026-12-13).
    computed: Vec<allium_elab::computed::ComputedVerdict>,
    exploration: Exploration,
    e: Elaborated,
    /// Per claim, the instances its verdict can rest on ([`claim_cones`]).
    cones: HashMap<String, BTreeSet<String>>,
}

impl Design {
    fn label(&self) -> String {
        self.choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ")
    }

    fn composition(&self) -> Option<&Composition> {
        self.e.composition.as_ref()
    }
}

fn world_word(n: &str) -> String {
    if let Some(x) = n.strip_suffix(".decide") {
        format!("values of {x} can be told apart")
    } else if let Some(x) = n.strip_suffix(".opening") {
        format!("the opening value of {x}")
    } else if let Some(x) = n.strip_suffix(".where") {
        format!("the `where` of {x}")
    } else if let Some(x) = n.strip_suffix(".assumption") {
        format!("the assumption `{x}` (asserted, not proved)")
    } else if let Some(x) = n.strip_suffix(".identity") {
        format!("{x} as a business identity (by construction)")
    } else if let Some(x) = n.strip_suffix(".filter") {
        format!("the filter on the type of {x}")
    } else {
        n.to_string()
    }
}

/// An assumption a verdict rests on, re-checked without it (decided 2026-12-18, R1).
#[derive(Clone, Debug)]
pub struct Breaking {
    /// As the verdict's "rests on" words it.
    pub assumption: String,
    /// The run that breaks the claim without it, where one is found.
    pub run: Option<Trace>,
    /// The verdict without it, in words.
    pub without: String,
}

/// What a proof rests on that is weaker than a proof (PRIN-11 as amended 2026-12-16), each with
/// its own strength: the named assumptions and `where` conditions the kernel's proof used (its
/// axioms), and the model's placeholders, declared simplifications and narrowing assumptions
/// (listed in what the verdict rests on). The wording is provisional.
fn weaker_pieces(axioms: &[String], rests_on: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for n in axioms {
        if let Some(x) = n.strip_suffix(".assumption") {
            out.push(format!("the assumption `{x}` (asserted, not proved)"));
        } else if let Some(x) = n.strip_suffix(".where") {
            out.push(format!("the `where` of {x} (asserted, not proved)"));
        }
    }
    for r in rests_on {
        let piece = if r.starts_with("placeholder") {
            format!("{r} (read as no effect, not proved)")
        } else if let Some(x) = r.strip_prefix("declared simplification: ") {
            format!("the declared simplification {x} (declared, not proved)")
        } else if let Some(x) = r.strip_prefix("assumption: ") {
            format!("the narrowing {x}")
        } else if let Some(x) = r.strip_prefix("failure model (the default, stated): ") {
            // The default failure model is an assumption like any other (decided 2026-12-18, R1).
            format!("the failure model: {x} (stated, not proved)")
        } else if let Some(x) = r.strip_prefix("restart bound (opt-in): ") {
            format!("the restart bound: {x}")
        } else {
            continue;
        };
        if !out.contains(&piece) {
            out.push(piece);
        }
    }
    out
}

/// A proof's text where the proof rests on something weaker (PRIN-11 as amended): never "proved
/// for every size" unqualified.
fn assuming_proof(text: &str) -> String {
    match text.strip_prefix("proved for every size") {
        Some(rest) => format!("proved, assuming what the verdict lists, for every size{rest}"),
        None => text.to_string(),
    }
}

/// A proof's bound with what it assumes.
fn assuming_bound(bound: &str, assuming: &[String]) -> String {
    format!("{bound}, assuming {}", assuming.join("; "))
}

/// Contagion through guarantees (PRIN-11 as amended 2026-12-16): a proof that used another
/// component's guarantee is no stronger than that guarantee's verdict in the same cell. Repeated
/// until nothing changes, so a weakness reaches every proof that rests on it, however deep.
fn spread_weakness(entries: &mut [ClaimEntry]) {
    loop {
        let mut changes: Vec<(usize, usize, String)> = Vec::new();
        for (ei, e) in entries.iter().enumerate() {
            for (ci, v) in e.cells.iter().enumerate() {
                if !matches!(v.word, Word::Holds | Word::HoldsAssuming) {
                    continue;
                }
                for g in &v.uses {
                    let Some(w) = entries.iter().find(|x| &x.name == g).and_then(|x| x.cells.iter().find(|c| c.cell == v.cell)) else { continue };
                    let piece = match w.word {
                        Word::Holds | Word::ProvedComputed => continue,
                        Word::HoldsAssuming => format!("the guarantee `{g}`, itself proved assuming {}", w.assuming.join("; ")),
                        other => format!("the guarantee `{g}`, which is only {} ({})", other.text(), w.bound),
                    };
                    // Where guarantees use each other in a cycle, a piece comes back naming the
                    // claim itself; restating it would grow without end (found 2026-12-18).
                    let own = format!("`{}`", e.name);
                    if !v.assuming.contains(&piece) && !piece.contains(&own) {
                        changes.push((ei, ci, piece));
                    }
                }
            }
        }
        if changes.is_empty() {
            return;
        }
        for (ei, ci, piece) in changes {
            let v = &mut entries[ei].cells[ci];
            if v.assuming.contains(&piece) {
                continue;
            }
            if v.word == Word::Holds {
                v.word = Word::HoldsAssuming;
                v.bound = assuming_bound(&v.bound, std::slice::from_ref(&piece));
                v.proof = assuming_proof(&v.proof);
            } else {
                v.bound = format!("{}; {piece}", v.bound);
            }
            v.assuming.push(piece);
        }
    }
}

fn errors_text(errs: &[allium_elab::ElabError]) -> Vec<String> {
    errs.iter().map(|e| e.to_string()).collect()
}

/// Every assignment of the settings, as (setting, alternative) pairs, fixed ones at their value.
fn assignments(model: &Model) -> Vec<Vec<(String, String)>> {
    let mut out: Vec<Vec<(String, String)>> = vec![vec![]];
    for (i, (n, alts)) in model.settings.iter().enumerate() {
        let pinned = model.pinned.iter().chain(&model.restricted).find(|(j, _)| *j == i).map(|(_, k)| *k);
        let alts: Vec<&String> = alts.iter().filter(|(_, k)| pinned.is_none_or(|p| p == *k)).map(|(a, _)| a).collect();
        out = out
            .iter()
            .flat_map(|c| {
                alts.iter().map(move |a| {
                    let mut d = c.clone();
                    d.push((n.clone(), (*a).clone()));
                    d
                })
            })
            .collect();
    }
    out
}

fn run_proofs(e: &mut Elaborated, model: &Model, opts: &Options, tool: &mut Vec<String>, tag: &str, decided: &[String]) -> Vec<ProofRun> {
    // The claims the spec makes (the stronger claims the elaborator states for them are tried
    // inside each attempt, never reported as claims of their own), but those already decided by
    // computation.
    let gs: Vec<String> = e.guarantees.iter().map(|g| g.name.clone()).filter(|g| allium_elab::pending::strengthens(g).is_none() && !decided.contains(g)).collect();
    let mut runs = Vec::new();
    let mut attempts: Vec<(String, ProofFile)> = Vec::new();
    for p in &opts.proofs {
        match read_proof_file(&p.text) {
            Ok(f) => attempts.push((p.name.clone(), f)),
            Err(m) => tool.push(format!("proof file {}: {m}", p.name)),
        }
    }
    attempts.push(("the elaborator's search alone".into(), ProofFile { settings: vec![], lemmas: vec![], proofs: vec![] }));
    let payload_free = |a: &str| -> bool {
        model.settings.iter().flat_map(|(_, xs)| xs.iter()).any(|(n, k)| {
            n == a && matches!(&model.prog.entries[*k as usize], crate::exec::Entry::Ctor { nfields: 0, .. })
        })
    };
    let open_attempts = attempts.len();
    // An attempt for one choice of settings, for the claims made only where a condition on
    // settings holds (`ack-point = on-applied implies ...`): over every choice, the search reasons
    // by cases on a setting itself, so only such a condition needs the settings fixed.
    let conditional: Vec<String> = e.claims.iter().filter(|c| !c.assuming.is_empty()).map(|c| c.name.clone()).collect();
    for asg in assignments(model) {
        if asg.iter().all(|(_, a)| payload_free(a)) {
            attempts.push(("the elaborator's search alone".into(), ProofFile { settings: asg, lemmas: vec![], proofs: vec![] }));
        }
    }
    for (i, (source, file)) in attempts.into_iter().enumerate() {
        let fixed = file.settings.clone();
        // An attempt for one choice of settings is needed only for a claim no attempt over
        // every choice proved.
        let todo: Vec<&str> = gs
            .iter()
            .filter(|g| {
                i < open_attempts
                    || (conditional.contains(g)
                        && !runs.iter().any(|r: &ProofRun| r.fixed.is_empty() && r.verdicts.iter().any(|v| &v.guarantee == *g && v.checked.is_some())))
            })
            .map(String::as_str)
            .collect();
        if todo.is_empty() {
            continue;
        }
        match e.check_proofs(&file, &todo) {
            Ok(v) => runs.push(ProofRun { source, fixed, verdicts: v }),
            Err(m) => tool.push(format!("{source} ({tag}): the proofs could not be checked: {m}")),
        }
    }
    runs
}

fn matches_assignment(fixed: &[(String, String)], asg: &[(String, String)]) -> bool {
    fixed.iter().all(|kv| asg.contains(kv))
}

/// The library files that read, and for each that does not, why: it is reported, and its
/// providers are unavailable to the design (an error only if the design binds one of them).
/// A library file given directly whose `library NAME` line carries no version takes the version
/// its manifest beside it states (`allium.library`: `library NAME`, `version N`), where there is
/// one; so the ledger can say which version of a provider's model a verdict rests on.
///
/// Where the file's own `library` line writes a version (the earlier form) that differs from the
/// manifest beside it, the manifest's is the version run and printed (stop 9 of the close read
/// of specimen 04, 2026-12-14: the version printed must be the version run), and the run says so.
fn manifest_version(path: &str, spec: &mut Spec) -> Option<String> {
    let dir = std::path::Path::new(path).parent()?;
    let text = std::fs::read_to_string(dir.join("allium.library")).ok()?;
    let field = |k: &str| text.lines().find_map(|l| l.trim().strip_prefix(k).map(|v| v.trim().to_string()));
    let (Some(name), Some(version)) = (field("library "), field("version ").and_then(|v| v.parse::<u32>().ok())) else { return None };
    let mut said = None;
    for item in spec.items.iter_mut() {
        if let Item::Library(l) = item {
            if l.name.text == name && l.version != Some(version) {
                if let Some(written) = l.version {
                    said = Some(format!("library `{name}` ({path}) writes version {written} on its `library` line; its manifest says {version}, which is the version run and printed"));
                }
                l.version = Some(version);
            }
        }
    }
    said
}

fn parse_libraries(opts: &Options) -> (Vec<LibraryFile>, Vec<String>) {
    let mut libs = Vec::new();
    let mut errs = Vec::new();
    for l in &opts.libraries {
        match allium_surface::parse(&l.text) {
            Ok(mut spec) => {
                if let Some(m) = manifest_version(&l.name, &mut spec) {
                    errs.push(m);
                }
                libs.push(LibraryFile { path: l.name.clone(), spec })
            }
            Err(es) => errs.push(format!(
                "the library file {} could not be read, so its providers are unavailable: {}",
                l.name,
                es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; ")
            )),
        }
    }
    (libs, errs)
}

/// The type the elaborator infers for each quantified name written without one, read in the
/// core forms withdrawn on 2026-12-16: for the migration aid, which writes it (`Payment |>
/// all(p -> ...)`). Whatever elaborates is read; a design that does not is skipped. A tool, not
/// language.
pub fn inferred_binder_types(src: &str, opts: &Options) -> Vec<(String, u32, u32, String)> {
    allium_surface::parser::reading_old_core_forms(|| {
        allium_elab::inferring_binder_types(|| {
            let mut spec = allium_surface::parse_with_recovery(src).spec;
            let imported = crate::imports::resolve(&mut spec, opts.imports.as_ref()).unwrap_or_default();
            let (mut libs, _) = parse_libraries(opts);
            libs.extend(imported);
            allium_elab::instances_by_type(&mut spec, &libs);
            let composed = (needs_composition(&spec) || !libs.is_empty()).then(|| compose(&spec, &libs).ok()).flatten();
            match composed {
                Some(comps) => {
                    for c in &comps {
                        let _ = allium_elab::elaborate_composition(c);
                    }
                }
                None => {
                    let _ = allium_elab::elaborate(&spec);
                }
            }
        })
        .1
    })
}

fn needs_composition(spec: &Spec) -> bool {
    spec.items.iter().any(|i| match i {
        Item::Deploy(_) | Item::Reopen(_) => true,
        // A composition, deployed by a definition (2026-12-14).
        Item::Component(c) if c.members.iter().any(|m| matches!(m, Member::Instance(_))) => true,
        Item::Component(c) => c.members.iter().any(|m| matches!(m, Member::Requires(_))),
        _ => false,
    })
}

/// How a run's scope and cells are chosen (2026-12-11): a scope the spec names, a scope derived
/// from the spec, or the engine options in [`Options::scope`] as given; and, optionally, one cell
/// of the design space.
#[derive(Clone, Debug, Default)]
pub struct Request {
    /// `--scope NAME`: a scope the spec defines (`def quick = scope(...)`).
    pub scope: Option<String>,
    /// No scope named and no size or depth asked for: derive the scope from the spec.
    pub derive: bool,
    /// Sizes, numbers and depth asked for alongside a named scope, applied over it.
    pub overrides: Overrides,
    /// `--cell ledger-db=VolatileStore,ack-point=on-applied` (provisional spelling): only that cell.
    pub cell: Vec<(String, String)>,
    /// The options as given, for the ledger's "asked for with" line.
    pub asked: Vec<String>,
}

/// Engine options given alongside a named scope.
#[derive(Clone, Debug, Default)]
pub struct Overrides {
    pub default_size: Option<u32>,
    pub sizes: Vec<(String, u32)>,
    pub numbers: Option<u64>,
    pub steps: Option<u32>,
}

impl Overrides {
    fn apply(&self, s: &mut Scope) {
        if let Some(n) = self.default_size {
            s.default_size = n;
        }
        for (t, n) in &self.sizes {
            s.sizes.insert(t.clone(), *n);
        }
        if let Some(n) = self.numbers {
            s.numbers = n;
        }
        if let Some(n) = self.steps {
            s.steps = n;
        }
    }
}

/// Compose, elaborate, prove, explore and assemble the ledger, with the scope as given.
pub fn run(src: &str, opts: &Options) -> Result<Ledger, Vec<String>> {
    run_with(src, opts, &Request::default())
}

/// The scope a run used, and how it came about, for the ledger.
struct ScopeChoice {
    /// `scope `quick``, or none where the scope is the engine options as given.
    label: Option<String>,
    /// The ledger's lines on where the scope came from and what was derived.
    lines: Vec<String>,
    /// Bench types take this size where the scope does not name them.
    bench_default: Option<u32>,
    named: BTreeMap<String, u32>,
}

/// What every run starts from: the spec parsed, its libraries, every design elaborated with its
/// model (the cell asked for selected), notes for the ledger, and the time it took.
struct Front {
    spec: Spec,
    libs: Vec<LibraryFile>,
    tool: Vec<String>,
    /// Structural matches of plain data types relied on (C9), for what was noticed.
    structural: Vec<String>,
    elaborating: Duration,
    built: Vec<Built>,
}

/// Parse, compose and elaborate `src`, and read every design's model.
fn front(src: &str, opts: &Options, req: &Request) -> Result<Front, Vec<String>> {
    let t0 = Instant::now();
    let mut spec = allium_surface::parse(src).map_err(|errs| errs.iter().map(|e| e.to_string()).collect::<Vec<_>>())?;
    let imported = crate::imports::resolve(&mut spec, opts.imports.as_ref())?;
    let structural = crate::imports::take_structural_matches();
    let (mut libs, unread) = parse_libraries(opts);
    let has_libraries = !libs.is_empty() || !imported.is_empty() || !opts.libraries.is_empty();
    libs.extend(imported);
    allium_elab::instances_by_type(&mut spec, &libs);
    let mut elaborated: Vec<(Vec<(String, String)>, Elaborated)> = Vec::new();
    if needs_composition(&spec) || has_libraries {
        let comps = compose(&spec, &libs).map_err(|e| {
            let mut v = errors_text(&e);
            v.extend(unread.iter().map(|u| format!("note: {u}")));
            v
        })?;
        for c in &comps {
            let e = allium_elab::elaborate_composition(c).map_err(|errs| {
                errors_text(&errs).into_iter().map(|x| if c.choice_text().is_empty() { x } else { format!("{x} (with {})", c.choice_text()) }).collect::<Vec<_>>()
            })?;
            elaborated.push((c.choice.clone(), e));
        }
    } else {
        elaborated.push((Vec::new(), allium_elab::elaborate(&spec).map_err(|e| errors_text(&e))?));
    }
    let mut elaborating = t0.elapsed();
    // The models, every design's, before any search: the scope is checked against them.
    let mut built = Vec::new();
    for (choice, e) in elaborated {
        let t = Instant::now();
        let model = Model::new(&e).map_err(|m| vec![format!("the explorer cannot read the elaboration: {m}")])?;
        elaborating += t.elapsed();
        built.push((choice, e, model));
    }
    select_cell(&mut built, &req.cell)?;
    Ok(Front { spec, libs, tool: unread, structural, elaborating, built })
}

/// The model of the design `choice`, built again from the spec: for a thread of its own (a model
/// cannot be shared between threads; [`crate::explore::Helpers`]).
fn rebuild(src: &str, opts: &Options, req: &Request, choice: &[(String, String)]) -> Result<Model, String> {
    let f = front(src, opts, req).map_err(|e| e.join("; "))?;
    f.built.into_iter().find(|(c, _, _)| c == choice).map(|(_, _, m)| m).ok_or_else(|| "the design is missing".to_string())
}

/// [`run`], with the scope and cells chosen as `req` says.
pub fn run_with(src: &str, opts: &Options, req: &Request) -> Result<Ledger, Vec<String>> {
    run_with_engine(src, opts, req, &allium_elab::engine::EngineSettings::default())
}

/// [`run_with`], with the proof engine run as `engine` says (tracing it, for developers).
/// What the save hook runs (decided 2026-12-21, CLI2): parse, type check and elaborate the spec
/// with its libraries, and show that a world exists within the scope (an instance satisfying the
/// spec's assumptions), without proofs or a search. The text says what was done and how long it
/// took; an error is the same as a full run's.
pub fn elaborate_only(src: &str, opts: &Options, req: &Request) -> Result<String, Vec<String>> {
    let t0 = Instant::now();
    let Front { spec, libs, built, .. } = allium_elab::without_obligations(|| front(src, opts, req))?;
    let mut opts = opts.clone();
    choose_scope(&spec, &libs, &built[0].2, &mut opts.scope, req)?;
    let elaborated = t0.elapsed();
    let t1 = Instant::now();
    let mut lines = Vec::new();
    let mut errs = Vec::new();
    for (choice, _, model) in &built {
        let tag = if choice.is_empty() { String::new() } else { format!(" ({})", choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ")) };
        let mut mach = crate::exec::Machine::new(&model.prog, opts.scope.numbers);
        let (insts, census) = crate::instance::instances(model, &mut mach, &opts.scope);
        if !census.errors.is_empty() {
            errs.extend(census.errors.iter().map(|e| format!("cannot read the scope's instances{tag}: {e}")));
        } else if insts.is_empty() {
            errs.push(format!("the assumptions cannot all hold together{tag}: no world within the scope ({}) satisfies them", opts.scope.options().join(" ")));
        } else {
            lines.push(format!("a world exists{tag}: {} instance(s) within the scope satisfy the spec's assumptions; {} claim(s), {} step(s)", insts.len(), model.claims.len(), model.steps.len()));
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    lines.push(format!("elaborated in {} ms (parse, types, composition), the world shown in {} ms; no proof or search was run (`allium-explore SPEC` checks it)", elaborated.as_millis(), t1.elapsed().as_millis()));
    Ok(lines.join("\n") + "\n")
}

pub fn run_with_engine(src: &str, opts: &Options, req: &Request, engine: &allium_elab::engine::EngineSettings) -> Result<Ledger, Vec<String>> {
    let given = opts;
    let Front { spec, libs, mut tool, structural, elaborating, built } = front(src, opts, req)?;
    let mut opts = opts.clone();
    let choice = choose_scope(&spec, &libs, &built[0].2, &mut opts.scope, req)?;
    opts.scope.budget.check(&built.iter().map(|(_, _, m)| m).collect::<Vec<_>>()).map_err(|e| vec![e])?;
    let (mut proving, mut searching) = (Duration::ZERO, Duration::ZERO);
    let mut designs = Vec::new();
    // The proof record, carried from cell to cell.
    let mut record = RecordRun::read(&opts, &mut tool);
    let (mut failed_found, mut failed_hits): (Vec<(String, String, String)>, usize) = (Vec::new(), 0);
    let (mut budgets, mut reused_budgets): (BTreeMap<String, u64>, BTreeMap<String, u64>) = (BTreeMap::new(), BTreeMap::new());
    let mut reused: Vec<(String, TrustedAdmission)> = Vec::new();
    for (choice, mut e, model) in built {
        let tag = if choice.is_empty() { "as written".to_string() } else { choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ") };
        e.engine = engine.clone();
        record.enter(&opts, &mut e, &tag);
        if let (Some(text), Some(build)) = (&opts.failed_proofs, build_identity()) {
            let key = failed_key(src, given, engine, &build);
            // Each line: key, the budgets the search ran with, its message (H9). A line without
            // its budgets (written before 2026-12-19, item 40) is not read.
            let known = text
                .lines()
                .filter_map(|l| {
                    let mut f = l.splitn(3, '\t');
                    Some((f.next()?, f.next()?, f.next()?))
                })
                .filter(|(k, _, _)| k.starts_with(&key))
                .map(|(k, b, m)| (k.to_string(), (unescape(b), unescape(m))))
                .collect();
            e.failed = allium_elab::FailedProofs { enabled: true, key, known, ..Default::default() };
        }
        let t = Instant::now();
        // Claims decided by computation first (2026-12-13): the proof search is not run on them.
        let tc = Instant::now();
        let computed = e.compute_claims();
        let tc = tc.elapsed();
        let tr = Instant::now();
        // R1's re-check hunts for breaking runs only: no proofs.
        let targets = RECHECK_TARGETS.with(|x| x.borrow().clone());
        let runs = if targets.is_some() { Vec::new() } else { run_proofs(&mut e, &model, &opts, &mut tool, &tag, &computed.iter().map(|c| c.claim.clone()).collect::<Vec<_>>()) };
        if std::env::var("ALLIUM_TIMING").is_ok() {
            eprintln!("{tag}: computed {:?}, proof search {:?}", tc, tr.elapsed());
        }
        proving += t.elapsed();
        record.leave(&opts, &e);
        failed_found.extend(e.failed.found.drain(..));
        failed_hits += e.failed.hits;
        for (b, n) in &e.budgets {
            *budgets.entry(b.clone()).or_insert(0) += n;
        }
        for (b, n) in &e.failed.reused_budgets {
            *reused_budgets.entry(b.clone()).or_insert(0) += n;
        }
        reused.extend(e.failed.reused.drain(..));
        // The search runs in full where a proof covers a claim too (proof first, 2026-12-11): the
        // ledger shows both, and a violation of a proved claim is a soundness bug, reported.
        let t = Instant::now();
        // Helper threads rebuild this design's model from the spec as given, which takes about
        // what elaborating took.
        // The helpers build the same variant (R1's re-check drops an assumption while composing).
        let dropped_now = allium_elab::compose::system::current_dropped();
        // And in the surface this thread reads (a test reading a dated surface; 2026-12-19).
        let surface = allium_surface::parser::current_surface();
        let rebuild_choice = || allium_surface::parser::reading_surface_of(surface, || allium_elab::compose::system::with_dropped(dropped_now.clone(), || rebuild(src, given, req, &choice)));
        let helpers = crate::explore::Helpers { rebuild: &rebuild_choice, cost: elaborating };
        let exploration = match &targets {
            // R1's re-check: only the claims resting on the dropped assumption are searched, and
            // an exploration stops at their first violations where nothing needs the whole graph.
            Some(t) => {
                let wanted = |c: &crate::model::ClaimModel| t.contains(&c.name);
                let proved: crate::explore::Proved = search_everything(&model).into_iter().map(|(a, v)| (a, v.iter().zip(&model.claims).map(|(_, c)| !wanted(c)).collect())).collect();
                let mut scope = opts.scope.clone();
                // The re-checks share one deadline across every design (their cost stays practical).
                if let Some(end) = RECHECK_DEADLINE.with(|x| x.get()) {
                    scope.time_cap = end.saturating_duration_since(Instant::now()).max(Duration::from_millis(1));
                }
                scope.stop_when_found = model.live.is_empty()
                    && model.probs.is_empty()
                    && model.claims.iter().filter(|c| wanted(c)).all(|c| c.after.is_none() && c.pairs.is_empty() && !matches!(c.role, allium_elab::ClaimRole::Liveness | allium_elab::ClaimRole::TwoRun));
                crate::explore::explore_with(&model, &scope, &proved, Some(&helpers))
            }
            None => crate::explore::explore_with(&model, &opts.scope, &search_everything(&model), Some(&helpers)),
        };
        searching += t.elapsed();
        let cones = claim_cones(&model);
        designs.push(Design { choice, model, runs, computed, exploration, e, cones });
    }
    let worlds = worlds_exist(&designs, &opts.scope)?;
    let extensions = if allium_elab::compose::call::is_call_form(&spec) { check_extensions(&spec, &libs, &opts, &choice, &mut tool) } else { Vec::new() };
    let timing = vec![("composing and elaborating", elaborating), ("proving (the proof search, and the kernel checking every proof)", proving), ("searching", searching)];
    let filtered = filtered_types(&designs);
    let (mut run_rests_on, pairs, not_promised, pair_search) = run_lines(&designs);
    // Every library the spec reaches through its imports, with its version, and where a
    // manifest asks for another version of a library than the one run (cold review of 14, round 2).
    if let Some(line) = libraries_reached(&libs, opts.imports.as_ref()) {
        run_rests_on.retain(|l| !l.starts_with("library versions run: "));
        run_rests_on.insert(0, line);
    }
    let mut budget_lines: Vec<String> = Vec::new();
    for d in &designs {
        if let Some(line) = opts.scope.budget.resolve(&d.model).map(|b| opts.scope.budget.rests_on(&b)) {
            if !budget_lines.contains(&line) {
                budget_lines.push(line);
            }
        }
    }
    // The assumptions the verdicts may rest on that the ledger can drop (decided 2026-12-18, R1).
    let mut droppable: Vec<(String, allium_elab::compose::system::Dropped)> = Vec::new();
    for d in &designs {
        for x in d.composition().map(|c| c.basis.droppable.clone()).unwrap_or_default() {
            if !droppable.contains(&x) {
                droppable.push(x);
            }
        }
    }
    let mut view_owners: Vec<(String, String)> = Vec::new();
    for d in &designs {
        for x in d.composition().map(|c| c.basis.view_owners.clone()).unwrap_or_default() {
            if !view_owners.contains(&x) {
                view_owners.push(x);
            }
        }
    }
    let mut ledger = assemble(designs, &opts, tool, timing, choice.label.as_deref());
    for e in ledger.entries.iter_mut() {
        let owner_contract = e.owner.strip_prefix("contract `").and_then(|x| x.split('`').next()).map(str::to_string);
        let Some(k) = e.contract.clone().or(owner_contract) else { continue };
        for (c, line) in &view_owners {
            if c == &k && !e.lines.contains(line) {
                e.lines.push(line.clone());
            }
        }
    }
    ledger.run_rests_on = run_rests_on;
    ledger.worlds = worlds;
    // A budget narrows every search: the whole run rests on it, and so does every verdict the
    // search gives that is not a failure (a run found within the budget is a run of the system;
    // [`crate::budget`]). Proofs and exact probabilities are not searches, and the budget does
    // not touch them.
    for line in budget_lines {
        for e in ledger.entries.iter_mut() {
            for v in e.cells.iter_mut() {
                if v.word.bounded_by_search() && !v.rests_on.contains(&line) {
                    v.rests_on.push(line.clone());
                }
            }
        }
        ledger.run_rests_on.push(line);
    }
    ledger.pairs = pairs;
    ledger.not_promised = not_promised;
    // A two-run claim's verdict is the search of pairs, and says so (PRIN-11).
    for e in ledger.entries.iter_mut() {
        let Some((_, line)) = pair_search.iter().find(|(n, _)| n == &e.name) else { continue };
        for v in e.cells.iter_mut() {
            v.search = format!("{} (checked on pairs of runs: self-composition, PRIN-13)", line);
            v.rests_on.push("a claim across two runs, checked on pairs of runs within the scope (each run up to the depth), in one instance and one choice of settings, without symmetry; no proof across runs is built".into());
        }
    }
    ledger.extensions = extensions;
    ledger.findings.extend(unused_givens(&spec));
    ledger.findings.extend(structural);
    ledger.scope_lines = choice.lines;
    ledger.filtered = filtered;
    if !req.asked.is_empty() {
        ledger.asked = Some(req.asked.join(" "));
    }
    if let Some(r) = &opts.record {
        ledger.record_notes = record.notes;
        if record.changed {
            let book = allium_elab::record::Book { entries: record.entries, ..Default::default() };
            ledger.record_text = Some(book.text(&r.spec_name));
        }
    }
    if opts.failed_proofs.is_some() {
        let mut lines: Vec<String> = failed_found.iter().map(|(k, b, m)| format!("{k}\t{}\t{}", escape(b), escape(m))).collect();
        lines.sort();
        lines.dedup();
        ledger.failed_proofs_text = Some(lines.join("\n") + "\n");
        if failed_hits > 0 {
            ledger.performance.push(format!("{failed_hits} proof search(es) not run again: each found nothing before on exactly these inputs (the spec, its libraries, the proof files, the engine and the program unchanged), and its open obligation is reported as it was"));
        }
    }
    // Claims the search left out (`--only`): a search verdict says so instead of reading as searched.
    if let Some(only) = &given.scope.only {
        for e in ledger.entries.iter_mut().filter(|e| !only.contains(&e.name)) {
            for v in e.cells.iter_mut() {
                if matches!(v.word, Word::NoViolationWithin | Word::Vacuous | Word::UnknownWithin) {
                    v.word = Word::UnknownWithin;
                    v.search = format!("not searched in this run: `--only` named {}", allium_elab::system::and_list(&only.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>()));
                    v.exercised = None;
                    v.reach = None;
                }
            }
        }
    }
    if !droppable.is_empty() && !given.no_recheck && !RECHECKING.with(|x| x.get()) {
        let t = Instant::now();
        recheck_without_assumptions(&mut ledger, &droppable, src, given, req, engine, searching);
        ledger.limits_hit();
        ledger.timing.push(("re-checking each claim without each assumption it rests on (R1)", t.elapsed()));
    }
    ledger.reused = reused;
    ledger.budgets = stated_budgets(&opts.scope, &budgets, &reused_budgets);
    ledger.record_entries();
    Ok(ledger)
}

thread_local! {
    /// Set while a claim is re-checked without an assumption, so the re-check does not re-check.
    static RECHECKING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The claims a re-check searches (those resting on the dropped assumption).
    static RECHECK_TARGETS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    /// When the re-check of one assumption must end, across every design it searches.
    static RECHECK_DEADLINE: std::cell::Cell<Option<Instant>> = const { std::cell::Cell::new(None) };
}

/// Is the named assumption about givens nothing run reads (the cold review of 14:
/// `mumbai-is-in-india` was shown as something the run rests on, while `territory`, `mumbai` and
/// `overseas` were read by nothing)? Then no verdict can rest on it.
fn unread_assumption(d: &Design, name: &str) -> bool {
    let Some(c) = d.composition() else { return false };
    let unread = &d.exploration.run.unread;
    for item in &c.flat.items {
        let Item::Component(k) = item else { continue };
        for m in &k.members {
            let Member::Given(g) = m else { continue };
            if g.name.text != name || g.result.name.text != allium_elab::compose::ASSUMPTION {
                continue;
            }
            let Some(f) = &g.fact else { return false };
            let givens: BTreeSet<String> = k.members.iter().filter_map(|m| if let Member::Given(x) = m { Some(x.name.text.clone()) } else { None }).collect();
            let mentioned: Vec<String> = allium_elab::compose::names_of(f).into_iter().filter(|n| givens.contains(n)).collect();
            return !mentioned.is_empty() && mentioned.iter().all(|n| unread.contains(n));
        }
    }
    false
}

/// A proof that was not found, said plainly (the cold review of 14: leftover goals printed in the
/// prover's own terms read as counterexamples): which steps could not be shown to keep the claim,
/// that this is no counterexample, and then the goals themselves in the spec's names (`s.` and `$`
/// dropped, a fresh variable `p'21` as `p`), marked as the prover's residue.
fn plain_proof(text: &str) -> Vec<String> {
    let Some(rest) = text.strip_prefix("not proved: ") else { return vec![text.to_string()] };
    let Some((head, body)) = rest.split_once(" open with the elaborator's search alone: ") else { return vec![text.to_string()] };
    let mut steps: Vec<String> = Vec::new();
    for marker in ["action `", "environment step `"] {
        let mut at = 0;
        while let Some(i) = body[at..].find(marker) {
            let start = at + i + marker.len();
            let Some(j) = body[start..].find('`') else { break };
            let step = &body[start..start + j];
            if body[start + j..].starts_with("` preserves") && !steps.iter().any(|x| x == step) {
                steps.push(step.to_string());
            }
            at = start + j;
        }
    }
    if steps.is_empty() {
        return vec![text.to_string()];
    }
    let shown: Vec<String> = steps.iter().take(4).map(|x| format!("`{x}`")).collect();
    let more = if steps.len() > 4 { format!(" and {} more", steps.len() - 4) } else { String::new() };
    vec![
        format!(
            "not proved ({head}): no proof was found that {}{more} keep the claim. This is not a counterexample: a violating run, if any, is what the search reports",
            allium_elab::system::and_list(&shown)
        ),
        spec_names(body),
    ]
}

/// The prover's terms in the spec's names: `s.india.stored` as `india.stored`, `$ready` as
/// `ready`, `p'21` as `p`, `any-b` as `contains`.
fn spec_names(t: &str) -> String {
    let t = t.replace("any-b(", "contains(").replace('$', "");
    let cs: Vec<char> = t.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < cs.len() {
        let prev_word = i > 0 && (cs[i - 1].is_alphanumeric() || matches!(cs[i - 1], '-' | '.' | '_' | '\''));
        if !prev_word && cs[i] == 's' && cs.get(i + 1) == Some(&'.') && cs.get(i + 2).is_some_and(|c| c.is_ascii_lowercase()) {
            i += 2;
            continue;
        }
        if cs[i] == '\'' && i > 0 && cs[i - 1].is_alphabetic() && cs.get(i + 1).is_some_and(|c| c.is_ascii_digit()) {
            i += 1;
            while cs.get(i).is_some_and(|c| c.is_ascii_digit()) {
                i += 1;
            }
            continue;
        }
        out.push(cs[i]);
        i += 1;
    }
    out
}

/// Every check first shows a world exists (decided 2026-12-18, cold review Q6; Alloy's `run`
/// before `check`, Event-B's axiom feasibility): one instance within the scope in which every
/// assumption, given and filter holds, shown as the start of a run. None is an error, not a pass:
/// every verdict would hold of nothing. A re-check without an assumption (R1) only widens what is
/// allowed, and does not repeat the check.
fn worlds_exist(designs: &[Design], scope: &Scope) -> Result<Vec<String>, Vec<String>> {
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for d in designs {
        let tag = if d.choice.is_empty() { String::new() } else { format!(" ({})", d.label()) };
        let conditions: Vec<String> = d.model.refinements.iter().map(|r| crate::scopes::refinement_words(&r.name)).collect();
        let held = if conditions.is_empty() { "the givens, with nothing assumed of them".to_string() } else { allium_elab::system::and_list(&conditions) };
        let idle: Vec<String> = d.model.refinements.iter().filter_map(|r| r.name.strip_suffix(".assumption")).filter(|n| unread_assumption(d, n)).map(|n| format!("`{n}`")).collect();
        let idle = if idle.is_empty() { String::new() } else { format!(". {} constrain only givens nothing run reads, so no verdict rests on them", allium_elab::system::and_list(&idle)) };
        match &d.exploration.example {
            Some(w) => out.push(format!(
                "the assumptions can all hold together{tag}: {held}, shown by the start of a run in {}{idle}",
                if w.is_empty() { "the one world within the scope".to_string() } else { format!("the world {w}") }
            )),
            None if d.exploration.census.errors.is_empty() && !RECHECKING.with(|x| x.get()) => {
                let refused: Vec<String> = d.exploration.census.refused.iter().map(|(r, n)| format!("{} discards {n}", crate::scopes::refinement_words(r))).collect();
                errs.push(format!(
                    "the assumptions cannot all hold together{tag}: no world within the scope ({}) satisfies {held}{}. Every verdict would hold of nothing, so none is given (decided 2026-12-18: every check first shows a world exists). Widen the scope, or correct what the spec assumes",
                    scope.options().join(" "),
                    if refused.is_empty() { String::new() } else { format!(" (candidates discarded: {})", refused.join(", ")) }
                ));
            }
            None => {}
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// Givens nothing reads, and assumptions only about them (cold review R11: declarations that
/// look load-bearing and are not used). A given is read where its name appears anywhere in the
/// spec other than its own declaration and the named assumptions; an assumption whose givens are
/// all unread constrains nothing a verdict depends on. Said, not refused.
fn unused_givens(spec: &Spec) -> Vec<String> {
    use allium_surface::ast::ClaimKind;
    let words = |text: &str| -> BTreeSet<String> {
        text.split(|c: char| !(c.is_alphanumeric() || c == '-' || c == '_')).filter(|w| !w.is_empty()).map(str::to_string).collect()
    };
    let givens: Vec<String> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Member(Member::Given(g)) if g.fact.is_none() => Some(g.name.text.clone()),
            _ => None,
        })
        .collect();
    let assumption = |i: &Item| matches!(i, Item::Member(Member::Claim(k)) if k.kind == ClaimKind::Asserts);
    let mut out = Vec::new();
    let mut unread: BTreeSet<String> = BTreeSet::new();
    for g in &givens {
        let rest = Spec {
            items: spec.items.iter().filter(|i| !assumption(i) && !matches!(i, Item::Member(Member::Given(x)) if &x.name.text == g)).cloned().collect(),
            surface: spec.surface,
        };
        if !words(&allium_surface::printer::print(&rest)).contains(g) {
            unread.insert(g.clone());
            out.push(format!("given `{g}` is declared and read by nothing: no claim, step, definition or other given uses it (cold review R11)"));
        }
    }
    for i in &spec.items {
        let Item::Member(Member::Claim(k)) = i else { continue };
        if k.kind != ClaimKind::Asserts {
            continue;
        }
        let Some(body) = &k.body else { continue };
        let mentioned: Vec<String> = givens.iter().filter(|g| words(&allium_surface::printer::expr(body)).contains(*g)).cloned().collect();
        if !mentioned.is_empty() && mentioned.iter().all(|g| unread.contains(g)) {
            out.push(format!(
                "assumption `{}` is only about {}, which nothing else reads: it constrains nothing a verdict depends on (cold review R11)",
                k.name.text,
                allium_elab::system::and_list(&mentioned.iter().map(|g| format!("`{g}`")).collect::<Vec<_>>())
            ));
        }
    }
    out
}

/// The assumption a re-check drops, in a few words, for "without ...".
fn dropped_words(d: &allium_elab::compose::system::Dropped) -> String {
    use allium_elab::compose::system::Dropped;
    match d {
        Dropped::Together(h) => format!("the failure model's \"together\" on `{h}` (each member may also stop on its own)"),
        Dropped::RestartBound(m) => format!("the restart bound of `{m}` (restarting takes an unknown time, possibly for ever)"),
        Dropped::Narrowing(b, k) => format!("the assertion `{k}` about `{b}`"),
    }
}

/// Assumptions shown with what breaks them (decided 2026-12-18, R1). For each assumption the
/// verdicts rest on, the spec is checked again without it, and each verdict that rests on it
/// gains the run that breaks the claim there. Where the claim holds without it, a search verdict
/// does not list it; a proof keeps it (the proof was not redone without it) and says so.
fn recheck_without_assumptions(ledger: &mut Ledger, droppable: &[(String, allium_elab::compose::system::Dropped)], src: &str, opts: &Options, req: &Request, engine: &allium_elab::engine::EngineSettings, searching: Duration) {
    use allium_elab::compose::system::with_dropped;
    let mut lines: Vec<String> = Vec::new();
    // The cost stays practical (decided 2026-12-18): the re-checks together take about what the
    // search itself took (at least 2 s); a re-check beyond that is not made, and the report says so.
    let budget = opts.scope.recheck_time.unwrap_or_else(|| searching.max(Duration::from_secs(2)));
    let started = Instant::now();
    for (text, d) in droppable {
        let rests = ledger.entries.iter().flat_map(|e| &e.cells).any(|v| v.rests_on.contains(text));
        if !rests {
            continue;
        }
        let words = dropped_words(d);
        let spent = started.elapsed();
        if spent >= budget {
            let why = match opts.scope.recheck_time {
                Some(_) => format!("not made: too costly (the re-checks are limited to {:.1} s by `--recheck-time`)", budget.as_secs_f64()),
                None => format!("not made: too costly (the re-checks are limited to the time the search itself took, {:.1} s; `--recheck-time SECS` gives them more)", budget.as_secs_f64()),
            };
            for v in ledger.entries.iter_mut().flat_map(|e| e.cells.iter_mut()) {
                if v.rests_on.contains(text) && !matches!(v.word, Word::Fails | Word::FailsLoop | Word::Refuted) {
                    v.breaking.push(Breaking { assumption: words.clone(), run: None, without: why.clone() });
                }
            }
            lines.push(format!("without {words}: {why}"));
            continue;
        }
        let mut capped = opts.clone();
        let cap = capped.scope.time_cap.min(budget - spent);
        capped.scope.time_cap = cap;
        let targets: Vec<String> = ledger.entries.iter().filter(|e| e.cells.iter().any(|v| v.rests_on.contains(text) && !matches!(v.word, Word::Fails | Word::FailsLoop | Word::Refuted))).map(|e| e.name.clone()).collect();
        RECHECKING.with(|x| x.set(true));
        RECHECK_TARGETS.with(|x| *x.borrow_mut() = Some(targets));
        RECHECK_DEADLINE.with(|x| x.set(Some(Instant::now() + cap)));
        let t_variant = Instant::now();
        let variant = with_dropped(Some(d.clone()), || run_with_engine(src, &capped, req, engine));
        if std::env::var("ALLIUM_TIMING").is_ok() {
            eprintln!("R1 without {words}: {:.2} s (cap {:.2} s){}", t_variant.elapsed().as_secs_f64(), cap.as_secs_f64(), variant.as_ref().map(|v| format!("; {}", v.timing.iter().map(|(p, t)| format!("{p} {:.2}", t.as_secs_f64())).collect::<Vec<_>>().join(", "))).unwrap_or_default());
        }
        RECHECK_DEADLINE.with(|x| x.set(None));
        RECHECK_TARGETS.with(|x| *x.borrow_mut() = None);
        RECHECKING.with(|x| x.set(false));
        let variant = match variant {
            Ok(v) => v,
            Err(errs) => {
                lines.push(format!("without {words}: not re-checked: {}", errs.join("; ")));
                continue;
            }
        };
        let mut broken = 0usize;
        let mut unsettled = 0usize;
        for e in ledger.entries.iter_mut() {
            let ve = variant.entries.iter().find(|x| x.name == e.name);
            for v in e.cells.iter_mut() {
                if !v.rests_on.contains(text) || matches!(v.word, Word::Fails | Word::FailsLoop | Word::Refuted) {
                    continue;
                }
                let w = ve.and_then(|x| x.cells.iter().find(|c| c.cell == v.cell));
                let proof = matches!(v.word, Word::Holds | Word::HoldsAssuming | Word::ProvedComputed);
                match w {
                    Some(w) if matches!(w.word, Word::Fails | Word::FailsLoop) && w.trace.is_some() => {
                        broken += 1;
                        v.breaking.push(Breaking { assumption: words.clone(), run: w.trace.clone(), without: format!("{}, with this run", w.word.text()) });
                        if !proof {
                            let piece = format!("{words} (an assumption; a run without it breaks the claim)");
                            if !v.assuming.contains(&piece) {
                                v.assuming.push(piece);
                            }
                        }
                    }
                    Some(w) if !matches!(w.word, Word::NoViolationWithin | Word::Holds | Word::HoldsAssuming | Word::ProvedComputed) => {
                        // Not settled without it (the search was cut short): it stays listed.
                        unsettled += 1;
                        v.breaking.push(Breaking { assumption: words.clone(), run: None, without: format!("no breaking run found within the re-check's limits ({:.1} s, the scope's memory budget): {}; not settled, so it stays listed", cap.as_secs_f64(), w.word.text()) });
                    }
                    Some(w) if proof => {
                        v.breaking.push(Breaking { assumption: words.clone(), run: None, without: format!("{} (the search, in the same scope): no run breaks the claim without it, but the proof was not redone without it, so it stays listed", w.word.text()) });
                    }
                    Some(w) => {
                        // It holds without it: not an assumption of this claim (R1).
                        v.rests_on.retain(|r| r != text);
                        v.breaking.push(Breaking { assumption: words.clone(), run: None, without: format!("{} (the same scope): unused by this claim, so it is not listed", w.word.text()) });
                    }
                    None => {
                        v.breaking.push(Breaking { assumption: words.clone(), run: None, without: "the claim is not checked in this cell without it".into() });
                    }
                }
            }
        }
        // The summary agrees with the claims' own lines (the cold review of 14): a re-check cut
        // short settles nothing, and says so.
        lines.push(match (broken, unsettled) {
            (b, 0) => format!("without {words}: re-checked; {b} verdict(s) broken by a run"),
            (0, u) => format!("without {words}: re-checked but not settled: cut short for {u} verdict(s), none broken by a run within its limits ({:.1} s)", cap.as_secs_f64()),
            (b, u) => format!("without {words}: re-checked; {b} verdict(s) broken by a run, {u} not settled (cut short at {:.1} s)", cap.as_secs_f64()),
        });
    }
    if !lines.is_empty() {
        ledger.run_rests_on.push(format!(
            "assumptions re-checked without each (decided 2026-12-18, R1): {}. Not dropped: the fail-stop default's \"cleanly\" and \"no gray failure, no fail-slow, no pauses\" (no finer failure model is given to check against; a pause of a component, or its slowness, is already among the runs of a search, as any component may wait), and perfect queues (core queues never lose or change a message: decided 2026-12-17)",
            lines.join("; ")
        ));
    }
}

/// What proving gave in one design, without the search: for the proof engine's regression corpus
/// and measurements (allium-rnd frontier/increments/proof-engine-architecture.md, section 4).
pub struct ProvedDesign {
    /// The design, as the ledger names it (`ledger-db = TransactionalStore, out = payments-out`).
    pub tag: String,
    /// The elaboration, its kernel environment holding every proof that was checked.
    pub e: Elaborated,
    /// The claims decided by computation.
    pub computed: Vec<allium_elab::computed::ComputedVerdict>,
    /// Each attempt (a proof file, or the search alone over every choice of settings or one).
    pub runs: Vec<ProvedRun>,
    /// What the tool reported while proving.
    pub tool: Vec<String>,
}

/// One attempt at a design's claims: where its proofs came from, the settings it fixed, and its
/// verdicts.
pub struct ProvedRun {
    pub source: String,
    pub fixed: Vec<(String, String)>,
    pub verdicts: Vec<ProofVerdict>,
}

/// Compose, elaborate and prove, as [`run_with`] does, without the search: every design's
/// proofs, with the proof engine run as `engine` says. No proof record is read or written.
pub fn prove_only(src: &str, opts: &Options, req: &Request, engine: &allium_elab::engine::EngineSettings) -> Result<Vec<ProvedDesign>, Vec<String>> {
    let Front { mut tool, built, .. } = front(src, opts, req)?;
    let mut record = RecordRun::read(opts, &mut tool);
    let mut out = Vec::new();
    for (choice, mut e, model) in built {
        let tag = if choice.is_empty() { "as written".to_string() } else { choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ") };
        e.engine = engine.clone();
        record.enter(opts, &mut e, &tag);
        let computed = e.compute_claims();
        let decided: Vec<String> = computed.iter().map(|c| c.claim.clone()).collect();
        let mut notes = Vec::new();
        let runs = run_proofs(&mut e, &model, opts, &mut notes, &tag, &decided);
        record.leave(opts, &e);
        tool.extend(notes);
        let runs = runs.into_iter().map(|r| ProvedRun { source: r.source, fixed: r.fixed, verdicts: r.verdicts }).collect();
        out.push(ProvedDesign { tag, e, computed, runs, tool: std::mem::take(&mut tool) });
    }
    Ok(out)
}

/// A design before its search: the choice of alternatives, its elaboration and its model.
type Built = (Vec<(String, String)>, Elaborated, Model);

/// A setting left open, by its index: its name and alternatives.
type OpenSetting<'m> = (usize, &'m (String, Vec<(String, u32)>));

/// One group of the ledger's claims: its heading, the kind of claim, and which entries it holds.
type ClaimGroup<'a> = (String, &'static str, Box<dyn Fn(&ClaimEntry) -> bool + 'a>);

/// `--cell`: keep only the designs with the bindings asked for, and restrict each setting asked
/// for to its one alternative. Anything not on an axis of the design space is an error.
fn select_cell(built: &mut Vec<Built>, cell: &[(String, String)]) -> Result<(), Vec<String>> {
    if cell.is_empty() {
        return Ok(());
    }
    let mut errors = Vec::new();
    let mut axes: Vec<(String, Vec<String>)> = Vec::new();
    for (choice, _, _) in built.iter() {
        for (b, p) in choice {
            match axes.iter_mut().find(|(n, _)| n == b) {
                Some((_, ps)) if !ps.contains(p) => ps.push(p.clone()),
                Some(_) => {}
                None => axes.push((b.clone(), vec![p.clone()])),
            }
        }
    }
    let m0 = &built[0].2;
    let open: Vec<OpenSetting> = m0.settings.iter().enumerate().filter(|(i, _)| !m0.pinned.iter().any(|(j, _)| j == i)).collect();
    let mut bindings = Vec::new();
    let mut settings = Vec::new();
    for (k, v) in cell {
        if let Some((_, alts)) = axes.iter().find(|(n, _)| n == k) {
            if alts.contains(v) {
                bindings.push((k.clone(), v.clone()));
            } else {
                errors.push(format!("--cell: `{k}` has no alternative `{v}` (its alternatives are {})", alts.join(", ")));
            }
        } else if let Some((i, (_, alts))) = open.iter().find(|(_, (n, _))| n == k) {
            if alts.iter().any(|(a, _)| a == v) {
                settings.push((*i, v.clone()));
            } else {
                errors.push(format!("--cell: `{k}` has no alternative `{v}` (its alternatives are {})", alts.iter().map(|(a, _)| a.as_str()).collect::<Vec<_>>().join(", ")));
            }
        } else {
            let names: Vec<String> = axes.iter().map(|(n, _)| n.clone()).chain(open.iter().map(|(_, (n, _))| n.clone())).collect();
            errors.push(format!("--cell: `{k}` is not an axis of the design space (its axes are {})", names.join(", ")));
        }
    }
    let missing: Vec<String> = axes.iter().map(|(n, _)| n.clone()).chain(open.iter().map(|(_, (n, _))| n.clone())).filter(|n| !cell.iter().any(|(k, _)| k == n)).collect();
    if !missing.is_empty() && errors.is_empty() {
        errors.push(format!("--cell names one cell: give a value for every axis; missing {}", missing.join(", ")));
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    built.retain(|(choice, _, _)| bindings.iter().all(|(k, v)| choice.iter().any(|(b, p)| b == k && p == v)));
    for (_, _, m) in built.iter_mut() {
        for (i, v) in &settings {
            if let Some((_, k)) = m.settings[*i].1.iter().find(|(a, _)| a == v) {
                m.restricted.push((*i, *k));
            }
        }
    }
    Ok(())
}

/// The run's scope: the spec's named scope, checked against its types with the sizes it leaves
/// out derived; a scope derived from the spec; or the engine options as given.
fn choose_scope(spec: &Spec, libs: &[LibraryFile], m: &Model, scope: &mut Scope, req: &Request) -> Result<ScopeChoice, Vec<String>> {
    let names = crate::scopes::names(spec);
    // Every `@[budget ...]` is read, whichever run is asked for: a mistake in one is reported.
    crate::scopes::attribute_budget(spec, "").map_err(|m| vec![m])?;
    let defined = if names.is_empty() { "the spec defines no scope".to_string() } else { format!("the spec defines {}", names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")) };
    if let Some(name) = &req.scope {
        // A run the `@[check ...]` attributes name (2026-12-14).
        // The budget the attributes give the run, with what the caller asked for over it.
        let budget = crate::scopes::attribute_budget(spec, name).map_err(|m| vec![m])?.with(&scope.budget);
        if let Some(r) = crate::scopes::attribute_scope(spec, name) {
            let (v, numbers, read) = r.map_err(|m| vec![m])?;
            let mut known: Vec<String> = m.carriers.iter().map(|c| c.name.clone()).collect();
            known.extend(bench_types(spec, libs));
            let what = format!("run `{name}`");
            crate::scopes::check_types(spec, &v.sizes, &known, &what)?;
            let r = crate::scopes::resolve(m, scope, &v.sizes, v.depth, &what)?;
            *scope = r.scope;
            if let Some(n) = numbers {
                scope.numbers = n;
            }
            scope.budget = budget;
            req.overrides.apply(scope);
            let mut lines = vec![format!("{what} is read from the spec's `@[check ...]` attributes (provisional reading, 2026-12-14): {}", read.join(", "))];
            lines.push(if r.derived.is_empty() {
                format!("the types they leave out take 1 each, which the spec's conditions admit; numbers up to {}", scope.numbers)
            } else {
                format!("the types they leave out take 1 each, except {} (derived: the least sizes the spec's conditions admit); numbers up to {}", r.derived.join("; "), scope.numbers)
            });
            return Ok(ScopeChoice { label: Some(what), lines, bench_default: Some(2), named: v.sizes });
        }
        let v = crate::scopes::evaluate(spec, name).map_err(|m| vec![m])?;
        let mut known: Vec<String> = m.carriers.iter().map(|c| c.name.clone()).collect();
        known.extend(bench_types(spec, libs));
        let what = format!("scope `{name}`");
        crate::scopes::check_types(spec, &v.sizes, &known, &what)?;
        let r = crate::scopes::resolve(m, scope, &v.sizes, v.depth, &what)?;
        *scope = r.scope;
        scope.budget = budget;
        // Sizes for the extensions' checks, which only they have.
        for (t, n) in &v.sizes {
            scope.sizes.insert(t.clone(), *n);
        }
        req.overrides.apply(scope);
        let mut lines = vec![format!("{what} is the spec's `def {name} = {}`", crate::scopes::written(&v))];
        lines.push(if r.derived.is_empty() {
            "the types it leaves out take 1 each, which the spec's conditions admit".to_string()
        } else {
            format!("the types it leaves out take 1 each, except {} (derived: the least sizes the spec's conditions admit)", r.derived.join("; "))
        });
        return Ok(ScopeChoice { label: Some(what), lines, bench_default: Some(2), named: v.sizes });
    }
    if req.derive {
        let d = Scope::default();
        let r = crate::scopes::resolve(m, scope, &BTreeMap::new(), d.steps, "the scope derived from the spec")?;
        *scope = r.scope;
        let mut lines = vec![format!("no scope was named, so it is derived from the spec ({defined}; `--scope NAME` runs one)")];
        lines.push(if r.derived.is_empty() {
            format!("derived: 1 of each open type, which the spec's conditions admit; numbers up to {}; runs up to {} steps (the tool's default depth)", scope.numbers, scope.steps)
        } else {
            format!(
                "derived: 1 of each open type, except {}; numbers up to {}; runs up to {} steps (the tool's default depth)",
                r.derived.join("; "),
                scope.numbers,
                scope.steps
            )
        });
        return Ok(ScopeChoice { label: Some("the derived scope".into()), lines, bench_default: Some(2), named: BTreeMap::new() });
    }
    Ok(ScopeChoice { label: None, lines: Vec::new(), bench_default: None, named: BTreeMap::new() })
}

/// The open types the extensions' checks declare (a store's `Slot` and `Value`): a scope may
/// size them too.
fn bench_types(spec: &Spec, libs: &[LibraryFile]) -> Vec<String> {
    let Ok(benches) = allium_elab::compose::call::benches(spec, libs) else { return Vec::new() };
    let mut out = Vec::new();
    for b in benches {
        for i in &b.composition.flat.items {
            let Item::Component(c) = i else { continue };
            for m in &c.members {
                match m {
                    Member::Type(t) if t.definition.is_none() => out.push(t.name.text.clone()),
                    Member::Entity(e) => out.push(e.name.text.clone()),
                    _ => {}
                }
            }
        }
    }
    out
}

/// Each given whose type is built by filtering, with how many candidates the instance search
/// discarded for it, per design.
fn filtered_types(designs: &[Design]) -> Vec<String> {
    let mut out = Vec::new();
    let Some(d0) = designs.first() else { return out };
    for w in d0.e.world.iter().filter(|w| w.contains(" (built by filtering): ")) {
        let g: String = w.trim_start_matches("given ").chars().take_while(|c| *c != '(' && *c != ' ').collect();
        let fact = format!("{g}.filter");
        let (decl, conds) = w.trim_start_matches("given ").split_once(" (built by filtering): ").unwrap_or((w, ""));
        let counts: BTreeSet<usize> = designs.iter().map(|d| d.exploration.census.refused.get(&fact).copied().unwrap_or(0)).collect();
        let discarded = match counts.iter().collect::<Vec<_>>().as_slice() {
            [n] => format!("{n} candidates discarded in the instance search of each design"),
            _ => designs
                .iter()
                .map(|d| format!("{} discarded with {}", d.exploration.census.refused.get(&fact).copied().unwrap_or(0), d.label()))
                .collect::<Vec<_>>()
                .join("; "),
        };
        out.push(format!("`{decl}`: the explorer builds only values that pass, as facts about the value the proofs may use (`{g}.filter`): {conds}; {discarded}"));
    }
    out
}

/// Each extension's assertions, checked against the extended provider's own model.
fn check_extensions(spec: &allium_surface::ast::Spec, libs: &[allium_elab::compose::LibraryFile], opts: &Options, choice: &ScopeChoice, tool: &mut Vec<String>) -> Vec<ExtensionCheck> {
    let benches = match allium_elab::compose::call::benches(spec, libs) {
        Ok(b) => b,
        Err(e) => {
            tool.extend(errors_text(&e).into_iter().map(|x| format!("checking an extension: {x}")));
            return Vec::new();
        }
    };
    let mut out = Vec::new();
    for b in benches {
        let extends = b
            .extends
            .iter()
            .map(|(p, v)| match v {
                Some((l, n)) => format!("{p} (library {l}, version {n})"),
                None => format!("{p} (no library version declared)"),
            })
            .collect::<Vec<_>>()
            .join(", ");
        let e = match allium_elab::elaborate_composition(&b.composition) {
            Ok(e) => e,
            Err(errs) => {
                tool.extend(errors_text(&errs).into_iter().map(|x| format!("checking `{}`: {x}", b.component)));
                continue;
            }
        };
        let model = match Model::new(&e) {
            Ok(m) => m,
            Err(m) => {
                tool.push(format!("checking `{}`: the explorer cannot read the elaboration: {m}", b.component));
                continue;
            }
        };
        let proved = search_everything(&model);
        // A provider's own model: its types the scope does not name take 2 each, so that two of
        // its values can differ (a scope named or derived; options given are used as given).
        let mut bench_scope = opts.scope.clone();
        if let Some(n) = choice.bench_default {
            for c in &model.carriers {
                if !choice.named.contains_key(&c.name) {
                    bench_scope.sizes.insert(c.name.clone(), n);
                }
            }
        }
        let ex = explore(&model, &bench_scope, &proved);
        let scope = match &choice.label {
            Some(l) => format!("{l} ({}; the provider's own types the scope does not name take 2 each)", bench_scope.describe(&model)),
            None => bench_scope.describe(&model),
        };
        let mut claims = Vec::new();
        for (i, c) in model.claims.iter().enumerate() {
            let Some(o) = ex.cells.first().map(|cell| &cell.claims[i]) else { continue };
            let word = if o.violation.is_some() {
                Word::Fails
            } else if !o.errors.is_empty() || !ex.cells[0].complete() {
                Word::UnknownWithin
            } else if o.exercised.is_none() {
                Word::Vacuous
            } else {
                Word::NoViolationWithin
            };
            let contradicts = match &o.violation {
                Some(t) => {
                    let last = t.step_ids.last().map(|s| model.steps[*s].name.clone()).unwrap_or_default();
                    b.guarantees
                        .iter()
                        .filter(|(_, text)| text.split(|ch: char| !(ch.is_alphanumeric() || ch == '-')).any(|w| w == last))
                        .map(|(n, _)| n.clone())
                        .collect()
                }
                None => Vec::new(),
            };
            let search = match word {
                Word::Fails => format!("a run of {} steps", o.violation.as_ref().map(|t| t.len).unwrap_or(0)),
                Word::UnknownWithin => {
                    let cell = &ex.cells[0];
                    let why: Vec<String> = o.errors.iter().chain(cell.errors.iter()).chain(cell.capped.iter()).chain(ex.errors.iter()).cloned().collect();
                    format!("not settled: {}", if why.is_empty() { "the search was cut short".to_string() } else { why.join("; ") })
                }
                Word::Vacuous => format!("never exercised within {scope}"),
                _ => format!("not contradicted within {scope}"),
            };
            claims.push(ExtensionClaim { name: c.name.clone(), text: c.text.clone(), word, contradicts, trace: o.violation.clone(), search });
        }
        let notes = e.notes.iter().map(|n| n.text.clone()).collect();
        out.push(ExtensionCheck { component: b.component.clone(), extends, provider: b.extends.first().map(|(p, _)| p.clone()).unwrap_or_default(), claims, notes, scope });
    }
    out
}

/// How one design's search ran, in the ledger's run details.
fn run_details(tag: &str, r: &crate::explore::RunInfo) -> Vec<String> {
    use crate::memo::MemoMode;
    let mut out = Vec::new();
    let threads = match (r.jobs, r.jobs_asked) {
        (1, _) => "one thread".to_string(),
        (n, true) => format!("up to {n} threads (`--jobs {n}`); {} took part", r.threads),
        (n, false) => format!("up to {n} threads (one per core; `--jobs` sets it); {} took part", r.threads),
    };
    out.push(format!("{tag}: run on {threads}; the ledger is the same whatever the number"));
    if r.merged > 0 {
        let names: Vec<String> = r.unread.iter().map(|n| format!("`{n}`")).collect();
        out.push(format!(
            "  instances merged: {} of {} differ from an explored one only in givens nothing run reads ({}), so its result stands for them, each shown in its own instance; {} explored",
            r.merged,
            r.merged + r.explored,
            names.join(", "),
            r.explored
        ));
    } else if !r.unread.is_empty() {
        let names: Vec<String> = r.unread.iter().map(|n| format!("`{n}`")).collect();
        out.push(format!("  givens nothing run reads: {}; no two instances differ only in them", names.join(", ")));
    }
    let pct = |hit: u64, miss: u64| if hit + miss == 0 { "none".to_string() } else { format!("{:.2}% of {}", 100.0 * hit as f64 / (hit + miss) as f64, hit + miss) };
    let m = &r.memo_stats;
    match r.memo {
        MemoMode::Off => out.push("  memo: off (`--no-memo`): every step and claim run by the machine".into()),
        mode => out.push(format!(
            "  memo of steps and claims by footprint: {} step lookups and {} claim lookups answered from memory; {} steps run directly (a choice's first firing, or a step the memo was turned off for: {} times, where under one in three lookups was answered){}",
            pct(m.step_hits, m.step_misses),
            pct(m.claim_hits, m.claim_misses),
            m.step_direct,
            m.steps_off,
            if mode == MemoMode::Check { "; check mode: every remembered outcome run again by the machine, no disagreement" } else { "" }
        )),
    }
    out
}

/// What the search is told is proved: nothing, so it searches every cell in full (proof first,
/// 2026-12-11: exploration runs alongside every proof, and the ledger shows both). The explorer
/// can still skip proved claims (see [`crate::explore`]); the ledger does not ask it to.
fn search_everything(model: &Model) -> Proved {
    assignments(model).iter().map(|asg| (asg.iter().map(|(_, a)| a.clone()).collect(), vec![false; model.claims.len()])).collect()
}

/// What would raise confidence in a cell with neither a proof nor a counterexample.
fn to_raise(scope: &Scope, m: &Model, cm: &crate::model::ClaimModel, co: &CellOutcome, o: &crate::explore::ClaimOutcome, proof: ProofRoute) -> ToRaise {
    let mut known = Vec::new();
    let (search, search_kind) = if !o.errors.is_empty() {
        known.push("the explorer cannot run this claim, so no scope can settle it".to_string());
        (Vec::new(), "none")
    } else if !co.complete() {
        let mut opts = Vec::new();
        // A run cut where a queue held a number beyond the scope's numbers (V1): more numbers, and
        // where a count needs longer runs, those too (no counter passes the run's length).
        let numbers_cut = co.capped.iter().any(|c| c.contains("beyond the scope's numbers"));
        let memory_cut = co.capped.iter().any(|c| c.contains("memory budget"));
        if numbers_cut {
            let needed = o.reach.filter(|(k, n)| k < n).map(|(_, n)| o.exercised.as_ref().map(|t| t.len as u64).unwrap_or(0) + n);
            let steps = needed.unwrap_or(scope.steps as u64).max(scope.steps as u64);
            opts.push(format!("--numbers {}", steps.max(scope.numbers * 2)));
            if steps > scope.steps as u64 {
                opts.push(format!("--steps {steps}"));
            }
        }
        if memory_cut {
            opts.push(format!("--memory-budget {}", (scope.memory_budget >> 20).max(1).saturating_mul(2)));
        }
        if co.capped.iter().any(|c| c.contains("time budget")) && co.not_run == 0 {
            opts.push(format!("--time-cap {}", scope.time_cap.as_secs().max(1).saturating_mul(2)));
        }
        if co.not_run > 0 {
            opts.push(format!("--time-cap {}", scope.time_cap.as_secs().max(1).saturating_mul(2)));
        }
        if opts.is_empty() {
            // Cut short by a step the explorer could not run: no cap would help.
            known.push("the explorer could not run a step here (see the tool's limits), so no scope can settle it".to_string());
            (Vec::new(), "none")
        } else {
            known.push("the search was cut short before it covered the scope".to_string());
            (opts, "room")
        }
    } else {
        // One more of each type the claim quantifies over, and two more steps where runs reached
        // the step bound.
        let mut opts = Vec::new();
        let mut types: Vec<&String> = cm.binder_types.iter().filter(|t| m.carriers.iter().any(|c| &&c.name == t)).collect();
        types.dedup();
        if types.is_empty() {
            opts.push(format!("--size {}", scope.default_size + 1));
        }
        for t in types {
            opts.push(format!("--size {t}={}", scope.size_of(t) + 1));
        }
        // A count that no run brought near its bound (Q8) needs a run long enough to hold the
        // trigger and then one step per advance: two more steps would not reach it (cold review of
        // 14, round 3: the suggested scope could not settle the deadline).
        let needed = o.reach.filter(|(k, n)| k < n).map(|(_, n)| o.exercised.as_ref().map(|t| t.len as u64).unwrap_or(0) + n);
        if co.bounded {
            let steps = match needed {
                Some(d) if d > scope.steps as u64 + 2 => d,
                _ => scope.steps as u64 + 2,
            };
            opts.push(format!("--steps {steps}"));
        } else {
            known.push(format!(
                "every reachable state was explored in fewer than {} steps, so longer runs find nothing new at these sizes; only larger instances can",
                scope.steps
            ));
        }
        (opts, "wider")
    };
    if let (Some((_, n)), Some(d)) = (o.reach.filter(|(k, n)| k < n), o.reach.filter(|(k, n)| k < n).map(|(_, n)| o.exercised.as_ref().map(|t| t.len as u64).unwrap_or(0) + n)) {
        if d > scope.steps as u64 {
            known.push(format!(
                "a count of {n} cannot be reached in runs of {} steps: the first trigger comes after {} step(s) and each advance of the count is a step of its own, so runs of at least {d} steps are needed; where the count's values travel in messages (a clock's readings), the scope's numbers must reach them too, as a queue cannot pass on a message with a number beyond them",
                scope.steps,
                d - n
            ));
        }
    }
    if let Some((k, n)) = o.reach.filter(|(k, n)| k < n) {
        known.push(format!(
            "its count{} reached at most {k} of {n} in any run explored: no obligation came near its deadline, so the search says nothing about the deadline being met (decided 2026-12-19, Q8); it needs a scope in which the count reaches {n}",
            within_of(&cm.text).map(|w| format!(" (`{w}`)")).unwrap_or_default()
        ));
    }
    if o.exercised.is_none() {
        known.push("never exercised within the scope here (no run where it holds other than through an empty premise), so its search says little; it needs a scope in which it is exercised".to_string());
    }
    ToRaise { proof, search, search_kind, known }
}

/// The `within(...)` a bounded response's text counts, where it has exactly one.
fn within_of(text: &str) -> Option<String> {
    let starts: Vec<usize> = text.match_indices("within(").map(|(i, _)| i).collect();
    let [i] = starts[..] else { return None };
    let mut depth = 0;
    for (j, ch) in text[i..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(text[i..i + j + 1].split_whitespace().collect::<Vec<_>>().join(" "));
                }
            }
            _ => {}
        }
    }
    None
}

/// The environment's steps a run takes, in words: what it fails under.
/// What one cell's run found against the proof record: entries new or replayed as they stand,
/// counted per proof; every difference in full.
fn record_lines(notes: &[allium_elab::record::Note]) -> Vec<String> {
    use allium_elab::record::Kind;
    let mut out = Vec::new();
    let mut proofs: Vec<(&str, &str)> = Vec::new();
    for n in notes {
        if !proofs.contains(&(n.proof.as_str(), n.cell.as_str())) {
            proofs.push((n.proof.as_str(), n.cell.as_str()));
        }
    }
    for (p, c) in proofs {
        let of = |k: fn(&Kind) -> bool| notes.iter().filter(|n| n.proof == p && n.cell == c && k(&n.kind)).count();
        let (new, same) = (of(|k| matches!(k, Kind::New)), of(|k| matches!(k, Kind::Same)));
        if new > 0 {
            out.push(format!("`{p}` ({c}): {new} obligation(s) recorded for the first time"));
        }
        if same > 0 {
            out.push(format!("`{p}` ({c}): {same} recorded proof(s) replayed: the kernel accepts the recorded term, no search"));
        }
    }
    out.extend(notes.iter().filter(|n| !matches!(n.kind, Kind::New | Kind::Same)).map(|n| n.line()));
    out
}

/// For a proof that does not satisfy `Invariant` in a cell: the counterexample to induction the
/// search found for its `holds` (the last step of the shortest run that falsifies it: every state
/// before is one where `holds` is true), or that none was found. The search reaches only reachable
/// states, so a counterexample from an unreachable state cannot be found this way; the text says so.
fn cti_text(d: &Design, asg: &[(String, String)], i: &allium_elab::invariant::InvariantUsed, scope: &crate::instance::Scope) -> String {
    let holds = i.proof.as_str();
    let Some(hi) = d.model.claims.iter().position(|c| c.name == holds) else {
        return format!("\n        counterexample to induction: not searched (`{holds}` is not a claim the explorer reads here)");
    };
    let full: Vec<String> = asg.iter().map(|(_, a)| a.clone()).collect();
    let Some(co) = d.exploration.cells.iter().find(|x| x.alts == full) else { return String::new() };
    let o = &co.claims[hi];
    match &o.violation {
        Some(t) => {
            let last = t.step_ids.last().map(|k| d.model.steps[*k].name.clone()).unwrap_or_default();
            let at_open = i.open_steps.iter().any(|s| s == &last);
            let mut out = format!(
                "\n        counterexample to induction (searched among reachable states only): `{holds}` is true in every state of the run below up to the last step, and the last step, `{last}`, makes it false{}:",
                if at_open { ", the step whose obligation is open" } else { " (NOTE: not a step whose obligation is open: a gap between the prover and the search)" }
            );
            out.push_str(&format!("\n          settings: {}\n          instance: {}", t.settings, t.instance));
            for (k, s) in t.steps.iter().enumerate() {
                out.push_str(&format!("\n            {}. {s}", k + 1));
            }
            out.push_str(&format!("\n          in short: {}", t.summary));
            out
        }
        None if co.complete() => {
            // Beyond the reachable states (2026-12-15): reachable states with the numbers the open
            // step's guard reads changed, each checked by running the model.
            let open: Vec<usize> = d.model.steps.iter().enumerate().filter(|(_, s)| i.open_steps.iter().any(|o| o == &s.name)).map(|(k, _)| k).collect();
            let beyond = if open.is_empty() { None } else { Some(crate::cti::search(&d.model, scope, hi, &open, &i.open_reads)) };
            match beyond {
                Some(Ok(crate::cti::Outcome::Found(c))) => {
                    let mut out = format!(
                        "\n        counterexample to induction (checked by running the model; a state need not be reachable to show `{holds}` is not inductive): `{holds}` is true in the state below and `{}` makes it false.",
                        c.step
                    );
                    out.push_str(&format!("\n          settings: {}\n          instance: {}", c.settings, c.instance));
                    if c.run.is_empty() {
                        out.push_str("\n          from the start state");
                    } else {
                        out.push_str("\n          a state the search reached:");
                        for (k, s) in c.run.iter().enumerate() {
                            out.push_str(&format!("\n            {}. {s}", k + 1));
                        }
                    }
                    if !c.changed.is_empty() {
                        let which = if c.changed_for_residual { "a number what the prover left to prove reads" } else { "a number the step's guard reads" };
                        out.push_str(&format!("\n          then changed, outside any run ({which}, beyond what the scope reached): {}", c.changed.join(", ")));
                    }
                    out.push_str(&format!("\n          `{holds}` is true there; the step `{}` changes {}, and `{holds}` is false after it", c.step, if c.step_changes.is_empty() { "nothing".to_string() } else { c.step_changes.join(", ") }));
                    out
                }
                Some(Ok(crate::cti::Outcome::None { seeds, tried, range })) => format!(
                    "\n        counterexample to induction: none among the reachable states within the scope ({} explorations), nor among {seeds} of them where `{holds}` holds with the numbers the open step reads{} changed (0 to {range}; {tried} tries{}); a state where `{holds}` is true and the open step makes it false may still exist outside them: `{holds}` may need strengthening there, or automation a further fact",
                    co.explorations,
                    residual_fields(&d.model, &i.open_reads),
                    if tried >= crate::cti::MAX_TRIES { ", the most it tries" } else { "" }
                ),
                Some(Err(e)) => format!("\n        counterexample to induction: none among the reachable states within the scope ({} explorations); the search beyond them failed: {e}", co.explorations),
                None => format!(
                    "\n        counterexample to induction: none among the reachable states within the scope ({} explorations); only reachable states could be searched, so a state where `{holds}` is true and the open step makes it false may still exist outside them: `{holds}` may need strengthening there, or automation a further fact",
                    co.explorations
                ),
            }
        }
        None => "\n        counterexample to induction: none found, but the search was cut short".into(),
    }
}

/// The fields what the prover left to prove reads, as the counterexample search changes them
/// besides the open step's guard: ", or what was left to prove reads (`server.taken`)", or nothing.
fn residual_fields(m: &Model, reads: &[String]) -> String {
    let known: Vec<String> = reads.iter().filter(|r| m.fields.contains(r)).map(|r| format!("`{r}`")).collect();
    if known.is_empty() {
        String::new()
    } else {
        format!(", or what the prover left to prove reads ({})", known.join(", "))
    }
}

fn fails_under(m: &Model, t: &Trace) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for id in &t.step_ids {
        let s = &m.steps[*id];
        if s.is_action {
            continue;
        }
        let line = format!("`{}`: {}", s.name, s.origin);
        if !out.contains(&line) {
            out.push(line);
        }
    }
    out
}

fn assemble(designs: Vec<Design>, opts: &Options, mut tool: Vec<String>, timing: Vec<(&'static str, Duration)>, label: Option<&str>) -> Ledger {
    let d0 = &designs[0];
    let m0 = &d0.model;
    let scope_text = match label {
        Some(l) => format!("{l}: {}", opts.scope.describe(m0)),
        None => opts.scope.describe(m0),
    };
    let within = label.map(|l| format!(" within {l}")).unwrap_or_default();
    // Dimensions: bindings with alternatives, then the settings left open.
    let mut bindings: Vec<(String, Vec<String>)> = Vec::new();
    for d in &designs {
        for (b, p) in &d.choice {
            match bindings.iter_mut().find(|(n, _)| n == b) {
                Some((_, ps)) => {
                    if !ps.contains(p) {
                        ps.push(p.clone());
                    }
                }
                None => bindings.push((b.clone(), vec![p.clone()])),
            }
        }
    }
    let open: Vec<usize> = (0..m0.settings.len()).filter(|i| !m0.pinned.iter().any(|(j, _)| j == i)).collect();
    let settings: Vec<(String, Vec<String>)> = open.iter().map(|i| (m0.settings[*i].0.clone(), m0.settings[*i].1.iter().map(|x| x.0.clone()).collect())).collect();
    let fixed: Vec<String> = m0
        .pinned
        .iter()
        .map(|(i, k)| {
            let (n, alts) = &m0.settings[*i];
            let a = alts.iter().find(|(_, c)| c == k).map(|(a, _)| a.clone()).unwrap_or_default();
            format!("{n} = {a}")
        })
        .chain(d0.e.notes.iter().filter(|n| n.kind == NoteKind::Assumed && n.text.contains("fixed by the deployment")).map(|n| n.text.split(" for ").next().unwrap_or(&n.text).replace('`', "")))
        .collect();
    let providers: Vec<(String, Vec<String>)> = designs
        .iter()
        .map(|d| {
            let ps = d.composition().map(|c| c.providers.iter().map(|p| format!("{} = {} ({})", p.binding, p.describe(), p.role)).collect()).unwrap_or_default();
            (d.label(), ps)
        })
        .collect();
    // Cells: per design, every combination of the open settings.
    let mut cells: Vec<DesignCell> = Vec::new();
    for (di, d) in designs.iter().enumerate() {
        for asg in assignments(&d.model) {
            let alts: Vec<String> = open.iter().map(|i| asg[*i].1.clone()).collect();
            let bvals: Vec<String> = bindings.iter().map(|(b, _)| d.choice.iter().find(|(x, _)| x == b).map(|(_, p)| p.clone()).unwrap_or_default()).collect();
            cells.push((di, Cell { bindings: bvals, alts }, asg));
        }
    }
    let outcome_of = |d: &Design, asg: &[(String, String)]| -> Option<CellOutcome> {
        let full: Vec<String> = asg.iter().map(|(_, a)| a.clone()).collect();
        d.exploration.cells.iter().find(|x| x.alts == full).cloned()
    };
    // Claims, in the order of the first design that has them.
    let mut claim_names: Vec<(String, ClaimRole)> = Vec::new();
    for d in &designs {
        for c in &d.e.claims {
            if c.role == ClaimRole::Liveness {
                continue;
            }
            if !claim_names.iter().any(|(n, _)| n == &c.name) {
                claim_names.push((c.name.clone(), c.role));
            }
        }
    }
    let owner_of = |d: &Design, n: &str| -> Option<ClaimOwner> { d.composition().and_then(|c| c.claims.get(n).cloned()) };
    let mut entries = Vec::new();
    for (name, role) in &claim_names {
        let mut vs = Vec::new();
        let mut text = String::new();
        let mut owner_text = "the component".to_string();
        let mut kind = "guarantee".to_string();
        let mut contract = None;
        let mut private = false;
        for (di, cell, asg) in &cells {
            let d = &designs[*di];
            let Some(ci) = d.model.claims.iter().position(|x| &x.name == name) else {
                continue;
            };
            let cm = &d.model.claims[ci];
            text = cm.text.clone();
            match owner_of(d, name) {
                Some(ClaimOwner::Provider { binding, provider }) => {
                    kind = "provider guarantee".into();
                    owner_text = format!("{provider}, bound to `{binding}`");
                }
                Some(ClaimOwner::Asserted { provider, version, binding, .. }) => {
                    kind = "asserted".into();
                    owner_text = format!("this team, added to {provider} version {version} (bound to `{binding}`)");
                }
                Some(ClaimOwner::Contract { contract: k }) => {
                    owner_text = format!("contract `{k}`, which {} satisfies (public)", satisfier(d, name));
                    contract = Some(k);
                }
                Some(ClaimOwner::Proof { proof }) => {
                    kind = "the holds of a proof".into();
                    owner_text = format!("the proof `{proof}`: what it supplies as `holds` (private), checked as a claim so the search can look for a counterexample to induction");
                    private = true;
                }
                Some(ClaimOwner::Component) if d.composition().is_some_and(|c| !c.contracts.is_empty()) => {
                    owner_text = format!("`{}` alone (private: in no contract it satisfies)", d.e.component);
                    private = true;
                }
                _ => {}
            }
            let Some(co) = outcome_of(d, asg) else { continue };
            let o = &co.claims[ci];
            // The proof side.
            let mut proved: Option<(&ProofRun, &ProofVerdict)> = None;
            let mut fewest_open: Option<(usize, Vec<Obligation>, &str)> = None;
            let mut fewest_verdict: Option<&ProofVerdict> = None;
            for r in &d.runs {
                if !matches_assignment(&r.fixed, asg) {
                    continue;
                }
                if let Some(v) = r.verdicts.iter().find(|v| &v.guarantee == name) {
                    if v.checked.is_some() {
                        if proved.is_none() {
                            proved = Some((r, v));
                        }
                    } else {
                        let open: Vec<Obligation> = v
                            .obligations
                            .iter()
                            .filter_map(|(h, d)| match d {
                                Discharge::Open(why) => Some((h.clone(), why.clone())),
                                _ => None,
                            })
                            .collect();
                        if fewest_open.as_ref().is_none_or(|(n, _, _)| open.len() < *n) {
                            fewest_open = Some((open.len(), open, r.source.as_str()));
                            fewest_verdict = Some(v);
                        }
                    }
                }
            }
            let not_claimed = o.claimed == 0 && o.not_claimed > 0;
            let proof_text = match (&proved, &fewest_open, role) {
                _ if not_claimed => "not needed: the claim is not made here".to_string(),
                (_, _, ClaimRole::Asserted) => "none: an asserted addition is checked, never proved".to_string(),
                (None, None, _) if cm.after.is_some() => "none: a claim about the state just after one step is checked by the search only".to_string(),
                (Some((_, v)), _, _) if v.invariant.is_some() => {
                    let i = v.invariant.as_ref().unwrap();
                    format!(
                        "proved for every size by the proof `{}`, which satisfies `{}` (covers {}): `init`, `step` and `complete` each proved, and the proof's value checked by the proof kernel; proof attempt {}",
                        i.proof,
                        i.contract,
                        v.covers,
                        millis(v.time)
                    )
                }
                (Some((r, v)), _, _) => {
                    let through = match &v.route {
                        None => String::new(),
                        Some(u) => format!(
                            ", through a stronger claim the tool states: the claim holds with any part of `{}` (messages the design has committed to `{}` and the log has not yet taken) appended{}",
                            u.queue,
                            u.log,
                            if u.steps.is_empty() { String::new() } else { format!(", using {} as proof steps", u.steps.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")) }
                        ),
                    };
                    format!("proved for every size ({}; covers {}{through}); checked by the proof kernel; proof attempt {}", r.source, v.covers, millis(v.time))
                }
                (None, Some((_, open, _)), _) if fewest_verdict.is_some_and(|v| v.invariant.is_some()) => {
                    let i = fewest_verdict.unwrap().invariant.as_ref().unwrap();
                    let shown: Vec<String> = open.iter().map(|(h, why)| format!("{h} ({why})")).collect();
                    let mut text = format!(
                        "not proved: the proof `{}` does not satisfy `{}` here: {} obligation(s) open: {}",
                        i.proof,
                        i.contract,
                        open.len(),
                        shown.join("; ")
                    );
                    text.push_str(&cti_text(d, asg, i, &opts.scope));
                    text
                }
                (None, Some((_, open, src)), _) => {
                    let shown: Vec<String> = open.iter().take(4).map(|(h, why)| format!("{h} ({why})")).collect();
                    let more = if open.len() > 4 { format!("; and {} more", open.len() - 4) } else { String::new() };
                    let through = match fewest_verdict.and_then(|v| v.route.as_ref()) {
                        Some(u) => format!(
                            " (the stronger claim over `{}`{})",
                            u.queue,
                            if u.steps.is_empty() { String::new() } else { format!(", with {} as proof steps", u.steps.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")) }
                        ),
                        None => String::new(),
                    };
                    let mut text = format!("not proved: {} obligation(s) open with {src}{through}: {}{more}", open.len(), shown.join("; "));
                    // Every other stronger claim tried, and where it stopped.
                    for t in fewest_verdict.map(|v| v.tried.as_slice()).unwrap_or_default() {
                        if fewest_verdict.and_then(|v| v.route.as_ref()).is_some_and(|u| u.queue == t.route.queue && u.steps == t.route.steps) {
                            continue;
                        }
                        let steps = if t.route.steps.is_empty() { String::new() } else { format!(", with {} as proof steps", t.route.steps.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")) };
                        let first: Vec<String> = t.open.iter().take(2).map(|(h, w)| format!("{h} ({w})")).collect();
                        let more = if t.open.len() > 2 { format!("; and {} more", t.open.len() - 2) } else { String::new() };
                        text.push_str(&format!("\n        also tried, the stronger claim over `{}`{steps}: {} open: {}{more}", t.route.queue, t.open.len(), first.join("; ")));
                    }
                    text
                }
                (None, None, _) => "not proved: no proof attempt covers this cell".into(),
            };
            let mut warnings = Vec::new();
            let mut depends_on = Vec::new();
            let mut fails = Vec::new();
            let mut raise = None;
            let mut uses: Vec<String> = Vec::new();
            let mut kernel_axioms: Vec<String> = Vec::new();
            let proof_route = || match (&fewest_open, role) {
                (_, ClaimRole::Asserted) => ProofRoute::NotAvailable("an asserted addition is checked, never proved".into()),
                _ if cm.after.is_some() => ProofRoute::NotAvailable("a claim about the state just after one step is checked by the search only".into()),
                (Some((_, open, src)), _) => ProofRoute::Open { with: src.to_string(), obligations: open.iter().map(|(h, _)| h.clone()).collect() },
                (None, _) => ProofRoute::NoAttempt,
            };
            let search_text;
            let (word, bound, trace) = if o.claimed == 0 && o.not_claimed > 0 {
                search_text = "not searched: the claim is not made here".into();
                (Word::NotClaimed, format!("only where {}", cm.assuming.iter().map(|(t, _)| t.clone()).collect::<Vec<_>>().join(", ")), None)
            } else {
                search_text = match (&o.violation, co.complete()) {
                    (Some(t), _) => match t.at_least {
                        Some(k) => format!(
                            "a violation in {} steps, found with partial-order reduction, which may fire steps a run does not need: the shortest has between {k} and {} steps (`--no-por` finds it)",
                            t.len, t.len
                        ),
                        None => format!("a violation in {} steps{within}", t.len),
                    },
                    (None, true) => format!("no violation in {} explorations ({})", co.explorations, scope_text),
                    (None, false) => match co.cut {
                        Some(c) => format!("no violation found, but the search was cut short: every run up to {} step{} checked in full", c.checked, if c.checked == 1 { "" } else { "s" }),
                        None => "no violation found, but the search was cut short".into(),
                    },
                };
                let provider_specs: Vec<String> = d
                    .composition()
                    .map(|c| c.providers.iter().map(|p| format!("{} as `{}`", p.describe(), p.binding)).collect())
                    .unwrap_or_default();
                if let Some(cv) = d.computed.iter().find(|c| &c.claim == name) {
                    // Decided by computation in the kernel (2026-12-13): a statement about the
                    // program's own choices, true or false once and for all.
                    kernel_axioms = cv.axioms.clone();
                    depends_on.push(if cv.axioms.is_empty() {
                        "no axiom: the kernel's own rules and the prelude's definitions and lemmas only".to_string()
                    } else {
                        format!("axioms: {}", cv.axioms.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(", "))
                    });
                    let agree = !(co.complete() && matches!((&cv.outcome, &o.violation), (allium_elab::computed::Computed::Proved, Some(_)) | (allium_elab::computed::Computed::Refuted { .. }, None)));
                    if !agree {
                        tool.push(format!("SOUNDNESS BUG: DISAGREEMENT on `{name}` ({}): the kernel decided it by computation one way and the search the other", cell_label(&bindings, &settings, cell)));
                        warnings.push("SOUNDNESS BUG: the kernel's computation and the search disagree".into());
                    }
                    match &cv.outcome {
                        allium_elab::computed::Computed::Proved => (Word::ProvedComputed, "decided by computation: no size or run length enters".to_string(), None),
                        allium_elab::computed::Computed::Refuted { at } => (
                            Word::Refuted,
                            if at.is_empty() { "computed".to_string() } else { format!("fails at {}", at.join(", ")) },
                            o.violation.clone(),
                        ),
                    }
                } else if let Some((r, v)) = proved {
                    // Provider guarantees the argument rests on through `by`.
                    let closure = d.e.guarantees.iter().find(|g| &g.name == name).map(|g| g.closure.clone()).unwrap_or_default();
                    let used_names: Vec<String> = closure.iter().filter(|g| matches!(owner_of(d, g), Some(ClaimOwner::Provider { .. }))).cloned().collect();
                    let used: Vec<String> = used_names.iter().map(|g| format!("`{g}`")).collect();
                    uses = used_names;
                    kernel_axioms = v.rests_on.clone();
                    depends_on.push(if used.is_empty() {
                        "no provider guarantee (the proof covers every provider action directly)".to_string()
                    } else {
                        format!("provider guarantees {}", used.join(", "))
                    });
                    if !provider_specs.is_empty() {
                        depends_on.push(format!("the providers' actions as their specs give them: {}", provider_specs.join("; ")));
                    }
                    if let Some(u) = &v.route {
                        if !u.steps.is_empty() {
                            depends_on.push(format!("proof steps: {} (the component's own claims, proved alongside)", u.steps.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")));
                        }
                    }
                    if let Some(i) = &v.invariant {
                        let mut all: Vec<String> = i.used.iter().flat_map(|(_, u)| u.clone().unwrap_or_default()).collect();
                        all.sort();
                        all.dedup();
                        depends_on.push(format!(
                            "the proof `{}` (`holds`: {}); what automation used for its obligations: {}",
                            i.proof,
                            i.holds,
                            if all.is_empty() { "the search's own moves alone".to_string() } else { all.join("; ") }
                        ));
                    }
                    depends_on.extend(axioms_text(&v.rests_on));
                    depends_on.push(format!("the proofs in {}", r.source));
                    if let Some(t) = &o.violation {
                        tool.push(format!(
                            "SOUNDNESS BUG: DISAGREEMENT on `{name}` ({}): the proof kernel accepted a proof for every size, yet the search found a violation in {} steps. One of them is wrong; no verdict on this claim can be trusted until it is found.",
                            cell_label(&bindings, &settings, cell),
                            t.len
                        ));
                        warnings.push(format!("SOUNDNESS BUG: the search found a violation in {} steps of a claim the kernel accepted a proof of", t.len));
                    }
                    (Word::Holds, "every size, every run length".to_string(), None)
                } else if let Some(t) = &o.violation {
                    for a in &t.assumed {
                        warnings.push(format!("the run passes through a step the elaborator assumed: {a}"));
                    }
                    fails = fails_under(&d.model, t);
                    if fails.is_empty() {
                        fails.push("no environment step: the component's own actions alone".into());
                    }
                    (Word::Fails, format!("{} steps", t.len), Some(t.clone()))
                } else if !co.complete() || !o.errors.is_empty() {
                    raise = Some(to_raise(&opts.scope, &d.model, cm, &co, o, proof_route()));
                    (Word::UnknownWithin, scope_text.clone(), None)
                } else {
                    raise = Some(to_raise(&opts.scope, &d.model, cm, &co, o, proof_route()));
                    if !provider_specs.is_empty() {
                        depends_on.push(format!("the providers' actions as their specs give them: {}", provider_specs.join("; ")));
                    }
                    depends_on.push("the search of every instance in the scope".into());
                    (Word::NoViolationWithin, scope_text.clone(), None)
                }
            };
            for e in &o.errors {
                warnings.push(format!("the explorer could not run the claim: {e}"));
            }
            let rests_on = rests_on(d, name, word, trace.as_ref(), &co.fired, &scope_text);
            // What the proofs behind the verdict rest on that the kernel took without checking.
            let kernel_trusted: Vec<(String, TrustedAdmission)> = d.computed.iter().filter(|c| &c.claim == name).flat_map(|c| c.trusted.clone()).chain(proved.iter().flat_map(|(_, v)| v.trusted.clone())).collect();
            // Weakness is contagious (PRIN-11 as amended 2026-12-16): a proof resting on anything
            // weaker than a proof is a proof assuming it.
            let assuming = if matches!(word, Word::Holds | Word::ProvedComputed) { weaker_pieces(&kernel_axioms, &rests_on) } else { Vec::new() };
            let (word, bound) = if assuming.is_empty() { (word, bound) } else { (Word::HoldsAssuming, assuming_bound(&bound, &assuming)) };
            let proof_text = if assuming.is_empty() { proof_text } else { assuming_proof(&proof_text) };            let proof_text = match d.computed.iter().find(|c| &c.claim == name) {
                Some(cv) => match &cv.outcome {
                    allium_elab::computed::Computed::Proved => format!("proved by computation: the kernel checked `{}`, a proof of the claim built from its parts by cases", cv.declaration),
                    allium_elab::computed::Computed::Refuted { at } => format!(
                        "refuted by computation: the kernel checked `{}`, a proof that the claim is false{}",
                        cv.declaration,
                        if at.is_empty() { String::new() } else { format!(" (it fails at {})", at.join(", ")) }
                    ),
                },
                None => proof_text,
            };
            vs.push(CellVerdict {
                cell: cell.clone(),
                word,
                bound,
                depends_on,
                rests_on,
                assuming,
                breaking: Vec::new(),
                uses,
                fails_under: fails,
                proof: proof_text,
                search: search_text,
                trace,
                exercised: o.exercised.clone(),
                reach: o.reach,
                warnings,
                to_raise: raise,
                random: o.random.clone(),
                beyond: if o.violation.is_none() { o.beyond.clone() } else { None },
                kernel_trusted,
                entered: None,
            });
        }
        let mut lines = Vec::new();
        // A bounded response states its frame (decided 2026-12-13; PRIN-8: every bound names its frame).
        if let Some(r) = designs.iter().find_map(|d| d.composition().and_then(|c| c.basis.responses.get(name).cloned())) {
            lines.push(format!("bounded response, a safety claim (decided 2026-12-13): {r}; a failure is the shortest run in which the bound passes with no outcome"));
        }
        // Asserted additions: where they are checked, and what contradicts them.
        if kind == "asserted" {
            for d in &designs {
                let present = d.model.claims.iter().any(|c| &c.name == name);
                if present {
                    continue;
                }
                if let Some(n) = d.e.notes.iter().find(|n| n.text.starts_with(&format!("`{name}`")) && n.text.contains("not checked")) {
                    lines.push(format!("{}: {}", d.label(), n.text));
                }
            }
            for v in vs.iter().filter(|v| v.word == Word::Fails) {
                let d = designs.iter().find(|d| bindings.iter().zip(&v.cell.bindings).all(|((b, _), p)| d.choice.iter().any(|(x, y)| x == b && y == p))).unwrap();
                if let (Some(t), Some(ClaimOwner::Asserted { provider, version, binding, .. })) = (&v.trace, owner_of(d, name)) {
                    let last = t.step_ids.last().map(|i| d.model.steps[*i].name.clone()).unwrap_or_default();
                    let mentioned: Vec<&(String, bool)> = t.last_changed.iter().filter(|(f, _)| text.contains(f.as_str())).collect();
                    let what = if mentioned.is_empty() {
                        "which changes the state it mentions".to_string()
                    } else {
                        let verb = if mentioned.iter().all(|(_, e)| *e) { "empties" } else { "changes" };
                        format!("which {verb} {}", allium_elab::system::and_list(&mentioned.iter().map(|(f, _)| format!("`{f}`")).collect::<Vec<_>>()))
                    };
                    let line = format!(
                        "`{name}`, added by this team to {provider} (version {version}), contradicts {provider}'s own `process-restarts` (bound to `{binding}`; here part of `{last}`), {what} ({})",
                        cell_label(&bindings, &settings, &v.cell)
                    );
                    if !lines.iter().any(|l: &String| l.starts_with(&line[..line.find(" (").unwrap_or(line.len())])) {
                        lines.push(line);
                    }
                }
            }
        }
        entries.push(ClaimEntry { kind, contract, private, owner: owner_text, name: name.clone(), text, cells: vs, word: None, lines });
    }
    spread_weakness(&mut entries);
    // Liveness promises (SCOPE-2 as amended, decided 2026-12-13): a run ending in a loop.
    let mut live_names: Vec<String> = Vec::new();
    for d in &designs {
        for l in &d.model.live {
            if !live_names.contains(&l.name) {
                live_names.push(l.name.clone());
            }
        }
    }
    for name in &live_names {
        let mut vs = Vec::new();
        let (mut text, mut contract, mut owner_text, mut kind) = (String::new(), None, String::new(), "guarantee");
        for (di, cell, asg) in &cells {
            let d = &designs[*di];
            let Some(li) = d.model.live.iter().position(|l| &l.name == name) else { continue };
            let l = &d.model.live[li];
            text = l.text.clone();
            (contract, owner_text, kind) = match &l.contract {
                Some(k) if l.of_composition => (Some(k.clone()), format!("contract `{k}`, which {} satisfies (public)", satisfier(d, name)), "guarantee"),
                Some(k) => (None, format!("contract `{k}`, which the component `{}` satisfies", l.owner), "component promise"),
                None => (None, format!("`{}` alone (private)", l.owner), "component promise"),
            };
            let Some(co) = outcome_of(d, asg) else { continue };
            let lc = &co.liveness[li];
            let (word, bound, trace, search) = match (&lc.lasso, &lc.inconclusive, co.complete() && lc.errors.is_empty()) {
                (Some(t), _, _) => {
                    let lp = t.note.strip_prefix("the loop: steps ").and_then(|x| x.split(' ').next()).and_then(|k| k.parse::<usize>().ok()).map(|k| t.len + 1 - k);
                    let shape = match lp {
                        Some(k) => format!("{} steps, then a loop of {k}", t.len - k),
                        None => format!("{} steps, then the last state for ever", t.len),
                    };
                    (Word::FailsLoop, shape, Some(t.clone()), format!("a run ending in a loop{within} ({} explorations, {} states)", lc.explorations, lc.states))
                }
                (None, Some(why), _) => (Word::Inconclusive, scope_text.clone(), None, format!("inconclusive: {why}")),
                (None, None, true) => (Word::NoViolationWithin, scope_text.clone(), None, format!("no run ending in a loop in {} explorations ({}; every state reachable within the bound, {} in all)", lc.explorations, scope_text, lc.states)),
                (None, None, false) => (Word::UnknownWithin, scope_text.clone(), None, "no run ending in a loop found, but the search was cut short".into()),
            };
            let mut rests = rests_on(d, name, if word == Word::FailsLoop { Word::Fails } else { Word::NoViolationWithin }, trace.as_ref(), &co.fired, &scope_text);
            rests.insert(0, format!("fairness: {}", crate::liveness::fairness_words(&l.fair, &l.fairness, &l.fairness_text)));
            if !lc.relied.is_empty() {
                rests.insert(1, format!(
                    "promises relied on, each checked before this one with no violation here (decided 2026-12-13): {}",
                    lc.relied.iter().map(|r| format!("`{r}`")).collect::<Vec<_>>().join(", ")
                ));
            }
            if !lc.not_relied.is_empty() {
                rests.insert(1, format!("not relied on: {}", lc.not_relied.iter().cloned().collect::<Vec<_>>().join("; ")));
            }
            if lc.relied.is_empty() && lc.not_relied.is_empty() {
                rests.insert(1, "no promise of another component relied on".into());
            }
            let mut warnings: Vec<String> = lc.errors.iter().map(|e| format!("the explorer could not run the search for a loop: {e}")).collect();
            if let Some(t) = &trace {
                for a in &t.assumed {
                    warnings.push(format!("the run passes through a step the elaborator assumed: {a}"));
                }
            }
            vs.push(CellVerdict {
                cell: cell.clone(),
                word,
                bound,
                depends_on: Vec::new(),
                rests_on: rests,
                assuming: Vec::new(),
                breaking: Vec::new(),
                uses: Vec::new(),
                fails_under: trace.as_ref().map(|t| fails_under(&d.model, t)).unwrap_or_default(),
                proof: "none: that a frame advances is checked by the search for a run ending in a loop; no proof route yet (a measure that falls, as Event-B's variants, is for the authority)".into(),
                search,
                trace,
                exercised: None,
                reach: None,
                warnings,
                to_raise: None,
                random: None,
                beyond: None,
                kernel_trusted: Vec::new(),
                entered: None,
            });
        }
        let response = designs.iter().find_map(|d| d.model.live.iter().find(|l| &l.name == name).and_then(|l| l.response.clone()));
        let line = match &response {
            Some(r) => format!("liveness: that the frame of the bounded response `{r}` advances, checked as a search for a run ending in a loop in which an obligation waits for ever (there its frame never advances and the bound never comes due; SCOPE-2 as amended). The bound itself is checked as `{r}`, a safety claim"),
            None => "liveness: checked as a search for a run ending in a loop (SCOPE-2 as amended)".into(),
        };
        entries.push(ClaimEntry { kind: kind.into(), contract, private: false, owner: owner_text, name: name.clone(), text, cells: vs, word: None, lines: vec![line] });
        claim_names.push((name.clone(), ClaimRole::Guarantee));
    }
    // A deadline counted in the promiser's own events (decided 2026-12-18, cold review Q3): that
    // its frame advances is a named assumption of the claim, shown with the run that breaks it
    // (the promiser stops counting), not a line of its own; and the tool warns.
    let mut own_frame_findings: Vec<String> = Vec::new();
    {
        let mut own: Vec<(String, String)> = Vec::new();
        for d in &designs {
            let Some(c) = d.composition() else { continue };
            let mut xs: Vec<(&String, &String)> = c.basis.own_frames.iter().collect();
            xs.sort();
            for (r, w) in xs {
                if !own.iter().any(|(x, _)| x == r) {
                    own.push((r.clone(), w.clone()));
                }
            }
        }
        for (r, words) in own {
            let Some(live_name) = designs.iter().find_map(|d| d.model.live.iter().find(|l| l.response.as_deref() == Some(r.as_str())).map(|l| l.name.clone())) else { continue };
            let (Some(li), Some(_)) = (entries.iter().position(|e| e.name == live_name), entries.iter().position(|e| e.name == r)) else { continue };
            let live = entries.remove(li);
            claim_names.retain(|(n, _)| n != &live_name);
            let ri = entries.iter().position(|e| e.name == r).unwrap();
            let e = &mut entries[ri];
            for v in e.cells.iter_mut() {
                let lv = live.cells.iter().find(|x| x.cell == v.cell);
                let (run, without) = match lv {
                    Some(x) if x.word == Word::FailsLoop => (x.trace.clone(), format!("the frame stops advancing: {} ({})", x.bound, x.search)),
                    Some(x) => (None, format!("{}: {}", x.word.text(), x.search)),
                    None => (None, "not checked in this cell".into()),
                };
                v.breaking.push(Breaking { assumption: words.clone(), run, without });
                if !v.assuming.contains(&words) {
                    v.assuming.push(words.clone());
                }
                if v.word == Word::Holds {
                    v.word = Word::HoldsAssuming;
                }
            }
            own_frame_findings.push(format!(
                "`{r}` counts its deadline in the promiser's own events: it is kept only while those events keep coming, so the claim reads as assuming they do, shown with the run in which they stop (decided 2026-12-18)"
            ));
        }
    }
    // Probabilities (2026-12-13): exact, over every state reachable within the bound, the least
    // and greatest over schedulers.
    let mut prob_names: Vec<String> = Vec::new();
    for d in &designs {
        for p in &d.model.probs {
            if !prob_names.contains(&p.name) {
                prob_names.push(p.name.clone());
            }
        }
    }
    for name in &prob_names {
        let mut vs = Vec::new();
        let (mut text, mut contract, mut owner_text) = (String::new(), None, String::new());
        for (di, cell, asg) in &cells {
            let d = &designs[*di];
            let Some(pi) = d.model.probs.iter().position(|p| &p.name == name) else { continue };
            let p = &d.model.probs[pi];
            text = p.text.clone();
            (contract, owner_text) = match &p.contract {
                Some(k) => (Some(k.clone()), format!("contract `{k}`, which `{}` satisfies", p.owner)),
                None => (None, format!("`{}` alone (private)", p.owner)),
            };
            let Some(co) = outcome_of(d, asg) else { continue };
            let pc = &co.probability[pi];
            let bound_q = crate::prob::Q::new(p.bound.0 as u128, p.bound.1 as u128).unwrap_or(crate::prob::Q::ZERO);
            let (word, bound, search) = match (pc.min.clone(), pc.max.clone(), pc.errors.is_empty()) {
                (Some(lo), Some(hi), true) => {
                    let ok = |q: &crate::prob::Exact| match p.op.as_str() {
                        "<=" => q.compare_q(bound_q).is_le(),
                        "<" => q.compare_q(bound_q).is_lt(),
                        ">=" => q.compare_q(bound_q).is_ge(),
                        ">" => q.compare_q(bound_q).is_gt(),
                        _ => q.compare_q(bound_q).is_eq(),
                    };
                    let judged = if ok(&lo) && ok(&hi) {
                        "holds under every scheduler"
                    } else if !ok(&lo) && !ok(&hi) {
                        "fails under every scheduler"
                    } else {
                        "holds under some schedulers and fails under others"
                    };
                    let claimed = format!("claimed {} {}", p.op, bound_q);
                    let factor = if bound_q.n > 0 && hi.compare_q(bound_q).is_gt() {
                        format!(", {} times the bound", hi.over(bound_q))
                    } else {
                        String::new()
                    };
                    // "At most" odds: only the worst case is printed (decided 2026-12-19, B3).
                    let at_most = matches!(p.op.as_str(), "<=" | "<");
                    let (w, b) = if lo == hi {
                        (Word::ProbabilityExactly, format!("{lo} ({claimed}: {judged}{factor})"))
                    } else if at_most {
                        (Word::ProbabilityBetween, format!("at worst {hi} ({claimed}: {judged}{factor})"))
                    } else {
                        (Word::ProbabilityBetween, format!("{lo} to {hi} ({claimed}: {judged}{factor})"))
                    };
                    // One line per instance size, with the figure under a uniformly random
                    // scheduler, labelled as the assumption it is (decided 2026-12-19, B3 and T7).
                    let sizes: Vec<String> = pc
                        .by_size
                        .iter()
                        .map(|(size, f)| {
                            let over = if f.min == f.max {
                                format!("{}", f.max)
                            } else if at_most {
                                format!("at worst {}", f.max)
                            } else {
                                format!("{} to {} over schedulers", f.min, f.max)
                            };
                            let uniform = if f.uniform_min.same(&f.uniform_max) { format!("{}", f.uniform_max) } else { format!("{} to {} over the {} instances of this size", f.uniform_min, f.uniform_max, f.instances) };
                            format!("{size}: {over}; {uniform} under a uniformly random scheduler (an assumption: every action enabled in a state equally likely)")
                        })
                        .collect();
                    (w, b, format!(
                        "computed exactly (no rounding, no sampling) over every state reachable within {scope_text}: {} states in {} explorations. Every choice the design leaves open (which step next, its arguments, the providers' faults) is a scheduler's; every drawn value follows its weights; a run ends where nothing can happen or at the bound. By instance size: {}",
                        pc.states,
                        pc.explorations,
                        sizes.join("; ")
                    ))
                }
                _ => (Word::UnknownWithin, scope_text.clone(), format!("not computed: {}", pc.errors.iter().cloned().collect::<Vec<_>>().join("; "))),
            };
            let rests = rests_on(d, name, Word::NoViolationWithin, None, &co.fired, &scope_text);
            vs.push(CellVerdict {
                cell: cell.clone(),
                word,
                bound,
                depends_on: vec!["the weights of every distribution drawn from, each summing to one (checked in every state)".into()],
                rests_on: rests,
                assuming: Vec::new(),
                breaking: Vec::new(),
                uses: Vec::new(),
                fails_under: Vec::new(),
                proof: "none: a probability over runs is computed within the scope; no proof route yet".into(),
                search,
                trace: None,
                exercised: None,
                reach: None,
                warnings: Vec::new(),
                to_raise: None,
                random: None,
                beyond: None,
                kernel_trusted: Vec::new(),
                entered: None,
            });
        }
        entries.push(ClaimEntry {
            kind: "guarantee".into(),
            contract,
            private: false,
            owner: owner_text,
            name: name.clone(),
            text,
            cells: vs,
            word: None,
            lines: vec!["probability of reaching an event within the scope (2026-12-13): the least and greatest over schedulers, as exact fractions".into()],
        });
        claim_names.push((name.clone(), ClaimRole::Guarantee));
    }
    // Deadlock (PRIN-12, decided 2026-12-13): where some connection is a pull rendezvous, a
    // send can wait for a take nobody makes. Checked by the search in every cell.
    if designs.iter().any(|d| d.model.steps.iter().any(|s| s.trailing.as_ref().is_some_and(|(_, ts)| ts.iter().any(|t| matches!(t, allium_elab::compose::Trailing::Wait(_)))))) {
        let name = DEADLOCK.to_string();
        let mut vs = Vec::new();
        for (di, cell, asg) in &cells {
            let d = &designs[*di];
            let Some(co) = outcome_of(d, asg) else { continue };
            let (word, bound, trace, search) = match (&co.deadlock, co.complete()) {
                (Some(t), _) => (Word::Fails, format!("{} steps", t.len), Some(t.clone()), format!("a deadlock in {} steps{within}", t.len)),
                (None, true) => (Word::NoViolationWithin, scope_text.clone(), None, format!("no deadlock in {} explorations ({})", co.explorations, scope_text)),
                (None, false) => (Word::UnknownWithin, scope_text.clone(), None, "no deadlock found, but the search was cut short".into()),
            };
            let rests_on = rests_on(d, &name, word, trace.as_ref(), &co.fired, &scope_text);
            vs.push(CellVerdict {
                cell: cell.clone(),
                word,
                bound,
                depends_on: Vec::new(),
                rests_on,
                assuming: Vec::new(),
                breaking: Vec::new(),
                uses: Vec::new(),
                fails_under: trace.as_ref().map(|t| fails_under(&d.model, t)).unwrap_or_default(),
                proof: "none: the tool checks for deadlock by search only".into(),
                search,
                trace,
                exercised: None,
                reach: None,
                warnings: Vec::new(),
                to_raise: None,
                random: None,
                beyond: None,
                kernel_trusted: Vec::new(),
                entered: None,
            });
        }
        entries.push(ClaimEntry {
            kind: "deadlock".into(),
            contract: None,
            private: false,
            owner: "the tool (PRIN-12: CSP's deadlock, read as quiescence of the design)".into(),
            name: name.clone(),
            text: "no reachable state in which a send waits for a take nobody has made and no step of the design can happen (a provider's fault on its own is not progress)".into(),
            cells: vs,
            word: None,
            lines: Vec::new(),
        });
        claim_names.push((name, ClaimRole::Guarantee));
    }
    // Everything recorded instead of elaborated, assumed or found, across designs.
    let mut findings = own_frame_findings;
    let mut assumed = Vec::new();
    let mut seen_notes: Vec<(String, Vec<String>)> = Vec::new();
    for d in &designs {
        for n in &d.e.notes {
            let key = format!("{:?}|{}", n.kind, n.text);
            match seen_notes.iter_mut().find(|(k, _)| *k == key) {
                Some((_, ds)) => ds.push(d.label()),
                None => seen_notes.push((key, vec![d.label()])),
            }
        }
    }
    for (key, ds) in &seen_notes {
        let (kind, text) = key.split_once('|').unwrap();
        let note = designs.iter().flat_map(|d| d.e.notes.iter()).find(|n| format!("{:?}", n.kind) == kind && n.text == text).unwrap();
        let only = if ds.len() < designs.len() { format!(" [{} only]", ds.join("; ")) } else { String::new() };
        let at = if note.line > 0 { format!("{}:{}  ", note.line, note.column) } else { String::new() };
        match note.kind {
            NoteKind::NotElaborated | NoteKind::Deferred | NoteKind::NotYetExpressible => entries.push(ClaimEntry {
                kind: note.kind.heading().to_string(),
                contract: None,
                private: false,
                owner: String::new(),
                name: if note.line > 0 { format!("{}:{}", note.line, note.column) } else { "-".into() },
                text: format!("{}{only}", note.text),
                cells: Vec::new(),
                word: Some(Word::NotElaborated),
                lines: Vec::new(),
            }),
            NoteKind::Assumed => assumed.push(format!("{at}{}{only}", note.text)),
            NoteKind::Finding => findings.push(format!("{at}{}{only}", note.text)),
        }
    }
    let measure = if designs.iter().any(|d| d.e.notes.iter().any(|n| n.text.contains("elaborated as unconstrained"))) {
        format!(", and an undeclared measure as any number up to {}", opts.scope.numbers)
    } else {
        String::new()
    };
    assumed.push(format!(
        "the explorer reads opening values and givens as part of each instance (every value within the scope){measure}"
    ));
    // Steps: per design's model, by name.
    let mut step_names: Vec<(String, String)> = Vec::new();
    for d in &designs {
        for s in &d.model.steps {
            if !step_names.iter().any(|(n, _)| n == &s.signature) {
                step_names.push((s.signature.clone(), s.origin.clone()));
            }
        }
    }
    let mut steps = Vec::new();
    for (sig, origin) in step_names {
        let mut fired = Vec::new();
        for (di, cell, asg) in &cells {
            let d = &designs[*di];
            let n = d.model.steps.iter().position(|s| s.signature == sig).and_then(|si| outcome_of(d, asg).map(|co| co.fired[si]));
            fired.push((cell.clone(), n));
        }
        steps.push(StepLine { step: sig, origin, fired });
    }
    let (never_taken, ignored) = never_taken_and_ignored(&designs, &cells, &bindings, &settings, &outcome_of);
    // The tool's own limits and failures, and performance.
    let mut performance = Vec::new();
    for d in &designs {
        let x = &d.exploration;
        let tag = if d.choice.is_empty() { "as written".into() } else { d.label() };
        let refused: Vec<String> = x.census.refused.iter().map(|(r, n)| format!("{n} by {}", crate::scopes::refinement_words(r))).collect();
        performance.push(format!(
            "{tag}: {} instances ({} interpretations; {} candidates discarded{}); {:.1} s",
            x.instances,
            x.census.interpretations,
            x.census.rejected_by_where,
            if refused.is_empty() { String::new() } else { format!(": {}", refused.join(", ")) },
            x.elapsed.as_secs_f64()
        ));
        for co in &x.cells {
            performance.push(format!(
                "  {}: {} explorations, {} states, {} steps taken, {:.2} s",
                co.alts.join(", "),
                co.explorations,
                co.states,
                co.transitions,
                co.elapsed.as_secs_f64()
            ));
            if co.restricted_states > 0 {
                performance.push(format!("    and {} states in searches restricted to some claims", co.restricted_states));
            }
            for cap in &co.capped {
                // How far a budget's cut search got (O1, 2026-12-21).
                let got = match (&co.cut, cap.contains("budget")) {
                    (Some(c), true) => format!(
                        "; how far it got: {} states expanded, {} found but not expanded, every run up to {} step{} checked in full",
                        c.expanded,
                        c.waiting,
                        c.checked,
                        if c.checked == 1 { "" } else { "s" }
                    ),
                    _ => String::new(),
                };
                tool.push(format!("{tag}, {}: {cap}{got}; the verdicts there are at best unknown within the scope", co.alts.join(", ")));
            }
            for e in &co.errors {
                tool.push(format!("{tag}, {}: the explorer could not run a step: {e}", co.alts.join(", ")));
            }
            if co.not_run > 0 {
                tool.push(format!("{tag}, {}: {} explorations not run", co.alts.join(", "), co.not_run));
            }
        }
        if let Some(t) = &x.timed_out {
            tool.push(format!("{tag}: {t}"));
        }
        for e in x.census.errors.iter().chain(&x.errors) {
            tool.push(format!("{tag}: {e}"));
        }
        for u in &d.model.unread {
            tool.push(format!("{tag}: the explorer cannot interpret `{u}`"));
        }
    }
    let run_details = designs.iter().flat_map(|d| run_details(&if d.choice.is_empty() { "as written".into() } else { d.label() }, &d.exploration.run)).collect();
    if tool.is_empty() {
        tool.push("none: every exploration ran to its bound, within the memory budget and the time budget".into());
    }
    let columns: Vec<String> = claim_names.iter().map(|(n, _)| n.clone()).collect();
    let mut library_claims: Vec<allium_elab::compose::LibraryClaim> = Vec::new();
    for d in &designs {
        for x in d.composition().map(|c| c.basis.library_claims.clone()).unwrap_or_default() {
            if !library_claims.contains(&x) {
                library_claims.push(x);
            }
        }
    }
    Ledger {
        component: d0.e.component.clone(),
        library_claims,
        scope: scope_text,
        scope_options: opts.scope.options(),
        scope_is_default: opts.scope.same_bound(&Scope::default()),
        bindings,
        settings,
        fixed,
        inferred: {
            let mut xs: Vec<String> = Vec::new();
            for d in &designs {
                for x in d.composition().map(|c| c.basis.inferred.as_slice()).unwrap_or_default() {
                    if !xs.contains(x) {
                        xs.push(x.clone());
                    }
                }
            }
            xs
        },
        providers,
        columns,
        cells: cells.into_iter().map(|(_, c, _)| c).collect(),
        entries,
        steps,
        findings,
        assumed,
        tool,
        performance,
        run_details,
        timing,
        symmetry: if opts.scope.symmetry {
            "instances that differ only by renaming the elements of an open type are explored once (the least of each class); the spec cannot name an element, so renaming preserves every verdict".into()
        } else {
            "off: every instance is explored".into()
        },
        reductions: reductions_text(opts, &designs),
        never_taken,
        ignored,
        extensions: Vec::new(),
        worlds: Vec::new(),
        scope_lines: Vec::new(),
        filtered: Vec::new(),
        asked: None,
        record_notes: Vec::new(),
        record_text: None,
        failed_proofs_text: None,
        run_rests_on: Vec::new(),
        pairs: Vec::new(),
        not_promised: Vec::new(),
        budgets: Vec::new(),
        trusted: Vec::new(),
        reused: Vec::new(),
    }
}

/// The run's "rests on" lines, the pair-search lines, the "not promised" lines, and per two-run
/// claim the line saying how its pairs were searched.
type RunLines = (Vec<String>, Vec<String>, Vec<String>, Vec<(String, String)>);

/// Each line of `text` longer than `width` characters, broken at spaces into lines of at most
/// `width` (a word longer than that stays whole), continued with two spaces more than the line's
/// own indent.
fn wrap_lines(text: &str, width: usize) -> String {
    let mut out = String::new();
    for line in text.split_inclusive('\n') {
        let (body, nl) = match line.strip_suffix('\n') {
            Some(b) => (b, "\n"),
            None => (line, ""),
        };
        if body.chars().count() <= width {
            out.push_str(line);
            continue;
        }
        let indent = body.len() - body.trim_start().len();
        let lead = if body.trim_start().starts_with("- ") { indent + 2 } else { indent + 2 };
        let pad = " ".repeat(lead);
        let mut cur = String::from(&body[..indent]);
        let mut first = true;
        for word in body.trim_start().split(' ') {
            let room = cur.chars().count() + 1 + word.chars().count();
            if !first && room > width && cur.trim().len() > 0 {
                out.push_str(cur.trim_end());
                out.push('\n');
                cur = pad.clone();
            } else if !first {
                cur.push(' ');
            }
            cur.push_str(word);
            first = false;
        }
        out.push_str(cur.trim_end());
        out.push_str(nl);
    }
    out
}

/// "library versions run: ...": every library reached through the spec's imports (directly or as
/// one library uses another), with its version, and, where a library's manifest asks for a version
/// of another library other than the one run, what it asks for. `None` where no import reached one.
/// The component that satisfies the contract a claim comes from, in words: `Book` (here `book`)
/// for a held instance, or the design's own component where it is the one that satisfies it
/// (2026-12-22: before, always the composition, which holds the instance but satisfies nothing).
fn satisfier(d: &Design, claim: &str) -> String {
    match d.composition().and_then(|c| c.basis.contract_claims.iter().find(|(n, _, _)| n == claim)) {
        Some((_, inst, comp)) if comp != &d.e.component => format!("`{comp}` (here `{inst}`)"),
        _ => format!("`{}`", d.e.component),
    }
}

/// `ledger 3`, or a library file's path `ledger.allium (library ledger, version 3)`, in words:
/// `ledger` version 3.
fn library_words(library: &str) -> String {
    let inner = library.split_once("(library ").and_then(|(_, r)| r.strip_suffix(')')).unwrap_or(library);
    match inner.split_once(", version ").or_else(|| inner.rsplit_once(' ')) {
        Some((n, v)) if v.chars().all(|c| c.is_ascii_digit()) => format!("`{n}` version {v}"),
        _ => format!("`{inner}`"),
    }
}

fn libraries_reached(libs: &[LibraryFile], loaded: Option<&allium_pkg::Loaded>) -> Option<String> {
    let loaded = loaded?;
    let reached: Vec<&allium_pkg::LoadedLibrary> = loaded
        .libraries
        .iter()
        .filter(|l| libs.iter().any(|f| f.path == format!("{}.allium (library {}, version {})", l.name, l.name, l.version)))
        .collect();
    if reached.is_empty() {
        return None;
    }
    let mut names: Vec<String> = reached.iter().map(|l| format!("{} {}", l.name, l.version)).collect();
    names.sort();
    let mut asks = Vec::new();
    for l in &reached {
        let Ok(text) = std::fs::read_to_string(l.file.with_file_name("allium.library")) else { continue };
        let Ok(m) = allium_pkg::formats::LibraryManifest::parse("allium.library", &text) else { continue };
        for u in &m.uses {
            if let Some(run) = reached.iter().find(|r| r.name == u.library).filter(|r| r.version != u.min) {
                asks.push(format!(
                    "{} {}'s manifest asks for {} {} or later, and this run composes it with {} {}{}",
                    l.name,
                    l.version,
                    u.library,
                    u.min,
                    u.library,
                    run.version,
                    if run.version > u.min { format!(": the library's author stated it against {} {}, not {}", u.library, u.min, run.version) } else { String::new() }
                ));
            }
        }
    }
    asks.sort();
    let mut line = format!("library versions run: {}", names.join(", "));
    if !asks.is_empty() {
        line.push_str(&format!(" ({})", asks.join("; ")));
    }
    Some(line)
}

/// What each design adds to the ledger for the forms of 2026-12-14: the run's own "rests on"
/// lines (libraries run, failure domains), the search of pairs of runs and what the conditions
/// of two-run claims leave out. Read before the designs are assembled.
fn run_lines(designs: &[Design]) -> RunLines {
    let mut rests = Vec::new();
    let mut pairs = Vec::new();
    let mut np = Vec::new();
    let mut search = Vec::new();
    let mut libs: BTreeSet<String> = BTreeSet::new();
    for d in designs {
        let Some(c) = d.composition() else { continue };
        for p in &c.providers {
            if let Some((l, v)) = &p.library {
                libs.insert(format!("{l} {v}"));
            }
        }
        for l in &c.basis.failure_domains {
            if !rests.contains(l) {
                rests.push(l.clone());
            }
        }
        let tag = if d.choice.is_empty() { String::new() } else { format!(" ({})", d.choice.iter().map(|(b, p)| format!("{b} = {p}")).collect::<Vec<_>>().join(", ")) };
        for cell in &d.exploration.cells {
            if cell.pairs.states == 0 {
                continue;
            }
            let line = format!(
                "pairs of runs{tag}: every reachable state without symmetry ({} states over {} explorations), {} classes the two-run claims tell apart, {} ordered pairs of different classes evaluated{}",
                cell.pairs.states,
                cell.explorations,
                cell.pairs.classes,
                cell.pairs.pairs,
                if cell.pairs.capped { "; a budget stopped it, so pairs beyond it were not evaluated" } else { "" }
            );
            pairs.push(line.clone());
            for (i, c) in d.model.claims.iter().enumerate() {
                if c.role == ClaimRole::TwoRun {
                    // How many pairs met the claim's condition (cold review H8).
                    let met = match cell.pairs.met.get(&i) {
                        Some(n) => format!("; {n} of the {} pairs met its condition", cell.pairs.pairs),
                        None if d.model.claims.iter().any(|k| k.name.starts_with(&format!("{}.$if-", c.name))) => format!("; none of the {} pairs met its condition", cell.pairs.pairs),
                        None => String::new(),
                    };
                    search.push((c.name.clone(), format!("{line}{met}")));
                }
                let Some(shown) = cell.not_promised.get(&i) else { continue };
                for (part, t, concl) in shown {
                    np.push(format!("`{}`{tag}, where `{part}` fails (conclusion {}): {}", c.name, if *concl { "holds" } else { "does not hold" }, t.note));
                    let mut body = String::new();
                    trace_lines(&mut body, t, "    ");
                    np.push(body.trim_end().to_string());
                }
            }
        }
    }
    if !libs.is_empty() {
        rests.insert(0, format!("library versions run: {}", libs.into_iter().collect::<Vec<_>>().join(", ")));
    }
    (rests, pairs, np, search)
}

/// The name of the tool's deadlock check in the table (provisional).
pub const DEADLOCK: &str = "deadlock-free";

/// A cell's search outcome, looked up by its design and settings.
type OutcomeOf = dyn Fn(&Design, &[(String, String)]) -> Option<CellOutcome>;

/// An ignored input: the step, why, and how often it was taken in each cell.
type IgnoredLine = (String, String, Vec<(Cell, u64)>);

/// Steps never taken in a cell, with the claims each could affect; and the inputs ignored.
fn never_taken_and_ignored(
    designs: &[Design],
    cells: &[DesignCell],
    bindings: &[(String, Vec<String>)],
    settings: &[(String, Vec<String>)],
    outcome_of: &OutcomeOf,
) -> (Vec<String>, Vec<String>) {
    // Per step name: (what it is, the claims it could affect, cells never, cells taken with counts).
    let mut never: Vec<(String, String, BTreeSet<String>, Vec<Cell>)> = Vec::new();
    let mut ignored: Vec<IgnoredLine> = Vec::new();
    for (di, cell, asg) in cells {
        let d = &designs[*di];
        let Some(co) = outcome_of(d, asg) else { continue };
        let Some(c) = d.composition() else { continue };
        let reach = influence(c);
        for (si, st) in d.model.steps.iter().enumerate() {
            let n = co.fired.get(si).copied().unwrap_or(0);
            if let Some(why) = c.basis.ignored.get(&st.name) {
                match ignored.iter_mut().find(|(s, _, _)| s == &st.signature) {
                    Some(x) => x.2.push((cell.clone(), n)),
                    None => ignored.push((st.signature.clone(), why.clone(), vec![(cell.clone(), n)])),
                }
            }
            if n > 0 {
                continue;
            }
            let what = match c.steps.get(&st.name) {
                Some(allium_elab::compose::StepRole::Provider(pa)) => format!("{}'s own `{}` (bound to `{}`): its model allows it; no run of the cell shows it", pa.provider, pa.action, pa.binding),
                Some(allium_elab::compose::StepRole::Action { .. }) => "a component's action, or an arm of one, never taken".to_string(),
                _ => "a step of the environment never taken".to_string(),
            };
            let affects: BTreeSet<String> = reach.get(&st.name).cloned().unwrap_or_default();
            match never.iter_mut().find(|(s, _, _, _)| s == &st.signature) {
                Some(x) => {
                    x.2.extend(affects);
                    x.3.push(cell.clone());
                }
                None => never.push((st.signature.clone(), what, affects, vec![cell.clone()])),
            }
        }
    }
    let label = |cs: &[Cell]| -> String {
        let all = cells.len();
        if cs.len() == all {
            "every cell".to_string()
        } else {
            cs.iter().map(|c| cell_label(bindings, settings, c)).collect::<Vec<_>>().join("; ")
        }
    };
    let mut out = Vec::new();
    for (sig, what, affects, cs) in &never {
        let claims = if affects.is_empty() {
            "no claim reads anything it changes, directly or through other steps".to_string()
        } else {
            format!("it could affect {}", allium_elab::system::and_list(&affects.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>()))
        };
        out.push(format!("{sig}: never taken in {}. {what}; {claims}", label(cs)));
    }
    let mut ign = Vec::new();
    for (sig, why, cs) in &ignored {
        let total: u64 = cs.iter().map(|(_, n)| n).sum();
        let taken: Vec<Cell> = cs.iter().filter(|(_, n)| *n > 0).map(|(c, _)| c.clone()).collect();
        let where_ = if taken.is_empty() { "in no cell".to_string() } else { format!("in {}", label(&taken)) };
        ign.push(format!("{sig}: {why}; taken {where_} ({total} times in all)"));
    }
    (out, ign)
}

/// For each step, the claims it could affect: those reading state it writes, directly or through
/// other steps whose guards or effects read it (cone of influence, over the flat component).
fn influence(c: &allium_elab::compose::Composition) -> HashMap<String, BTreeSet<String>> {
    use allium_surface::ast::{Effect, Expr, ExprKind};
    fn names(e: &Expr, out: &mut BTreeSet<String>) {
        if let ExprKind::Name(n) = &e.kind {
            out.insert(n.clone());
        }
        for ch in e.children() {
            names(ch, out);
        }
    }
    fn effect_rw(e: &Effect, reads: &mut BTreeSet<String>, writes: &mut BTreeSet<String>) {
        match e {
            Effect::Assign { target, value } | Effect::Becomes { target, value } => {
                match &target.kind {
                    ExprKind::Name(n) => {
                        writes.insert(n.clone());
                    }
                    ExprKind::Apply { function, args } => {
                        if let ExprKind::Name(n) = &function.kind {
                            writes.insert(n.clone());
                        }
                        for a in args {
                            names(&a.value, reads);
                        }
                    }
                    _ => {}
                }
                names(value, reads);
            }
            Effect::Every { effect, .. } => effect_rw(effect, reads, writes),
            Effect::Match(m) => {
                names(&m.scrutinee, reads);
                for a in &m.arms {
                    for x in &a.effects {
                        effect_rw(x, reads, writes);
                    }
                }
            }
            Effect::Bare(x) => names(x, reads),
            Effect::Nothing(_) => {}
        }
    }
    let states: BTreeSet<String> = c.states.keys().cloned().collect();
    let mut steps: Vec<(String, BTreeSet<String>, BTreeSet<String>)> = Vec::new();
    let mut claims: Vec<(String, BTreeSet<String>)> = Vec::new();
    for item in &c.flat.items {
        let Item::Component(k) = item else { continue };
        for m in &k.members {
            match m {
                Member::Action(a) => {
                    let (mut r, mut w) = (BTreeSet::new(), BTreeSet::new());
                    for g in &a.guard {
                        names(g, &mut r);
                    }
                    for e in a.effect_list() {
                        effect_rw(e, &mut r, &mut w);
                    }
                    r.retain(|x| states.contains(x));
                    steps.push((a.name.text.clone(), r, w));
                }
                Member::Claim(k) => {
                    let mut r = BTreeSet::new();
                    if let Some(b) = &k.body {
                        names(b, &mut r);
                    }
                    r.retain(|x| states.contains(x));
                    claims.push((k.name.text.clone(), r));
                }
                _ => {}
            }
        }
    }
    let mut out: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (claim, reads) in &claims {
        // Every state that can influence what the claim reads.
        let mut relevant = reads.clone();
        loop {
            let before = relevant.len();
            for (_, r, w) in &steps {
                if w.iter().any(|x| relevant.contains(x)) {
                    relevant.extend(r.iter().cloned());
                }
            }
            if relevant.len() == before {
                break;
            }
        }
        for (name, _, w) in &steps {
            if w.iter().any(|x| relevant.contains(x)) {
                out.entry(name.clone()).or_default().insert(claim.clone());
            }
        }
    }
    out
}

/// Everything a verdict rests on (PRIN-11): what its run takes (a failure) or what its search or
/// proof covers (any other verdict).
/// The instances whose behaviour can reach what each claim reads (its cone), by claim name: the
/// fields the claim reads, then every step that writes one of them, and what that step reads,
/// until nothing is added (the footprints partial-order reduction uses, read off the kernel
/// terms). An instance is a field's owner, or the instance whose event starts a step (a host's
/// `crashes`, a clock's `ticks`). A step whose shape is not recognised reaches every field.
/// A claim with no entry reaches everything, as before.
pub fn claim_cones(m: &Model) -> HashMap<String, BTreeSet<String>> {
    use crate::exec::Entry;
    use crate::footprint::{Analyser, StepFootprint};
    let analyser = Analyser::new(&m.prog, m.state_mk, m.fields.len());
    let steps: Vec<StepFootprint> = m
        .steps
        .iter()
        .map(|s| match &m.prog.entries[s.ctor as usize] {
            Entry::Ctor { ty, .. } => analyser.step(ty, 1 + s.n_params + s.n_hidden, s.n_hyps),
            _ => StepFootprint::default(),
        })
        .collect();
    let owner = |f: &str| f.split('.').next().unwrap_or(f).to_string();
    let mut out = HashMap::new();
    for c in &m.claims {
        let reads = match &m.prog.entries[c.cid as usize] {
            Entry::Def { term, .. } => analyser.claim(term),
            _ => continue,
        };
        let mut fields: BTreeSet<usize> = reads.iter().map(|l| l.field).collect();
        let mut taken: BTreeSet<usize> = BTreeSet::new();
        loop {
            let before = (fields.len(), taken.len());
            for (i, fp) in steps.iter().enumerate() {
                if taken.contains(&i) {
                    continue;
                }
                if !fp.exact || fp.writes.iter().any(|l| fields.contains(&l.field)) {
                    taken.insert(i);
                    if !fp.exact {
                        fields.extend(0..m.fields.len());
                    }
                    fields.extend(fp.reads.iter().chain(fp.hyps.iter().flatten()).map(|l| l.field));
                }
            }
            if (fields.len(), taken.len()) == before {
                break;
            }
        }
        let mut insts: BTreeSet<String> = fields.iter().filter_map(|f| m.fields.get(*f)).map(|f| owner(f)).collect();
        insts.extend(taken.iter().map(|i| owner(m.steps[*i].name.split(' ').next().unwrap_or(""))));
        out.insert(c.name.clone(), insts);
    }
    out
}

fn rests_on(d: &Design, claim: &str, word: Word, trace: Option<&Trace>, fired: &[u64], scope: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let push = |out: &mut Vec<String>, x: String| {
        if !out.contains(&x) {
            out.push(x);
        }
    };
    let Some(c) = d.composition() else {
        if matches!(word, Word::NoViolationWithin | Word::UnknownWithin) {
            out.push(scope_words(scope));
        }
        return out;
    };
    let failing = word == Word::Fails;
    // The steps the verdict involves: those the run takes, or every step the search took (a
    // proof covers every step).
    let steps: Vec<&str> = match (word, trace) {
        (Word::Fails, Some(t)) => t.step_ids.iter().map(|i| d.model.steps[*i].name.as_str()).collect(),
        (Word::Holds, _) => d.model.steps.iter().map(|s| s.name.as_str()).collect(),
        // A claim decided by computation involves no step.
        (Word::ProvedComputed | Word::Refuted, _) => Vec::new(),
        _ => d.model.steps.iter().enumerate().filter(|(i, _)| fired.get(*i).is_some_and(|n| *n > 0)).map(|(_, s)| s.name.as_str()).collect(),
    };
    for p in c.basis.claim_placeholders.get(claim).into_iter().flatten() {
        push(&mut out, format!("placeholder: {p}"));
    }
    for st in &steps {
        for p in c.basis.step_placeholders.get(*st).into_iter().flatten() {
            push(&mut out, format!("placeholder: {p}"));
        }
    }
    // A placeholder where a type goes is an opaque type in every run.
    for p in allium_surface::parser::placeholder_types(&c.flat) {
        push(&mut out, format!("placeholder (an opaque type): {p}"));
    }
    if !failing {
        for p in &c.basis.design_placeholders {
            push(&mut out, format!("placeholder: {p}"));
        }
    }
    // The provider models: those taking part in the run, or every one the design runs.
    let mut insts: BTreeSet<String> = BTreeSet::new();
    for st in &steps {
        match c.basis.participants.get(*st) {
            Some(ps) => insts.extend(ps.iter().cloned()),
            None => match c.steps.get(*st) {
                Some(allium_elab::compose::StepRole::Provider(pa)) => {
                    insts.insert(pa.binding.clone());
                }
                Some(allium_elab::compose::StepRole::Action { with: Some(pa) }) => {
                    insts.insert(pa.binding.clone());
                }
                _ => {}
            },
        }
    }
    // What the claim's verdict can rest on: the instances in its cone (the cold review of 14:
    // a claim was listed as resting on queues it cannot see). A claim decided by computation
    // reads no state and rests on no model.
    let computed = matches!(word, Word::ProvedComputed | Word::Refuted);
    let cone = d.cones.get(claim);
    let reaches = |b: &str| !computed && cone.is_none_or(|k| k.contains(b) || k.contains(b.split('/').next().unwrap_or(b)));
    for p in &c.providers {
        let not_run = p.role.contains("not run");
        // Every model the search ran, as before (a model can matter through a step a narrowing
        // removed, which no footprint shows); its declared simplifications only where the claim's
        // footprint reaches it.
        if !not_run && !computed && (!failing || insts.contains(&p.binding)) {
            push(&mut out, format!("model: {} as `{}`", p.describe(), p.binding));
            // What is declared gentler than the real thing about it (METHOD-6).
            for x in c.basis.provider_asserts.get(&p.binding).into_iter().flatten().filter(|_| failing || p.holds_state || reaches(&p.binding)) {
                push(&mut out, format!("declared simplification: {x}"));
            }
            // A written `asserts` that narrows the model (decided 2026-12-13).
            for x in c.basis.narrowings.get(&p.binding).into_iter().flatten() {
                push(&mut out, format!("assumption: {x}"));
            }
        }
    }
    // The failure default's simplification (decided 2026-12-17, question 2), wherever the run
    // takes part in a host things are placed on or any of its members (every verdict of a search).
    for (h, (members, x)) in &c.basis.fail_stop {
        let near = reaches(h) || members.iter().any(|m| reaches(m));
        if (!failing && near) || insts.contains(h) || members.iter().any(|m| insts.contains(m)) {
            // An assumption: a proof resting on it reads "proved, assuming" (decided 2026-12-18,
            // R1), and the ledger re-checks the claim without it.
            push(&mut out, format!("failure model (the default, stated): {x}"));
        }
    }
    // Opt-in restart bounds (2026-12-18), wherever the run takes part in the member.
    for (m, x) in &c.basis.restart_bounds {
        if (!failing && reaches(m)) || insts.contains(m) {
            push(&mut out, format!("restart bound (opt-in): {x}"));
        }
    }
    for x in &c.basis.simplifications {
        push(&mut out, format!("declared simplification: {x}"));
    }
    for x in c.basis.durability.get(claim).into_iter().flatten() {
        push(&mut out, format!("durability promise: {x}"));
    }
    // Conditions on givens narrow every instance.
    for item in &c.flat.items {
        let Item::Component(k) = item else { continue };
        for m in &k.members {
            let Member::Given(g) = m else { continue };
            if let Some(w) = &g.where_clause {
                push(&mut out, format!("given `{}` where {}", g.name.text, allium_surface::printer::expr(w)));
            }
            // A named assumption of the world narrows every instance too (core forms Q10).
            if let Some(f) = g.fact.as_ref().filter(|_| g.result.name.text == allium_elab::compose::ASSUMPTION && !unread_assumption(d, &g.name.text)) {
                push(&mut out, format!("assumption `{}` (asserted, not proved): {}", g.name.text, allium_surface::printer::expr(f)));
            }
            for n in &g.narrowed {
                push(&mut out, format!("given `{}` |> {}", g.name.text, allium_surface::printer::expr(n)));
            }
        }
    }
    if !failing {
        for x in &c.basis.not_run {
            let short = x.split(':').next().unwrap_or(x);
            push(&mut out, format!("left out: {short} (cone of influence)"));
        }
    }
    if matches!(word, Word::NoViolationWithin | Word::UnknownWithin) {
        push(&mut out, scope_words(scope));
    }
    out
}

/// `scope `quick`: ...` as what a verdict rests on.
fn scope_words(scope: &str) -> String {
    if scope.starts_with("scope ") {
        scope.to_string()
    } else {
        format!("the scope: {scope}")
    }
}

/// What the reductions within instances did, over every design and cell.
fn reductions_text(opts: &Options, designs: &[Design]) -> Vec<String> {
    let cells: Vec<&CellOutcome> = designs.iter().flat_map(|d| &d.exploration.cells).collect();
    let mut out = Vec::new();
    if opts.scope.state_symmetry {
        let sym: u64 = cells.iter().map(|c| c.reductions.symmetric_explorations).sum();
        let all: u64 = cells.iter().map(|c| c.explorations).sum();
        let order = cells.iter().map(|c| c.reductions.largest_group).max().unwrap_or(0);
        let renamed: u64 = cells.iter().map(|c| c.reductions.renamed).sum();
        let mut examples: BTreeSet<&String> = BTreeSet::new();
        for c in &cells {
            examples.extend(c.reductions.renamings.iter());
        }
        let examples: Vec<&str> = examples.iter().take(4).map(|s| s.as_str()).collect();
        out.push(if sym == 0 {
            format!("within an instance: no instance in the scope has a renaming that fixes every given and setting, so no states were merged ({all} explorations)")
        } else {
            format!(
                "within an instance: states that differ only by a renaming fixing every given and setting are explored once; {sym} of {all} explorations had such renamings (groups of order up to {order}; for example {}); {renamed} successor states were replaced by a renaming",
                examples.join("; ")
            )
        });
    } else {
        out.push("within an instance: off (`--no-symmetry`): every state is explored".into());
    }
    if opts.scope.por {
        let reduced: u64 = cells.iter().map(|c| c.reductions.reduced).sum();
        let full: u64 = cells.iter().map(|c| c.reductions.full).sum();
        let mut off: BTreeSet<&String> = BTreeSet::new();
        for c in &cells {
            off.extend(c.reductions.por_off.iter());
        }
        out.push(format!(
            "partial-order reduction (strong stubborn sets, Valmari; none of their enabled steps visible to the claims checked, Peled; cycle proviso): {reduced} states expanded through a smaller set of steps, {full} in full; steps a reduced expansion fires do not count against `--steps`, so no violation within the bound is lost, but a counterexample may be longer than the shortest, and is marked where it may be; a violation met in a run longer than the bound is reported apart, never as the verdict"
        ));
        for o in off {
            out.push(format!("partial-order reduction not used in some explorations: {o}"));
        }
    } else {
        out.push("partial-order reduction: off (the default; `--por` turns it on): every enabled step is fired from every state".into());
    }
    if opts.scope.random_runs > 0 {
        let runs: u64 = cells.iter().map(|c| c.random_runs).sum();
        let steps: u64 = cells.iter().map(|c| c.random_steps).sum();
        out.push(format!(
            "random runs: {runs} runs of up to {} steps ({steps} steps in all); a violation one finds is reported as found by a random run, never as a verdict within the scope",
            opts.scope.random_depth
        ));
    }
    out
}

/// A duration in milliseconds, for a proof attempt.
fn millis(d: Duration) -> String {
    format!("{} ms", d.as_millis())
}

/// The axioms a proof rests on (the kernel's `axioms_of`), grouped: the conditions on the world
/// the spec states, the equality decisions updates need, and the rest of the world as declared.
fn axioms_text(rests_on: &[String]) -> Vec<String> {
    let mut conditions = Vec::new();
    let mut decide = Vec::new();
    let mut world = Vec::new();
    let mut other = Vec::new();
    for n in rests_on {
        if n.ends_with(".where") || n.ends_with(".filter") || n.ends_with(".identity") || n.ends_with(".assumption") {
            conditions.push(world_word(n));
        } else if let Some(t) = n.strip_suffix(".decide") {
            decide.push(t.to_string());
        } else if n.ends_with(".opening") || !n.contains("List.") && !n.contains("finite-sum") {
            world.push(n.clone());
        } else {
            other.push(n.clone());
        }
    }
    let mut out = Vec::new();
    if !conditions.is_empty() {
        out.push(format!("axioms: the spec's conditions on the world ({})", conditions.join("; ")));
    }
    if !decide.is_empty() {
        out.push(format!("axioms: any two values can be told apart, of {}", decide.join(", ")));
    }
    if !world.is_empty() {
        out.push(format!("axioms: the world as declared, every value open ({})", world.join(", ")));
    }
    if !other.is_empty() {
        out.push(format!("axioms of the prelude: {}", other.join(", ")));
    }
    out
}

/// An obligation still open: its headline, and why it is open.
type Obligation = (String, String);

/// A cell, with the design it belongs to and its full assignment of settings.
type DesignCell = (usize, Cell, Vec<(String, String)>);

fn cell_label(bindings: &[(String, Vec<String>)], settings: &[(String, Vec<String>)], c: &Cell) -> String {
    bindings
        .iter()
        .map(|(n, _)| n)
        .chain(settings.iter().map(|(n, _)| n))
        .zip(c.values())
        .map(|(n, v)| format!("{n} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

// ---- Printing ------------------------------------------------------------------------------

fn short(v: &CellVerdict) -> String {
    match v.word {
        Word::Fails => format!("{} ({})", v.word.text(), v.bound),
        Word::FailsLoop => format!("fails (model, {})", v.bound),
        Word::Refuted => format!("refuted by proof ({})", v.bound),
        Word::ProbabilityExactly => format!("probability {}", v.bound.split(" (").next().unwrap_or(&v.bound)),
        Word::ProbabilityBetween => format!("probability {} over schedulers", v.bound.split(" (").next().unwrap_or(&v.bound)),
        w => w.text().to_string(),
    }
}

fn trace_lines(o: &mut String, t: &Trace, indent: &str) {
    let _ = writeln!(o, "{indent}settings: {}", t.settings);
    let _ = writeln!(o, "{indent}instance: {}", t.instance);
    for (i, s) in t.steps.iter().enumerate() {
        let _ = writeln!(o, "{indent}  {}. {s}", i + 1);
    }
    let _ = writeln!(o, "{indent}in short: {}", t.summary);
    if !t.note.is_empty() {
        let _ = writeln!(o, "{indent}{}", t.note);
    }
}

impl Ledger {
    fn dims(&self) -> Vec<(String, Vec<String>)> {
        self.bindings.iter().chain(&self.settings).cloned().collect()
    }

    fn label(&self, c: &Cell) -> String {
        cell_label(&self.bindings, &self.settings, c)
    }

    /// A group of cells, as briefly as the dimensions allow: `db = DurableStore (any ack-point)`.
    fn group_label(&self, cs: &[&Cell]) -> String {
        let dims = self.dims();
        let vals: Vec<BTreeSet<String>> = (0..dims.len()).map(|i| cs.iter().map(|c| c.values()[i].clone()).collect()).collect();
        let product: usize = vals.iter().map(|v| v.len()).product();
        if product != cs.len() {
            return cs.iter().map(|c| self.label(c)).collect::<Vec<_>>().join("; ");
        }
        let mut fixed = Vec::new();
        let mut any = Vec::new();
        for ((n, alts), v) in dims.iter().zip(&vals) {
            if v.len() == alts.len() && alts.len() > 1 {
                any.push(format!("any {n}"));
            } else {
                fixed.push(format!("{n} = {}", v.iter().cloned().collect::<Vec<_>>().join(" or ")));
            }
        }
        match (fixed.is_empty(), any.is_empty()) {
            (true, _) => "every cell".into(),
            (false, true) => fixed.join(", "),
            (false, false) => format!("{} ({})", fixed.join(", "), any.join(", ")),
        }
    }

    /// The report as printed: [`Ledger::human`] with every summary line after the table wrapped
    /// at 120 columns, so the summary reads on its own in a terminal or a review (cold review of
    /// 14, round 3). The text is the same word for word.
    pub fn printed(&self) -> String {
        let h = self.human();
        let Some(table) = h.find("\n== summary ==\n") else { return h };
        // The table ends at the first blank line after its header.
        // Past the lines a failing library check leads with (E1), written already wrapped.
        let lead = self.library_failures();
        let lead_len = if lead.is_empty() { 0 } else { lead.iter().map(|l| wrap_lines(l, 120).len() + 1).sum::<usize>() + 1 };
        let body = table + "\n== summary ==\n\n".len() + lead_len;
        let Some(end_of_table) = h[body..].find("\n\n").map(|i| body + i + 1) else { return h };
        let Some(detail) = h.find("\n== full detail ==") else { return h };
        if detail < end_of_table {
            return h;
        }
        format!("{}{}{}", &h[..end_of_table], wrap_lines(&h[end_of_table..detail], 120), &h[detail..])
    }

    pub fn human(&self) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "{} · verdict ledger", self.component);
        self.summary(&mut o);
        let dims: Vec<String> = self.dims().iter().map(|(n, _)| n.clone()).collect();
        let _ = writeln!(o, "design space: {} ({} cells)", if dims.is_empty() { "one design".into() } else { dims.join(" × ") }, self.cells.len());
        if !self.fixed.is_empty() {
            let _ = writeln!(o, "fixed by the deployment: {}", self.fixed.join("; "));
        }
        for x in &self.inferred {
            let _ = writeln!(o, "inferred at a call: {x}");
        }
        for (d, ps) in &self.providers {
            if !ps.is_empty() {
                let _ = writeln!(o, "providers ({}): {}", if d.is_empty() { "as written" } else { d }, ps.join("; "));
            }
        }
        let _ = writeln!(o, "scope: {}", self.scope);
        for b in &self.budgets {
            let _ = writeln!(o, "  within: {b}");
        }
        match &self.asked {
            Some(asked) => {
                let _ = writeln!(o, "  asked for with: `{asked}`, the same as `{}`", self.scope_options.join(" "));
            }
            None => {
                let _ = writeln!(
                    o,
                    "  {}: `{}`; a wider scope is asked for with --size, --numbers and --steps",
                    if self.scope_is_default { "the default scope" } else { "asked for with" },
                    self.scope_options.join(" ")
                );
            }
        }
        for l in &self.scope_lines {
            let _ = writeln!(o, "  {l}");
        }
        for f in &self.filtered {
            let _ = writeln!(o, "type built by filtering: {f}");
        }
        let _ = writeln!(o, "symmetry: {}", self.symmetry);
        for r in &self.reductions {
            let _ = writeln!(o, "  {r}");
        }
        // The table.
        let _ = writeln!(o, "\n== design-space table ==\n");
        let mut header: Vec<String> = dims.clone();
        header.extend(self.columns.iter().cloned());
        let mut rows: Vec<Vec<String>> = Vec::new();
        for c in &self.cells {
            let mut r: Vec<String> = c.values();
            for g in &self.columns {
                let e = self.entries.iter().find(|e| &e.name == g).unwrap();
                r.push(e.cells.iter().find(|v| &v.cell == c).map(short).unwrap_or_else(|| "-".into()));
            }
            rows.push(r);
        }
        let widths: Vec<usize> = (0..header.len())
            .map(|i| rows.iter().map(|r| r[i].chars().count()).chain([header[i].chars().count()]).max().unwrap_or(0))
            .collect();
        let line = |cells: &[String]| -> String {
            cells.iter().zip(&widths).map(|(c, w)| format!("{c:<w$}")).collect::<Vec<_>>().join("  ").trim_end().to_string()
        };
        let _ = writeln!(o, "{}", line(&header));
        for r in &rows {
            let _ = writeln!(o, "{}", line(r));
        }
        let _ = writeln!(o, "\n- = the claim does not exist in that design");
        self.confidence(&mut o);
        // Per claim: the component's public promises by contract, then its private ones, then
        // the providers' and the team's.
        let mut contracts: Vec<&String> = Vec::new();
        for e in &self.entries {
            if let Some(k) = &e.contract {
                if !contracts.contains(&k) {
                    contracts.push(k);
                }
            }
        }
        let mut groups: Vec<ClaimGroup> = Vec::new();
        for k in &contracts {
            let k = (*k).clone();
            groups.push((
                format!(
                    "guarantees of `{k}`, a contract {} satisfies (public: what others may rely on)",
                    // The satisfier as each claim's owner names it (2026-12-22: the component, not the
                    // composition holding it).
                    self.entries
                        .iter()
                        .filter(|e| e.contract.as_ref() == Some(&k))
                        .find_map(|e| e.owner.strip_prefix(&format!("contract `{k}`, which ")).and_then(|r| r.strip_suffix(" satisfies (public)")).map(str::to_string))
                        .unwrap_or_else(|| format!("`{}`", self.component))
                ),
                "guarantee",
                Box::new(move |e: &ClaimEntry| e.contract.as_ref() == Some(&k)),
            ));
        }
        groups.push((
            if contracts.is_empty() { "guarantees".to_string() } else { format!("private to `{}`: guarantees in no contract it satisfies (nothing outside may rely on them)", self.component) },
            "guarantee",
            Box::new(|e: &ClaimEntry| e.contract.is_none()),
        ));
        groups.push(("bounded responses of the components the design holds: that each frame advances, each checked on its own (fairness on its own actions; decided 2026-12-13)".into(), "component promise", Box::new(|_| true)));
        groups.push(("guarantees of the providers, checked against the composed design".into(), "provider guarantee", Box::new(|_| true)));
        groups.push(("additions this team asserted about a provider".into(), "asserted", Box::new(|_| true)));
        groups.push(("deadlock (PRIN-12: a send waits for a take nobody makes, and nothing of the design can happen)".into(), "deadlock", Box::new(|_| true)));
        for (heading, kind, keep) in &groups {
            let kind = *kind;
            let es: Vec<&ClaimEntry> = self.entries.iter().filter(|e| e.kind == kind && keep(e)).collect();
            if es.is_empty() {
                continue;
            }
            let _ = writeln!(o, "\n== {heading} ==");
            for e in es {
                let word = match kind {
                    "asserted" => "asserted",
                    "deadlock" => "check",
                    _ => "guarantee",
                };
                let _ = writeln!(o, "\n{word} {} : {}", e.name, e.text);
                if kind != "guarantee" || e.contract.is_some() || e.private {
                    let _ = writeln!(o, "  by: {}", e.owner);
                }
                for l in &e.lines {
                    let _ = writeln!(o, "  {l}");
                }
                self.claim_cells(&mut o, e);
            }
        }
        // Knowledge a team asserts about a provider, checked on its own.
        if !self.extensions.is_empty() {
            let _ = writeln!(o, "\n== knowledge a team asserts about a provider ==");
            for x in &self.extensions {
                let _ = writeln!(o, "\n{} extends {}", x.component, x.extends);
                let _ = writeln!(o, "  checked on {}'s own model alone, within {}", x.provider, x.scope);
                for c in &x.claims {
                    let _ = writeln!(o, "  asserts {} : {}", c.name, c.text);
                    match (&c.trace, c.word) {
                        (Some(t), Word::Fails) => {
                            let by = if c.contradicts.is_empty() {
                                String::new()
                            } else {
                                format!(", which its guarantee {} describes", allium_elab::system::and_list(&c.contradicts.iter().map(|g| format!("`{g}`")).collect::<Vec<_>>()))
                            };
                            let last = t.summary.rsplit(", ").next().unwrap_or("");
                            let _ = writeln!(o, "    CONTRADICTED by {}'s own behaviour: `{last}`{by} ({} steps)", x.provider, t.len);
                            let _ = writeln!(o, "      instance: {}", t.instance);
                            for (i, s) in t.steps.iter().enumerate() {
                                let _ = writeln!(o, "      {}. {s}", i + 1);
                            }
                            if !t.note.is_empty() {
                                let _ = writeln!(o, "      {}", t.note);
                            }
                            let _ = writeln!(o, "    a design passing `{}` in place of `{}` rests on an assertion its own provider does not keep", x.component, x.provider);
                        }
                        _ => {
                            let _ = writeln!(o, "    {}  {}", c.word.text(), c.search);
                        }
                    }
                }
            }
        }
        // Steps.
        let _ = writeln!(o, "\n== does every step occur? ==\n");
        for s in &self.steps {
            let present: Vec<&(Cell, Option<u64>)> = s.fired.iter().filter(|(_, n)| n.is_some()).collect();
            let never: Vec<&Cell> = present.iter().filter(|(_, n)| *n == Some(0)).map(|(c, _)| c).collect();
            let absent: Vec<&Cell> = s.fired.iter().filter(|(_, n)| n.is_none()).map(|(c, _)| c).collect();
            let total: u64 = present.iter().map(|(_, n)| n.unwrap_or(0)).sum();
            let where_ = if never.is_empty() {
                "occurs in every cell where it exists".to_string()
            } else if never.len() == present.len() {
                "NEVER occurs in any cell".to_string()
            } else {
                format!("never occurs in: {}", self.group_label(&never))
            };
            let only = if absent.is_empty() {
                String::new()
            } else {
                let here: Vec<&Cell> = present.iter().map(|(c, _)| c).collect();
                format!(" [exists only in: {}]", self.group_label(&here))
            };
            let _ = writeln!(o, "  {:<34} ({}) {where_}; {total} occurrences in all{only}", s.step, s.origin);
        }
        if !self.never_taken.is_empty() {
            let _ = writeln!(o, "\n== never taken, and what it could affect (METHOD-6: behaviour allowed, never shown) ==\n");
            for l in &self.never_taken {
                let _ = writeln!(o, "  {l}");
            }
        }
        if !self.ignored.is_empty() {
            let _ = writeln!(o, "\n== inputs ignored (PRIN-10: a receiver cannot block an output; where its `when` does not hold, it ignores it) ==\n");
            for l in &self.ignored {
                let _ = writeln!(o, "  {l}");
            }
        }
        let _ = writeln!(o, "\n== not elaborated (nothing silent) ==\n");
        for e in self.entries.iter().filter(|e| e.word == Some(Word::NotElaborated)) {
            let _ = writeln!(o, "  {}  {}  [{}]  {}", Word::NotElaborated.text(), e.name, e.kind, e.text);
        }
        let _ = writeln!(o, "\n== noticed while composing and elaborating ==\n");
        for a in &self.findings {
            let _ = writeln!(o, "  {a}");
        }
        let _ = writeln!(o, "\n== assumed where the spec is silent ==\n");
        for a in &self.assumed {
            let _ = writeln!(o, "  {a}");
        }
        if !self.record_notes.is_empty() {
            let _ = writeln!(o, "\n== the proof record (what automation used, replayed first; 2026-12-12) ==\n");
            for n in &self.record_notes {
                let _ = writeln!(o, "  {n}");
            }
            if self.record_text.is_some() {
                let _ = writeln!(o, "  (the record gains or replaces entries: it is written beside the spec)");
            }
        }
        let _ = writeln!(o, "\n== the tool's own limits and failures ==\n");
        for t in &self.tool {
            let _ = writeln!(o, "  {t}");
        }
        let _ = writeln!(o, "\n== performance ==\n");
        for p in self.performance.iter().chain(&self.run_details) {
            let _ = writeln!(o, "  {p}");
        }
        let phases: Vec<String> = self.timing.iter().map(|(p, t)| format!("{p} {:.1} s", t.as_secs_f64())).collect();
        let _ = writeln!(o, "  in all: {}", phases.join("; "));
        o
    }

    /// Cells by what their verdict rests on: (proved, failed, neither, not claimed).
    /// The TL;DR (2026-12-14): one short table, claim, verdict, steps, first; then what the whole
    /// run rests on, the pairs of runs searched and what conditions leave out. Every verdict's
    /// full detail follows, unchanged.
    /// Record how each verdict entered, and what the run took from outside itself (decided
    /// 2026-12-19, item 22). Run once the verdicts are final.
    pub fn record_entries(&mut self) {
        for e in &mut self.entries {
            for v in &mut e.cells {
                v.entered = entered(v);
            }
        }
        let mut by_why: Vec<(&'static str, Vec<String>)> = Vec::new();
        let mut note = |by: &TrustedAdmission, what: String| match by_why.iter_mut().find(|(w, _)| *w == by.why()) {
            Some((_, xs)) => {
                if !xs.contains(&what) {
                    xs.push(what);
                }
            }
            None => by_why.push((by.why(), vec![what])),
        };
        for e in &self.entries {
            for v in &e.cells {
                if let Some(Entered::Trusted(by)) = &v.entered {
                    note(by, format!("`{}`", e.name));
                }
                for (n, by) in &v.kernel_trusted {
                    note(by, format!("`{n}`, in the proof of `{}`", e.name));
                }
            }
        }
        for (n, by) in &self.reused {
            note(by, format!("`{n}`"));
        }
        self.trusted = by_why.into_iter().map(|(why, xs)| format!("{why}: {}", xs.join(", "))).collect();
    }

    /// How the verdicts entered, and whether the run is clean (night plan item 22).
    fn entered_lines(&self, o: &mut String) {
        let vs: Vec<&Entered> = self.entries.iter().flat_map(|e| &e.cells).filter_map(|v| v.entered.as_ref()).collect();
        let n = |w: &str| vs.iter().filter(|a| a.word() == w).count();
        // With no verdict, there is nothing to call clean.
        if vs.is_empty() {
            let _ = writeln!(o, "\nhow the verdicts entered: no verdict was reached");
            return;
        }
        // Which proofs say little (cold review of 14, round 3): one that reads no state, or one of a
        // claim nothing in the scope triggered.
        let (mut constant, mut vacuous) = (0usize, 0usize);
        for e in &self.entries {
            for v in e.cells.iter().filter(|v| v.entered.as_ref().is_some_and(|a| a.word() == "proved")) {
                match self.vacuity(e, v) {
                    Vacuity::Constant => constant += 1,
                    Vacuity::Vacuous => vacuous += 1,
                    _ => {}
                }
            }
        }
        let of_them = match (constant, vacuous) {
            (0, 0) => String::new(),
            (c, 0) => format!("; of them, {c} read no state (a fact about settings)"),
            (0, v) => format!("; of them, {v} of a claim nothing in the scope triggered"),
            (c, v) => format!("; of them, {c} read no state (a fact about settings) and {v} of a claim nothing in the scope triggered"),
        };
        let _ = writeln!(
            o,
            "\nhow the verdicts entered: {} proved (checked by the proof kernel{of_them}), {} explored (this run's own search, within its stated scope), {} trusted (taken from outside the run)",
            n("proved"),
            n("explored"),
            n("trusted")
        );
        if self.clean() {
            let _ = writeln!(o, "clean: nothing in this run was taken from outside it. This says how the verdicts were reached, not that the system is sound or healthy");
        } else {
            let _ = writeln!(o, "not clean: taken from outside the run:");
            for l in &self.trusted {
                let _ = writeln!(o, "- {l}");
            }
        }
    }

    /// What no run reached (cold review of 14, round 3): actions never taken, claims never
    /// triggered, and counts no run of this length can bring to their bound. Read beside every
    /// "no violation within": a search says nothing of what it never reached.
    fn coverage(&self, o: &mut String) {
        let mut actions: Vec<(String, u64, bool)> = Vec::new();
        for st in &self.steps {
            let head = st.step.split(" / ").next().unwrap_or(&st.step).split(" [").next().unwrap_or(&st.step).to_string();
            let n: u64 = st.fired.iter().filter_map(|(_, n)| *n).sum();
            let present = st.fired.iter().any(|(_, n)| n.is_some());
            match actions.iter_mut().find(|(h, _, _)| h == &head) {
                Some(a) => {
                    a.1 += n;
                    a.2 |= present;
                }
                None => actions.push((head, n, present)),
            }
        }
        let never: Vec<String> = actions.iter().filter(|(_, n, present)| *present && *n == 0).map(|(h, _, _)| format!("`{h}`")).collect();
        let taken = actions.iter().filter(|(_, n, _)| *n > 0).count();
        let vacuous: Vec<&String> = self.entries.iter().filter(|e| e.cells.iter().any(|v| matches!(v.word, Word::NoViolationWithin | Word::Holds | Word::HoldsAssuming | Word::UnknownWithin) && self.vacuity(e, v) == Vacuity::Vacuous)).map(|e| &e.name).collect();
        let short: Vec<String> = self
            .entries
            .iter()
            .filter_map(|e| {
                e.cells.iter().find_map(|v| {
                    let k = v.to_raise.as_ref()?.known.iter().find(|k| k.contains("cannot be reached in runs of"))?;
                    let needed = k.split("runs of at least ").nth(1)?.split(' ').next()?;
                    Some(format!("`{}` (needs runs of at least {needed} steps)", e.name))
                })
            })
            .collect();
        if never.is_empty() && vacuous.is_empty() && short.is_empty() {
            return;
        }
        let _ = writeln!(o, "\nwhat no run reached, so no verdict above covers it:");
        if !never.is_empty() {
            let _ = writeln!(o, "- {} of {} actions never taken in any run: {}", never.len(), taken + never.len(), allium_elab::system::and_list(&never));
        }
        if !vacuous.is_empty() {
            let _ = writeln!(o, "- {} claim(s) never triggered (marked vacuous above)", vacuous.len());
        }
        if !short.is_empty() {
            let _ = writeln!(o, "- deadlines no run of this length can reach: {}", allium_elab::system::and_list(&short));
        }
    }

    /// The command line's exit status for this ledger (2026-12-21: a checker must be able to gate
    /// CI): [`EXIT_FAILS`] where a claim fails (a counterexample, a run ending in a loop, a
    /// refutation, or a team's assertion about a provider contradicted); otherwise
    /// [`EXIT_UNSETTLED`] where a claim the run was asked to settle is "unknown within" or
    /// inconclusive (a search cut short reads so); otherwise 0. A claim `--only` left out of the
    /// search is not one the run was asked to settle.
    pub fn exit_status(&self) -> u8 {
        let cells = || self.entries.iter().flat_map(|e| &e.cells);
        let fails = cells().any(|v| matches!(v.word, Word::Fails | Word::FailsLoop | Word::Refuted))
            || self.extensions.iter().flat_map(|x| &x.claims).any(|c| c.word == Word::Fails);
        if fails {
            return EXIT_FAILS;
        }
        if cells().any(|v| matches!(v.word, Word::UnknownWithin | Word::Inconclusive) && !v.search.starts_with("not searched in this run")) {
            return EXIT_UNSETTLED;
        }
        0
    }

    /// Nothing in the run was taken from outside it.
    pub fn clean(&self) -> bool {
        self.trusted.is_empty()
    }

    /// The limits a run hit beyond the search's caps (the cold review of 14: the report said
    /// "none" while every proof search ran out of budget, re-checks were not made, and claims held
    /// only because nothing they speak of happened).
    fn limits_hit(&mut self) {
        let mut add: Vec<String> = Vec::new();
        let names = |xs: &[String]| allium_elab::system::and_list(&xs.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>());
        let budget: Vec<String> = self.entries.iter().filter(|e| e.cells.iter().any(|v| v.proof.contains("the budget ran out"))).map(|e| e.name.clone()).collect();
        if !budget.is_empty() {
            add.push(format!("the proof search ran out of budget on {} claim(s): {}; their verdicts rest on the search alone", budget.len(), names(&budget)));
        }
        let vacuous: Vec<String> = self.entries.iter().filter(|e| e.cells.iter().any(|v| matches!(v.word, Word::NoViolationWithin | Word::Holds | Word::HoldsAssuming | Word::UnknownWithin) && self.vacuity(e, v) == Vacuity::Vacuous)).map(|e| e.name.clone()).collect();
        if !vacuous.is_empty() {
            add.push(format!("the scope triggers {} claim(s) in no run, so they hold only because nothing they speak of happened (vacuous): {}", vacuous.len(), names(&vacuous)));
        }
        for l in &self.run_rests_on {
            let Some(r) = l.strip_prefix("assumptions re-checked without each (decided 2026-12-18, R1): ") else { continue };
            let r = r.split(". Not dropped:").next().unwrap_or(r);
            let skipped = r.split("; without ").filter(|x| x.contains("not made: too costly")).count();
            let unsettled = r.split("; without ").filter(|x| x.contains("not settled")).count();
            if skipped > 0 {
                add.push(format!("{skipped} assumption re-check(s) not made: too costly; no run without those assumptions was searched for, so whether one breaks a verdict resting on them is unknown (`--recheck-time SECS` gives the re-checks more time)"));
            }
            if unsettled > 0 {
                add.push(format!("{unsettled} assumption re-check(s) cut short, settling nothing"));
            }
        }
        if add.is_empty() {
            return;
        }
        let none = "none: every exploration ran to its bound, within the memory budget and the time budget";
        if let Some(i) = self.tool.iter().position(|t| t == none) {
            self.tool[i] = "every exploration ran to its bound, within the memory budget and the time budget; but:".into();
        }
        self.tool.extend(add);
    }

    /// Why a cell's claim was never exercised (the cold review of 14, 2026-12-19): a claim that
    /// reads no state has nothing to exercise; a queue's law is checked at every receive; any
    /// other held only because nothing it speaks of happened, and says so plainly.
    fn vacuity(&self, e: &ClaimEntry, v: &CellVerdict) -> Vacuity {
        // The tool's own checks (deadlock) have no premise to exercise.
        if v.exercised.is_some() || e.kind == "deadlock" {
            return Vacuity::Exercised;
        }
        if v.search.starts_with("not searched in this run") {
            return Vacuity::NotSearched;
        }
        if v.word == Word::ProvedComputed || v.proof.starts_with("proved by computation") {
            return Vacuity::Constant;
        }
        if let Some(q) = e.name.strip_suffix(".received-is-a-prefix-of-sent") {
            let prefix = format!("{q}.receive ");
            let n: u64 = self.steps.iter().filter(|s| s.step.starts_with(&prefix)).flat_map(|s| s.fired.iter().filter(|(c, _)| c == &v.cell).filter_map(|(_, n)| *n)).sum();
            if n > 0 {
                return Vacuity::Law(n);
            }
        }
        Vacuity::Vacuous
    }

    /// The run's opening lines where a library's own check fails at use (decided 2026-12-20, E1):
    /// each failing guarantee of a contract a library's own component satisfies, naming the
    /// library and showing the run. The verdict words below are unchanged; the run exits as failed.
    pub fn library_failures(&self) -> Vec<String> {
        let mut out = Vec::new();
        for x in &self.library_claims {
            let Some(e) = self.entries.iter().find(|e| e.name == x.claim) else { continue };
            for v in e.cells.iter().filter(|v| matches!(v.word, Word::Fails | Word::FailsLoop | Word::Refuted)) {
                let cell = if self.cells.len() > 1 { format!(" (in the cell {})", v.cell.values().join(", ")) } else { String::new() };
                let run = match &v.trace {
                    Some(t) => format!(" in {} steps: {}", t.len, t.summary),
                    None => String::new(),
                };
                out.push(format!(
                    "a library's own check fails: library {}'s component `{}` (here `{}`) does not satisfy its contract `{}`: `{}` {}{cell}{run}. Every verdict that relies on `{}` rests on a contract the library's own component breaks (decided 2026-12-20, E1); the run is under `{}` in the detail",
                    library_words(&x.library), x.component, x.instance, x.contract, x.claim, v.word.text(), x.contract, x.claim
                ));
            }
        }
        out
    }

    fn summary(&self, o: &mut String) {
        let _ = writeln!(o, "\n== summary ==\n");
        let lead = self.library_failures();
        for l in &lead {
            let _ = writeln!(o, "{}", wrap_lines(l, 120));
        }
        if !lead.is_empty() {
            let _ = writeln!(o);
        }
        let mut rows: Vec<[String; 3]> = vec![["claim".into(), "verdict".into(), "steps".into()]];
        for e in &self.entries {
            if e.cells.is_empty() {
                continue;
            }
            for v in &e.cells {
                let name = if self.cells.len() > 1 { format!("{} ({})", e.name, v.cell.values().join(", ")) } else { e.name.clone() };
                let steps = v.trace.as_ref().map(|t| t.len.to_string()).unwrap_or_else(|| "-".into());
                // A search verdict an assumption carries (R1): "no violation within, assuming".
                let word = if !matches!(v.word, Word::Holds | Word::HoldsAssuming | Word::ProvedComputed | Word::Fails | Word::FailsLoop | Word::Refuted) && v.breaking.iter().any(|b| b.run.is_some()) { format!("{}, assuming", v.word.text()) } else { v.word.text().to_string() };
                // A claim held only because nothing it speaks of happened says so here too.
                let word = if matches!(v.word, Word::NoViolationWithin | Word::Holds | Word::HoldsAssuming | Word::UnknownWithin) && self.vacuity(e, v) == Vacuity::Vacuous { format!("{word}, vacuous: never triggered") } else { word };
                // How far its count got, where a search verdict rests on a count it never
                // finished (decided 2026-12-19, Q8): an unreached deadline reads as unreached.
                // A real run that breaks the claim, found by partial-order reduction past the step
                // bound (V1, 2026-12-21: it sat in the detail under "no violation within").
                let word = match &v.beyond {
                    Some(t) if matches!(v.word, Word::NoViolationWithin | Word::UnknownWithin) => format!("{word}, but a real run breaks it in {} steps (past the bound; see the detail)", t.len),
                    _ => word,
                };
                let word = match v.reach {
                    // Triggered, so not vacuous; but no run reached the bound, so the deadline itself
                    // was not checked (cold review of 14, round 2).
                    Some((k, n)) if k < n && matches!(v.word, Word::NoViolationWithin | Word::UnknownWithin) => format!("{word}, triggered, but no run reached its bound of {n} (count reached {k})"),
                    _ => word,
                };
                rows.push([name, word, steps]);
            }
        }
        let w: Vec<usize> = (0..3).map(|i| rows.iter().map(|r| r[i].chars().count()).max().unwrap_or(0)).collect();
        for r in &rows {
            let _ = writeln!(o, "{:<a$}  {:<b$}  {}", r[0], r[1], r[2], a = w[0], b = w[1]);
        }
        let mut full_watch: Vec<String> = Vec::new();
        self.coverage(o);
        if !self.worlds.is_empty() {
            let _ = writeln!(o);
            for l in &self.worlds {
                let _ = writeln!(o, "{l}");
            }
        }
        if !self.run_rests_on.is_empty() {
            let _ = writeln!(o, "\nthe whole run rests on:");
            for l in &self.run_rests_on {
                let _ = writeln!(o, "- {l}");
            }
        }
        for l in &self.pairs {
            let _ = writeln!(o, "- {l}");
        }
        self.entered_lines(o);
        let watch = self.worth_monitoring();
        if !watch.is_empty() {
            // Ranked (decided 2026-12-19, B2): first what a run without it shows breaking a claim,
            // then what a proof uses, then what a verdict is stated under, then what only the
            // footprint reaches; within each, by how many verdicts it carries. Each says what a
            // breach voids.
            let all: Vec<&String> = self.entries.iter().filter(|e| !e.cells.is_empty()).map(|e| &e.name).collect();
            let names = |xs: &[&String]| allium_elab::system::and_list(&xs.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>());
            let many = |xs: &[&String]| -> String {
                if xs.len() <= 8 {
                    return names(xs);
                }
                let left: Vec<&String> = all.iter().filter(|c| !xs.contains(c)).copied().collect();
                if left.is_empty() {
                    format!("every claim ({})", xs.len())
                } else if left.len() <= 8 {
                    format!("{} claims: every claim but {}", xs.len(), names(&left))
                } else {
                    format!("{} claims", xs.len())
                }
            };
            let mut rows: Vec<(usize, usize, String, String)> = Vec::new();
            for (a, cs) in &watch {
                let broken = |c: &str| self.entries.iter().filter(|e| e.name == c).flat_map(|e| &e.cells).any(|v| v.breaking.iter().any(|b| &b.assumption == a && b.run.is_some()));
                // "By its proof" only where a proof was found and uses it; a claim whose verdict is
                // stated under the assumption with no proof says so (cold review of 14, round 2).
                let assumes = |c: &str, proof: bool| self.entries.iter().filter(|e| e.name == c).flat_map(|e| &e.cells).any(|v| v.assuming.iter().any(|x| x == a) && matches!(v.word, Word::Holds | Word::HoldsAssuming) == proof);
                let (by_run, rest): (Vec<&String>, Vec<&String>) = cs.iter().partition(|c| broken(c));
                let (by_proof, rest): (Vec<&String>, Vec<&String>) = rest.into_iter().partition(|c| assumes(c, true));
                let (by_statement, by_reach): (Vec<&String>, Vec<&String>) = rest.into_iter().partition(|c| assumes(c, false));
                // In the summary, a list of more than three claims is its count; the detail has
                // every name (cold review of 14, round 3: a summary readable on its own).
                let brief = |xs: &[&String]| if xs.len() <= 3 { names(xs) } else { format!("{} claims", xs.len()) };
                let mut short = Vec::new();
                if !by_run.is_empty() {
                    short.push(format!("a breach breaks {}: a run without it breaks each", brief(&by_run)));
                }
                if !by_proof.is_empty() {
                    short.push(format!("a breach voids the proof of {}, which uses it", brief(&by_proof)));
                }
                if !by_statement.is_empty() {
                    short.push(format!("a breach voids the verdict of {}, stated under it (no proof was found)", brief(&by_statement)));
                }
                if !by_reach.is_empty() {
                    short.push(format!("by footprint only, {} (an over-approximation)", if by_reach.len() <= 3 { names(&by_reach) } else { format!("{} claims", by_reach.len()) }));
                }
                let mut parts = Vec::new();
                if !by_run.is_empty() {
                    parts.push(format!("a breach breaks {}: a run without it breaks each", names(&by_run)));
                }
                if !by_proof.is_empty() {
                    parts.push(format!("a breach voids the proof of {}, which uses it", names(&by_proof)));
                }
                if !by_statement.is_empty() {
                    parts.push(format!("a breach voids the verdict of {}, stated under it (no proof was found)", names(&by_statement)));
                }
                if !by_reach.is_empty() {
                    parts.push(format!("by footprint only, {} could be affected: an over-approximation (what each reads could be changed through it, following every step that writes what it reads and then what those steps read), with no run showing a breach changing a verdict", many(&by_reach)));
                }
                let tier = if !by_run.is_empty() { 0 } else if !by_proof.is_empty() { 1 } else if !by_statement.is_empty() { 2 } else { 3 };
                let strong = by_run.len() + by_proof.len() + by_statement.len();
                rows.push((tier, usize::MAX - if tier < 3 { strong } else { by_reach.len() }, format!("- {a} ({})", short.join("; ")), format!("- {a} ({})", parts.join("; "))));
            }
            rows.sort_by(|x, y| (x.0, x.1).cmp(&(y.0, y.1)));
            let _ = writeln!(o, "\nworth monitoring in production, most telling first: each assumption a verdict rests on, with what a breach voids; decided by a re-check (a run without it breaks the claim), by the claim's proof (which uses it), by the verdict's statement, or by the claim's footprint alone (an over-approximation, last); monitoring itself is outside the tool. Every claim each one reaches is listed under \"worth monitoring, in full\" in the detail:");
            for (_, _, l, _) in &rows {
                let _ = writeln!(o, "{l}");
            }
            full_watch = rows.into_iter().map(|(_, _, _, l)| l).collect();
        }
        if !self.not_promised.is_empty() {
            let _ = writeln!(o, "\n== not promised (PRIN-11): pairs of runs a condition leaves out, and what happens ==\n");
            for l in &self.not_promised {
                let _ = writeln!(o, "{l}");
            }
        }
        let _ = writeln!(o, "\n== full detail ==\n");
        if !full_watch.is_empty() {
            let _ = writeln!(o, "worth monitoring, in full: each assumption with every claim it reaches");
            for l in &full_watch {
                let _ = writeln!(o, "{l}");
            }
            let _ = writeln!(o);
        }
    }

    /// The assumptions worth monitoring (decided 2026-12-18, evening tail: assumptions are also
    /// what is worth monitoring, and the report lists them as such): every assumption a verdict
    /// rests on, those re-checked without it (R1) and those a proof rests on, each with the
    /// claims resting on it, in the order first met.
    pub fn worth_monitoring(&self) -> Vec<(String, Vec<String>)> {
        let mut out: Vec<(String, Vec<String>)> = Vec::new();
        for e in &self.entries {
            for v in &e.cells {
                // A search verdict rests on the declared simplifications and failure models in its
                // footprint too, not only on what a proof assumed (the cold review of 14).
                let searched = if matches!(v.word, Word::NoViolationWithin | Word::UnknownWithin) { weaker_pieces(&[], &v.rests_on) } else { Vec::new() };
                for a in v.breaking.iter().map(|b| &b.assumption).chain(&v.assuming).chain(&searched) {
                    match out.iter_mut().find(|(x, _)| x == a) {
                        Some((_, cs)) => {
                            if !cs.contains(&e.name) {
                                cs.push(e.name.clone());
                            }
                        }
                        None => out.push((a.clone(), vec![e.name.clone()])),
                    }
                }
            }
        }
        out
    }

    pub fn counts(&self) -> (usize, usize, usize, usize) {
        let vs: Vec<&CellVerdict> = self.entries.iter().flat_map(|e| &e.cells).collect();
        let n = |f: &dyn Fn(Word) -> bool| vs.iter().filter(|v| f(v.word)).count();
        (
            n(&|w| matches!(w, Word::Holds | Word::ProvedComputed)),
            n(&|w| matches!(w, Word::Fails | Word::FailsLoop | Word::Refuted)),
            n(&|w| matches!(w, Word::NoViolationWithin | Word::UnknownWithin | Word::Inconclusive)),
            n(&|w| w == Word::NotClaimed),
        )
    }

    /// Cells proved, but resting on something weaker than a proof (PRIN-11 as amended).
    pub fn assuming_count(&self) -> usize {
        self.entries.iter().flat_map(|e| &e.cells).filter(|v| v.word == Word::HoldsAssuming).count()
    }

    /// The cells by what their verdict rests on, and for every cell with neither a proof nor a
    /// counterexample, what would raise confidence.
    fn confidence(&self, o: &mut String) {
        let (proved, fails, neither, not_claimed) = self.counts();
        let _ = writeln!(o, "\n== confidence ==\n");
        let computed = self.entries.iter().flat_map(|e| &e.cells).filter(|v| v.word == Word::ProvedComputed).count();
        let _ = writeln!(o, "  {proved} cells proved for every size (each proof checked by the proof kernel in this run; the search ran there too){}", if computed > 0 { format!("; {computed} of them by computation, where no size enters") } else { String::new() });
        let assuming = self.assuming_count();
        if assuming > 0 {
            let _ = writeln!(o, "  {assuming} cells proved, assuming something weaker than a proof (a named assumption, a placeholder, a declared simplification or a guarantee only checked; each listed with its verdict): no stronger than what they assume");
        }
        let _ = writeln!(o, "  {fails} cells fail, each with a shortest counterexample (or, for a claim decided by computation, a proof of its negation)");
        let _ = writeln!(o, "  {not_claimed} cells where the claim is not made");
        let _ = writeln!(o, "  {neither} cells with neither a proof nor a counterexample: no violation within the scope, or none found before the search was cut short");
        for e in &self.entries {
            let mut groups: Vec<(&ToRaise, Vec<&Cell>, Word)> = Vec::new();
            for v in &e.cells {
                let Some(r) = &v.to_raise else { continue };
                match groups.iter_mut().find(|(x, _, w)| *x == r && *w == v.word) {
                    Some(g) => g.1.push(&v.cell),
                    None => groups.push((r, vec![&v.cell], v.word)),
                }
            }
            for (r, cs, w) in groups {
                let _ = writeln!(o, "    {} ({}): {}", e.name, self.group_label(&cs), w.text());
                let _ = writeln!(o, "      for confidence: {}", r.line());
                let v = e.cells.iter().find(|v| v.cell == *cs[0]);
                for k in &r.known {
                    let _ = writeln!(o, "      from the search: {}", v.map_or(k.clone(), |v| self.known_line(e, v, k)));
                }
            }
        }
    }

    /// A "from the search" line, with "never exercised" said as the cell's vacuity says it.
    fn known_line(&self, e: &ClaimEntry, v: &CellVerdict, k: &str) -> String {
        if !k.starts_with("never exercised within the scope here") {
            return k.to_string();
        }
        match self.vacuity(e, v) {
            Vacuity::Law(n) => format!("a queue's law, checked at each of the {n} receives the search took"),
            Vacuity::Constant => "nothing to exercise: the claim reads no state or history".to_string(),
            _ => k.to_string(),
        }
    }

    fn claim_cells(&self, o: &mut String, e: &ClaimEntry) {
        let mut groups: Vec<(String, Vec<&CellVerdict>)> = Vec::new();
        for v in &e.cells {
            let key = self.cell_body(v, false);
            match groups.iter_mut().find(|(k, _)| *k == key) {
                Some(g) => g.1.push(v),
                None => groups.push((key, vec![v])),
            }
        }
        for (_, vs) in &groups {
            let mut body = self.cell_body(vs[0], true);
            const NEVER: &str = "never exercised within the scope here (no run where it holds other than through an empty premise), so its search says little; it needs a scope in which it is exercised";
            if body.contains(NEVER) {
                body = body.replace(NEVER, &self.known_line(e, vs[0], NEVER));
            }
            let cs: Vec<&Cell> = vs.iter().map(|v| &v.cell).collect();
            let _ = writeln!(o, "  {}", self.group_label(&cs));
            let mut lines = body.lines();
            if let Some(first) = lines.next() {
                let _ = writeln!(o, "{first}");
            }
            let mut proofs: Vec<(&str, Vec<&Cell>)> = Vec::new();
            for v in vs {
                match proofs.iter_mut().find(|(p, _)| *p == v.proof) {
                    Some(p) => p.1.push(&v.cell),
                    None => proofs.push((&v.proof, vec![&v.cell])),
                }
            }
            if proofs.len() == 1 {
                for (i, l) in plain_proof(proofs[0].0).iter().enumerate() {
                    let _ = writeln!(o, "      {}: {l}", if i == 0 { "proof" } else { "proof residue" });
                }
            } else {
                for (p, pcs) in &proofs {
                    for (i, l) in plain_proof(p).iter().enumerate() {
                        let _ = writeln!(o, "      {} ({}): {l}", if i == 0 { "proof" } else { "proof residue" }, self.group_label(pcs));
                    }
                }
            }
            for l in lines {
                let _ = writeln!(o, "{l}");
            }
        }
        // The tool's own checks, and liveness promises, have no non-vacuity line.
        if e.kind == "deadlock" || e.lines.first().is_some_and(|l| l.starts_with("liveness:") || l.starts_with("probability of reaching")) {
            return;
        }
        // Non-vacuity: prefer a run from a cell where the claim holds.
        let good = |v: &&CellVerdict| matches!(v.word, Word::Holds | Word::HoldsAssuming | Word::NoViolationWithin | Word::ProvedComputed);
        let ex = e
            .cells
            .iter()
            .filter(good)
            .filter_map(|v| v.exercised.as_ref())
            .min_by_key(|t| (t.len, t.coincidences))
            .or_else(|| e.cells.iter().filter_map(|v| v.exercised.as_ref()).min_by_key(|t| (t.len, t.coincidences)));
        let never: Vec<&Cell> = e.cells.iter().filter(|v| v.exercised.is_none() && v.word != Word::NotClaimed).map(|v| &v.cell).collect();
        match ex {
            Some(t) if t.len == 0 => {
                let _ = writeln!(o, "  non-vacuity: exercised in the start state, where it holds for a reason other than an empty premise ({})", t.settings);
            }
            Some(t) => {
                let _ = writeln!(o, "  non-vacuity: exercised in {} steps: {} ({})", t.len, t.summary, t.settings);
            }
            None => match e.cells.first().map(|v| self.vacuity(e, v)) {
                Some(Vacuity::Constant) => {
                    let _ = writeln!(o, "  non-vacuity: nothing to exercise: the claim reads no state or history, so no run enters it");
                }
                Some(Vacuity::Law(n)) => {
                    let _ = writeln!(o, "  non-vacuity: a queue's law, checked at each of the {n} receives the search took");
                }
                _ => {
                    let _ = writeln!(o, "  non-vacuity: VACUOUS: it held only because nothing it speaks of happened within the scope (no run triggers it); the verdict says nothing about that behaviour");
                }
            },
        }
        if !never.is_empty() && ex.is_some() {
            let _ = writeln!(o, "    not exercised within the scope in: {}", self.group_label(&never));
        }
    }

    /// A cell's verdict and evidence; `with_settings` adds the settings line of its run (left out
    /// when grouping cells whose runs agree in everything else).
    fn cell_body(&self, v: &CellVerdict, with_settings: bool) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "    {}  {}", v.word.text(), v.bound);
        if !v.rests_on.is_empty() {
            let _ = writeln!(o, "      rests on: {}", v.rests_on.join("; "));
        }
        for b in &v.breaking {
            match &b.run {
                Some(t) => {
                    let _ = writeln!(o, "      without {}: {} ({} steps): {}", b.assumption, b.without, t.len, t.summary);
                }
                None => {
                    let _ = writeln!(o, "      without {}: {}", b.assumption, b.without);
                }
            }
        }
        if !v.depends_on.is_empty() {
            let _ = writeln!(o, "      depends on: {}", v.depends_on.join("; "));
        }
        if !v.fails_under.is_empty() {
            let _ = writeln!(o, "      fails under: {}", v.fails_under.join("; "));
        }
        let _ = writeln!(o, "      search: {}", v.search);
        if let Some(r) = &v.to_raise {
            let _ = writeln!(o, "      for confidence: {}", r.line());
            for k in &r.known {
                let _ = writeln!(o, "      from the search: {k}");
            }
        }
        for w in &v.warnings {
            let _ = writeln!(o, "      {w}");
        }
        if let Some(t) = &v.beyond {
            let _ = writeln!(o, "      found beyond the bound by partial-order reduction (a real run, not a verdict within the scope), {} steps:", t.len);
            let mut lines = String::new();
            trace_lines(&mut lines, t, "        ");
            for l in lines.lines() {
                let _ = writeln!(o, "{l}");
            }
        }
        if let Some(t) = &v.random {
            let _ = writeln!(o, "      found by a random run (a real run, not a verdict within the scope), {} steps:", t.len);
            let mut lines = String::new();
            trace_lines(&mut lines, t, "        ");
            for l in lines.lines() {
                let _ = writeln!(o, "{l}");
            }
        }
        if let (Some(t), Word::FailsLoop) = (&v.trace, v.word) {
            let _ = writeln!(o, "      a run ending in a loop (from the step marked `(the loop begins)`, the run repeats for ever):");
            let mut lines = String::new();
            trace_lines(&mut lines, t, "        ");
            for l in lines.lines() {
                if with_settings || !l.trim_start().starts_with("settings:") {
                    let _ = writeln!(o, "{l}");
                }
            }
        } else if let Some(t) = &v.trace {
            match t.at_least {
                Some(k) => {
                    let _ = writeln!(o, "      counterexample (a shortest has at least {k} steps):");
                }
                None => {
                    let _ = writeln!(o, "      shortest counterexample:");
                }
            }
            let mut lines = String::new();
            trace_lines(&mut lines, t, "        ");
            for l in lines.lines() {
                if with_settings || !l.trim_start().starts_with("settings:") {
                    let _ = writeln!(o, "{l}");
                }
            }
        }
        o
    }

    pub fn json(&self) -> String {
        let trace = |t: &Trace| {
            J::obj(vec![
                ("length", J::Num(t.len as u64)),
                ("shortest_at_least", J::opt(t.at_least, |k| J::Num(k as u64))),
                ("settings", J::s(&t.settings)),
                ("instance", J::s(&t.instance)),
                ("steps", J::strs(t.steps.iter().cloned())),
                ("summary", J::s(&t.summary)),
                ("note", J::s(&t.note)),
                ("assumed", J::strs(t.assumed.iter().cloned())),
            ])
        };
        let dims = self.dims();
        let cell = |c: &Cell| J::Obj(dims.iter().zip(c.values()).map(|((n, _), v)| (n.clone(), J::s(v))).collect());
        let entries: Vec<J> = self
            .entries
            .iter()
            .map(|e| {
                J::obj(vec![
                    ("kind", J::s(&e.kind)),
                    ("owner", J::s(&e.owner)),
                    ("contract", J::opt(e.contract.as_ref(), J::s)),
                    ("private", J::Bool(e.private)),
                    ("name", J::s(&e.name)),
                    ("text", J::s(&e.text)),
                    ("verdict", J::opt(e.word, |w| J::s(w.text()))),
                    ("lines", J::strs(e.lines.iter().cloned())),
                    (
                        "cells",
                        J::Arr(
                            e.cells
                                .iter()
                                .map(|v| {
                                    J::obj(vec![
                                        ("cell", cell(&v.cell)),
                                        ("verdict", J::s(v.word.text())),
                                        ("trust", J::s(v.word.trust())),
                                        ("entered", J::opt(v.entered.as_ref(), |a| J::s(a.word()))),
                                        ("bound", J::s(&v.bound)),
                                        ("depends_on", J::strs(v.depends_on.iter().cloned())),
                                        ("rests_on", J::strs(v.rests_on.iter().cloned())),
                                        ("fails_under", J::strs(v.fails_under.iter().cloned())),
                                        ("proof", J::s(&v.proof)),
                                        ("search", J::s(&v.search)),
                                        ("warnings", J::strs(v.warnings.iter().cloned())),
                                        ("counterexample", J::opt(v.trace.as_ref(), trace)),
                                        ("exercised", J::opt(v.exercised.as_ref(), trace)),
                                        ("count_reached", J::opt(v.reach, |(k, n)| J::obj(vec![("reached", J::Num(k)), ("of", J::Num(n))]))),
                                        ("found_by_random_run", J::opt(v.random.as_ref(), trace)),
                                        ("found_beyond_the_bound", J::opt(v.beyond.as_ref(), trace)),
                                        ("to_raise_confidence", J::opt(v.to_raise.as_ref(), to_raise_json)),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect();
        let steps: Vec<J> = self
            .steps
            .iter()
            .map(|s| {
                J::obj(vec![
                    ("step", J::s(&s.step)),
                    ("origin", J::s(&s.origin)),
                    (
                        "occurred",
                        J::Arr(s.fired.iter().map(|(c, n)| J::obj(vec![("cell", cell(c)), ("occurrences", J::opt(*n, J::Num))])).collect()),
                    ),
                ])
            })
            .collect();
        let (proved, fails, neither, not_claimed) = self.counts();
        J::obj(vec![
            ("component", J::s(&self.component)),
            ("scope", J::s(&self.scope)),
            ("budgets_and_caps", J::strs(self.budgets.iter().cloned())),
            ("scope_options", J::strs(self.scope_options.iter().cloned())),
            ("scope_is_default", J::Bool(self.scope_is_default)),
            ("scope_origin", J::strs(self.scope_lines.iter().cloned())),
            ("asked_for_with", J::opt(self.asked.as_ref(), J::s)),
            ("types_built_by_filtering", J::strs(self.filtered.iter().cloned())),
            ("clean", J::opt(self.entries.iter().flat_map(|e| &e.cells).any(|v| v.entered.is_some()).then(|| self.clean()), J::Bool)),
            ("taken_without_the_kernel", J::strs(self.trusted.iter().cloned())),
            (
                "cells_by_trust",
                J::obj(vec![
                    ("proof", J::Num(proved as u64)),
                    ("counterexample", J::Num(fails as u64)),
                    ("neither", J::Num(neither as u64)),
                    ("not_claimed", J::Num(not_claimed as u64)),
                ]),
            ),
            ("symmetry", J::s(&self.symmetry)),
            ("reductions", J::strs(self.reductions.iter().cloned())),
            ("bindings", J::Obj(self.bindings.iter().map(|(n, a)| (n.clone(), J::strs(a.iter().cloned()))).collect())),
            ("settings", J::Obj(self.settings.iter().map(|(n, a)| (n.clone(), J::strs(a.iter().cloned()))).collect())),
            ("fixed", J::strs(self.fixed.iter().cloned())),
            ("inferred", J::strs(self.inferred.iter().cloned())),
            ("providers", J::Obj(self.providers.iter().map(|(d, ps)| (d.clone(), J::strs(ps.iter().cloned()))).collect())),
            ("entries", J::Arr(entries)),
            ("steps", J::Arr(steps)),
            ("findings", J::strs(self.findings.iter().cloned())),
            ("assumed", J::strs(self.assumed.iter().cloned())),
            ("worlds", J::strs(self.worlds.iter().cloned())),
            ("worth_monitoring", J::Arr(self.worth_monitoring().into_iter().map(|(a, cs)| J::obj(vec![("assumption", J::s(&a)), ("claims", J::strs(cs.into_iter()))])).collect())),
            ("tool", J::strs(self.tool.iter().cloned())),
            ("performance", J::strs(self.performance.iter().cloned())),
            ("run_details", J::strs(self.run_details.iter().cloned())),
            ("timing_ms", J::Obj(self.timing.iter().map(|(p, t)| (p.to_string(), J::Num(t.as_millis() as u64))).collect())),
            (
                "extensions",
                J::Arr(
                    self.extensions
                        .iter()
                        .map(|x| {
                            J::obj(vec![
                                ("component", J::s(&x.component)),
                                ("extends", J::s(&x.extends)),
                                ("scope", J::s(&x.scope)),
                                (
                                    "asserts",
                                    J::Arr(
                                        x.claims
                                            .iter()
                                            .map(|c| {
                                                J::obj(vec![
                                                    ("name", J::s(&c.name)),
                                                    ("text", J::s(&c.text)),
                                                    ("verdict", J::s(if c.word == Word::Fails { "contradicted" } else { c.word.text() })),
                                                    ("contradicts", J::strs(c.contradicts.iter().cloned())),
                                                    ("search", J::s(&c.search)),
                                                    ("trace", J::opt(c.trace.as_ref(), trace)),
                                                ])
                                            })
                                            .collect(),
                                    ),
                                ),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
        .pretty()
    }
}

fn to_raise_json(r: &ToRaise) -> J {
    let proof = match &r.proof {
        ProofRoute::Open { with, obligations } => J::obj(vec![
            ("route", J::s("open-obligations")),
            ("with", J::s(with)),
            ("obligations_open", J::strs(obligations.iter().cloned())),
        ]),
        ProofRoute::NoAttempt => J::obj(vec![("route", J::s("none-given"))]),
        ProofRoute::NotAvailable(why) => J::obj(vec![("route", J::s("not-available")), ("why", J::s(why))]),
    };
    J::obj(vec![
        ("proof", proof),
        (
            "search",
            if r.search.is_empty() {
                J::Null
            } else {
                J::obj(vec![("kind", J::s(r.search_kind)), ("options", J::strs(r.search.iter().cloned()))])
            },
        ),
        ("known", J::strs(r.known.iter().cloned())),
        ("line", J::s(r.line())),
    ])
}
