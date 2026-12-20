//! The proof record (2026-12-12; file name and format provisional): what automation used for each
//! obligation of a proof that satisfies `Invariant`, kept in a file beside the spec
//! (`PaymentIntakeOnLibrary.allium.proofs`), as `allium.lock` keeps versions. Lean's `simp?` is the
//! lesson: a proof found by automation is replayed from what it used, so a change to a library
//! fact, or to the automation, shows as a difference to review instead of a silently different
//! proof.
//!
//! ```text
//! proof replies-match-store
//!   cell ledger-db = TransactionalStore, out = payments-out
//!     obligation action `settle [some(a)](t)` preserves `replies-match-store`
//!       used cases on whether two `Transfer` are equal
//!       used fact `List.any-concat-left`
//!       fact List.any-concat-left 9f0c2b1d4e5a6f70
//!       term 4a1c0e9b7d2f3a65
//! ...
//! cache 4a1c0e9b7d2f3a65 l4:acks...
//! ```
//!
//! An obligation's entry is the script of its proof: the rule applications the search took, in
//! order, one `used` line each, written in words derived from the data
//! ([`allium_prover::script::Used`]) and read back by the exact inverse; then every fact any of
//! them applied, with a fingerprint of the fact's statement (`fact NAME HASH`); then the kernel's
//! proof term, by its fingerprint (`term HASH`), kept as a cache at the end of the file (working
//! answer 1 of the proof engine note: the script is the record, the term a cache). On a later
//! run (2026-12-16):
//!
//! * where no fact the proof applied has changed, the cached term is handed to the kernel: no
//!   search at all. Where the kernel accepts it, the proof replays;
//! * where a fact changed, the term is missing, or the kernel refuses it, the script is replayed
//!   by the search with every fact it may apply, by any move, restricted to the recorded ones, and
//!   the run says so;
//! * only where that fails, or where asked ([`Book::recheck`]), does the search run with every
//!   fact, and any difference is reported. A proof that no longer replays is not accepted in its
//!   place unless asked (`--accept-proofs`): the obligation stays open, with the difference;
//! * a missing entry is regenerated, and reported as new.
//!
//! Nothing here is trusted: every proof, replayed, cached or new, is checked by the kernel.
//!
//! Records written before 2026-12-16 (`used` lines summarised with counts, `(x2)`, and no term)
//! are read and converted: each counted line becomes that many applications, and the sentence for
//! no application becomes none.

pub mod codec;
pub mod sha256;
pub use sha256::sha256_hex;

use allium_prover::script::{self, Used};
use std::fmt::Write as _;

/// What one obligation's proof used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub proof: String,
    /// The design cell, in words (`ledger-db = TransactionalStore, out = payments-out`).
    pub cell: String,
    /// The obligation's headline.
    pub obligation: String,
    /// The rule applications its proof took, in order.
    pub script: Vec<Used>,
    /// Each fact applied, with a fingerprint of its statement.
    pub facts: Vec<(String, String)>,
    /// Each of the spec's definitions the kernel unfolded while checking the proof, with a
    /// fingerprint of its value (night plan item 23): an edit to one marks the proof for search,
    /// as a changed fact does; an edit elsewhere leaves it to the kernel alone.
    pub unfolded: Vec<(String, String)>,
    /// The kernel's proof term, encoded by [`codec`]: a cache, rechecked by the kernel before it
    /// is used.
    pub term: Option<String>,
}

impl Entry {
    /// What its proof used, as the ledger shows it.
    pub fn used(&self) -> Vec<String> {
        script::summary(&self.script)
    }
}

/// A difference between the record and this run, or a new entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// No entry: the proof found is recorded.
    New,
    /// The recorded proof replays: the kernel accepts the recorded term (and, where asked,
    /// automation with every fact finds the same script).
    Same,
    /// The recorded term was not used (`why`); the recorded script, replayed by the search
    /// restricted to the recorded facts, gives the recorded proof again.
    Searched { why: String },
    /// The recorded proof replays, but automation with every fact now finds a different one
    /// (what it uses now). The recorded proof is kept.
    Differs { now: Vec<String> },
    /// The recorded proof no longer checks. Automation now finds `now` (or nothing).
    NoLongerChecks { recorded: Vec<String>, now: Option<Vec<String>>, accepted: bool },
    /// A fact the recorded proof applied has a different statement now (or is gone).
    FactChanged { fact: String },
    /// A definition the kernel unfolded while checking the recorded proof has a different value
    /// now (or is gone).
    DefinitionChanged { definition: String },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub proof: String,
    pub cell: String,
    pub obligation: String,
    pub kind: Kind,
}

impl Note {
    /// One line for the ledger.
    pub fn line(&self) -> String {
        let at = format!("`{}`, {} ({})", self.proof, self.obligation, self.cell);
        match &self.kind {
            Kind::New => format!("new: {at}: recorded"),
            Kind::Same => format!("replayed: {at}"),
            Kind::Searched { why } => format!("replayed by search: {at}: {why}; the search restricted to the recorded facts finds the recorded proof again"),
            Kind::Differs { now } => format!(
                "DIFFERENCE: {at}: the recorded proof replays, but automation now finds a different one, using {}; the recorded one is kept (run with --accept-proofs to take the new one)",
                shown(now)
            ),
            Kind::NoLongerChecks { recorded, now, accepted } => {
                let now = match now {
                    Some(n) => format!("automation now finds one using {}", shown(n)),
                    None => "automation finds none".into(),
                };
                let what = if *accepted { "the new proof is accepted and recorded (--accept-proofs)" } else { "the obligation is left open until the new proof is accepted (--accept-proofs)" };
                format!("DIFFERENCE: {at}: the recorded proof (using {}) no longer checks; {now}; {what}", shown(recorded))
            }
            Kind::FactChanged { fact } => format!("DIFFERENCE: {at}: the fact `{fact}` the recorded proof applied has changed since it was recorded"),
            Kind::DefinitionChanged { definition } => format!("DIFFERENCE: {at}: the definition `{definition}`, which the kernel unfolded to check the recorded proof, has changed since it was recorded"),
        }
    }
}

fn shown(xs: &[String]) -> String {
    if xs.is_empty() {
        "the search's own moves alone".into()
    } else {
        xs.join("; ")
    }
}

/// The record as one run reads and updates it.
#[derive(Clone, Debug, Default)]
pub struct Book {
    /// Whether a record is kept at all (the ledger is asked for one).
    pub enabled: bool,
    /// `--accept-proofs`: take a new proof where the recorded one no longer replays.
    pub accept: bool,
    /// Run the search with every fact even where the recorded proof replays, and report any
    /// difference (otherwise the full search runs only where replay fails).
    pub recheck: bool,
    pub entries: Vec<Entry>,
    /// The cell being checked, in words.
    pub cell: String,
    /// What this run found, against the record.
    pub notes: Vec<Note>,
    /// Whether the entries changed (the file is to be written).
    pub changed: bool,
}

impl Book {
    pub fn entry(&self, proof: &str, obligation: &str) -> Option<&Entry> {
        self.entries.iter().find(|e| e.proof == proof && e.cell == self.cell && e.obligation == obligation)
    }

    pub fn put(&mut self, e: Entry) {
        self.entries.retain(|x| !(x.proof == e.proof && x.cell == e.cell && x.obligation == e.obligation));
        self.entries.push(e);
        self.changed = true;
    }

    pub fn note(&mut self, proof: &str, obligation: &str, kind: Kind) {
        self.notes.push(Note { proof: proof.into(), cell: self.cell.clone(), obligation: obligation.into(), kind });
    }

    /// The file's text: entries grouped by proof, then cell, in a stable order.
    pub fn text(&self, spec_name: &str) -> String {
        let mut s = format!(
            "-- {spec_name}.proofs: what automation used for each obligation of a proof that satisfies `Invariant`, written by the\n\
             -- tool (provisional format, 2026-12-16). Each obligation's script: the rule applications its proof took, in order;\n\
             -- each fact they applied, fingerprinted; and the kernel's proof term, kept as a cache at the end. A later run hands\n\
             -- the term to the kernel, replays the script by search where it cannot, and reports any difference; it adds what is\n\
             -- missing, and replaces an entry only when asked (--accept-proofs). Do not edit it by hand.\n"
        );
        let mut es = self.entries.clone();
        es.sort_by(|a, b| (&a.proof, &a.cell, &a.obligation).cmp(&(&b.proof, &b.cell, &b.obligation)));
        let mut last_proof = None;
        let mut last_cell = None;
        for e in &es {
            if last_proof.as_ref() != Some(&e.proof) {
                let _ = write!(s, "\nproof {}\n", e.proof);
                last_proof = Some(e.proof.clone());
                last_cell = None;
            }
            if last_cell.as_ref() != Some(&e.cell) {
                let _ = writeln!(s, "  cell {}", e.cell);
                last_cell = Some(e.cell.clone());
            }
            let _ = writeln!(s, "    obligation {}", e.obligation);
            for u in &e.script {
                let _ = writeln!(s, "      used {}", u.prose());
            }
            for (f, h) in &e.facts {
                let _ = writeln!(s, "      fact {f} {h}");
            }
            for (d, h) in &e.unfolded {
                let _ = writeln!(s, "      unfolded {d} {h}");
            }
            if let Some(t) = &e.term {
                let _ = writeln!(s, "      term {}", fingerprint(t));
            }
        }
        let mut cached: Vec<(String, &String)> = es.iter().filter_map(|e| e.term.as_ref().map(|t| (fingerprint(t), t))).collect();
        cached.sort();
        cached.dedup();
        if !cached.is_empty() {
            s.push_str("\n-- The kernel's proof terms, by fingerprint: a cache the kernel rechecks before any is used.\n");
            for (h, t) in cached {
                let _ = writeln!(s, "cache {h} {t}");
            }
        }
        s
    }

    /// Read a record, converting one written before 2026-12-16. A malformed line is an error with
    /// its number.
    pub fn parse(text: &str) -> Result<Vec<Entry>, String> {
        let mut out: Vec<Entry> = Vec::new();
        // Each entry's term, by fingerprint, until the cache is read.
        let mut wanted: Vec<(usize, String)> = Vec::new();
        let mut cache: Vec<(String, String)> = Vec::new();
        let (mut proof, mut cell) = (None::<String>, None::<String>);
        for (i, raw) in text.lines().enumerate() {
            let n = i + 1;
            let line = raw.trim_end();
            let t = line.trim_start();
            if t.is_empty() || t.starts_with("--") {
                continue;
            }
            let (word, rest) = t.split_once(' ').unwrap_or((t, ""));
            match word {
                "proof" => {
                    proof = Some(rest.to_string());
                    cell = None;
                }
                "cell" => cell = Some(rest.to_string()),
                "obligation" => {
                    let (Some(p), Some(c)) = (&proof, &cell) else {
                        return Err(format!("line {n}: an obligation outside a `proof` and `cell`"));
                    };
                    out.push(Entry { proof: p.clone(), cell: c.clone(), obligation: rest.to_string(), script: Vec::new(), facts: Vec::new(), unfolded: Vec::new(), term: None });
                }
                "used" => {
                    let Some(e) = out.last_mut() else { return Err(format!("line {n}: `used` outside an obligation")) };
                    if rest == script::BOOKKEEPING {
                        continue;
                    }
                    let (sentence, times) = counted(rest);
                    let Some(u) = Used::parse(sentence) else {
                        return Err(format!("line {n}: `{rest}` is not a rule application the search records"));
                    };
                    e.script.extend(std::iter::repeat_n(u, times));
                }
                "fact" => {
                    let Some((f, h)) = rest.split_once(' ') else {
                        return Err(format!("line {n}: expected `fact NAME FINGERPRINT`"));
                    };
                    match out.last_mut() {
                        Some(e) => e.facts.push((f.to_string(), h.to_string())),
                        None => return Err(format!("line {n}: `fact` outside an obligation")),
                    }
                }
                "unfolded" => {
                    // A definition's name may hold spaces (`receive [none].after`); the
                    // fingerprint is the last word.
                    let Some((d, h)) = rest.rsplit_once(' ') else {
                        return Err(format!("line {n}: expected `unfolded NAME FINGERPRINT`"));
                    };
                    match out.last_mut() {
                        Some(e) => e.unfolded.push((d.to_string(), h.to_string())),
                        None => return Err(format!("line {n}: `unfolded` outside an obligation")),
                    }
                }
                "term" => {
                    if out.is_empty() {
                        return Err(format!("line {n}: `term` outside an obligation"));
                    }
                    wanted.push((out.len() - 1, rest.to_string()));
                }
                "cache" => {
                    let Some((h, term)) = rest.split_once(' ') else {
                        return Err(format!("line {n}: expected `cache FINGERPRINT TERM`"));
                    };
                    if fingerprint(term) != h {
                        return Err(format!("line {n}: the cached term does not have the fingerprint it is filed under"));
                    }
                    cache.push((h.to_string(), term.to_string()));
                }
                other => return Err(format!("line {n}: unexpected `{other}` (expected `proof`, `cell`, `obligation`, `used`, `fact`, `unfolded`, `term` or `cache`)")),
            }
        }
        // A term missing from the cache is dropped: the script is replayed by search instead.
        for (k, h) in wanted {
            out[k].term = cache.iter().find(|(c, _)| *c == h).map(|(_, t)| t.clone());
        }
        Ok(out)
    }
}

/// A `used` line as written before 2026-12-16: the sentence and how many times (`... (x2)`).
fn counted(s: &str) -> (&str, usize) {
    if let Some((sentence, n)) = s.strip_suffix(')').and_then(|r| r.rsplit_once(" (x")) {
        if let Ok(k) = n.parse::<usize>() {
            return (sentence, k);
        }
    }
    (s, 1)
}

/// A fingerprint of a text (64-bit FNV-1a, as hex): stable across runs and builds.
pub fn fingerprint(s: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}
