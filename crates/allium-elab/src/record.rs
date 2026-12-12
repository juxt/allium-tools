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
//!       fact List.any-concat-left 9f0c2b1d4e5a6f70
//! ```
//!
//! An obligation's entry lists what its proof used (`used`: facts, case splits, rules) and each
//! fact it applied with a fingerprint of the fact's statement (`fact NAME HASH`). On a later run:
//!
//! * the recorded proof is replayed first: the same automation, applying only the recorded facts;
//! * a fact whose statement changed since is reported;
//! * where the replay no longer checks, or automation with every fact now finds a different
//!   proof, the difference is reported. A proof that no longer replays is not accepted in its
//!   place unless asked (`--accept-proofs`): the obligation stays open, with the difference;
//! * a missing entry is regenerated, and reported as new.
//!
//! Nothing here is trusted: every proof, replayed or new, is checked by the kernel.

use std::fmt::Write as _;

/// What one obligation's proof used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub proof: String,
    /// The design cell, in words (`ledger-db = TransactionalStore, out = payments-out`).
    pub cell: String,
    /// The obligation's headline.
    pub obligation: String,
    pub used: Vec<String>,
    /// Each fact applied, with a fingerprint of its statement.
    pub facts: Vec<(String, String)>,
}

/// A difference between the record and this run, or a new entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// No entry: the proof found is recorded.
    New,
    /// The recorded proof replays, and automation finds the same.
    Same,
    /// The recorded proof replays, but automation with every fact now finds a different one
    /// (what it uses now). The recorded proof is kept.
    Differs { now: Vec<String> },
    /// The recorded proof no longer checks. Automation now finds `now` (or nothing).
    NoLongerChecks { recorded: Vec<String>, now: Option<Vec<String>>, accepted: bool },
    /// A fact the recorded proof applied has a different statement now (or is gone).
    FactChanged { fact: String },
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
             -- tool (provisional format, 2026-12-12). A later run replays each recorded proof first and reports any difference;\n\
             -- it adds what is missing, and replaces an entry only when asked (--accept-proofs). Do not edit it by hand.\n"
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
            for u in &e.used {
                let _ = writeln!(s, "      used {u}");
            }
            for (f, h) in &e.facts {
                let _ = writeln!(s, "      fact {f} {h}");
            }
        }
        s
    }

    /// Read a record. A malformed line is an error with its number.
    pub fn parse(text: &str) -> Result<Vec<Entry>, String> {
        let mut out: Vec<Entry> = Vec::new();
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
                    out.push(Entry { proof: p.clone(), cell: c.clone(), obligation: rest.to_string(), used: Vec::new(), facts: Vec::new() });
                }
                "used" => match out.last_mut() {
                    Some(e) => e.used.push(rest.to_string()),
                    None => return Err(format!("line {n}: `used` outside an obligation")),
                },
                "fact" => {
                    let Some((f, h)) = rest.split_once(' ') else {
                        return Err(format!("line {n}: expected `fact NAME FINGERPRINT`"));
                    };
                    match out.last_mut() {
                        Some(e) => e.facts.push((f.to_string(), h.to_string())),
                        None => return Err(format!("line {n}: `fact` outside an obligation")),
                    }
                }
                other => return Err(format!("line {n}: unexpected `{other}` (expected `proof`, `cell`, `obligation`, `used` or `fact`)")),
            }
        }
        Ok(out)
    }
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
