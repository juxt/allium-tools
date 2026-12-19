//! How each item entered (allium-rnd night plan item 22, after AnTT's `Admission`): checked by the
//! kernel, assumed (a named axiom), or trusted (taken without the kernel).
//!
//! Taking anything without the kernel needs a [`TrustedAdmission`], and only a few named places
//! build one. The tripwire test `tests/trusted_admission_sites.rs` lists every place in the
//! workspace's sources that calls [`TrustedAdmission::grant`] and fails when a new one appears,
//! so adding a way round the kernel is a reviewed change, never an accident.

/// Permission to take something without the kernel, with why. Build one only through
/// [`TrustedAdmission::grant`], at a place the tripwire test lists.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TrustedAdmission {
    why: &'static str,
}

impl TrustedAdmission {
    /// Grant permission to take something without the kernel. `why` says what took it, in words
    /// a report can print ("the search, this run").
    pub fn grant(why: &'static str) -> TrustedAdmission {
        TrustedAdmission { why }
    }

    pub fn why(&self) -> &'static str {
        self.why
    }
}

/// How an item entered.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Admission {
    /// Checked by the kernel.
    Checked,
    /// Assumed: a named axiom, or a result resting on one.
    Assumed,
    /// Taken without the kernel.
    Trusted(TrustedAdmission),
}

impl Admission {
    /// One word for a report or a machine reader: `checked`, `assumed` or `trusted`.
    pub fn word(&self) -> &'static str {
        match self {
            Admission::Checked => "checked",
            Admission::Assumed => "assumed",
            Admission::Trusted(_) => "trusted",
        }
    }
}
