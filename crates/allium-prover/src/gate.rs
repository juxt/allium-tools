//! The gate: the only way a proof becomes a result.
//!
//! The engine is untrusted; only the kernel is (the de Bruijn criterion, allium-rnd
//! frontier/increments/proof-engine-architecture.md, section 2). [`gate`] hands a declaration to
//! the kernel and returns [`Proved`] only where the kernel accepted it. `Proved` has no other
//! constructor (its field is private to this module), so nothing else in the elaborator can
//! make one: every obligation discharged, every verdict and every claim decided by computation
//! names a declaration the kernel checked.
//!
//! A rejection is returned as [`Rejected`], with the kernel's words for developers. What it means
//! depends on who built the term: for a term the engine built it is a bug in the engine, never
//! the author's fault, and never shown to the author in kernel words (METHOD-1a); for a proof an
//! author wrote it is an error in that proof.

use allium_kernel::{Decl, Environment, Name, Term};

/// A declaration the kernel checked and holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proved {
    decl: String,
}

impl Proved {
    /// The kernel declaration that holds the proof.
    pub fn decl(&self) -> &str {
        &self.decl
    }

    /// The axioms the proof rests on, as the kernel finds them.
    pub fn rests_on(&self, env: &Environment) -> Result<Vec<Name>, String> {
        env.axioms_of(&Name::new(&self.decl)).map_err(|e| e.to_string())
    }

    /// What the proof rests on that the kernel took without checking (`trusted_of`), each with
    /// why. Empty where the kernel checked everything it rests on.
    pub fn trusted(&self, env: &Environment) -> Result<Vec<(Name, allium_kernel::TrustedAdmission)>, String> {
        env.trusted_of(&Name::new(&self.decl)).map_err(|e| e.to_string())
    }
}

/// A declaration the kernel refused, and its reason in the kernel's words (for developers only).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rejected {
    pub decl: String,
    pub kernel: String,
}

/// Add `name : ty := value` to the kernel's environment: [`Proved`] where the kernel accepts it,
/// [`Rejected`] where it does not (the environment is then unchanged).
pub fn gate(env: &mut Environment, name: &str, ty: Term, value: Term) -> Result<Proved, Rejected> {
    match env.add(Decl::Definition { name: Name::new(name), ty, value }) {
        Ok(()) => Ok(Proved { decl: name.to_string() }),
        Err(e) => Err(Rejected { decl: name.to_string(), kernel: e.to_string() }),
    }
}
