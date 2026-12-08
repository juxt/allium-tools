//! Which binders of library constants the elaborator fills by unification.
//!
//! Implicit arguments are an elaborator notion, not a kernel one (the kernel sees every
//! argument written out). The table covers the logic, the verification library and the
//! prelude; constants generated from a spec get their entries when they are declared.

use crate::core::{ArgKind, Core};
use allium_kernel::Name;

const I: ArgKind = ArgKind::Implicit;
const X: ArgKind = ArgKind::Explicit;

pub fn install(core: &mut Core) {
    let table: &[(&str, &[ArgKind])] = &[
        // Logic.
        ("Eq.refl", &[I, I]),
        ("Eq.symm", &[I, I, I, X]),
        ("Eq.trans", &[I, I, I, I, X, X]),
        ("Eq.congr", &[I, I, X, I, I, X]),
        ("Eq.subst", &[I, ArgKind::Motive { abstracts: 3 }, I, I, X, X]),
        ("And.intro", &[I, I, X, X]),
        ("And.left", &[I, I, X]),
        ("And.right", &[I, I, X]),
        ("Or.inl", &[I, I, X]),
        ("Or.inr", &[I, I, X]),
        ("Or.elim", &[I, I, I, X, X, X]),
        ("Exists.intro", &[I, I, X, X]),
        ("impossible", &[I, X]),
        ("yes", &[I, X]),
        ("no", &[I, X]),
        ("by_cases", &[I, ArgKind::Motive { abstracts: 2 }, X, X, X]),
        ("below_one", &[I, X]),
        // The verification library: the system and the property are found from the goal.
        ("inductive_invariant_rule", &[I, I, X, X]),
        ("preserved_by_cases", &[I, I, X, X]),
        ("invariant_by_cases", &[I, I, X, X, X]),
        ("always_implies", &[I, I, I, X, X]),
        ("supporting_invariant_rule", &[I, I, I, X, X, X]),
        ("holds_at_start", &[I, I, I, X]),
    ];
    for (name, kinds) in table {
        core.implicits.insert(Name::new(name), kinds.to_vec());
    }
}
