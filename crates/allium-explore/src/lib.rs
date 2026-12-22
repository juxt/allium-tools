//! Allium's explorer and verdict ledger (provisional).
//!
//! The explorer runs the definitions the proof kernel checked (VISION.md element 2, growth
//! check 6 of `kernel-design.md`: one term language for proof and execution). It reads an
//! elaborated spec's kernel declarations, enumerates every instance of the world up to a scope
//! (engine configuration, kept apart from the spec), and searches every reachable state of each
//! instance for every choice of the spec's settings. The ledger combines what the search found
//! with what the elaborator's proofs establish for every size, one entry per claim, with
//! nothing silent. A composed spec (a component with the providers its deployment binds) is
//! explored as the flat component [`allium_elab::compose`] makes of it, one per point of the
//! deployment's design space.
//!
//! Module map:
//! * [`exec`]: the executable reading of kernel terms (compiled code, a call-by-value machine,
//!   deciding propositions over finite instances).
//! * [`model`]: what the explorer reads from an elaborated spec.
//! * [`instance`]: the scope and every instance within it, up to renaming.
//! * [`explore`]: explicit-state search per instance and settings value, folded per cell.
//! * [`symmetry`]: states that are renamings of each other under an instance's automorphisms,
//!   explored once.
//! * [`footprint`]: what each step reads and writes and each claim reads, from the kernel terms.
//! * [`por`]: partial-order reduction (stubborn sets) under a step bound; off by default.
//! * [`liveness`]: liveness promises checked as a search for a run ending in a loop (SCOPE-2 as
//!   amended, 2026-12-13), fair to the promising component's own actions, relying only on
//!   promises checked before.
//! * [`ledger`]: the design-space table and the ledger (what each verdict depends on and fails
//!   under, the providers' guarantees, a team's asserted additions), in the spec's words and as
//!   JSON.
//! * [`state`]: states as flat rows of small integers, one layout per instance.
//! * [`seen`]: the states an exploration keeps, end to end, with an exact index.
//! * [`fx`]: the fast hasher for the explorer's tables.
//! * [`memo`]: each step's outcome and each claim's truth remembered by the atoms its footprint
//!   reads (on by default; `--memo-check` checks every remembered outcome).
//! * [`spike`]: what remains of the speed spike of 2026-12-14 (measurements), off by default.
//! * [`render`]: values, instances and steps in the spec's terms.
//! * [`imports`]: `import ... refer ...`, read through a project's lock file.
//! * [`scopes`]: scopes as values in the spec (`def quick = scope(...)`), checked against its
//!   types, with the sizes a scope leaves out derived from the spec's conditions.
//! * [`budget`]: budgets on how often each provider's own actions happen in one run, part of
//!   the scope (`@[budget thorough: 1]`, `--budget`); none by default.
//!
//! A spec in the form of 2026-12-11 is explored the same way: each point of its deployment's
//! design space is one flat component; a log's contents and a process's unsent messages are
//! sequence-valued state, rendered in traces as `[m1, m2]`. A component that extends a provider is
//! checked on the provider's own model alone; the ledger reports each assertion it contradicts.

#![forbid(unsafe_code)]

pub mod budget;
pub mod cti;
pub mod exec;
pub mod explore;
pub mod footprint;
pub mod fx;
pub mod imports;
pub mod instance;
pub mod json;
pub mod cli;
pub mod ledger;
pub mod liveness;
pub mod memo;
pub mod model;
pub mod pairs;
pub mod por;
pub mod prob;
pub mod public_surface;
pub mod render;
pub mod scopes;
pub mod seen;
pub mod spike;
pub mod state;
pub mod symmetry;
