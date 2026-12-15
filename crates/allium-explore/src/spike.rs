//! What remains of the speed spike (2026-12-14): measurements, every one off by default.
//!
//! Nothing here changes a verdict while [`Spike`] is left at its default. The spike's prototype,
//! the memo of steps and claims, is now [`crate::memo`]; its census of unread givens is the
//! merging of instances in [`crate::instance::unread_classes`]; its shards are `--jobs`. What is
//! left (allium-rnd `frontier/increments/explorer-speed-spike.md`):
//!
//! * [`Spike::fault_budget`]: the safety search counts the steps whose names match
//!   [`Spike::fault_kinds`] along each run and refuses a run past the budget. A restriction of
//!   the search, for measuring only: it changes what is covered, so it is not a reduction, and
//!   whether it becomes part of the scope is the authority's decision.
//! * [`Spike::stats`]: per exploration, the time of each search and the memo's counts, on stderr.

/// The spike's options; the default is the explorer as it is.
#[derive(Clone, Debug, Default)]
pub struct Spike {
    pub fault_budget: Option<u32>,
    /// Words naming fault steps (`crashes`, `tears`): a step is a fault where its name has
    /// `.word` in it.
    pub fault_kinds: Vec<String>,
    pub stats: bool,
}

impl Spike {
    /// Is this step a fault, for the budget?
    pub fn is_fault(&self, name: &str) -> bool {
        self.fault_kinds.iter().any(|k| name.contains(&format!(".{k}")))
    }
}
