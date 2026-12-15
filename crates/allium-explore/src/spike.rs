//! What remains of the speed spike (2026-12-14): measurements, every one off by default.
//!
//! Nothing here changes a verdict while [`Spike`] is left at its default. The spike's prototype,
//! the memo of steps and claims, is now [`crate::memo`]; its census of unread givens is the
//! merging of instances in [`crate::instance::unread_classes`]; its shards are `--jobs`; its fault
//! budget is now the budget on providers' own actions, part of the scope ([`crate::budget`],
//! 2026-12-15). What is left (allium-rnd `frontier/increments/explorer-speed-spike.md`):
//!
//! * [`Spike::stats`]: per exploration, the time of each search and the memo's counts, on stderr.

/// The spike's options; the default is the explorer as it is.
#[derive(Clone, Debug, Default)]
pub struct Spike {
    pub stats: bool,
}
