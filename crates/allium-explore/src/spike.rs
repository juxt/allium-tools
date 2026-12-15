//! What remains of the speed spike (2026-12-14): measurements, every one off by default.
//!
//! Nothing here changes a verdict while [`Spike`] is left at its default. The spike's prototype,
//! the memo of steps and claims, is now [`crate::memo`]; its census of unread givens is the
//! merging of instances in [`crate::instance::unread_classes`]; its shards are `--jobs`. What is
//! left (allium-rnd `frontier/increments/explorer-speed-spike.md`):
//!
//! * [`Spike::fault_budget`]: every search (safety, loops, pairs of runs) counts the steps whose
//!   names match [`Spike::fault_kinds`] along each run and refuses a run past the budget. A
//!   restriction of the search: it changes what is covered, so it is not a reduction. Off unless
//!   asked for; when used, the ledger states it in the scope line, in what the whole run rests
//!   on and in what every verdict not a failure rests on (2026-12-15). Its default and name are
//!   the authority's decision; it has no command-line flag.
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

    /// The budget as the searches use it: at most so many steps of a run among those marked.
    pub fn budget(&self, m: &crate::model::Model) -> Option<Budget> {
        self.fault_budget.map(|max| Budget { max, is_fault: m.steps.iter().map(|s| self.is_fault(&s.name)).collect() })
    }

    /// The budget in the ledger's words, where one is set: for the scope line, and for what the
    /// verdicts rest on.
    pub fn describe(&self, m: &crate::model::Model) -> Option<(String, String)> {
        let max = self.fault_budget?;
        let mut names: Vec<&str> = m.steps.iter().filter(|s| self.is_fault(&s.name)).map(|s| s.name.split(" / ").next().unwrap_or(&s.name)).collect();
        names.dedup();
        let kinds: Vec<String> = self.fault_kinds.iter().map(|k| format!("`{k}`")).collect();
        let kinds = if kinds.is_empty() { "none named, so it bounds nothing".to_string() } else { kinds.join(", ") };
        let steps = if names.is_empty() { "no step of this design".to_string() } else { names.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ") };
        Some((
            format!("each run takes at most {max} fault step{} ({kinds}; fault budget, opt-in)", if max == 1 { "" } else { "s" }),
            format!(
                "a fault budget (opt-in, a restriction of the scope, not a reduction): runs that take more than {max} of the steps {steps} are not explored, by any search; state symmetry is off under it"
            ),
        ))
    }
}

/// A fault budget as the searches apply it: a run's count of marked steps is kept after its
/// row's own positions, so two states that differ only in it are different states.
#[derive(Clone, Debug)]
pub struct Budget {
    pub max: u32,
    /// Per step: does it count against the budget?
    pub is_fault: Vec<bool>,
}

impl Budget {
    /// The count after step `si` from a state whose row (with its count last) is `before`; none
    /// where the run would go past the budget.
    pub fn after(&self, before: &[u32], si: usize) -> Option<u32> {
        let used = before.last().copied().unwrap_or(0) + u32::from(self.is_fault[si]);
        (used <= self.max).then_some(used)
    }
}
