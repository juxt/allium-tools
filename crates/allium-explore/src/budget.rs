//! Budgets: how often each provider's own actions may happen in one run (decided 2026-12-15,
//! allium-rnd `DECISIONS.md`, "bounds on every source of growth").
//!
//! A budget is part of the scope, asked for beside it: `@[budget thorough: 1]` on the deployment
//! (each provider's own action at most once per run), a map of named actions
//! (`@[budget thorough: { requests.lose: 2, desk-machine.crashes: 1 }]`), or both, the number for
//! every action the map does not name (provisional spelling, allium-rnd
//! `frontier/increments/provisional-names.md`); on the command line, `--budget N` and
//! `--budget requests.lose=2,...`. Only a provider's own `action` is ever bounded (an instance the
//! spec binds, never one of its own components), by its qualified name; inputs and the spec's
//! own components' actions are not. Budgets are by action, never by a category of "fault"
//! (allium-rnd `REJECTED.md` R9). No budget means unbounded, and then nothing here runs.
//!
//! **What it means.** A run that would take a budgeted action beyond its count is not extended by
//! that step: the step is disabled in that state, in every search (safety, loops, pairs of
//! runs). It is a restriction of the scope, not a reduction: what is not explored may fail, so
//! every verdict other than a failure holds only within the budget, and says so (PRIN-11). A
//! failure found within a budget is a run of the system:
//!
//! * a safety failure is a finite run, every step of it a step of the system;
//! * a deadlock is reported only where no step of the design can happen, a budgeted one
//!   included (a step the budget alone holds back is a step the system could take);
//! * a run ending in a loop takes no budgeted step in its loop (a count only grows), and a fair
//!   action the budget alone holds back counts as enabled, so the loop is fair in the system;
//! * a pair of runs is two runs of the system.
//!
//! **How it is kept.** A run's counts are part of its state, after the row's own positions, so
//! two states that differ only in what is left of a budget are different states. They are
//! packed, each count in base (its budget + 1), as many to a 32-bit word as fit: a budget of one
//! on 15 actions costs one word a state. The step and claim memo ([`crate::memo`]) never reads
//! them: whether a budget holds a step back is decided from the counts after the memo has said
//! what the step does, so a remembered outcome never depends on them. State symmetry and
//! partial-order reduction are off under a budget: symmetry renames a row's own positions only,
//! and every budgeted step depends on the others of its action through its count, which the
//! reduction's footprints do not see.

use crate::model::Model;
use std::collections::BTreeMap;

/// A budget as asked for: a number for every provider's own action, named overrides, or both.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Asked {
    /// Every provider's own action at most this many times per run.
    pub each: Option<u32>,
    /// By qualified action (`requests.lose`): at most this many times per run, over `each`.
    pub named: BTreeMap<String, u32>,
}

fn times(n: u32) -> &'static str {
    if n == 1 {
        "time"
    } else {
        "times"
    }
}

impl Asked {
    pub fn is_none(&self) -> bool {
        self.each.is_none() && self.named.is_empty()
    }

    /// `self`, with what `over` asks for in its place: its number, and each action it names.
    pub fn with(&self, over: &Asked) -> Asked {
        let mut out = self.clone();
        if over.each.is_some() {
            out.each = over.each;
        }
        out.named.extend(over.named.iter().map(|(k, v)| (k.clone(), *v)));
        out
    }

    /// `--budget N` or `--budget requests.lose=2,desk-machine.crashes=1`.
    pub fn parse_flag(v: &str) -> Result<Asked, String> {
        let mut out = Asked::default();
        if let Ok(n) = v.trim().parse() {
            out.each = Some(n);
            return Ok(out);
        }
        for part in v.split(',') {
            let Some((k, n)) = part.split_once('=') else {
                return Err(format!("--budget takes a number, or `action=N` pairs separated by commas; found `{part}`"));
            };
            let n: u32 = n.trim().parse().map_err(|_| format!("--budget: `{}` is a whole number of times; found `{}`", k.trim(), n.trim()))?;
            if out.named.insert(k.trim().to_string(), n).is_some() {
                return Err(format!("--budget gives `{}` twice", k.trim()));
            }
        }
        Ok(out)
    }

    /// The budget as the command-line options that ask for it.
    pub fn options(&self) -> Vec<String> {
        let mut out: Vec<String> = self.each.map(|n| format!("--budget {n}")).into_iter().collect();
        if !self.named.is_empty() {
            out.push(format!("--budget {}", self.named.iter().map(|(k, n)| format!("{k}={n}")).collect::<Vec<_>>().join(",")));
        }
        out
    }

    /// For the scope line: what the budget asks for, in words.
    pub fn describe(&self) -> Option<String> {
        if self.is_none() {
            return None;
        }
        let named = |lead: bool| -> Vec<String> {
            self.named
                .iter()
                .enumerate()
                .map(|(i, (k, n))| if i == 0 && lead { format!("`{k}` at most {n} {} per run", times(*n)) } else { format!("`{k}` at most {n}") })
                .collect()
        };
        Some(match self.each {
            Some(n) if self.named.is_empty() => format!("budget: each provider's own action at most {n} {} per run", times(n)),
            Some(n) => format!("budget: each provider's own action at most {n} {} per run, except {}", times(n), named(false).join(", ")),
            None => format!("budget: {}", named(true).join(", ")),
        })
    }

    /// Every name the budget gives is a provider's own action of some design; otherwise the
    /// error names those it could give.
    pub fn check(&self, models: &[&Model]) -> Result<(), String> {
        let mut available: Vec<&str> = models.iter().flat_map(|m| m.steps.iter().filter_map(|s| s.provided.as_deref())).collect();
        available.sort();
        available.dedup();
        let unknown: Vec<&String> = self.named.keys().filter(|k| !available.contains(&k.as_str())).collect();
        if unknown.is_empty() {
            return Ok(());
        }
        let these = unknown.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", ");
        let is = if unknown.len() == 1 { "is not an action of a provider" } else { "are not actions of a provider" };
        Err(if available.is_empty() {
            format!("budget: {these} {is} this spec runs; it runs no provider's own action, so a budget has nothing to bound")
        } else {
            format!("budget: {these} {is} this spec runs; a budget names a provider's own action, qualified: {}", available.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", "))
        })
    }

    /// The budget as the searches of this design apply it; none where it bounds nothing here.
    pub fn resolve(&self, m: &Model) -> Option<Budget> {
        if self.is_none() {
            return None;
        }
        let mut names: Vec<(String, u32)> = Vec::new();
        let mut slot = Vec::with_capacity(m.steps.len());
        for s in &m.steps {
            let max = s.provided.as_ref().and_then(|a| self.named.get(a).copied().or(self.each).map(|n| (a, n)));
            slot.push(max.map(|(a, n)| match names.iter().position(|(x, _)| x == a) {
                Some(k) => k as u16,
                None => {
                    names.push((a.clone(), n));
                    (names.len() - 1) as u16
                }
            }));
        }
        if names.is_empty() {
            return None;
        }
        // Pack the counts, each in base (its budget + 1), as many to a word as fit.
        let mut counters = Vec::with_capacity(names.len());
        let (mut word, mut mul) = (0usize, 1u64);
        for (name, max) in names {
            let radix = u64::from(max) + 1;
            if mul * radix > 1u64 << 32 {
                word += 1;
                mul = 1;
            }
            counters.push(Counter { name, max, word, mul: mul as u32 });
            mul *= radix;
        }
        Some(Budget { slot, words: word + 1, counters })
    }

    /// What every verdict but a failure rests on, and the whole run: the budget, with every
    /// action it bounds in this design.
    pub fn rests_on(&self, b: &Budget) -> String {
        let mut bounded: Vec<String> = b.counters.iter().map(|c| format!("`{}` {}", c.name, c.max)).collect();
        bounded.sort();
        format!(
            "a budget (part of the scope; a restriction, not a reduction): no search explores a run that takes a provider's own action more times than its budget, so a verdict other than a failure holds only within it; at most, per run: {}; inputs and the spec's own components' actions are not budgeted; state symmetry and partial-order reduction are off under a budget",
            bounded.join(", ")
        )
    }
}

#[derive(Clone, Debug)]
struct Counter {
    name: String,
    max: u32,
    /// The word after the row's own positions that holds it, and its place value there.
    word: usize,
    mul: u32,
}

/// A budget as the searches apply it to one design: per step, the count it adds to, if any.
#[derive(Clone, Debug)]
pub struct Budget {
    slot: Vec<Option<u16>>,
    counters: Vec<Counter>,
    words: usize,
}

impl Budget {
    /// The words a state's counts take after its own positions.
    pub fn words(&self) -> usize {
        self.words
    }

    /// The start state's row: its own positions, then the counts, none taken.
    pub fn start(&self, own: &[u32]) -> Vec<u32> {
        own.iter().copied().chain(std::iter::repeat_n(0, self.words)).collect()
    }

    fn count(&self, tail: &[u32], c: &Counter) -> u32 {
        (tail[c.word] / c.mul) % (c.max + 1)
    }

    /// May step `si` be taken from the state whose row (its counts after `width` positions) is
    /// `row`? Only a budgeted step whose action has used its budget may not.
    pub fn allows(&self, row: &[u32], width: usize, si: usize) -> bool {
        match self.slot[si] {
            Some(k) => {
                let c = &self.counters[k as usize];
                self.count(&row[width..], c) < c.max
            }
            None => true,
        }
    }

    /// Is step `si` budgeted at all?
    pub fn bounds(&self, si: usize) -> bool {
        self.slot[si].is_some()
    }

    /// The row after step `si` from `row`: `next`'s own positions, then `row`'s counts with the
    /// step's added. The step must be one [`Budget::allows`].
    pub fn carry(&self, row: &[u32], width: usize, si: usize, next: &mut Vec<u32>) {
        next.truncate(width);
        next.extend_from_slice(&row[width..width + self.words]);
        if let Some(k) = self.slot[si] {
            let c = &self.counters[k as usize];
            next[width + c.word] += c.mul;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_flag_is_a_number_or_named_actions() {
        assert_eq!(Asked::parse_flag("2").unwrap(), Asked { each: Some(2), named: BTreeMap::new() });
        let a = Asked::parse_flag("requests.lose=2,desk-machine.crashes=1").unwrap();
        assert_eq!(a.named.get("requests.lose"), Some(&2));
        assert_eq!(a.options(), vec!["--budget desk-machine.crashes=1,requests.lose=2".to_string()]);
        assert!(Asked::parse_flag("requests.lose").unwrap_err().contains("`action=N` pairs"));
        assert!(Asked::parse_flag("a=1,a=2").unwrap_err().contains("twice"));
    }

    #[test]
    fn named_actions_override_the_number() {
        let base = Asked { each: Some(1), named: BTreeMap::new() };
        let over = Asked { each: None, named: [("requests.lose".to_string(), 2)].into() };
        let both = base.with(&over);
        assert_eq!(both.describe().unwrap(), "budget: each provider's own action at most 1 time per run, except `requests.lose` at most 2");
        assert_eq!(over.describe().unwrap(), "budget: `requests.lose` at most 2 times per run");
    }

    #[test]
    fn counts_are_packed_and_carried() {
        // Three actions with budgets 1, 2 and 1 (radix 2, 3, 2) share one word.
        let b = Budget {
            slot: vec![Some(0), None, Some(1), Some(2)],
            counters: vec![
                Counter { name: "a.x".into(), max: 1, word: 0, mul: 1 },
                Counter { name: "a.y".into(), max: 2, word: 0, mul: 2 },
                Counter { name: "a.z".into(), max: 1, word: 0, mul: 6 },
            ],
            words: 1,
        };
        let row = b.start(&[7, 7]);
        let mut next = vec![9, 9];
        b.carry(&row, 2, 2, &mut next);
        b.carry(&next.clone(), 2, 2, &mut next);
        assert!(!b.allows(&next, 2, 2), "a.y used twice");
        assert!(b.allows(&next, 2, 0) && b.allows(&next, 2, 1) && b.allows(&next, 2, 3));
        b.carry(&next.clone(), 2, 0, &mut next);
        assert!(!b.allows(&next, 2, 0));
        assert!(b.allows(&next, 2, 3));
        assert_eq!(next, vec![9, 9, 1 + 2 * 2]);
    }
}
