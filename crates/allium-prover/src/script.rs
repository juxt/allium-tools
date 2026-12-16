//! What a proof used, as data: the rule applications a search took on the path to its proof, in
//! order (allium-rnd frontier/increments/proof-engine-architecture.md, section 3, "record"; step 3
//! of section 5).
//!
//! Each application is a [`Used`]. The sentence the ledger and the proof record show is derived
//! from it ([`Used::prose`]), and read back by the exact inverse ([`Used::parse`]), so the record
//! stays readable without being parsed by searching its prose for words. Every fact a rule applies
//! is named by the rule ([`Used::facts`]), whichever rule it is: the comparison chain names each of
//! `Nat.le-trans`, `Nat.le-of-succ-le` and `Nat.lt-irrefl` it used, not a fixed pair.

/// One rule application on the path to a proof.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Used {
    /// A prelude fact applied to the goal, its parameters worked out by unification.
    Fact { fact: String },
    /// Cases on a value the goal or a hypothesis is stuck on: `on` reads "whether two `Transfer`
    /// are equal", or "a `Reply`".
    Cases { on: String },
    /// Equal alternatives have equal fields (from `some(x) = some(y)`, `x = y`).
    Fields,
    /// Every-value hypotheses instantiated at the values in scope.
    Instances,
    /// Comparisons of numbers that chain to a number above itself, along the facts named.
    Comparisons { facts: Vec<String> },
    /// One step of a fold over a log one message longer (or over no message), along `fact`.
    FoldStep { fact: String },
    /// The value a claim pins (`List.agree-all-equal`, at `value`).
    Pinned { value: String },
    /// A log takes the first message pending for it: `contents ++ queue` is unchanged, along
    /// `List.concat-take` (no search).
    Take { contents: String, queue: String },
}

/// The fact the move "the value a claim pins" applies.
pub const PINS: &str = "List.agree-all-equal";
/// The fact the rule for a log taking a pending message applies.
pub const TAKES: &str = "List.concat-take";

const FIELDS: &str = "equal alternatives have equal fields";
const INSTANCES: &str = "an every-value fact at the values in scope";
const COMPARISONS: &str = "comparisons that chain to a number above itself (facts ";
const FOLD: &str = "a step of a fold (fact `";
const PINNED: &str = "the value a claim pins, `";
const TAKE: &str = "the log takes a pending message: `";

impl Used {
    /// The sentence the ledger and the record show.
    pub fn prose(&self) -> String {
        match self {
            Used::Fact { fact } => format!("fact `{fact}`"),
            Used::Cases { on } => format!("cases on {on}"),
            Used::Fields => FIELDS.into(),
            Used::Instances => INSTANCES.into(),
            Used::Comparisons { facts } => {
                format!("{COMPARISONS}{})", facts.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", "))
            }
            Used::FoldStep { fact } => format!("{FOLD}{fact}`)"),
            Used::Pinned { value } => format!("{PINNED}{value}` (fact `{PINS}`)"),
            Used::Take { contents, queue } => format!("{TAKE}{contents} ++ {queue}` is unchanged (fact `{TAKES}`)"),
        }
    }

    /// The application a sentence of [`Used::prose`] describes; `None` for any other text.
    pub fn parse(s: &str) -> Option<Used> {
        if s == FIELDS {
            return Some(Used::Fields);
        }
        if s == INSTANCES {
            return Some(Used::Instances);
        }
        if let Some(rest) = s.strip_prefix(COMPARISONS) {
            let inner = rest.strip_suffix(')')?;
            let facts: Option<Vec<String>> = inner.split(", ").map(|f| f.strip_prefix('`')?.strip_suffix('`').map(str::to_string)).collect();
            return Some(Used::Comparisons { facts: facts? });
        }
        if let Some(rest) = s.strip_prefix(FOLD) {
            return Some(Used::FoldStep { fact: rest.strip_suffix("`)")?.to_string() });
        }
        if let Some(rest) = s.strip_prefix(PINNED) {
            return Some(Used::Pinned { value: rest.strip_suffix(&format!("` (fact `{PINS}`)"))?.to_string() });
        }
        if let Some(rest) = s.strip_prefix(TAKE) {
            let (contents, queue) = rest.strip_suffix(&format!("` is unchanged (fact `{TAKES}`)"))?.split_once(" ++ ")?;
            return Some(Used::Take { contents: contents.into(), queue: queue.into() });
        }
        if let Some(on) = s.strip_prefix("cases on ") {
            return Some(Used::Cases { on: on.into() });
        }
        if let Some(rest) = s.strip_prefix("fact `") {
            return Some(Used::Fact { fact: rest.strip_suffix('`')?.to_string() });
        }
        None
    }

    /// The prelude facts this application applies.
    pub fn facts(&self) -> Vec<&str> {
        match self {
            Used::Fact { fact } | Used::FoldStep { fact } => vec![fact],
            Used::Comparisons { facts } => facts.iter().map(String::as_str).collect(),
            Used::Pinned { .. } => vec![PINS],
            Used::Take { .. } => vec![TAKES],
            Used::Cases { .. } | Used::Fields | Used::Instances => Vec::new(),
        }
    }
}

/// Every fact a script applies, each once, in the order first applied.
pub fn facts_of(script: &[Used]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for u in script {
        for f in u.facts() {
            if !out.iter().any(|x| x == f) {
                out.push(f.to_string());
            }
        }
    }
    out
}

/// What a script used, as the ledger shows it: each sentence once, sorted, with how many times
/// ("cases on whether two `Transfer` are equal (x2)"); a script with no application is the
/// search's bookkeeping alone.
pub fn summary(script: &[Used]) -> Vec<String> {
    if script.is_empty() {
        return vec![BOOKKEEPING.into()];
    }
    let mut used: Vec<String> = script.iter().map(Used::prose).collect();
    used.sort();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    while i < used.len() {
        let mut j = i;
        while j < used.len() && used[j] == used[i] {
            j += 1;
        }
        out.push(if j - i > 1 { format!("{} (x{})", used[i], j - i) } else { used[i].clone() });
        i = j;
    }
    out
}

/// Whether two scripts apply the same rules the same number of times, in any order: what replay
/// compares (a record converted from the format before 2026-12-16 kept no order).
pub fn same_applications(a: &[Used], b: &[Used]) -> bool {
    summary(a) == summary(b)
}

/// The summary of an empty script.
pub const BOOKKEEPING: &str = "the search's bookkeeping alone (no fact, no case split)";

#[cfg(test)]
mod tests {
    use super::*;

    fn every_kind() -> Vec<Used> {
        vec![
            Used::Fact { fact: "List.any-concat-left".into() },
            Used::Cases { on: "whether two `Transfer` are equal".into() },
            Used::Cases { on: "a `(Maybe Nat)`".into() },
            Used::Fields,
            Used::Instances,
            Used::Comparisons { facts: vec!["Nat.le-trans".into(), "Nat.le-of-succ-le".into(), "Nat.lt-irrefl".into()] },
            Used::Comparisons { facts: vec!["Nat.lt-irrefl".into()] },
            Used::FoldStep { fact: "List.reduce-snoc".into() },
            Used::Pinned { value: "(answer s (key u))".into() },
            Used::Take { contents: "payments-out.contents".into(), queue: "payments-out.unsent".into() },
        ]
    }

    /// The record is read back by the inverse of the prose it was written in; a sentence that
    /// parsed to another application would silently change what replay restricts to.
    #[test]
    fn every_application_reads_back_from_its_prose() {
        for u in every_kind() {
            assert_eq!(Used::parse(&u.prose()), Some(u.clone()), "{}", u.prose());
        }
        assert_eq!(Used::parse("a sentence no rule writes"), None);
    }

    /// The comparison chain's sentence named two facts by a fixed text while the move could also
    /// apply `Nat.le-of-succ-le`; a fact a rule applies must be named, so a change to it shows.
    #[test]
    fn every_fact_the_comparison_chain_applies_is_named() {
        let u = Used::Comparisons { facts: vec!["Nat.le-trans".into(), "Nat.le-of-succ-le".into(), "Nat.lt-irrefl".into()] };
        assert_eq!(u.facts(), ["Nat.le-trans", "Nat.le-of-succ-le", "Nat.lt-irrefl"]);
        assert!(u.prose().contains("`Nat.le-of-succ-le`"));
        let script = vec![u, Used::Pinned { value: "v".into() }, Used::Fields, Used::Fact { fact: "Nat.le-trans".into() }];
        assert_eq!(facts_of(&script), ["Nat.le-trans", "Nat.le-of-succ-le", "Nat.lt-irrefl", PINS]);
    }

    #[test]
    fn the_summary_counts_repeats_and_names_bookkeeping() {
        let c = Used::Cases { on: "a `Reply`".into() };
        assert_eq!(summary(&[c.clone(), Used::Fields, c]), ["cases on a `Reply` (x2)", FIELDS]);
        assert_eq!(summary(&[]), [BOOKKEEPING]);
    }
}
