//! The core names: the one place that lists every name visible in every file without an import
//! (scoping rule S-9, taken provisionally 2026-12-16).
//!
//! A file may exclude core names, `import core exclude count, filter` (spelling provisional), and
//! may then declare them for itself. Declaring a core name without excluding it is an error. A
//! core name is always reachable qualified, `core.count` (spelling provisional).

/// Types the language provides.
pub const CORE_TYPES: &[&str] = &[
    "Natural", "Integer", "Boolean", "Prop", "Type", "Sequence", "Event", "Order", "Steps", "Count", "Offset", "Run", "Self",
];

/// Constructors the language provides: the maybe's and the truth values'.
pub const CORE_CONSTRUCTORS: &[&str] = &["some", "none", "true", "false"];

/// Operations the language provides (combinators over sequences, responses and their bounds,
/// probability, functions).
pub const CORE_OPERATIONS: &[&str] = &[
    // Sequences (2026-12-11).
    "filter", "map", "all-equal", "contains", "all", "take-while", "distinct-by", "reduce", "scan", "merge", "responds",
    "count", "take-before", "within",
    // Functions (2026-12-15).
    "updated",
    // Time (2026-12-13).
    "eventually",
    // Probability (2026-12-13).
    "uniform", "bernoulli", "probability",
    // Scopes of exploration (2026-12-11).
    "scope",
];

/// The qualifier that reaches a core name, excluded or not (provisional).
pub const CORE_QUALIFIER: &str = "core";

/// Is `n` a core name?
pub fn is_core(n: &str) -> bool {
    CORE_TYPES.contains(&n) || CORE_CONSTRUCTORS.contains(&n) || CORE_OPERATIONS.contains(&n)
}

/// Every core name, in the order listed.
pub fn all() -> impl Iterator<Item = &'static str> {
    CORE_TYPES.iter().chain(CORE_CONSTRUCTORS).chain(CORE_OPERATIONS).copied()
}
