//! The public surface of a contract, on request (allium-rnd `DECISIONS.md` 2026-12-17, "`satisfies`
//! means only what is published must match", its clarity requirement): what a contract publishes,
//! events with their shapes, those it extends, and its guarantees; its state, where it declares
//! any, shown apart and labelled a description, not a promise.

use allium_explore::public_surface::{contract_surface, STATE_IS_A_DESCRIPTION};
use allium_surface::parse;

const TIME: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-17/time/time.allium");
const NETWORK: &str = include_str!("../../allium-pkg/tests/fixtures/library-2026-12-17/network/network.allium");

fn files() -> Vec<(String, allium_surface::ast::Spec)> {
    vec![("time.allium".into(), parse(TIME).unwrap()), ("network.allium".into(), parse(NETWORK).unwrap())]
}

#[test]
fn a_contract_shows_its_events_with_their_shapes_and_those_it_extends() {
    let t = contract_surface(&files(), "Timeout").unwrap();
    assert!(t.starts_with("contract `Timeout(Key : Type)` (time.allium): what it promises"), "{t}");
    assert!(t.contains("    on set : Key   (an input: another component's event it takes part in)"), "{t}");
    assert!(t.contains("    action fires : Key   (its own event)"), "{t}");
    assert!(t.contains("  from `Crashable`, extended as `c`:\n    on crash   (an input"), "{t}");
    assert!(t.contains("guarantee fires-only-when-set : <placeholder:"), "{t}");
    assert!(t.contains(&format!("state ({STATE_IS_A_DESCRIPTION}):\n    none declared")), "{t}");
    // Several parts: the shape is the tuple.
    let p = contract_surface(&files(), "Prompt").unwrap();
    assert!(p.contains("    on set-for : (k : Key, d : clock.Ticks)"), "{p}");
    assert!(p.contains("    action ticks   (its own event)"), "{p}");
}

#[test]
fn a_contracts_state_is_labelled_a_description() {
    let src = "contract Account\n  state balance : Natural := 0\n  action deposit : Natural\n\n  guarantee never-negative : balance >= 0\nend\n";
    let t = contract_surface(&[("bank.allium".into(), parse(src).unwrap())], "Account").unwrap();
    let state = t.split("state (").nth(1).unwrap_or_else(|| panic!("{t}"));
    assert!(state.starts_with("a description, not a promise: `satisfies` checks only the published events (decided 2026-12-17)):\n    balance : Natural"), "{t}");
    // The state is not listed among what is published.
    let published = t.split("guarantees (").next().unwrap();
    assert!(!published.contains("balance"), "{t}");
}

#[test]
fn a_component_is_not_a_contract() {
    let e = contract_surface(&files(), "PromptTimer").unwrap_err();
    assert!(e.contains("`PromptTimer` (time.allium) is a component, not a contract: what it promises is what the contracts it satisfies publish (`Timeout(Key)`, `Cancellable(Key, clock)`, `Prompt(Key, clock, lateness)`)"), "{e}");
    assert!(contract_surface(&files(), "Nothing").unwrap_err().contains("no contract `Nothing`"));
}
