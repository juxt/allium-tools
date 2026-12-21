//! A maybe of a truth value, `Boolean?` (2026-12-21): read as `Maybe Prop`. Before, "a maybe of a truth value is not
//! yet supported"; a store's `Value(s)?` over a field of type `Boolean` (14's vault under the interference spike's
//! M4) needs it. Fixture `2026-12-21/maybe-boolean.allium`.

use allium_explore::ledger::{run_with, Ledger, Options, Request, Word};

const SPEC: &str = include_str!("fixtures/2026-12-21/maybe-boolean.allium");

fn ledger(src: &str) -> Result<Ledger, Vec<String>> {
    run_with(src, &Options::default(), &Request { scope: Some("fast".into()), ..Request::default() })
}

fn word(l: &Ledger, claim: &str) -> Word {
    l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no {claim}\n{}", l.human())).cells[0].word
}

#[test]
fn a_maybe_of_a_truth_value_is_read_set_compared_and_matched() {
    let l = ledger(SPEC).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "ledger.once-decided-says-so"), Word::NoViolationWithin, "{}", l.human());
    assert!(l.human().contains("ledger.decides"), "{}", l.human());
    // A claim that a decided order is always approved fails: `some(false)` is reachable.
    let strict = SPEC.replace("some(b) -> b or not b", "some(b) -> b");
    let l = ledger(&strict).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "ledger.once-decided-says-so"), Word::Fails, "{}", l.human());
}
