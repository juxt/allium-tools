//! Shared by the explorer's tests: the target with its library, at a small scope.
#![allow(dead_code)]

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, LibrarySource, Options, ProofSource};

pub const TARGET: &str = include_str!("../../../allium-surface/tests/fixtures/PaymentIntakeOnLibrary.allium");
const LOG: &str = include_str!("../../../allium-surface/tests/fixtures/library/log.allium");
const STORE: &str = include_str!("../../../allium-surface/tests/fixtures/library/store.allium");
const PROOFS: &str = include_str!("../../../allium-elab/tests/fixtures/PaymentIntakeOnLibrary.proofs");
const ACKED_PROOFS: &str = include_str!("../../../allium-elab/tests/fixtures/PaymentIntakeOnLibrary.acked.proofs");

pub fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

pub fn libraries() -> Vec<LibrarySource> {
    vec![
        LibrarySource { name: "log.allium".into(), text: LOG.into() },
        LibrarySource { name: "store.allium".into(), text: STORE.into() },
    ]
}

pub fn proofs() -> Vec<ProofSource> {
    vec![
        ProofSource { name: "PaymentIntakeOnLibrary.proofs".into(), text: PROOFS.into() },
        ProofSource { name: "PaymentIntakeOnLibrary.acked.proofs".into(), text: ACKED_PROOFS.into() },
    ]
}

/// One of each open type except two accounts; amounts, balances and offsets 0 or 1.
pub fn small(steps: u32) -> Scope {
    let mut s = Scope { numbers: 1, steps, default_size: 1, ..Scope::default() };
    s.sizes.insert("Account".into(), 2);
    s
}

pub fn ledger(src: &str, scope: Scope, with_proofs: bool) -> Ledger {
    let opts = Options { scope, proofs: if with_proofs { proofs() } else { vec![] }, libraries: libraries(), imports: None, record: None, no_recheck: false, failed_proofs: None };
    run(src, &opts).unwrap_or_else(|e| panic!("{e:?}"))
}

pub fn cell(l: &Ledger, claim: &str, store: &str, ack: &str) -> CellVerdict {
    let want = Cell { bindings: vec![store.into()], alts: vec![ack.into()] };
    l.entries
        .iter()
        .find(|e| e.name == claim && !e.cells.is_empty())
        .unwrap_or_else(|| panic!("no claim {claim}"))
        .cells
        .iter()
        .find(|v| v.cell == want)
        .unwrap_or_else(|| panic!("no cell {want:?} for {claim}"))
        .clone()
}
