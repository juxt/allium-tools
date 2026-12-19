//! Message identity through an outbox (PRIN-10, decided 2026-12-12): the relay appends each
//! message with the identity it was appended to the outbox with, so a message relayed again is
//! the same event twice, and `distinct-by(id)` removes exactly those copies. Run on the payment
//! intake of 2026-12-11 (its surface read as dated), with two claims added whose verdicts are
//! known by hand: counted per append, an outbox's entry may appear twice; counted per event, once.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, LibrarySource, Options, Word};
use std::path::Path;
use std::sync::OnceLock;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");

const EXTRA: &str = "
  guarantee one-entry-per-append :
    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> reduce(0, (n, _) -> n + 1) <= 1)

  guarantee one-entry-per-event :
    Transfer |> all(t -> postings |> distinct-by(id) |> filter(entry(x, _, _, _) -> x == t) |> reduce(0, (n, _) -> n + 1) <= 1)

";

fn spec() -> String {
    let anchor = "  -- What a client relies on (replaces exactly-once).\n";
    assert_eq!(SPEC.matches(anchor).count(), 1);
    SPEC.replacen(anchor, &format!("{EXTRA}{anchor}"), 1).lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn ledger() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let libraries = ["log", "kafka-3-7-1", "store"]
            .iter()
            .map(|l| {
                let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
                LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
            })
            .collect();
        let mut scope = Scope { numbers: 1, steps: 7, default_size: 1, state_cap: 2_000_000, ..Scope::default() };
        scope.sizes.insert("Account".into(), 2);
        scope.sizes.insert("Value".into(), 2);
        let opts = Options { scope, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None };
        run(&spec(), &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")))
    })
}

fn cell(claim: &str, store: &str, out: &str, ack: &str) -> CellVerdict {
    let want = Cell { bindings: vec![store.into(), out.into()], alts: vec![ack.into()] };
    let e = ledger().entries.iter().find(|e| e.name == claim).unwrap_or_else(|| panic!("no claim {claim}"));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?}: {:?}", e.cells.iter().map(|c| (&c.cell, c.word)).collect::<Vec<_>>())).clone()
}

#[test]
fn a_relayed_again_entry_is_one_event() {
    let out = "Outbox";
    // Per append, the relay's second copy counts: the outbox relays at least once.
    let v = cell("one-entry-per-append", "TransactionalStore", out, "on-applied");
    assert_eq!(v.word, Word::Fails);
    let s = v.trace.unwrap().summary;
    assert!(s.contains("relay [again]"), "{s}");
    // Per event, it does not: the copy has the identity of the first.
    assert_eq!(cell("one-entry-per-event", "TransactionalStore", out, "on-applied").word, Word::NoViolationWithin);
}

#[test]
fn where_nothing_relays_again_every_entry_is_its_own_event() {
    // With no outbox the log's entries are each the writer's own append: counted per event or
    // per append, the verdicts agree in every such cell.
    let l = ledger();
    let per = |claim: &str| l.entries.iter().find(|e| e.name == claim).unwrap().cells.iter().filter(|c| c.cell.bindings[1] == "payments-out").map(|c| (c.cell.clone(), c.word)).collect::<Vec<_>>();
    assert_eq!(per("one-entry-per-append"), per("one-entry-per-event"));
}
