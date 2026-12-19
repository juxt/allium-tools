//! The sequence combinators claims are written with (2026-12-11), run by the explorer on the
//! payment intake: claims added to the fixture whose verdicts are known by hand, one true and one
//! false for each thing checked, so a combinator that computed the wrong sequence would show.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, LibrarySource, Options, Word};
use std::path::Path;
use std::sync::OnceLock;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");

/// Claims with known verdicts, added before `same-key-same-answer`.
const EXTRA: &str = "
  -- `take-while` stops strictly before the first message its predicate fails on.
  guarantee take-while-stops-before :
    Transfer |> all(t -> not (replies |> take-while(not(answered(x, paid) -> x == t)) |> contains(answered(x, paid) -> x == t)))

  -- ... and keeps everything before it: false once an entry precedes the answer.
  guarantee take-while-keeps-nothing :
    Transfer |> all(t -> not (merge(postings, replies) |> take-while(not(answered(x, _) -> x == t)) |> contains(entry(x, _, _, _) -> x == t)))

  -- False as soon as a transfer is paid.
  guarantee never-paid :
    Transfer |> all(t -> not (replies |> contains(answered(x, paid) -> x == t)))

  -- The published ledger moves an account's balance: false once an entry is published.
  guarantee ledger-never-moves :
    Account |> all(a -> ledger-balance(a, postings) == opening-balance(a))

  -- With one transfer of at most 1, no account moves by more than 1: each transfer is counted once,
  -- though an outbox may publish its entry twice (a relay, a restart, the relay again).
  guarantee ledger-moves-at-most-one :
    Account |> all(a -> ledger-balance(a, postings) + 1 >= opening-balance(a))

";

fn spec() -> String {
    let anchor = "  -- What a client relies on (replaces exactly-once).\n";
    assert_eq!(SPEC.matches(anchor).count(), 1);
    SPEC.replacen(anchor, &format!("{EXTRA}{anchor}"), 1).lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn libraries() -> Vec<LibrarySource> {
    ["log", "kafka-3-7-1", "store"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

fn ledger() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let mut scope = Scope { numbers: 1, steps: 6, default_size: 1, state_cap: 2_000_000, ..Scope::default() };
        scope.sizes.insert("Account".into(), 2);
        scope.sizes.insert("Value".into(), 2);
        let opts = Options { scope, proofs: vec![], libraries: libraries(), imports: None, record: None, no_recheck: false, failed_proofs: None };
        run(&spec(), &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")))
    })
}

fn cell(claim: &str, store: &str, out: &str, ack: &str) -> CellVerdict {
    let want = Cell { bindings: vec![store.into(), out.into()], alts: vec![ack.into()] };
    ledger().entries.iter().find(|e| e.name == claim).unwrap_or_else(|| panic!("no claim {claim}")).cells.iter().find(|v| v.cell == want).unwrap().clone()
}

fn every_cell(claim: &str) -> Vec<Word> {
    ledger().entries.iter().find(|e| e.name == claim).unwrap().cells.iter().map(|c| c.word).collect()
}

#[test]
fn take_while_stops_strictly_before_its_first_failure() {
    assert!(every_cell("take-while-stops-before").iter().all(|w| *w == Word::NoViolationWithin));
    let v = cell("take-while-keeps-nothing", "TransactionalStore", "payments-out", "on-applied");
    assert_eq!(v.word, Word::Fails);
    assert!(v.trace.as_ref().unwrap().summary.ends_with("payments-out.append(entry(t1, a1, a2, 1))"), "{}", v.trace.as_ref().unwrap().summary);
}

#[test]
fn contains_finds_a_published_answer() {
    let v = cell("never-paid", "TransactionalStore", "payments-out", "on-applied");
    assert_eq!(v.word, Word::Fails);
    assert_eq!(
        v.trace.as_ref().unwrap().summary,
        "source.append(r1), receive [some(t), on-applied](r1), settle [none, true](t1), payments-out.append(entry(t1, a1, a2, 1)), payments-out.append(answered(t1, paid))"
    );
}

#[test]
fn reduce_folds_the_published_ledger() {
    let v = cell("ledger-never-moves", "TransactionalStore", "payments-out", "on-applied");
    assert_eq!(v.word, Word::Fails);
    assert!(v.trace.as_ref().unwrap().summary.ends_with("payments-out.append(entry(t1, a1, a2, 1))"), "{}", v.trace.as_ref().unwrap().summary);
    // Each transfer is counted once, and a debit takes the balance below its opening value
    // (a signed amount): within the scope no account moves by more than the one amount.
    assert!(every_cell("ledger-moves-at-most-one").iter().all(|w| *w == Word::NoViolationWithin));
}
