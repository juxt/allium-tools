//! The payment intake as it stands after the decisions of 2026-12-11, explored (allium-rnd
//! frontier/showcase/allium/PaymentIntakeOnLibrary.allium; the fixture writes its history
//! placeholders in provisional forms over the logs' contents).
//!
//! The scope is small and explicit: one record, transfer and key, two accounts, two values per
//! store slot, numbers up to 1, runs up to 8 steps. The verdicts and shortest runs below are what
//! the explorer finds there; where the hand-worked expectations at the end of the spec differ,
//! the difference is recorded at the assertion, never adjusted away.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, LibrarySource, Options, Word};
use allium_pkg::local_remote::LocalRemote;
use allium_pkg::Context;
use std::path::Path;
use std::sync::{Once, OnceLock};

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");
const NAMES: [&str; 3] = ["log", "kafka-3-7-1", "store"];

fn without_imports() -> String {
    SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn libraries() -> Vec<LibrarySource> {
    NAMES
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

fn scope(steps: u32) -> Scope {
    let mut s = Scope { numbers: 1, steps, default_size: 1, state_cap: 2_000_000, ..Scope::default() };
    s.sizes.insert("Account".into(), 2);
    s.sizes.insert("Value".into(), 2);
    s
}

fn gate() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let opts = Options { scope: scope(8), proofs: vec![], libraries: libraries(), imports: None };
        let l = run(&without_imports(), &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")));
        println!("{}", l.human());
        l
    })
}

fn cell(l: &Ledger, claim: &str, store: &str, out: &str, ack: &str) -> CellVerdict {
    let want = Cell { bindings: vec![store.into(), out.into()], alts: vec![ack.into()] };
    l.entries
        .iter()
        .find(|e| e.name == claim)
        .unwrap_or_else(|| panic!("no claim {claim}"))
        .cells
        .iter()
        .find(|v| v.cell == want)
        .unwrap_or_else(|| panic!("no cell {want:?} for {claim}"))
        .clone()
}

fn word_len(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

const STORES: [&str; 3] = ["VolatileStore", "DurableStore", "TransactionalStore"];
const OUTS: [&str; 2] = ["payments-out", "Outbox"];
const F: Word = Word::Fails;

#[test]
fn the_design_space_is_ledger_db_by_out_by_ack_point() {
    let l = gate();
    assert_eq!(l.cells.len(), 12);
    assert_eq!(l.bindings.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>(), ["ledger-db", "out"]);
    assert!(l.tool.iter().all(|t| !t.contains("was hit")), "{:?}", l.tool);
}

#[test]
fn prompt_answer_fails_for_every_combination_under_on_applied() {
    // The known bug: `commit` has no guard (agrees with the hand-worked expectation).
    let l = gate();
    for store in STORES {
        for out in OUTS {
            let v = cell(l, "prompt-answer", store, out, "on-applied");
            assert_eq!(word_len(&v), (F, Some(3)), "{store}, {out}");
            assert!(v.trace.as_ref().unwrap().summary.ends_with("commit(p1)"), "{}", v.trace.as_ref().unwrap().summary);
            assert_eq!(cell(l, "prompt-answer", store, out, "on-take").word, Word::NotClaimed);
        }
    }
}

#[test]
fn the_dual_write_sends_paid_without_its_debit() {
    // Agrees with the hand-worked expectation for TransactionalStore: the store commits, the
    // intake restarts before its postings are taken by the log, the transfer is handed again and
    // answered as a duplicate.
    let l = gate();
    let v = cell(l, "paid-means-debited", "TransactionalStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(7)));
    assert_eq!(
        v.trace.as_ref().unwrap().summary,
        "source.append(r1), receive [some(t), on-applied](r1), settle [none, true](t1), intake.restarts, receive [some(t), on-applied](r1), settle [some(a)](t1), payments-out.append(answered(t1, paid))"
    );
    // Differs from the hand-worked expectation, which names only TransactionalStore: the same
    // run fails with a volatile store (a cache server keeps its answers across the intake's
    // restart) and with a durable one (the answer's write lands, the postings are lost).
    assert_eq!(word_len(&cell(l, "paid-means-debited", "VolatileStore", "payments-out", "on-applied")), (F, Some(7)));
    assert_eq!(word_len(&cell(l, "paid-means-debited", "DurableStore", "payments-out", "on-applied")), (F, Some(8)));
    // With the outbox and a transactional store, no violation within the scope.
    assert_eq!(cell(l, "paid-means-debited", "TransactionalStore", "Outbox", "on-applied").word, Word::NoViolationWithin);
}

#[test]
fn a_durable_store_breaks_decisions_match_ledger_inside_one_settle() {
    // Agrees with the hand-worked expectation (the restart falls inside one action: the
    // balance's write lands, the answer's does not), with one transfer: handed again, the
    // transfer is declined against the debited balance, though the published ledger has no debit.
    let l = gate();
    let v = cell(l, "decisions-match-ledger", "DurableStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(8)));
    assert!(v.trace.as_ref().unwrap().summary.contains("ledger-db.write-lands(balance(a1)), intake.restarts"), "{}", v.trace.as_ref().unwrap().summary);
    assert_eq!(cell(l, "decisions-match-ledger", "TransactionalStore", "Outbox", "on-applied").word, Word::NoViolationWithin);
}

#[test]
fn claims_over_a_log_fail_between_two_appends() {
    // Differs from the hand-worked expectation ("all guarantees except prompt-answer hold" with
    // the outbox): `lockstep` compares the store with the published log, which lags it, and
    // `conserved` is false between a debit's append and its credit's.
    let l = gate();
    for store in STORES {
        for out in OUTS {
            assert_eq!(word_len(&cell(l, "lockstep", store, out, "on-applied")), (F, Some(3)), "{store}, {out}");
            assert_eq!(cell(l, "conserved", store, out, "on-applied").word, F, "{store}, {out}");
        }
    }
}

#[test]
fn the_team_s_assertion_contradicts_the_volatile_store() {
    // Agrees with the hand-worked expectation.
    let l = gate();
    let [x] = l.extensions.as_slice() else { panic!("{:?}", l.extensions) };
    assert_eq!((x.component.as_str(), x.provider.as_str()), ("TrustedCache", "VolatileStore"));
    let [c] = x.claims.as_slice() else { panic!() };
    assert_eq!(c.word, F);
    assert_eq!(c.contradicts, ["forgets-on-restart"]);
    assert_eq!(c.trace.as_ref().unwrap().summary, "write(s1, v2), restarts");
}

// ---- Through the package process --------------------------------------------------------------

fn hermetic_git() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        for (k, v) in [
            ("GIT_CONFIG_GLOBAL", "/dev/null"),
            ("GIT_CONFIG_NOSYSTEM", "1"),
            ("GIT_AUTHOR_NAME", "Allium test"),
            ("GIT_AUTHOR_EMAIL", "test@example.invalid"),
            ("GIT_COMMITTER_NAME", "Allium test"),
            ("GIT_COMMITTER_EMAIL", "test@example.invalid"),
        ] {
            std::env::set_var(k, v);
        }
    });
}

#[test]
fn the_spec_reads_its_libraries_through_the_lock() {
    hermetic_git();
    let root = std::env::temp_dir().join(format!("allium-explore-2026-12-11-{}", std::process::id()));
    let remote = LocalRemote::create(&root.join("remote")).unwrap();
    for l in NAMES {
        remote.commit_library_from(l, &Path::new(LIBRARIES).join(l)).unwrap();
        remote.publish(l).unwrap();
    }
    let dir = root.join("project");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    allium_pkg::init(&dir, &[remote.tap()]).unwrap();
    let ctx = Context::new(&dir, root.join("cache"));
    for l in NAMES {
        allium_pkg::add(&ctx, l, Some(1)).unwrap();
    }
    allium_pkg::lock(&ctx).unwrap();
    let loaded = allium_pkg::load(&ctx).unwrap();
    let opts = Options { scope: scope(3), proofs: vec![], libraries: vec![], imports: Some(loaded) };
    let l = run(SPEC, &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let providers = l.providers.iter().flat_map(|(_, ps)| ps.iter()).cloned().collect::<Vec<_>>().join("\n");
    assert!(providers.contains("ledger-db = DurableStore (library store, version 1)"), "{providers}");
    assert!(providers.contains("out = Outbox (library store, version 1)"), "{providers}");
    assert!(l.extensions[0].extends.contains("VolatileStore (library store, version 1)"));
    // The spec as it stands in allium-rnd imports neither `AppendLog`, `RecordStore` nor
    // `Outbox`, which it uses: each is reported where it is used.
    let as_in_rnd = SPEC
        .replace("import log refer DurableLog, AppendLog ", "import log refer DurableLog ")
        .replace(", RecordStore, Outbox   ", "   ");
    let opts = Options { scope: scope(3), proofs: vec![], libraries: vec![], imports: Some(allium_pkg::load(&ctx).unwrap()) };
    let e = run(&as_in_rnd, &opts).expect_err("an error");
    let all = e.join("\n");
    for n in ["AppendLog", "RecordStore", "Outbox"] {
        assert!(all.contains(&format!("`{n}` is declared in library")), "{n}: {all}");
    }
}
