//! The payment intake as it stands after the decisions of 2026-12-11, explored (allium-rnd
//! frontier/showcase/allium/PaymentIntakeOnLibrary.allium: claims as sequence combinators over the
//! published logs, logs indexed by their order; the fixture's header lists what it changes).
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
        let opts = Options { scope: scope(8), proofs: vec![], libraries: libraries(), imports: None, record: None, no_recheck: false, failed_proofs: None };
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
fn the_contract_s_guarantees_are_public_and_the_proof_steps_private() {
    // Contracts are the public API (2026-12-11): the ledger lists `PaymentService`'s guarantees
    // under its name, and `lockstep` as private to the intake.
    let l = gate();
    for g in ["same-key-same-answer", "same-entry-for-each-transfer", "paid-means-debited", "decisions-match-ledger"] {
        let e = l.entries.iter().find(|e| e.name == g).unwrap();
        assert_eq!((e.contract.as_deref(), e.private), (Some("PaymentService"), false), "{g}");
    }
    let lockstep = l.entries.iter().find(|e| e.name == "lockstep").unwrap();
    assert_eq!((lockstep.contract.as_deref(), lockstep.private), (None, true));
    let human = l.human();
    let public = human.find("== guarantees of `PaymentService`, a contract `PaymentIntake` satisfies (public: what others may rely on) ==").unwrap();
    let private = human.find("== private to `PaymentIntake`: guarantees in no contract it satisfies (nothing outside may rely on them) ==").unwrap();
    let at = |g: &str| human.find(&format!("\nguarantee {g} :")).unwrap();
    assert!(public < at("same-key-same-answer") && at("decisions-match-ledger") < private && private < at("lockstep"));
}

#[test]
fn prompt_answer_is_reported_not_yet_expressible() {
    // Written with a placeholder (it cannot be stated from outside unless the source's commits and
    // the replies share an order): reported, never checked, never silent.
    let l = gate();
    assert!(!l.entries.iter().any(|e| e.name == "prompt-answer" && !e.cells.is_empty()));
    assert!(
        l.entries.iter().any(|e| e.word == Some(Word::NotElaborated)
            && e.kind == "not yet expressible"
            && e.text.contains("guarantee `prompt-answer`")
            && e.text.contains("contains a placeholder")),
        "{:?}",
        l.entries.iter().filter(|e| e.word == Some(Word::NotElaborated)).map(|e| &e.text).collect::<Vec<_>>()
    );
}

#[test]
fn conserved_is_gone_and_one_entry_per_transfer_holds() {
    // Conservation by construction (one journal entry); an outbox may publish an entry twice, and
    // every copy is the same entry (agrees with the hand-worked expectation).
    let l = gate();
    assert!(!l.entries.iter().any(|e| e.name == "conserved"));
    for store in STORES {
        for out in OUTS {
            for ack in ["on-take", "on-applied"] {
                // Proved for every size with a transactional store and the dual write, through
                // lockstep (proof first, 2026-12-12); no violation within the scope elsewhere.
                // The proof rests on the `where` of `key` and on placeholders, so it is proved
                // assuming them (PRIN-11 as amended 2026-12-16: weakness is contagious).
                let want = if (store, out) == ("TransactionalStore", "payments-out") { Word::HoldsAssuming } else { Word::NoViolationWithin };
                assert_eq!(cell(l, "same-entry-for-each-transfer", store, out, ack).word, want, "{store}, {out}, {ack}");
            }
        }
    }
}

#[test]
fn lockstep_one_way_holds_with_a_transactional_store() {
    // Published implies decided: no longer failing everywhere. It holds with a transactional store;
    // with a volatile one the cache forgets the answer after the entry is published, and with a
    // durable one the intake restarts before the answer's write lands.
    let l = gate();
    for out in OUTS {
        for ack in ["on-take", "on-applied"] {
            // Proved for every size with the dual write (proof first, 2026-12-12); with the outbox,
            // whose relays may repeat a message, no violation within the scope.
            let want = if out == "payments-out" { Word::HoldsAssuming } else { Word::NoViolationWithin };
            let v = cell(l, "lockstep", "TransactionalStore", out, ack);
            assert_eq!(v.word, want, "{out}, {ack}");
            if want == Word::HoldsAssuming {
                assert!(v.assuming.iter().any(|a| a == "the `where` of key (asserted, not proved)"), "{:?}", v.assuming);
            }
        }
    }
    let v = cell(l, "lockstep", "VolatileStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(5)));
    assert_eq!(
        v.trace.as_ref().unwrap().summary,
        "source.append(r1), receive [some(t), on-applied](r1), settle [none, true](t1), payments-out.append(entry(t1, a1, a2, 1)), ledger-db.restarts"
    );
    let v = cell(l, "lockstep", "DurableStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(5)));
    assert!(v.trace.as_ref().unwrap().summary.ends_with("payments-out.append(entry(t1, a1, a2, 1)), intake.restarts"));
}

#[test]
fn the_dual_write_answers_paid_without_its_entry() {
    // Agrees with the hand-worked expectation, now that the claim is stated only for transfers
    // answered paid (allium-rnd 0ff8fdf): the store commits the answer, the intake restarts before
    // its postings are taken by the log, and the transfer, handed again, is answered as a
    // duplicate with no entry ever published. Every store with the dual write; none with the outbox
    // and a transactional store.
    let l = gate();
    let v = cell(l, "paid-means-debited", "TransactionalStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(7)));
    assert_eq!(
        v.trace.as_ref().unwrap().summary,
        "source.append(r1), receive [some(t), on-applied](r1), settle [none, true](t1), intake.restarts, receive [some(t), on-applied](r1), settle [some(a)](t1), payments-out.append(answered(t1, paid))"
    );
    assert_eq!(word_len(&cell(l, "paid-means-debited", "VolatileStore", "payments-out", "on-applied")), (F, Some(7)));
    assert_eq!(word_len(&cell(l, "paid-means-debited", "DurableStore", "payments-out", "on-applied")), (F, Some(8)));
    assert_eq!(cell(l, "paid-means-debited", "TransactionalStore", "Outbox", "on-applied").word, Word::NoViolationWithin);
}

#[test]
fn a_durable_store_breaks_decisions_match_ledger_inside_one_settle() {
    // Agrees with the hand-worked expectation, now that the prefix stops before t's own entry or
    // answer (allium-rnd 0ff8fdf): the balance's write lands, the answer's does not; handed again,
    // the transfer is declined against the debited balance, though nothing was published.
    let l = gate();
    let v = cell(l, "decisions-match-ledger", "DurableStore", "payments-out", "on-applied");
    assert_eq!(word_len(&v), (F, Some(8)));
    assert_eq!(
        v.trace.as_ref().unwrap().summary,
        "source.append(r1), receive [some(t), on-applied](r1), settle [none, true](t1), ledger-db.write-lands(balance(a1)), intake.restarts, receive [some(t), on-applied](r1), settle [none, false](t1), payments-out.append(answered(t1, declined))"
    );
    for out in OUTS {
        assert_eq!(cell(l, "decisions-match-ledger", "TransactionalStore", out, "on-applied").word, Word::NoViolationWithin);
        // The volatile store's failure needs a second transfer from the same account: not in this scope.
        assert_eq!(cell(l, "decisions-match-ledger", "VolatileStore", out, "on-applied").word, Word::NoViolationWithin);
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
        // Published on 2026-12-11, before a published library had to be free of placeholders.
        remote.seed_published_before_the_placeholder_rule(l).unwrap();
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
    let opts = Options { scope: scope(3), proofs: vec![], libraries: vec![], imports: Some(loaded), record: None, no_recheck: false, failed_proofs: None };
    let l = run(SPEC, &opts).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let providers = l.providers.iter().flat_map(|(_, ps)| ps.iter()).cloned().collect::<Vec<_>>().join("\n");
    assert!(providers.contains("ledger-db = DurableStore (library store, version 1)"), "{providers}");
    assert!(providers.contains("out = Outbox (library store, version 1)"), "{providers}");
    assert!(l.extensions[0].extends.contains("VolatileStore (library store, version 1)"));
    // The spec as it stands in allium-rnd imports neither `AppendLog`, `RecordStore` nor
    // `Outbox`, which it uses: each is reported where it is used.
    let as_in_rnd = SPEC
        .replace("import log refer [DurableLog, AppendLog] ", "import log refer [DurableLog] ")
        .replace(", RecordStore, Outbox]   ", "]   ");
    let opts = Options { scope: scope(3), proofs: vec![], libraries: vec![], imports: Some(allium_pkg::load(&ctx).unwrap()), record: None, no_recheck: false, failed_proofs: None };
    let e = run(&as_in_rnd, &opts).expect_err("an error");
    let all = e.join("\n");
    for n in ["AppendLog", "RecordStore", "Outbox"] {
        assert!(all.contains(&format!("`{n}` is declared in library")), "{n}: {all}");
    }
}
