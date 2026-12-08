//! The increment-1 gate, as fixed expectations: the payment intake's design-space table for
//! `lockstep`, `exactly-once` and `acked-means-applied`, the vacuity of `crash-preserves-lockstep`
//! for `crash`, and the `exactly-once` counterexample with the rely off.
//!
//! The ground truth is `allium-rnd/frontier/showcase/allium/LEDGER.md`. Since the authority's
//! decisions of 2026-12-08 the fixture says what the stand-in assumed (keys unique, a transfer
//! never to its own source account, applying takes the delivery, `steps-since-seen` declared), so
//! the gate runs on the fixture as written, at 6 steps (the longest stand-in run). Where a cell
//! still differs from LEDGER.md the reason is recorded at the expectation.

use allium_explore::explore::Trace;
use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, Options, ProofSource, Word};
use std::sync::OnceLock;

const FIXTURE: &str = include_str!("../../allium-surface/tests/fixtures/PaymentIntake.allium");
const DURABLE_PROOFS: &str = include_str!("../../allium-elab/tests/fixtures/PaymentIntakeDurable.proofs");
const ACKED_PROOFS: &str = include_str!("../../allium-elab/tests/fixtures/PaymentIntake.acked.proofs");

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

fn proofs() -> Vec<ProofSource> {
    vec![
        ProofSource { name: "PaymentIntakeDurable.proofs".into(), text: DURABLE_PROOFS.into() },
        ProofSource { name: "PaymentIntake.acked.proofs".into(), text: ACKED_PROOFS.into() },
    ]
}

fn ledger_of(src: &str, steps: u32) -> Ledger {
    let opts = Options { proofs: proofs(), scope: Scope { steps, ..Scope::default() } };
    run(src, &opts).unwrap_or_else(|e| panic!("{e:?}"))
}

fn gate() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let l = ledger_of(FIXTURE, 6);
        println!("{}", l.human());
        l
    })
}

/// The fixture without decision 2 (keys unique): what the fixture said before.
fn shared_keys() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let src = variant(
            FIXTURE,
            "    where every u. key(u) = key(t) implies u = t            -- decision 2: no two transfers share a key\n",
            "",
        );
        ledger_of(&src, 4)
    })
}

fn cell(l: &Ledger, g: &str, ack: &str, dedup: &str, rely: bool) -> CellVerdict {
    let want = Cell { alts: vec![ack.into(), dedup.into()], relies: vec![rely] };
    l.entries
        .iter()
        .find(|e| e.kind == "guarantee" && e.name == g)
        .unwrap_or_else(|| panic!("no guarantee {g}"))
        .cells
        .iter()
        .find(|v| v.cell == want)
        .unwrap_or_else(|| panic!("no cell {want:?} for {g}"))
        .clone()
}

fn word_len(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

const ACKS: [&str; 2] = ["on-delivery", "on-applied"];
const DEDUPS: [&str; 2] = ["forever", "ttl"];

#[test]
fn the_design_space_table_matches_the_ground_truth() {
    let l = gate();
    for ack in ACKS {
        for dedup in DEDUPS {
            for rely in [true, false] {
                // lockstep. LEDGER.md: holds ⚠ (forever, rely on); fails in 3 steps (forever, rely
                // off); fails in 4 steps (ttl, rely on or off). Here the same, except ttl with the
                // rely off: 3 steps. That cell has two ways to fail, the crash (3 steps) and the
                // expiry (4); the explorer shows the shortest, LEDGER.md rendered the expiry.
                let v = cell(l, "lockstep", ack, dedup, rely);
                let want = match (dedup, rely) {
                    ("forever", true) => (Word::Holds, None),
                    ("ttl", true) => (Word::Fails, Some(4)),
                    _ => (Word::Fails, Some(3)),
                };
                assert_eq!(word_len(&v), want, "lockstep {ack} {dedup} {rely}");
                // exactly-once. LEDGER.md: holds ⚠ (forever, rely on); fails in 5 steps (forever,
                // rely off); fails in 6 steps (ttl). Here the same, except ttl with the rely off:
                // 5 steps, through the crash, for the reason above.
                let v = cell(l, "exactly-once", ack, dedup, rely);
                let want = match (dedup, rely) {
                    ("forever", true) => (Word::Holds, None),
                    ("ttl", true) => (Word::Fails, Some(6)),
                    _ => (Word::Fails, Some(5)),
                };
                assert_eq!(word_len(&v), want, "exactly-once {ack} {dedup} {rely}");
                // ⚠ on both, as in LEDGER.md: each tolerates the crash the rely defines away.
                for g in ["lockstep", "exactly-once"] {
                    let v = cell(l, g, ack, dedup, rely);
                    let marked = v.warnings.iter().any(|w| w.starts_with('⚠'));
                    assert_eq!(marked, dedup == "forever" && rely, "⚠ on {g} {ack} {dedup} {rely}");
                }
                // acked-means-applied. LEDGER.md: holds under on-applied, fails in 2 steps under
                // on-delivery, in every cell. (Claimed here only for runs without a crash or a
                // redelivery: it tolerates neither.)
                let v = cell(l, "acked-means-applied", ack, dedup, rely);
                let want = if ack == "on-applied" { (Word::Holds, None) } else { (Word::Fails, Some(2)) };
                assert_eq!(word_len(&v), want, "acked-means-applied {ack} {dedup} {rely}");
            }
        }
    }
}

fn summary(t: &Option<Trace>) -> String {
    t.as_ref().map(|t| t.summary.clone()).unwrap_or_default()
}

#[test]
fn the_counterexamples_read_in_the_spec_s_terms() {
    let l = gate();
    // The gate's run: "t1 delivered, applied, crash loses seen(k1), redelivered, applied again".
    // Here the redelivery comes before the crash: a run of the same length, found first.
    let v = cell(l, "exactly-once", "on-delivery", "forever", false);
    let t = v.trace.as_ref().unwrap();
    assert_eq!(t.summary, "deliver(t1), apply(t1), redelivery(t1), crash loses seen(k1), apply(t1)");
    assert_eq!(t.note, "fails for t = t1");
    assert!(t.steps[1].contains("delivered(t1) unset"), "{:?}", t.steps);
    assert!(t.steps[2].trim_end().ends_with("delivered(t1) set"), "{:?}", t.steps);
    // Only what changed: the crash line names nothing but the lost record.
    assert!(t.steps[3].trim_end().ends_with("seen(k1) lost"), "{:?}", t.steps);
    assert!(t.steps[4].contains("applied(t1) 1→2"), "{:?}", t.steps);
    // lockstep, rely off: the stand-in's 3-step run, exactly.
    let v = cell(l, "lockstep", "on-applied", "forever", false);
    assert_eq!(summary(&v.trace), "deliver(t1), apply(t1), crash loses seen(k1)");
    // Under ttl the record expires after a step passes; `steps-since-seen` is declared, so
    // nothing in the run is an assumption of the elaborator.
    let v = cell(l, "lockstep", "on-applied", "ttl", true);
    assert_eq!(summary(&v.trace), "deliver(t1), apply(t1), tick(k1), forget(k1)");
    assert!(v.warnings.is_empty(), "{:?}", v.warnings);
    // exactly-once under ttl, rely on: the stand-in's explicit-state variant. Expiry overtakes a
    // copy that already waits; a redelivery after the expiry is refused by the rely, which must
    // hold after every environment step.
    let v = cell(l, "exactly-once", "on-applied", "ttl", true);
    assert_eq!(
        summary(&v.trace),
        "deliver(t1), apply(t1), tick(k1), redelivery(t1), forget(k1), apply(t1)"
    );
    // acknowledged before applied.
    let v = cell(l, "acked-means-applied", "on-delivery", "ttl", false);
    assert_eq!(summary(&v.trace), "deliver(t1), ack-on-delivery(t1)");
}

#[test]
fn the_rely_is_vacuous_for_the_crash() {
    let l = gate();
    let h = l.hazard_checks.iter().find(|h| h.hazard == "crash").expect("a check for crash");
    assert_eq!(h.relies, ["crash-preserves-lockstep"]);
    assert_eq!(h.word, Word::Vacuous);
    assert_eq!(h.per_cell.len(), 4);
    for (c, changing, unchanged, refused) in &h.per_cell {
        assert_eq!(*changing, 0, "{c:?}");
        assert!(*unchanged > 0 && *refused > 0, "{c:?}");
    }
    // The instance: the crash fires where it loses nothing, in a state where a firing that
    // would lose seen(k1) is refused.
    assert_eq!(summary(&h.example_unchanged), "deliver(t1), apply(t1), crash (loses nothing)");
    assert_eq!(summary(&h.example_refused), "deliver(t1), apply(t1), crash loses seen(k1)");
    assert_eq!(summary(&h.example_without), "deliver(t1), apply(t1), crash loses seen(k1)");
    assert_eq!(h.tolerated_by, ["lockstep", "exactly-once"]);
    assert!(h.proof.starts_with("not covered for every size"));
    let r = l.entries.iter().find(|e| e.kind == "rely").unwrap();
    assert_eq!(r.word, Some(Word::Vacuous));
    // lockstep holds under the rely only because the crash is defined away.
    let v = cell(l, "lockstep", "on-delivery", "forever", true);
    assert!(v.warnings.iter().any(|w| w.starts_with('†')), "{:?}", v.warnings);
}

#[test]
fn every_guarantee_is_exercised_and_every_step_fires() {
    let l = gate();
    for e in l.entries.iter().filter(|e| e.kind == "guarantee") {
        assert!(e.cells.iter().any(|v| v.exercised.is_some()), "{} never exercised", e.name);
    }
    let v = cell(l, "acked-means-applied", "on-applied", "forever", true);
    assert_eq!(summary(&v.exercised), "deliver(t1), apply(t1), ack-on-applied(t1)");
    for s in &l.steps {
        let total: u64 = s.fired.iter().map(|(_, n)| n).sum();
        assert!(total > 0, "{} never fires", s.step);
        let never: Vec<&Cell> = s.fired.iter().filter(|(_, n)| *n == 0).map(|(c, _)| c).collect();
        match s.step.as_str() {
            "forget(k)" => assert!(never.iter().all(|c| c.alts[1] == "forever") && never.len() == 4),
            "ack-on-delivery(t)" => assert!(never.iter().all(|c| c.alts[0] == "on-applied") && never.len() == 4),
            "ack-on-applied(t)" => assert!(never.iter().all(|c| c.alts[0] == "on-delivery") && never.len() == 4),
            _ => assert!(never.is_empty(), "{} {never:?}", s.step),
        }
        if s.step == "crash" {
            let ch = s.changed.as_ref().unwrap();
            for (c, n) in ch {
                assert_eq!(*n == 0, c.relies[0], "crash changes the state exactly when the rely is off: {c:?}");
            }
        }
    }
}

#[test]
fn each_guarantee_says_what_runs_it_is_claimed_for() {
    let l = gate();
    let lines = |g: &str| l.entries.iter().find(|e| e.name == g).unwrap().lines.clone();
    assert_eq!(lines("lockstep"), ["claimed for: every run (it tolerates `crash` and `redelivery`)"]);
    assert_eq!(lines("exactly-once"), ["claimed for: every run (it tolerates `crash` and `redelivery`)"]);
    assert!(lines("acked-means-applied")[0]
        .starts_with("claimed for: only the runs in which `redelivery` and `crash` never occur"));
    assert!(l.human().contains("a guarantee is claimed only for runs in which no hazard missing from its `tolerates` occurs"));
}

#[test]
fn nothing_is_silent() {
    let l = gate();
    let not_elaborated: Vec<&str> = l
        .entries
        .iter()
        .filter(|e| e.word == Some(Word::NotElaborated))
        .map(|e| e.text.as_str())
        .collect();
    for want in ["guarantee `conserved`", "guarantee `prompt-ack`", "rely `step-time`", "watch `ack-latency`", "<placeholder: design-space query", "retention: 7d"] {
        assert!(not_elaborated.iter().any(|t| t.contains(want)), "missing: {want}");
    }
    // Decision 5: no step stands on an undeclared measure any more.
    assert!(!l.assumed.iter().any(|a| a.contains("unconstrained") || a.contains("undeclared measure")), "{:?}", l.assumed);
    assert!(l.assumed.iter().any(|a| a.contains("they never name the same value")), "{:?}", l.assumed);
    // No disagreement between the proofs and the search, and no cap hit.
    assert_eq!(l.tool.len(), 1, "{:?}", l.tool);
    assert!(l.tool[0].starts_with("none"));
    let human = l.human();
    for w in ["placeholder:holds", "placeholder:fails", "placeholder:vacuous", "placeholder:not-elaborated"] {
        assert!(human.contains(w));
    }
    // The ledger speaks Allium, not the kernel (METHOD-1a), and does not show the source's own
    // record of what it has delivered.
    for word in [".rec", "Sort", "Prop", "Nat", "Decision", "Eq ", "fires", "happens", "System", "State.mk", "lambda", "in-claim", "was-delivered"] {
        assert!(!human.contains(word), "kernel vocabulary `{word}` in the ledger");
    }
    let json = l.json();
    for k in ["\"entries\"", "\"rely_against_hazard\"", "\"placeholder:vacuous\"", "\"counterexample\"", "\"tool\""] {
        assert!(json.contains(k), "{k} missing from the JSON");
    }
    let depth = json.chars().fold(0i64, |d, c| d + matches!(c, '{' | '[') as i64 - matches!(c, '}' | ']') as i64);
    assert_eq!(depth, 0);
}

#[test]
fn without_unique_keys_two_transfers_share_a_key() {
    // Decision 2 removed: lockstep fails in 2 steps in every cell, as the fixture did before:
    // applying t1 records k1, which t2 shares, though t2 was never applied. The durable proof
    // needs `key.where`, which does not exist here, and is rejected.
    let l = shared_keys();
    for ack in ACKS {
        for dedup in DEDUPS {
            for rely in [true, false] {
                let v = cell(l, "lockstep", ack, dedup, rely);
                assert_eq!(word_len(&v), (Word::Fails, Some(2)), "lockstep {ack} {dedup} {rely}");
                let t = v.trace.as_ref().unwrap();
                assert_eq!(t.summary, "deliver(t1), apply(t1)");
                assert_eq!(t.note, "fails for t = t2");
                assert!(t.instance.contains("t1 (key k1") && t.instance.contains("t2 (key k1"), "{}", t.instance);
            }
        }
    }
    let v = cell(l, "lockstep", "on-applied", "forever", true);
    assert!(v.proof.contains("unknown name `key.where`"), "{}", v.proof);
    // exactly-once still survives the scope under the rely, but nothing proves it for every size.
    let v = cell(l, "exactly-once", "on-applied", "forever", true);
    assert_eq!(v.word, Word::NoViolationWithin);
    // acked-means-applied does not depend on keys.
    assert_eq!(cell(l, "acked-means-applied", "on-applied", "ttl", false).word, Word::Holds);
}
