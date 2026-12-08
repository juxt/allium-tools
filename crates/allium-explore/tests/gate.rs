//! The increment-1 gate, as fixed expectations: the payment intake's design-space table for
//! `lockstep`, `exactly_once` and `acked_means_applied`, the vacuity of `crash_preserves_lockstep`
//! for `crash`, and the `exactly_once` counterexample with the rely off.
//!
//! The ground truth is `allium-rnd/frontier/showcase/allium/LEDGER.md`. It assumed idempotency
//! keys are unique; the fixture leaves that unsaid. So the gate runs on the fixture with that one
//! `where` added (as `allium-elab/tests/ground_truth.rs` does), and a second test pins what the
//! fixture as written gives. Step counts differ from LEDGER.md for recorded reasons (see the
//! comments at each expectation).

use allium_explore::explore::Trace;
use allium_explore::ledger::{run, Cell, CellVerdict, Ledger, Options, ProofSource, Word};
use std::sync::OnceLock;

const FIXTURE: &str = include_str!("../../allium-surface/tests/fixtures/PaymentIntake.allium");
const DURABLE_PROOFS: &str = include_str!("../../allium-elab/tests/fixtures/PaymentIntakeDurable.proofs");
const ACKED_PROOFS: &str = include_str!("../../allium-elab/tests/fixtures/PaymentIntake.acked.proofs");

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

fn unique_keys() -> String {
    variant(
        FIXTURE,
        "given key(t : Transfer)    : IdempotencyKey\n",
        "given key(t : Transfer)    : IdempotencyKey where every u. key(u) = key(t) implies u = t\n",
    )
}

fn proofs() -> Vec<ProofSource> {
    vec![
        ProofSource { name: "PaymentIntakeDurable.proofs".into(), text: DURABLE_PROOFS.into() },
        ProofSource { name: "PaymentIntake.acked.proofs".into(), text: ACKED_PROOFS.into() },
    ]
}

fn ledger_of(src: &str) -> Ledger {
    let opts = Options { proofs: proofs(), ..Options::default() };
    run(src, &opts).unwrap_or_else(|e| panic!("{e:?}"))
}

fn gate() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| {
        let l = ledger_of(&unique_keys());
        println!("{}", l.human());
        l
    })
}

fn as_written() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| ledger_of(FIXTURE))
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

const ACKS: [&str; 2] = ["on_delivery", "on_applied"];
const DEDUPS: [&str; 2] = ["forever", "ttl"];

#[test]
fn the_design_space_table_matches_the_ground_truth() {
    let l = gate();
    for ack in ACKS {
        for dedup in DEDUPS {
            for rely in [true, false] {
                // lockstep. LEDGER.md: holds (forever, rely on); fails in 3 steps (forever, rely off);
                // fails in 4 steps (ttl). Here the ttl run is 3 steps: `steps_since_seen(k)` is
                // undeclared and elaborated as unconstrained, and the model has no "time passes"
                // step, so `forget` may fire straight after `apply`.
                let v = cell(l, "lockstep", ack, dedup, rely);
                let want = match (dedup, rely) {
                    ("forever", true) => (Word::Holds, None),
                    _ => (Word::Fails, Some(3)),
                };
                assert_eq!(word_len(&v), want, "lockstep {ack} {dedup} {rely}");
                // exactly_once. LEDGER.md: holds ⚠ (forever, rely on); fails in 5 steps (forever,
                // rely off); fails in 6 steps (ttl). Here 4 and 4: the elaborator records that
                // nothing takes a delivered message, so `delivered(t1)` stays set and the second
                // `apply` needs no redelivery; and, under ttl, as for lockstep.
                let v = cell(l, "exactly_once", ack, dedup, rely);
                let want = match (dedup, rely) {
                    ("forever", true) => (Word::Holds, None),
                    _ => (Word::Fails, Some(4)),
                };
                assert_eq!(word_len(&v), want, "exactly_once {ack} {dedup} {rely}");
                let marked = v.warnings.iter().any(|w| w.starts_with('⚠'));
                assert_eq!(marked, dedup == "forever" && rely, "⚠ on exactly_once {ack} {dedup} {rely}");
                // acked_means_applied. LEDGER.md: holds under on_applied, fails in 2 steps under
                // on_delivery, in every cell.
                let v = cell(l, "acked_means_applied", ack, dedup, rely);
                let want = if ack == "on_applied" { (Word::Holds, None) } else { (Word::Fails, Some(2)) };
                assert_eq!(word_len(&v), want, "acked_means_applied {ack} {dedup} {rely}");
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
    // Here without the redelivery (delivered messages are never consumed).
    let v = cell(l, "exactly_once", "on_delivery", "forever", false);
    let t = v.trace.as_ref().unwrap();
    assert_eq!(t.summary, "deliver(t1), apply(t1), crash loses seen(k1), apply(t1)");
    assert_eq!(t.note, "fails for t = t1");
    assert!(t.steps[2].contains("seen(k1) lost"), "{:?}", t.steps);
    assert!(t.steps[3].contains("applied(t1) 1→2"), "{:?}", t.steps);
    // Only what changed: the crash line names nothing but the lost record.
    assert!(t.steps[2].trim_end().ends_with("seen(k1) lost"), "{:?}", t.steps);
    // lockstep, rely off: the stand-in's 3-step run, exactly.
    let v = cell(l, "lockstep", "on_applied", "forever", false);
    assert_eq!(summary(&v.trace), "deliver(t1), apply(t1), crash loses seen(k1)");
    // Under ttl the run goes through the unconstrained measure, and says so.
    let v = cell(l, "lockstep", "on_applied", "ttl", true);
    assert_eq!(summary(&v.trace), "deliver(t1), apply(t1), forget(k1)");
    assert!(v.warnings.iter().any(|w| w.contains("steps_since_seen(k)") && w.contains("may be spurious")));
    // acknowledged before applied.
    let v = cell(l, "acked_means_applied", "on_delivery", "ttl", false);
    assert_eq!(summary(&v.trace), "deliver(t1), ack_on_delivery(t1)");
}

#[test]
fn the_rely_is_vacuous_for_the_crash() {
    let l = gate();
    let h = l.hazard_checks.iter().find(|h| h.hazard == "crash").expect("a check for crash");
    assert_eq!(h.relies, ["crash_preserves_lockstep"]);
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
    assert_eq!(h.tolerated_by, ["exactly_once"]);
    assert!(h.proof.starts_with("not covered for every size"));
    let r = l.entries.iter().find(|e| e.kind == "rely").unwrap();
    assert_eq!(r.word, Some(Word::Vacuous));
    // lockstep holds under the rely only because the crash is defined away: †, as LEDGER.md's ⚠.
    let v = cell(l, "lockstep", "on_delivery", "forever", true);
    assert!(v.warnings.iter().any(|w| w.starts_with('†')), "{:?}", v.warnings);
}

#[test]
fn every_guarantee_is_exercised_and_every_step_fires() {
    let l = gate();
    for e in l.entries.iter().filter(|e| e.kind == "guarantee") {
        assert!(e.cells.iter().any(|v| v.exercised.is_some()), "{} never exercised", e.name);
    }
    let v = cell(l, "acked_means_applied", "on_applied", "forever", true);
    assert_eq!(summary(&v.exercised), "deliver(t1), apply(t1), ack_on_applied(t1)");
    for s in &l.steps {
        let total: u64 = s.fired.iter().map(|(_, n)| n).sum();
        assert!(total > 0, "{} never fires", s.step);
        let never: Vec<&Cell> = s.fired.iter().filter(|(_, n)| *n == 0).map(|(c, _)| c).collect();
        match s.step.as_str() {
            "forget(k)" => assert!(never.iter().all(|c| c.alts[1] == "forever") && never.len() == 4),
            "ack_on_delivery(t)" => assert!(never.iter().all(|c| c.alts[0] == "on_applied") && never.len() == 4),
            "ack_on_applied(t)" => assert!(never.iter().all(|c| c.alts[0] == "on_delivery") && never.len() == 4),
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
fn nothing_is_silent() {
    let l = gate();
    let not_elaborated: Vec<&str> = l
        .entries
        .iter()
        .filter(|e| e.word == Some(Word::NotElaborated))
        .map(|e| e.text.as_str())
        .collect();
    for want in ["guarantee `conserved`", "guarantee `prompt_ack`", "rely `step_time`", "watch `ack_latency`", "<placeholder: design-space query", "retention: 7d"] {
        assert!(not_elaborated.iter().any(|t| t.contains(want)), "missing: {want}");
    }
    assert!(l.assumed.iter().any(|a| a.contains("steps_since_seen(k)")));
    // No disagreement between the proofs and the search, and no cap hit at the default scope.
    assert_eq!(l.tool.len(), 1, "{:?}", l.tool);
    assert!(l.tool[0].starts_with("none"));
    let human = l.human();
    for w in ["placeholder:holds", "placeholder:fails", "placeholder:vacuous", "placeholder:not-elaborated"] {
        assert!(human.contains(w));
    }
    // The ledger speaks Allium, not the kernel (METHOD-1a).
    for word in [".rec", "Sort", "Prop", "Nat", "Decision", "Eq ", "fires", "happens", "System", "State.mk", "lambda"] {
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
fn the_fixture_as_written_lets_two_transfers_share_a_key() {
    // The fixture does not say keys are unique. Then lockstep fails in 2 steps in every cell:
    // applying t1 records k1, which t2 shares, though t2 was never applied. The durable proof
    // needs `key.where`, which does not exist here, and is rejected.
    let l = as_written();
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
    let v = cell(l, "lockstep", "on_applied", "forever", true);
    assert!(v.proof.contains("unknown name `key.where`"), "{}", v.proof);
    // exactly_once still survives the scope under the rely, but nothing proves it for every size.
    let v = cell(l, "exactly_once", "on_applied", "forever", true);
    assert_eq!(v.word, Word::NoViolationWithin);
    let v = cell(l, "exactly_once", "on_applied", "forever", false);
    assert_eq!(word_len(&v), (Word::Fails, Some(4)));
    // acked_means_applied does not depend on keys.
    assert_eq!(cell(l, "acked_means_applied", "on_applied", "ttl", false).word, Word::Holds);
}
