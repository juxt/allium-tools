//! Race-gallery specimen 04 (allium-rnd frontier/race-gallery/04-timeout-late-reply.allium, revised
//! 2026-12-12): a payment desk and a payment server, composed by `PaymentSystem` through their
//! parameters, over locally written channels and timer and the version-2 libraries, run end to end.
//!
//! The run lengths below are what the explorer finds; they agree with the specimen's `predicted:`
//! lines (allium-rnd frontier/race-gallery/results/04-ledger.txt has the comparison). What each
//! verdict rests on is checked as PRIN-11 asks, and what the search never did as METHOD-6 asks.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;
use std::sync::OnceLock;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-12/04-timeout-late-reply.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { state_cap: 4_000_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false }
}

fn ledger(scope: &str, cell: &[(&str, &str)]) -> Ledger {
    let req = Request { scope: Some(scope.into()), cell: cell.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(), ..Request::default() };
    run_with(SPEC, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn one_payment() -> &'static Ledger {
    static L: OnceLock<Ledger> = OnceLock::new();
    L.get_or_init(|| ledger("one-payment", &[]))
}

fn verdict(l: &Ledger, claim: &str, dup: &str, db: &str, dedup: &str) -> CellVerdict {
    let want = Cell { bindings: vec![dup.into(), db.into(), dedup.into()], alts: vec![] };
    l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}")).cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?}")).clone()
}

fn shape(v: &CellVerdict) -> (Word, Option<usize>) {
    (v.word, v.trace.as_ref().map(|t| t.len))
}

const CLAIMS: [&str; 3] = ["paid-once", "debited-at-most-once", "same-key-same-answer"];

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn the_design_space_is_duplicates_by_store_by_dedup() {
    let l = one_payment();
    assert_eq!(l.cells.len(), 12);
    assert_eq!(l.bindings.iter().map(|(b, _)| b.as_str()).collect::<Vec<_>>(), ["requests.duplicates", "dedup-db", "dedup"]);
    assert!(l.tool.iter().all(|t| !t.contains("was hit")), "{:?}", l.tool);
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn one_payment_verdicts_and_shortest_runs() {
    let l = one_payment();
    let f = Word::Fails;
    for c in CLAIMS {
        for dup in ["false", "true"] {
            for db in ["ledger-db", "VolatileStore"] {
                // No dedup: send, debit, time out and resend, debit again.
                assert_eq!(shape(&verdict(l, c, dup, db, "off")), (f, Some(4)), "{c} {dup} {db}");
                // A cache that restarts forgets the record: five events.
                if db == "VolatileStore" {
                    for k in ["keep-for(1)", "keep-for(8)"] {
                        assert_eq!(shape(&verdict(l, c, dup, db, k)), (f, Some(5)), "{c} {dup} {k}");
                    }
                }
            }
        }
        // The record kept one request: eight events through a desk restart, seven through duplicates.
        assert_eq!(shape(&verdict(l, c, "false", "ledger-db", "keep-for(1)")), (f, Some(8)), "{c}");
        assert_eq!(shape(&verdict(l, c, "true", "ledger-db", "keep-for(1)")), (f, Some(7)), "{c}");
        for dup in ["false", "true"] {
            assert_eq!(verdict(l, c, dup, "ledger-db", "keep-for(8)").word, Word::NoViolationWithin, "{c} {dup}");
        }
    }
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn every_verdict_states_what_it_rests_on() {
    let l = one_payment();
    // A failure rests on the models its run takes part in, never on a placeholder it does not take.
    let v = verdict(l, "paid-once", "false", "ledger-db", "off");
    assert!(v.rests_on.iter().any(|r| r.starts_with("model: LossyChannel (written in this spec)")), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|r| !r.starts_with("placeholder:")), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|r| !r.contains("Kafka")), "{:?}", v.rests_on);
    // No violation within the scope rests on the scope, every model run, and the model left out.
    // The rewrite to the evening forms (2026-12-12) removed the placeholders it rested on before:
    // `hear`'s empty arm and TransactionalStore's empty restart are now `()`, and the key's
    // uniqueness is the entity's business identity (by construction, not an assumption). Since
    // 2026-12-13 an `asserts` must assert: the store library's declared simplifications were
    // placeholders, so the fixture keeps them as comments, and no verdict lists them.
    let v = verdict(l, "paid-once", "false", "ledger-db", "keep-for(8)");
    assert!(v.rests_on.iter().all(|r| !r.starts_with("declared simplification: `TransactionalStore.")), "{:?}", v.rests_on);
    for want in [
        "scope `one-payment`",
        "model: TransactionalStore (library store, version 2)",
        "left out: `postings`",
    ] {
        assert!(v.rests_on.iter().any(|r| r.contains(want)), "{want} not in {:?}", v.rests_on);
    }
    assert!(v.rests_on.iter().all(|r| !r.starts_with("placeholder:") && !r.contains("given `key`")), "{:?}", v.rests_on);
    // Kafka is not run, so its own simplifications are not what this verdict rests on.
    assert!(v.rests_on.iter().all(|r| !r.contains("Kafka-3-7-1.")), "{:?}", v.rests_on);
    // No verdict word carries the old `placeholder:` prefix.
    assert!(l.human().lines().all(|x| !x.contains("placeholder:holds") && !x.contains("placeholder:fails") && !x.contains("placeholder:no-violation")));
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn a_dead_forget_is_linked_to_the_claims_it_could_affect() {
    let l = one_payment();
    // Since 2026-12-16 the guard is written with `<-` (only `<-` binds in a guard), read as a match
    // whose arm is the action's path `[keep-for(n), some(t)]`.
    let line = l.never_taken.iter().find(|x| x.starts_with("server.forget [keep-for(n), some(t)]")).unwrap_or_else(|| panic!("{:?}", l.never_taken));
    assert!(line.contains("dedup = keep-for(8)") && !line.contains("keep-for(1)"), "{line}");
    for c in CLAIMS {
        assert!(line.contains(&format!("`{c}`")), "{line}");
    }
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn an_input_the_desk_does_not_wait_for_is_ignored_not_refused() {
    let l = one_payment();
    let line = l.ignored.iter().find(|x| x.starts_with("timer.fires / desk ignores it")).unwrap_or_else(|| panic!("{:?}", l.ignored));
    assert!(line.contains("taken in every cell"), "{line}");
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn another_payment_ages_the_record() {
    let l = ledger("two-payments", &[("requests.duplicates", "false"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(1)")]);
    assert_eq!(shape(&verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)")), (Word::Fails, Some(7)));
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn deep_enough_for_forget_no_lifetime_survives() {
    let l = ledger("deep", &[("requests.duplicates", "true"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(8)")]);
    let v = verdict(&l, "paid-once", "true", "ledger-db", "keep-for(8)");
    assert_eq!(shape(&v), (Word::Fails, Some(21)));
    let summary = v.trace.unwrap().summary;
    assert!(summary.contains("server.forget [keep-for(n), some(t)](k1)"), "{summary}");
}

#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn a_run_names_each_payment_by_its_business_key() {
    let v = verdict(one_payment(), "paid-once", "false", "ledger-db", "off");
    let t = v.trace.unwrap();
    assert!(t.summary.contains("p1 (key k1)"), "{}", t.summary);
}

/// METHOD-6: a simplification declared by extending a provider is listed in every verdict
/// resting on it; written as `never(a)`, it narrows the model (decided 2026-12-13).
#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn an_extension_s_assertions_narrow_the_model_and_are_listed() {
    let src = SPEC.replace("    desk-scratch := Memory,", "    desk-scratch := SteadyMemory,")
        + "\ncomponent SteadyMemory extends Memory\n  asserts never-restarts : never(process-restarts)\nend\n";
    let req = Request {
        scope: Some("one-payment".into()),
        cell: [("requests.duplicates", "false"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(1)")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(),
        ..Request::default()
    };
    let l = run_with(&src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    // keep-for(1) with duplicates off failed only through the desk's restart (8 events); with the
    // restart narrowed away, nothing is found.
    let v = verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)");
    assert_eq!(v.word, Word::NoViolationWithin);
    let line = v.rests_on.iter().find(|r| r.contains("SteadyMemory.never-restarts")).unwrap_or_else(|| panic!("{:?}", v.rests_on));
    assert!(line.contains("asserted about `Memory` by `SteadyMemory` extending it; not proved): `desk-scratch.process-restarts` never happens, so runs that take it are not explored"), "{line}");
}

/// Why: `extends K as k` (decided 2026-12-13, S-11; scoping stock-take SC-1): an extension uses
/// what it extends through the name it gives it. A bare use is an error naming the qualified
/// form; the qualified form narrows the model exactly as the bare one did before; an override
/// is still an error; `never(a) when c` cuts the action's steps exactly where `c` holds.
#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn an_extension_names_what_it_extends() {
    let with = |ext: &str| SPEC.replace("    desk-scratch := Memory,", "    desk-scratch := SteadyMemory,") + ext;
    let req = Request {
        scope: Some("one-payment".into()),
        cell: [("requests.duplicates", "false"), ("dedup-db", "ledger-db"), ("dedup", "keep-for(1)")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(),
        ..Request::default()
    };
    let bare = with("\ncomponent SteadyMemory extends Memory as m\n  asserts never-restarts : never(process-restarts)\nend\n");
    let errs = run_with(&bare, &options(), &req).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`process-restarts` is `Memory`'s, which `SteadyMemory` extends as `m`: write `m.process-restarts`"), "{errs}");
    let unknown = with("\ncomponent SteadyMemory extends Memory as m\n  asserts never-restarts : never(m.restarts-twice)\nend\n");
    let errs = run_with(&unknown, &options(), &req).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`m.restarts-twice`: `Memory`, which `SteadyMemory` extends as `m`, has no `restarts-twice`"), "{errs}");
    let overriding = with("\ncomponent SteadyMemory extends Memory as m\n  action process-restarts\n    () -> then nothing changes\n          end\n  end\nend\n");
    let errs = run_with(&overriding, &options(), &req).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`process-restarts` is already declared by `Memory`: an extension only adds (SEAL-2)"), "{errs}");
    // Qualified, it narrows the model as before.
    let qualified = with("\ncomponent SteadyMemory extends Memory as m\n  asserts never-restarts : never(m.process-restarts)\nend\n");
    let l = run_with(&qualified, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let v = verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)");
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.contains("`desk-scratch.process-restarts` never happens, so runs that take it are not explored")), "{:?}", v.rests_on);
    // With a condition (SC-1): the restart is cut exactly where the condition holds. Where it
    // always holds, as `never(a)`; where it never holds, nothing is cut.
    let when = |c: &str| with(&format!("\ncomponent SteadyMemory extends Memory as m\n  asserts never-restarts : never(m.process-restarts) when {c}\nend\n"));
    let run = |src: String| run_with(&src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let l = run(when("true"));
    let v = verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)");
    assert_eq!(v.word, Word::NoViolationWithin, "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.contains("`desk-scratch.process-restarts` never happens where `true` holds, so its steps there are not explored")), "{:?}", v.rests_on);
    assert!(!l.human().contains("does not yet read this form"), "{}", l.human());
    let l = run(when("false"));
    let v = verdict(&l, "paid-once", "false", "ledger-db", "keep-for(1)");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    assert!(v.rests_on.iter().any(|r| r.contains("never happens where `false` holds")), "{:?}", v.rests_on);
    // The condition is read in `Memory`'s published terms: its private state is refused.
    let private = when("Slot |> any(s -> m.held(s) != none)");
    let errs = run_with(&private, &options(), &req).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`held` (state) is private to `Memory`"), "{errs}");
}

/// Under the evening decisions a claim names its view of a log: over plain `postings` (what
/// readers get) the tool needs Kafka's durability promise, which version 2 does not make, so
/// the claim is not checked and the ledger says why.
#[test]
#[ignore = "Kafka-3-7-1 version 2 has todos in its steps: using it is an error since 2026-12-18 (a library model with a todo); see check_rules_2026_12_19"]
fn a_claim_over_what_readers_of_kafka_get_is_not_checked() {
    let src = SPEC.replace(
        "contract Bank(postings : AppendLog(Posting), replies : AppendLog(Reply))\n  guarantee paid-once :\n    Payment |> all(p -> emitted(postings)",
        "contract Bank(postings : AppendLog(Posting), replies : AppendLog(Reply))\n  guarantee paid-once :\n    Payment |> all(p -> postings",
    );
    assert_ne!(src, SPEC);
    let req = Request {
        scope: Some("one-payment".into()),
        cell: [("requests.duplicates", "false"), ("dedup-db", "ledger-db"), ("dedup", "off")].iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(),
        ..Request::default()
    };
    let l = run_with(&src, &options(), &req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let text = l.human();
    assert!(text.contains("guarantee `paid-once` of `Bank` is not checked: `postings` names what readers of `postings` (Kafka-3-7-1 (library kafka-3-7-1, version 2)) get, and `Kafka-3-7-1` states no durability promise"), "{text}");
}
