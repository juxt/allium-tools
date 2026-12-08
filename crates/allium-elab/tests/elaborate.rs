//! The fixture, elaborated: every declaration checked by the kernel, the obligations printed in
//! the spec's words, and nothing silent.

mod common;
use common::*;

#[test]
fn the_fixture_elaborates_and_prints_its_obligations() {
    let e = elaborate(FIXTURE);
    let report = e.report();
    println!("{report}");
    let headlines: Vec<String> = e
        .obligations
        .iter()
        .map(|o| format!("{} | {}", o.claim, o.headline))
        .collect();
    let mut expected = Vec::new();
    // Decision 6: a guarantee has an obligation for a hazard only if it tolerates it.
    // `lockstep` and `exactly-once` tolerate `crash` and `redelivery`; `acked-means-applied`
    // tolerates neither, so its claim leaves out every run with a crash or a redelivery.
    for (g, tolerant) in [("lockstep", true), ("exactly-once", true), ("acked-means-applied", false)] {
        expected.push(format!("{g} | `{g}` holds initially"));
        for a in ["apply(t)", "skip(t)", "ack-on-delivery(t)", "ack-on-applied(t)", "tick(k)", "forget(k)"] {
            expected.push(format!("{g} | action `{a}` preserves `{g}`"));
        }
        expected.push(format!(
            "{g} | environment step `deliver(m)` (from `source : MessageSource`) preserves `{g}`"
        ));
        if tolerant {
            expected.push(format!(
                "{g} | environment step `redelivery(m)` (raised by `source = Kafka(retention: 7d)`) preserves `{g}`"
            ));
            expected.push(format!("{g} | hazard `crash` preserves `{g}`"));
        }
    }
    assert_eq!(headlines, expected);

    // `by`, the rely and the guard read as the spec writes them.
    let apply_eo = e
        .obligations
        .iter()
        .find(|o| o.headline == "action `apply(t)` preserves `exactly-once`")
        .unwrap();
    assert_eq!(
        apply_eo.details,
        [
            "when delivered(t), not seen(key(t)), balance(from(t)) >= amount(t)",
            "by `lockstep`"
        ]
    );
    let crash = e
        .obligations
        .iter()
        .find(|o| o.headline == "hazard `crash` preserves `exactly-once`")
        .unwrap();
    assert_eq!(
        crash.details,
        [
            "any record of `seen` may be lost",
            "under rely `crash-preserves-lockstep`",
            "by `lockstep`"
        ]
    );
    let forget = e
        .obligations
        .iter()
        .find(|o| o.headline == "action `forget(k)` preserves `lockstep`")
        .unwrap();
    assert_eq!(
        forget.details,
        ["when dedup-memory = ttl(w), seen(k), steps-since-seen(k) > w"]
    );
    let redelivery = e
        .obligations
        .iter()
        .find(|o| o.headline.starts_with("environment step `redelivery(m)`") && o.claim == "lockstep")
        .unwrap();
    assert_eq!(
        redelivery.details,
        ["when m was delivered before, not delivered(m)", "under rely `crash-preserves-lockstep`"]
    );

    // Every guarantee this increment covers has its generated proof rule, checked by the kernel,
    // over the runs it is claimed for.
    let gs: Vec<(&str, Vec<&str>, Vec<&str>)> = e
        .guarantees
        .iter()
        .map(|g| {
            (
                g.name.as_str(),
                g.closure.iter().map(String::as_str).collect(),
                g.excluded.iter().map(String::as_str).collect(),
            )
        })
        .collect();
    assert_eq!(
        gs,
        [
            ("lockstep", vec!["lockstep"], vec![]),
            ("exactly-once", vec!["exactly-once", "lockstep"], vec![]),
            ("acked-means-applied", vec!["acked-means-applied"], vec!["redelivery", "crash"]),
        ]
    );
    assert_eq!(e.guarantees[0].system, "PaymentIntake.system");
    assert_eq!(e.guarantees[2].system, "PaymentIntake.acked-means-applied.system");
    assert!(report.contains(
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1  (claimed only for runs without `redelivery` and `crash`)"
    ));
}

#[test]
fn nothing_is_dropped_silently() {
    let e = elaborate(FIXTURE);
    let report = e.report();
    for expected in [
        "deferred\n  100:3  guarantee `conserved` : every c. total(balance, c) = total(balance, c) @ initial: conservation is deferred (needs a finite sum over accounts)",
        "106:3  guarantee `prompt-ack` : every t. delivered(t) implies acked(t) within 2 steps: `within N steps` is deferred",
        "108:3  rely `step-time` : p99(step-duration over 1h) < 80ms: percentiles are statistical (monitored), not elaborated",
        "109:3  watch `ack-latency` : p99(ack-latency over 1h) < 200ms: watches are recorded, not checked here",
        "110:5  <placeholder: cite what a watch rests on",
        "114:3  <placeholder: design-space query",
        "118:3  <placeholder: instance query",
        "120:3  <placeholder: exploration scope",
        "126:29  `retention: 7d` in `source = Kafka(retention: 7d)`: provider configuration is recorded, not elaborated",
        "28:32  type `IdempotencyKey` is not declared; elaborated as an open type",
        "16:3  `source` (a `MessageSource`) provides `delivered(m)`: m has reached the component and waits there until the component takes it",
        "35:3  the spec does not say what `balance` starts as",
        // Decision 3: the double write is no longer a hazard, and the elaborator says why.
        "51:3  action `apply` changes `balance` 2 times (`balance(from(t))`, `balance(to(t))`); they never name the same value: the `where` of `to` says so",
        "given key where every u. key(u) = key(t) implies u = t",
        "given to where ccy(to(t)) = ccy(from(t)) and to(t) <> from(t)",
    ] {
        assert!(report.contains(expected), "missing from the report: {expected}\n{report}");
    }
    // Decision 5: `steps-since-seen` is declared, so nothing stands in for it.
    assert!(!report.contains("unconstrained"), "{report}");
    // The source's own record of what it has delivered is not state the spec can see.
    assert!(report.contains("state: delivered, balance, seen, steps-since-seen, applied, acked\n"), "{report}");
}

#[test]
fn the_report_speaks_allium_not_the_kernel() {
    let e = elaborate(FIXTURE);
    let report = e.report();
    for word in [
        ".rec", "Sort", "Prop", "Type 0", "Nat", "Decision", "Eq ", "fires", "happens",
        "System", "$l", "?m", "lambda", "fun ",
    ] {
        assert!(!report.contains(word), "kernel vocabulary `{word}` in the report:\n{report}");
    }
}

#[test]
fn types_left_out_are_worked_out_by_unification() {
    let e = elaborate(FIXTURE);
    // `apply(t)`: t is a Transfer, learnt from `key(t)` and `delivered(t)`; the message type of
    // `source` is learnt the same way.
    let apply = e.actions.iter().find(|a| a.name == "apply").unwrap();
    let t = apply.params[0];
    let ty = e.core.zonk(&e.core.local_info(t).ty.clone());
    assert_eq!(allium_elab::core::const_name(&ty), Some("PaymentIntake.Transfer"));
    let forget = e.actions.iter().find(|a| a.name == "forget").unwrap();
    let k = forget.params[0];
    let ty = e.core.zonk(&e.core.local_info(k).ty.clone());
    assert_eq!(allium_elab::core::const_name(&ty), Some("PaymentIntake.IdempotencyKey"));
    // `ttl(w)` binds w (a number of steps); `steps-since-seen` is declared state, so nothing else
    // is hidden.
    assert_eq!(forget.hidden.len(), 1);
}

#[test]
fn a_type_nothing_fixes_is_reported() {
    let src = variant(
        FIXTURE,
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1",
        "guarantee acked-means-applied : every x. x = x",
    );
    assert_eq!(
        errors(&src),
        ["102:3: in guarantee `acked-means-applied`: cannot work out the type of `x` in `every x. x = x`"]
    );
}

// ---- Decision 6: what `tolerates` claims, and the rule for `by` --------------------------

#[test]
fn a_guarantee_may_rest_only_on_guarantees_that_tolerate_what_it_does() {
    let src = variant(FIXTURE, "    tolerates crash, redelivery                    -- decision 6\n", "");
    assert_eq!(
        errors(&src),
        // (one line shorter: the `tolerates` line is gone)
        ["93:3: in guarantee `exactly-once`: `exactly-once` tolerates `crash` and `redelivery` but rests on \
          `lockstep`, which does not: add `tolerates crash, redelivery` to `lockstep`, or drop them from `exactly-once`"]
    );
    let src = variant(FIXTURE, "    tolerates crash, redelivery                    -- decision 6\n", "    tolerates redelivery\n");
    assert_eq!(
        errors(&src),
        ["94:3: in guarantee `exactly-once`: `exactly-once` tolerates `crash` but rests on `lockstep`, which does \
          not: add `tolerates crash` to `lockstep`, or drop it from `exactly-once`"]
    );
}

#[test]
fn only_a_hazard_can_be_tolerated() {
    let src = variant(
        FIXTURE,
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1",
        "guarantee acked-means-applied : every t. acked(t) implies applied(t) >= 1 tolerates deliver",
    );
    assert_eq!(
        errors(&src),
        ["102:3: in guarantee `acked-means-applied`: `tolerates deliver`: `deliver` is how `source` normally behaves, not a hazard"]
    );
}

// ---- Decision 1: names may contain `-` ----------------------------------------------------

#[test]
fn a_hyphenated_name_that_is_unknown_suggests_a_subtraction() {
    // `w-1` is one name (names may contain `-`); `w` and `1` are known, so the message says so.
    let src = variant(FIXTURE, "steps-since-seen(k) > w\n", "steps-since-seen(k) > w-1\n");
    assert_eq!(
        errors(&src),
        ["72:64: in action `forget`: unknown name `w-1`: did you mean `w - 1`? names may contain `-`, so \
          subtraction needs spaces"]
    );
    // Two names joined, applied: the suggestion keeps the arguments.
    let src = variant(
        FIXTURE,
        "action tick(k) = when seen(k) then",
        "action tick(k) = when seen(k), applied-steps-since-seen(k) > 0 then",
    );
    assert_eq!(
        errors(&src),
        ["69:34: in action `tick`: unknown name `applied-steps-since-seen`: did you mean \
          `applied - steps-since-seen(k)`? names may contain `-`, so subtraction needs spaces"]
    );
    // With spaces it is a subtraction (and then needs a covering guard, as any subtraction does).
    let src = variant(FIXTURE, "steps-since-seen(k) > w\n", "steps-since-seen(k) > w - 1\n");
    assert!(errors(&src)[0].contains("`w - 1` may be negative"), "{:?}", errors(&src));
}
