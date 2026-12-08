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
    for (g, crash) in [
        ("lockstep", "not in `tolerates`"),
        ("exactly_once", "tolerated"),
        ("acked_means_applied", "not in `tolerates`"),
    ] {
        expected.push(format!("{g} | `{g}` holds initially"));
        for a in ["apply(t)", "ack_on_delivery(t)", "ack_on_applied(t)", "forget(k)"] {
            expected.push(format!("{g} | action `{a}` preserves `{g}`"));
        }
        expected.push(format!(
            "{g} | environment step `deliver(m)` (from `source : MessageSource`) preserves `{g}`"
        ));
        expected.push(format!(
            "{g} | environment step `redelivery(m)` (raised by `source = Kafka(retention: 7d)`) preserves `{g}`"
        ));
        expected.push(format!("{g} | hazard `crash` ({crash}) preserves `{g}`"));
    }
    assert_eq!(headlines, expected);

    // `by`, the rely and the guard read as the spec writes them.
    let apply_eo = e
        .obligations
        .iter()
        .find(|o| o.headline == "action `apply(t)` preserves `exactly_once`")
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
        .find(|o| o.headline == "hazard `crash` (tolerated) preserves `exactly_once`")
        .unwrap();
    assert_eq!(
        crash.details,
        [
            "any record of `seen` may be lost",
            "under rely `crash_preserves_lockstep`",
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
        ["when dedup_memory = ttl(w), seen(k), steps_since_seen(k) > w"]
    );

    // Every guarantee this increment covers has its generated proof rule, checked by the kernel.
    let gs: Vec<(&str, Vec<&str>)> = e
        .guarantees
        .iter()
        .map(|g| (g.name.as_str(), g.closure.iter().map(String::as_str).collect()))
        .collect();
    assert_eq!(
        gs,
        [
            ("lockstep", vec!["lockstep"]),
            ("exactly_once", vec!["exactly_once", "lockstep"]),
            ("acked_means_applied", vec!["acked_means_applied"]),
        ]
    );
}

#[test]
fn nothing_is_dropped_silently() {
    let e = elaborate(FIXTURE);
    let report = e.report();
    for expected in [
        "deferred\n  78:3  guarantee `conserved` : every c. total(balance, c) = total(balance, c) @ initial: conservation is deferred (needs a finite sum over accounts)",
        "84:3  guarantee `prompt_ack` : every t. delivered(t) implies acked(t) within 2 steps: `within N steps` is deferred",
        "86:3  rely `step_time` : p99(step_duration over 1h) < 80ms: percentiles are statistical (monitored), not elaborated",
        "87:3  watch `ack_latency` : p99(ack_latency over 1h) < 200ms: watches are recorded, not checked here",
        "88:5  <placeholder: cite what a watch rests on",
        "92:3  <placeholder: design-space query",
        "96:3  <placeholder: instance query",
        "98:3  <placeholder: exploration scope",
        "104:29  `retention: 7d` in `source = Kafka(retention: 7d)`: provider configuration is recorded, not elaborated",
        "24:32  type `IdempotencyKey` is not declared; elaborated as an open type",
        "55:42  `steps_since_seen(k)` is not declared; in action `forget` it is elaborated as unconstrained",
        "29:3  the spec does not say what `balance` starts as",
        "44:3  action `apply` changes `balance` 2 times (`balance(from(t))`, `balance(to(t))`)",
    ] {
        assert!(report.contains(expected), "missing from the report: {expected}\n{report}");
    }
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
    // `ttl(w)` binds w (a number of steps) and the undeclared measure is a further hidden value.
    assert_eq!(forget.hidden.len(), 2);
}

#[test]
fn a_type_nothing_fixes_is_reported() {
    let src = variant(
        FIXTURE,
        "guarantee acked_means_applied : every t. acked(t) implies applied(t) >= 1",
        "guarantee acked_means_applied : every x. x = x",
    );
    assert_eq!(
        errors(&src),
        ["80:3: in guarantee `acked_means_applied`: cannot work out the type of `x` in `every x. x = x`"]
    );
}
