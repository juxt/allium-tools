//! The target, composed with the library and elaborated: one flat component per store, every
//! declaration checked by the kernel, the obligations printed in the spec's words, and nothing
//! silent.

mod common;
use allium_elab::compose::StepRole;
use common::*;

#[test]
fn one_flat_component_per_store() {
    let cs = designs(TARGET).unwrap();
    let choices: Vec<String> = cs.iter().map(|c| c.choice_text()).collect();
    assert_eq!(choices, ["db = VolatileStore", "db = DurableStore", "db = TransactionalStore"]);
    for c in &cs {
        // The deployment fixes Kafka's `acks`; `min-in-sync-replicas` is substituted.
        assert_eq!(c.pinned, [("source.acks".to_string(), "all-in-sync".to_string())]);
        // The provider's actions are the environment's; `take` is the component's, with `hand`.
        assert!(c.steps["source.append"].is_environment());
        assert!(matches!(&c.steps["take"], StepRole::Action { with: Some(pa) } if pa.action == "hand" && pa.provider == "Kafka-3-7-1"));
        assert!(matches!(&c.steps["intake.restarts"], StepRole::Restart { .. }));
        // Ghost state is never placed; placed state knows its store.
        assert!(c.states["applied"].ghost && c.states["applied"].placed.is_none());
        assert_eq!(c.states["seen"].placed.as_deref(), Some("db"));
        assert_eq!(c.states["waiting"].placed.as_deref(), Some("memory"));
    }
    // Only the durable store queues writes: a landed copy of each placed state, and a landing
    // step for each, that reads as the store's own action.
    let durable = &cs[1];
    assert!(durable.states["db.landed-seen"].internal);
    assert_eq!(durable.labels["db.write-lands-balance"], ("db.write-lands".to_string(), "balance".to_string()));
    assert!(!cs[2].steps.contains_key("db.write-lands-balance"));
    // The reopened VolatileStore is checked only where VolatileStore holds `seen`.
    assert!(cs[0].claims.contains_key("crash-preserves-lockstep"));
    assert!(!cs[1].claims.contains_key("crash-preserves-lockstep"));
}

#[test]
fn the_flat_component_reads_as_a_spec() {
    let durable = allium_surface::print(&design(TARGET, "DurableStore").flat);
    for expected in [
        // `take` together with `hand`: both guards, both effects.
        "  action take\n    t -> when source.appended(carried-by(t)),\n              source.offset(carried-by(t)) == source.position(me, source.partition-of(carried-by(t)))\n         then waiting(t),",
        // `hand` alone only where the intake takes no part in it.
        "not (any(t -> c == me and r == carried-by(t)))\n",
        "  action source.consumer-restarts\n    (c, p) -> when not c == me\n",
        // The process restarts everything in it, in one step.
        "  action intake.restarts\n    () -> then all(p -> source.position(me, p) becomes source.committed(me, p)),\n               all(t -> not waiting(t)),\n               all(a -> balance(a) becomes db.landed-balance(a)),\n               all(k -> seen(k) becomes db.landed-seen(k))\n",
        "  action db.write-lands-seen\n    k -> when seen(k) != db.landed-seen(k)\n         then db.landed-seen(k) becomes seen(k)\n",
        // The frame of the bound, per partition: the record's own.
        "before source.committed(me, source.partition-of(carried-by(t))) passes source.offset(carried-by(t))",
        "  guarantee crash-preserves-lockstep",
    ] {
        if expected.contains("crash-preserves") {
            assert!(!durable.contains(expected), "{durable}");
        } else {
            assert!(durable.contains(expected), "missing:\n{expected}\n--- flat ---\n{durable}");
        }
    }
    let volatile = allium_surface::print(&design(TARGET, "VolatileStore").flat);
    assert!(volatile.contains("               all(a -> balance(a) becomes 0),\n               all(k -> not seen(k))\n"), "{volatile}");
    assert!(volatile.contains("  guarantee crash-preserves-lockstep : (Transfer |> all(t -> seen(key(t)) == (applied(t) >= 1))) @ after intake.restarts\n"));
}

#[test]
fn every_design_elaborates_and_prints_its_obligations() {
    for store in ["VolatileStore", "DurableStore", "TransactionalStore"] {
        let e = elaborate(TARGET, store);
        let report = e.report();
        let headlines: Vec<String> = e.obligations.iter().filter(|o| o.claim == "lockstep").map(|o| o.headline.clone()).collect();
        let mut expected = vec!["`lockstep` holds initially".to_string()];
        for a in ["take(t)", "apply(t)", "decline(t)", "skip(t)", "commit(p)", "ack-on-take(t)", "ack-on-applied(t)"] {
            expected.push(format!("action `{a}` preserves `lockstep`"));
        }
        for s in ["append(r)", "replicate(r)", "acknowledge(r)", "hand(c, r)", "commit(c, p)", "consumer-restarts(c, p)", "replay(c, p)", "broker-fails(r)"] {
            expected.push(format!("environment step `source.{s}` preserves `lockstep`"));
        }
        if store == "DurableStore" {
            expected.push("environment step `db.write-lands-balance(a)` preserves `lockstep`".into());
            expected.push("environment step `db.write-lands-seen(k)` preserves `lockstep`".into());
        }
        expected.push("environment step `intake.restarts` preserves `lockstep`".into());
        assert_eq!(headlines, expected, "{store}");
        let apply_eo = e.obligations.iter().find(|o| o.headline == "action `apply(t)` preserves `exactly-once`").unwrap();
        assert_eq!(apply_eo.details, ["when waiting(t), not seen(key(t)), balance(from(t)) >= amount(t)", "by `lockstep`"]);
        // A condition on settings stated in the body scopes the claim.
        let pa = e.obligations.iter().find(|o| o.headline == "action `commit(p)` preserves `prompt-answer`").unwrap();
        assert_eq!(pa.details, ["claimed only where ack-point == on-applied"]);
        // The asserted addition has no obligations: it is checked, never proved.
        assert!(!e.obligations.iter().any(|o| o.claim == "crash-preserves-lockstep"));
        assert!(report.contains("guarantee conserved : Currency |> all(c -> total(balance, c) == total(balance, c) @ initial)"), "{report}");
    }
}

#[test]
fn nothing_is_dropped_silently() {
    let e = elaborate(TARGET, "DurableStore");
    let texts: Vec<String> = e.notes.iter().map(|n| format!("[{}] {}", n.kind.heading(), n.text)).collect();
    let all = texts.join("\n");
    for expected in [
        "[not elaborated] watch `ack-latency` : p99(ack-latency over 1h) < 200ms: watches are recorded, not checked here",
        "[not elaborated] guarantee `finished-writes-survive` of `DurableStore` (bound to `db`)",
        "[not yet expressible] in library file log.allium: <placeholder: reopen a provider version",
        "[noticed while elaborating] `acked`, `declined` are not placed in the deployment (and not marked ghost)",
        "[noticed while elaborating] `Kafka-3-7-1` restates `kept` of `DurableLog` in its own words",
        "[assumed where the spec is silent] type `Offset` is not declared; read as a whole number from 0",
        "[assumed where the spec is silent] `memory` is process memory, which behaves as `VolatileStore`",
        "[assumed where the spec is silent] `db` (DurableStore) queues writes",
        "[assumed where the spec is silent] process `intake` restarts as one step `intake.restarts`",
        "[assumed where the spec is silent] `source.min-in-sync-replicas` = 2 for `source`, fixed by the deployment",
        "is kept per `Partition`; read as `source.committed(me, source.partition-of(carried-by(t)))`",
        "is checked as a safety property in the frame's own terms",
    ] {
        assert!(all.contains(expected), "missing note: {expected}\n--- notes ---\n{all}");
    }
    let t = elaborate(TARGET, "TransactionalStore");
    assert!(t.notes.iter().any(|n| n.text.starts_with("guarantee `an-action-commits-whole` of `TransactionalStore`") && n.text.contains("a placeholder")));
    let v = designs(TARGET).unwrap();
    assert!(v[1].notes.iter().any(|(_, _, n)| n.contains("`crash-preserves-lockstep`, added by this team to VolatileStore (version 1), is not checked in this design")));
}

#[test]
fn the_report_speaks_allium_not_the_kernel() {
    let report = elaborate(TARGET, "VolatileStore").report();
    for word in [
        ".rec", "Sort", "Prop", "Type 0", "Nat", "Decision", "Eq ", "fires", "happens", "System", "$l", "?m",
        "lambda", "fun ", "finite-sum", "assuming",
    ] {
        assert!(!report.contains(word), "kernel or withdrawn vocabulary `{word}` in the report:\n{report}");
    }
}

#[test]
fn types_left_out_are_worked_out_by_unification() {
    let e = elaborate(TARGET, "TransactionalStore");
    let ty_of = |name: &str, i: usize| {
        let t = e.actions.iter().chain(&e.environment).find(|a| a.name == name).unwrap();
        let ty = e.core.zonk(&e.core.local_info(t.params[i]).ty.clone());
        allium_elab::core::const_name(&ty).map(str::to_string)
    };
    assert_eq!(ty_of("apply", 0).as_deref(), Some("PaymentIntake.Transfer"));
    // `commit(p)`: a partition, learnt from Kafka's `commit(me, p)`.
    assert_eq!(ty_of("commit", 0).as_deref(), Some("PaymentIntake.source.Partition"));
    assert_eq!(ty_of("source.hand", 0).as_deref(), Some("PaymentIntake.source.Consumer"));
}

#[test]
fn a_type_nothing_fixes_is_reported() {
    let src = variant(
        TARGET,
        "guarantee acked-means-applied : Transfer |> all(t -> acked(t) implies applied(t) >= 1)",
        "guarantee acked-means-applied : [] |> all(x -> x == x)",
    );
    let line = line_of(&src, "guarantee acked-means-applied");
    let es = errors(&src);
    assert!(es[0].starts_with(&format!("{line}:")) && es[0].contains("in guarantee `acked-means-applied`: cannot work out what the list holds: write it"), "{es:?}");
}

// ---- The collapsed claim model --------------------------------------------------------------

#[test]
fn a_component_changes_a_providers_state_only_through_the_providers_actions() {
    let src = variant(TARGET, "         then not waiting(t)\n         end\n  end\n\n  -- Tell the log", "         then not waiting(t), not source.appended(carried-by(t))\n         end\n  end\n\n  -- Tell the log");
    let errs = errors(&src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].contains(
        "in action `skip`: `skip` changes `source.appended`, which belongs to `source` (Kafka-3-7-1): a provider's state changes only through its own actions; take part in one with `with source.ACTION(...)`"
    ), "{}", errs[0]);
}

#[test]
fn placement_is_checked() {
    // Ghost state is never placed.
    let src = variant(TARGET, "balance, seen = db", "balance, seen, applied = db");
    assert!(errors(&src).iter().any(|e| e.contains("`applied` is ghost (bookkeeping) state: it is never stored, so it is never placed")));
    // State must be placed in a store.
    let src = variant(TARGET, "waiting       = memory", "waiting       = disk");
    assert!(errors(&src).iter().any(|e| e.contains("`waiting` places state in `disk`, which is not a store")), "{:?}", errors(&src));
    // A provider no library declares.
    let src = variant(TARGET, "db            = VolatileStore | DurableStore | TransactionalStore", "db            = VolatileStore | Postgres");
    assert!(errors(&src).iter().any(|e| e.contains("unknown provider `Postgres` for `db`")), "{:?}", errors(&src));
    // A setting with nothing to explore must be given a value.
    let src = variant(TARGET, "Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2)", "Kafka-3-7-1(acks := all-in-sync)");
    assert!(errors(&src).iter().any(|e| e.contains("`Kafka-3-7-1`'s setting `min-in-sync-replicas` has no alternatives to explore")), "{:?}", errors(&src));
}

#[test]
fn a_providers_name_needs_its_binding() {
    let src = variant(TARGET, "passes source.offset(carried-by(t))", "passes offset(carried-by(t))");
    let errs = errors(&src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].ends_with(
        "in guarantee `prompt-answer`: unknown name `offset`: did you mean `source.offset`? `offset` belongs to what `source` is bound to (Kafka-3-7-1), so the component names it through `source`"
    ), "{}", errs[0]);
}

#[test]
fn a_bound_in_steps_is_reported_not_checked() {
    let src = variant(
        TARGET,
        "guarantee acked-means-applied : Transfer |> all(t -> acked(t) implies applied(t) >= 1)",
        "guarantee acked-means-applied : Transfer |> all(t -> waiting(t) implies acked(t) within 2 steps)",
    );
    let e = elaborate(&src, "TransactionalStore");
    assert!(!e.claims.iter().any(|c| c.name == "acked-means-applied"));
    assert!(e.notes.iter().any(|n| n.text.contains("`within N steps` is not supported: there is no global time (PRIN-8), so a bound names its frame")));
}

// ---- Names may contain `-` ----------------------------------------------------------------

#[test]
fn a_hyphenated_name_that_is_unknown_suggests_a_subtraction() {
    let src = variant(TARGET, "when ack-point == on-applied, applied(t) >= 1", "when ack-point == on-applied, applied(t) >= ack-point-1");
    let errs = errors(&src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].contains("in action `ack-on-applied`: unknown name `ack-point-1`: did you mean `ack-point - 1`? names may contain `-`, so subtraction needs spaces"), "{}", errs[0]);
}
