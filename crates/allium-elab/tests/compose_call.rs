//! The form of 2026-12-11 composed: the world outside the component, a header of typed
//! parameters, state declared through its store, logs typed by their messages, matches, and a
//! call-style deployment (allium-rnd frontier/showcase/allium/PaymentIntakeOnLibrary.allium; the
//! fixture's header lists what it changes), and logs indexed by their order.

use allium_elab::compose::call::benches;
use allium_elab::compose::{compose, Composition, LibraryFile, StepRole};
use allium_surface::ast::{Item, Member};

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

/// The spec without its imports (the libraries are given directly).
fn spec_text() -> String {
    SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn libs() -> Vec<LibraryFile> {
    LIBRARIES.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect()
}

fn designs(src: &str) -> Result<Vec<Composition>, Vec<String>> {
    let spec = allium_surface::parse(src).map_err(|es| es.iter().map(|e| e.to_string()).collect::<Vec<_>>())?;
    compose(&spec, &libs()).map_err(|es| es.iter().map(|e| e.to_string()).collect())
}

fn errors(src: &str) -> Vec<String> {
    let e = designs(src).expect_err("an error");
    println!("{}", e.join("\n"));
    e
}

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

fn design<'a>(ds: &'a [Composition], store: &str, out: &str) -> &'a Composition {
    ds.iter()
        .find(|c| c.choice.iter().any(|(b, p)| b == "ledger-db" && p == store) && c.choice.iter().any(|(b, p)| b == "out" && p == out))
        .unwrap_or_else(|| panic!("no design {store}, {out}"))
}

fn steps(c: &Composition) -> Vec<String> {
    let mut s: Vec<String> = c.steps.keys().cloned().collect();
    s.sort();
    s
}

#[test]
fn the_design_space_is_the_bindings_with_alternatives() {
    let ds = designs(&spec_text()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(ds.len(), 6);
    let choices: Vec<String> = ds.iter().map(|c| c.choice_text()).collect();
    assert!(choices.contains(&"ledger-db = DurableStore, out = Outbox".to_string()), "{choices:?}");
    // `ack-point` is a design choice of the component: a setting, explored in every design.
    let c = &ds[0];
    let Item::Component(flat) = &c.flat.items[0] else { panic!() };
    assert!(flat.members.iter().any(|m| matches!(m, Member::Setting(s) if s.name.text == "ack-point" && s.alternatives.len() == 2)));
    assert!(c.pinned.contains(&("source.acks".to_string(), "all-in-sync".to_string())));
}

#[test]
fn each_path_through_a_match_is_one_action() {
    let ds = designs(&spec_text()).unwrap();
    let c = design(&ds, "TransactionalStore", "payments-out");
    let actions: Vec<String> = steps(c).into_iter().filter(|s| matches!(c.steps[s], StepRole::Action { .. })).collect();
    assert_eq!(
        actions,
        [
            "commit",
            "receive [none]",
            "receive [some(t), on-applied]",
            "receive [some(t), on-take]",
            "settle [none, false]",
            "settle [none, true]",
            "settle [some(a)]"
        ]
    );
}

#[test]
fn stores_logs_and_the_outbox_bring_their_own_steps() {
    let ds = designs(&spec_text()).unwrap();
    // A volatile store stands alone: it restarts by itself.
    let v = design(&ds, "VolatileStore", "payments-out");
    assert!(steps(v).contains(&"ledger-db.restarts".to_string()), "{:?}", steps(v));
    // A durable store lands each write by its own step; it restarts with the process.
    let d = design(&ds, "DurableStore", "Outbox");
    let s = steps(d);
    for x in ["ledger-db.write-lands-balance", "ledger-db.write-lands-answer", "ledger-db.write-lands-out.waiting", "out.relay", "out.mark-relayed", "intake.restarts"] {
        assert!(s.contains(&x.to_string()), "{x} not in {s:?}");
    }
    assert!(!s.contains(&"ledger-db.restarts".to_string()));
    // The intake sends to the log; the log takes each message by its own `append`.
    let t = design(&ds, "TransactionalStore", "payments-out");
    assert!(steps(t).contains(&"payments-out.append".to_string()));
    // One log carries replies, postings and dead letters: one sequence, one order.
    assert_eq!(t.logs.len(), 1);
    assert_eq!(t.logs[0].views.len(), 3);
    // The intake's restart takes down its memory, its consumer and what it had not yet sent.
    let StepRole::Restart { parts, .. } = &t.steps["intake.restarts"] else { panic!() };
    // TransactionalStore's restart is a placeholder: read as no effect, never as code, and every
    // verdict whose run takes the restart rests on it (PRIN-11).
    assert!(t.basis.step_placeholders["intake.restarts"].iter().any(|p| p.contains("<placeholder: nothing>")), "{:?}", t.basis.step_placeholders);
    let all = parts.join("; ");
    for x in ["`scratch` (Memory) loses `waiting`", "not yet sent to `payments-out`", "consumer-restarts", "`ledger-db` (TransactionalStore) is read as keeping (its restart is a placeholder) `balance` and `answer`"] {
        assert!(all.contains(x), "{x} not in {all}");
    }
}

#[test]
fn a_match_must_cover_every_case() {
    let src = variant(
        &spec_text(),
        "           none ->\n             dead-letters.append(r)                    -- a poison record: set aside and reported (business decision)\n",
        "",
    );
    let e = errors(&src);
    assert!(e[0].contains("the match on `parse(r)` does not cover `none`: a match must cover every case"), "{e:?}");
    let src = variant(&spec_text(), "               false ->                                            -- the source", "               true ->                                            -- the source");
    let e = errors(&src);
    assert!(e[0].contains("`true` is covered twice"), "{e:?}");
}

#[test]
fn an_undeclared_type_is_an_error() {
    // PRIN-1: nothing is assumed open.
    let src = variant(&spec_text(), "type IdempotencyKey\n", "");
    let c = designs(&src).unwrap().remove(0);
    let e: Vec<String> = allium_elab::elaborate_composition(&c).err().expect("an error").iter().map(|x| x.to_string()).collect();
    assert!(e.iter().any(|x| x.contains("unknown type `IdempotencyKey`: declare it")), "{e:?}");
}

#[test]
fn a_second_writer_is_reported() {
    // The ownership rule: two intakes given `ledger-db` both write `balance` and `answer`.
    let src = variant(
        &spec_text(),
        "    dead-letters := payments-out)\nend",
        "    dead-letters := payments-out)\n  other = PaymentIntake(\n    source := Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2),\n    ack-point := on-take,\n    ledger := ledger-db,\n    scratch := Memory,\n    replies := out,\n    postings := out,\n    dead-letters := payments-out)\nend",
    );
    let e = errors(&src);
    assert!(e.iter().any(|x| x.contains("`ledger-db` is given to `intake` and `other`, which each write `answer` and `balance` through it: a second writer")), "{e:?}");
}

#[test]
fn an_extension_only_adds() {
    let src = variant(
        &spec_text(),
        "component TrustedCache extends VolatileStore\n",
        "component TrustedCache extends VolatileStore\n  action restarts\n    () -> then nothing changes\n          end\n  end\n",
    );
    let e = errors(&src);
    assert!(e.iter().any(|x| x.contains("`restarts` is already declared by `VolatileStore`: an extension only adds (SEAL-2)")), "{e:?}");
    let src = variant(&spec_text(), "component TrustedCache extends VolatileStore\n", "component TrustedCache extends VolatileStore, Memory\n");
    let e = errors(&src);
    assert!(e.iter().any(|x| x.contains("is declared by both `VolatileStore` and `Memory`") && x.contains("a name clash")), "{e:?}");
}

#[test]
fn an_extension_is_checked_on_the_provider_it_extends() {
    let spec = allium_surface::parse(&spec_text()).unwrap();
    let bs = benches(&spec, &libs()).unwrap_or_else(|e| panic!("{e:?}"));
    let [b] = bs.as_slice() else { panic!("{bs:?}") };
    assert_eq!(b.component, "TrustedCache");
    assert_eq!(b.extends[0].0, "VolatileStore");
    let mut s = steps(&b.composition);
    s.sort();
    assert_eq!(s, ["restarts", "write"]);
    assert!(b.guarantees.iter().any(|(g, _)| g == "forgets-on-restart"));
}

#[test]
fn every_design_elaborates() {
    for c in designs(&spec_text()).unwrap() {
        if let Err(e) = allium_elab::elaborate_composition(&c) {
            panic!("{}: {}", c.choice_text(), e.iter().map(|x| format!("{x} [{:?}]", x.internal)).collect::<Vec<_>>().join("\n"));
        }
    }
}

// ---- Logs indexed by their order (2026-12-11) ---------------------------------------------------

#[test]
fn logs_sharing_an_order_must_be_bound_to_one_log() {
    // `replies` and `postings` are both `AppendLog(..., order)`: bound to two logs, the call is
    // wrong. (An outbox relaying into `payments-out` puts its messages in `payments-out`'s order,
    // so `out` and `payments-out` are one log here; a second Kafka is not.)
    let src = variant(&spec_text(), "    postings :=     out,\n", "    postings :=     audit-log,\n");
    let src = variant(&src, "  payments-out = Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2)\n", "  payments-out = Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2)\n  audit-log    = Kafka-3-7-1(acks := all-in-sync, min-in-sync-replicas := 2)\n");
    let e = errors(&src);
    assert!(
        e.iter().any(|x| x.contains("`replies` and `postings` share the order `order` in `PaymentIntake`'s header, so they must be bound to logs in one order; here intake binds `replies` to `payments-out` and `postings` to `audit-log`")
            && x.contains("(PRIN-8")),
        "{e:?}"
    );
}

#[test]
fn the_order_is_read_from_the_logs_never_passed() {
    let src = variant(&spec_text(), "    replies :=      out,\n", "    order :=        out,\n    replies :=      out,\n");
    let e = errors(&src);
    assert!(e.iter().any(|x| x.contains("`order` is not passed: it is the order the logs given for it share")), "{e:?}");
}

#[test]
fn merging_logs_in_different_orders_is_a_type_error() {
    // The source log has its own order; so has `dead-letters` (its type names no order index),
    // even where the deployment binds it to the same log as `replies`.
    for (merged, other) in [
        ("merge([source |> filter(_), replies])", "`source` in an order of its own"),
        ("merge([dead-letters, replies])", "`dead-letters` in an order of its own"),
    ] {
        // A guarantee of the component's own (private): a contract could not name `dead-letters`.
        let src = variant(
            &spec_text(),
            "  -- Not in the contract, so private",
            &format!("  guarantee mixed :\n    Transfer |> all(t -> {merged} |> contains(answered(x, paid) -> x == t))\n\n  -- Not in the contract, so private"),
        );
        let e = errors(&src);
        assert!(
            e.iter().any(|x| x.contains(&format!("`{merged}` is a type error"))
                && x.contains(other)
                && x.contains("`replies` in the order `order`")
                && x.contains("there is no order between two logs (PRIN-8)")),
            "{merged}: {e:?}"
        );
    }
}

#[test]
fn merging_logs_in_one_order_reads_one_log() {
    // `postings` and `replies` share `order`; bound to one log, their merge is that log's messages
    // of either kind as they stand in it (here with dead letters among them: `$merge`).
    let ds = designs(&spec_text()).unwrap();
    let c = design(&ds, "TransactionalStore", "payments-out");
    let Item::Component(flat) = &c.flat.items[0] else { panic!() };
    let body = flat
        .members
        .iter()
        .find_map(|m| match m {
            Member::Claim(k) if k.name.text == "paid-means-debited" => k.body.as_ref().map(allium_surface::printer::expr),
            _ => None,
        })
        .unwrap();
    assert!(body.contains("$merge(payments-out.contents, $payments-out:Posting, $payments-out:Reply)"), "{body}");
}

/// A placeholder is text the author marked as not yet a construct: never read as code
/// (2026-12-12). A restart written `<placeholder: every s. held(s) := none>` changes nothing,
/// and every verdict whose run takes it rests on it.
#[test]
fn a_placeholder_is_never_read_as_code() {
    let store = LIBRARIES[2].1;
    let prose = store.replacen("then Slot |> all(s -> held(s) := none) ", "then <placeholder: Slot |> all(s -> held(s) := none)>", 1);
    assert_ne!(prose, store);
    let mut ls = libs();
    ls[2].spec = allium_surface::parse(&prose).unwrap();
    let spec = allium_surface::parse(&spec_text()).unwrap();
    let ds = compose(&spec, &ls).unwrap_or_else(|e| panic!("{e:?}"));
    let v = design(&ds, "VolatileStore", "payments-out");
    // The cache's restart reads as no effect, so no step is left for it; the design rests on it.
    assert!(!v.steps.contains_key("ledger-db.restarts"), "{:?}", steps(v));
    assert!(v.basis.design_placeholders.iter().any(|p| p.contains("Slot |> all(s -> held(s) := none)")), "{:?}", v.basis);
}
