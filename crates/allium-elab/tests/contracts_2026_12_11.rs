//! Contracts as the public API, and result types narrowed by filtering (decisions of 2026-12-11),
//! on the payment intake (allium-rnd frontier/showcase/allium/PaymentIntakeOnLibrary.allium; the
//! fixture's header lists what it changes).

use allium_elab::compose::{compose, ClaimOwner, Composition, LibraryFile};

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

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

fn errors(src: &str) -> String {
    let e = designs(src).expect_err("an error").join("\n");
    println!("{e}");
    e
}

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

// ---- Contracts are the public API ---------------------------------------------------------------

#[test]
fn the_contract_s_guarantees_are_checked_under_its_name_and_the_rest_is_private() {
    let ds = designs(&spec_text()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    for d in &ds {
        assert_eq!(d.contracts, ["PaymentService"]);
        for g in ["same-key-same-answer", "same-entry-for-each-transfer", "paid-means-debited", "decisions-match-ledger"] {
            assert_eq!(d.claims.get(g), Some(&ClaimOwner::Contract { contract: "PaymentService".into() }), "{g}");
        }
        assert_eq!(d.claims.get("lockstep"), Some(&ClaimOwner::Component));
    }
}

const AUDITOR: &str = "
component Auditor(intake : PaymentIntake)
  guarantee trusts-the-intake : Transfer |> all(t -> true)
    by intake.lockstep
end
";

#[test]
fn a_component_relying_on_a_private_guarantee_is_refused() {
    let e = errors(&format!("{}\n{AUDITOR}", spec_text()));
    assert!(
        e.contains(
            "in component `Auditor`: `lockstep` (guarantee) is private to `PaymentIntake`; to rely on it, its owner must publish it in a contract, or you can assert it yourself by extending `PaymentIntake`"
        ),
        "{e}"
    );
    // What the contract publishes may be relied on.
    let public = AUDITOR.replace("intake.lockstep", "intake.same-key-same-answer");
    let e = errors(&format!("{}\n{public}", spec_text()));
    assert!(!e.contains("is private to"), "{e}");
}

#[test]
fn private_state_is_refused_to_an_extension_and_to_the_deployment() {
    // An extension of the designed component sees only its public part.
    let ext = "
component TrustingIntake extends PaymentIntake
  asserts paid-is-remembered : Transfer |> all(t -> answer(key(t)) == some(paid))
end
";
    let e = errors(&format!("{}\n{ext}", spec_text()));
    assert!(e.contains("in component `TrustingIntake`: `answer` (state) is private to `PaymentIntake`: an extension sees only what `PaymentIntake` publishes in the contracts it satisfies (`PaymentService`)"), "{e}");
    // A store's sealed state, from an extension of the store.
    let peek = "
component PeekingCache extends VolatileStore
  asserts empty-after-restart : Slot |> all(s -> held(s) == none)
end
";
    let e = errors(&format!("{}\n{peek}", spec_text()));
    assert!(e.contains("`held` (state) is private to `VolatileStore`: an extension sees only what `VolatileStore` publishes in the contracts it satisfies (`RecordStore` and `Volatile`)"), "{e}");
    // A claim made at the deployment, about the intake it binds.
    let src = variant(&spec_text(), "    dead-letters := payments-out)\nend", "    dead-letters := payments-out)\n  guarantee decided : IdempotencyKey |> all(k -> intake.answer(k) == none)\nend");
    let e = errors(&src);
    assert!(e.contains("in guarantee `decided` of the deployment: `answer` (state) is private to `PaymentIntake`; to rely on it"), "{e}");
}

#[test]
fn the_team_s_extension_of_the_store_uses_only_published_terms() {
    // `TrustedCache` asserts in `read` and `last-written`, which the tool provides over the
    // store's published `write` and restarts: nothing private, so the design composes.
    designs(&spec_text()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
}

#[test]
fn a_contract_guarantee_naming_a_non_parameter_is_an_error() {
    let src = variant(
        &spec_text(),
        "    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> all-equal)\n",
        "    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> all-equal and answer(key(t)) == some(paid))\n",
    );
    let e = errors(&src);
    assert!(
        e.contains(
            "in guarantee `same-entry-for-each-transfer` of contract `PaymentService`: `answer` is not a parameter of `PaymentService`, one of its own declarations, part of the world or a `def`: a contract states only what an outsider can observe (PRIN-9), so its guarantees mention only its parameters (`source`, `order`, `replies` and `postings`), what it declares, the world and `def`s"
        ),
        "{e}"
    );
    // A proof step named with `by` is the component's business, not the contract's.
    let src = variant(&spec_text(), "    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> all-equal)\n", "    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> all-equal)\n    by lockstep\n");
    assert!(errors(&src).contains("`lockstep` is not a parameter of `PaymentService`"));
}

#[test]
fn a_component_may_satisfy_two_contracts() {
    // `same-key-same-answer` moves to a narrower contract of its own.
    let promise = "  -- What a client relies on (replaces exactly-once).
  guarantee same-key-same-answer :
    Transfer |> all(t -> Transfer |> all(u -> key(t) == key(u) implies
      replies |> filter(e -> match e answered(x, _) -> x == t or x == u _ -> false end) |> map(answered(_, a) -> a) |> all-equal))
";
    let src = variant(&spec_text(), promise, "");
    let src = variant(
        &src,
        "contract PaymentService(",
        &format!("contract ClientPromise(order : Order, replies : AppendLog(Reply, order))\n{promise}end\n\ncontract PaymentService("),
    );
    let src = variant(&src, "satisfies PaymentService(source, order, replies, postings)", "satisfies PaymentService(source, order, replies, postings), ClientPromise(order, replies)");
    let ds = designs(&src).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let d = &ds[0];
    assert_eq!(d.contracts, ["PaymentService", "ClientPromise"]);
    assert_eq!(d.claims.get("same-key-same-answer"), Some(&ClaimOwner::Contract { contract: "ClientPromise".into() }));
    assert_eq!(d.claims.get("paid-means-debited"), Some(&ClaimOwner::Contract { contract: "PaymentService".into() }));
    assert_eq!(d.claims.get("lockstep"), Some(&ClaimOwner::Component));
    // Arguments are checked against the contract's parameters.
    let wrong = variant(&src, "ClientPromise(order, replies)", "ClientPromise(order, postings)");
    assert!(errors(&wrong).contains("`ClientPromise`'s parameter `replies` is `AppendLog(Reply, order)`, but `PaymentIntake` passes `postings`, which is `AppendLog(Posting, order)`"));
    // Two contracts promising under one name clash.
    let clash = variant(&src, "  guarantee paid-means-debited :", "  guarantee same-key-same-answer :");
    assert!(errors(&clash).contains("`same-key-same-answer` is promised by both `PaymentService` and `ClientPromise`, which `PaymentIntake` satisfies: a name clash"));
}

// ---- Result types narrowed by filtering ---------------------------------------------------------

#[test]
fn a_condition_on_one_value_is_a_filter_not_a_where() {
    let src = variant(
        &spec_text(),
        "given to(t : Transfer)     : Account\n  |> filter(same-currency-as(from(t)))\n  |> filter(a -> a != from(t))",
        "given to(t : Transfer)     : Account\n  where ccy(to(t)) == ccy(from(t)) and to(t) != from(t)",
    );
    let e = errors(&src);
    assert!(e.contains("in given `to`: a condition on one value of `to` is a filter on its type (2026-12-11): `given to(t : Transfer) : Account |> filter(v -> ...)`; `where` is kept for a condition across values (`where U |> all(u -> ...)`)"), "{e}");
}

#[test]
fn the_filters_become_one_fact_about_the_given_s_value() {
    let ds = designs(&spec_text()).unwrap();
    let e = allium_elab::elaborate_composition(&ds[0]).unwrap_or_else(|es| panic!("{es:?}"));
    // The proofs see `to.filter`, the conditions stated of `to(t)`, with the named one put in place.
    assert!(e.aliases.contains_key("to.filter"), "{:?}", e.aliases.keys().collect::<Vec<_>>());
    let line = e.world.iter().find(|w| w.contains("built by filtering")).unwrap();
    assert_eq!(
        line,
        "given to(t : Transfer) : Account |> filter(same-currency-as(from(t))) |> filter(a -> a != from(t)) (built by filtering): ccy(to(t)) == ccy(from(t)) and to(t) != from(t)"
    );
    // The fact still shows the two credits of one settle never name the same account.
    assert!(e.notes.iter().any(|n| n.text.contains("they never name the same value: the filter on the type of `to` says so")), "{:?}", e.notes);
}

#[test]
fn map_on_a_type_and_other_steps_are_reported() {
    let src = variant(&spec_text(), "  |> filter(a -> a != from(t))", "  |> map(a -> a)");
    let ds = designs(&src).unwrap();
    let e = allium_elab::elaborate_composition(&ds[0]).err().unwrap();
    assert!(e.iter().any(|x| x.message.contains("`map(a -> a)`: `map` on a type (the values a function takes over it) is not yet read by the tool")), "{e:?}");
}
