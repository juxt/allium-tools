//! Substitution without capture (engine-binders-audit B1 and B4, allium-rnd
//! frontier/increments/engine-binders-audit.md): a definition's arguments put in place in a
//! filtered result type, a contract's parameters in its claims, and a hook's parameter renamed to
//! the action's keep meaning what they meant where they were written, even where a binder inside
//! has the same name.

use allium_elab::compose::{compose, Composition, LibraryFile};

const PAYMENTS: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const PAYMENT_LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

const PIPELINE: &str = include_str!("../../allium-explore/tests/fixtures/2026-12-12-evening/queue-pipeline.allium");
const PIPELINE_LIBRARIES: [(&str, &str); 4] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/log/log.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/store/store.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/kafka-3-7-1/kafka-3-7-1.allium")),
    ("queue.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-12-evening/queue/queue.allium")),
];

fn payments() -> String {
    PAYMENTS.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn designs(src: &str, libraries: &[(&str, &str)]) -> Vec<Composition> {
    let libs: Vec<LibraryFile> = libraries.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect();
    let spec = allium_surface::parse(src).unwrap_or_else(|es| panic!("{es:?}"));
    compose(&spec, &libs).unwrap_or_else(|es| panic!("{}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n")))
}

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

/// The fact the elaborator states of `partner`'s value, for the payment intake with `extra`
/// (definitions and a given `partner(a : Account) : Account` narrowed by filters) added.
fn partner_fact(extra: &str) -> String {
    let src = format!("{}\n{extra}\n", payments());
    let ds = designs(&src, &PAYMENT_LIBRARIES);
    let e = allium_elab::elaborate_composition(&ds[0]).unwrap_or_else(|es| panic!("{es:?}"));
    assert!(e.aliases.contains_key("partner.filter"), "{:?}", e.aliases.keys().collect::<Vec<_>>());
    let line = e.world.iter().find(|w| w.starts_with("given partner(") && w.contains("built by filtering")).unwrap_or_else(|| panic!("{:#?}", e.world));
    line.split("(built by filtering): ").nth(1).unwrap_or_else(|| panic!("{line}")).to_string()
}

// ---- Filtered result types (B1) ---------------------------------------------------------------

/// Why: `b := a` put in place under the definition's binder `a` read `ccy(partner(a)) =
/// ccy(partner(a))`, a filter that silently admitted every account.
#[test]
fn a_filter_named_by_a_definition_keeps_the_given_s_parameter_apart_from_its_binder() {
    // `same-currency-as` is the fixture's own: `def same-currency-as(b : Account) = a -> ccy(a) = ccy(b)`.
    let fact = partner_fact("given partner(a : Account) : Account\n  |> filter(same-currency-as(a))");
    assert_eq!(fact, "ccy(partner(a)) == ccy(a)");
}

/// Why: the same capture read `partner(a) <> partner(a)`, a false fact, so the explorer found no
/// instance at all and blamed the author's filter.
#[test]
fn a_filter_excluding_the_given_s_parameter_states_that_the_value_differs_from_it() {
    let fact = partner_fact("def other-than(b : Account) = a -> a != b\ngiven partner(a : Account) : Account\n  |> filter(other-than(a))");
    assert_eq!(fact, "partner(a) != a");
}

/// Why: race-gallery 02 (`02-write-skew.allium`, lines 47-52) has exactly this given; once it
/// parses, its three filters must read as written.
#[test]
fn specimen_02_s_partner_filters_read_as_written() {
    let fact = partner_fact(
        "entity Holding
given holding(a : Account) : Holding
given partner(a : Account) : Account
  |> filter(b -> b != a)
  |> filter(same-currency-as(a))
  |> filter(b -> holding(b) == holding(a))",
    );
    assert_eq!(fact, "partner(a) != a and ccy(partner(a)) == ccy(a) and holding(partner(a)) == holding(a)");
}

// ---- Contract claims (B1) ---------------------------------------------------------------------

/// Why: a contract's parameter put in place in a claim whose binder has the argument's name read
/// the argument as the bound variable, so the claim spoke of something else.
#[test]
fn a_contract_claim_s_binder_named_like_the_argument_does_not_capture_it() {
    let promise = "  -- What a client relies on (replaces exactly-once).
  guarantee same-key-same-answer :
    Transfer |> all(t -> Transfer |> all(u -> key(t) == key(u) implies
      replies |> filter(e -> match e answered(x, _) -> x == t or x == u _ -> false end) |> map(answered(_, a) -> a) |> all-equal))
";
    // The contract calls the log `r`, and names its first binder `replies`, the component's name
    // for the log it passes.
    let renamed = "  guarantee same-key-same-answer :
    Transfer |> all(replies -> Transfer |> all(u -> key(replies) == key(u) implies
      r |> filter(e -> match e answered(x, _) -> x == replies or x == u _ -> false end) |> map(answered(_, a) -> a) |> all-equal))
";
    let src = variant(&payments(), promise, "");
    let src = variant(&src, "contract PaymentService(", &format!("contract ClientPromise(order : Order, r : AppendLog(Reply, order))\n{renamed}end\n\ncontract PaymentService("));
    let src = variant(&src, "satisfies PaymentService(source, order, replies, postings)", "satisfies PaymentService(source, order, replies, postings), ClientPromise(order, replies)");
    let flat = allium_surface::printer::print(&designs(&src, &PAYMENT_LIBRARIES)[0].flat);
    let claim = flat.lines().skip_while(|l| !l.contains("same-key-same-answer")).take(3).collect::<Vec<_>>().join("\n");
    assert!(claim.contains("Transfer |> all(replies' -> Transfer |> all(u -> key(replies') == key(u) implies"), "{claim}");
    // The written-out test is elaborated as written (SC-7): the renaming reaches inside it.
    assert!(claim.contains("answered(x, _) -> x == replies' or x == u"), "{claim}");
    assert!(!claim.contains("answered(replies, _)"), "{claim}");
}

// ---- Hooks (B4) -------------------------------------------------------------------------------

/// Why: a hook's parameter `x`, renamed to the event's `m` where several components take part in
/// one event, was captured by a quantifier of the hook's own named `m`, so `every m. last(m) :=
/// (m = x)` read `last(m) := (m = m)`.
#[test]
#[ignore = "the 2026-12-12 library `Queue`, given without a version, runs its own model, which has todos in its steps: an error since 2026-12-18 (a library model with a todo); library `queue` is withdrawn with core queues"]
fn a_hook_s_quantifier_named_like_the_event_s_parameter_does_not_capture_it() {
    // A second component takes part in each delivery, as the consumer does.
    let src = variant(
        PIPELINE,
        "component Pipeline(",
        "component Watcher(inbox : QueueOut(Msg))\n  state last(n : Msg) : Boolean := false\n\n  on inbox.deliver\n    x -> Msg |> all(m -> last(m) := (m == x))\n  end\nend\n\ncomponent Pipeline(",
    );
    let src = variant(&src, "  consumer = Consumer(inbox := q, done := done)\n", "  consumer = Consumer(inbox := q, done := done)\n  watcher = Watcher(inbox := q)\n");
    let flat = allium_surface::printer::print(&designs(&src, &PIPELINE_LIBRARIES)[0].flat);
    let step: Vec<&str> = flat.lines().filter(|l| l.contains("watcher.last(") && !l.contains("state ")).collect();
    assert!(!step.is_empty(), "{flat}");
    assert!(step.iter().all(|l| l.contains("Msg |> all(m' ->") && l.contains("m' == m")), "{flat}");
}
