//! The scoping rules (allium-rnd DECISIONS 2026-12-16: patterns only take things apart,
//! comparisons are written as comparisons; S-1 to S-12 taken provisionally, strict for now).
//! Each test names the behaviour it protects and fails if the tool went back to the old reading.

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

fn libs(libraries: &[(&str, &str)]) -> Vec<LibraryFile> {
    libraries.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect()
}

fn composed(src: &str, libraries: &[(&str, &str)]) -> Result<Vec<Composition>, Vec<String>> {
    let spec = allium_surface::parse(src).unwrap_or_else(|es| panic!("{es:?}"));
    compose(&spec, &libs(libraries)).map_err(|es| es.iter().map(|e| e.to_string()).collect())
}

fn errors(src: &str, libraries: &[(&str, &str)]) -> Vec<String> {
    match composed(src, libraries) {
        Ok(_) => panic!("expected errors"),
        Err(es) => es,
    }
}

fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

/// The composition's flat spec, printed: what the elaborator reads.
fn flat(src: &str, libraries: &[(&str, &str)]) -> String {
    let ds = composed(src, libraries).unwrap_or_else(|es| panic!("{}", es.join("\n")));
    allium_surface::printer::print(&ds[0].flat)
}

const ALL_EQUAL: &str = "    Transfer |> all(t -> postings |> filter(entry(x, _, _, _) -> x == t) |> all-equal)\n";

// ---- Patterns only take things apart ----------------------------------------------------------

/// Why: under the old reading `filter(entry(t, _, _, _))` silently compared with the quantifier's
/// `t`; read as Haskell or OCaml read it, it says something stronger. The same text must not mean
/// two things, so a name in scope in a pattern is refused, with how to compare.
#[test]
fn a_name_in_scope_used_in_a_pattern_is_rejected_with_how_to_compare() {
    let src = variant(&payments(), ALL_EQUAL, "    Transfer |> all(t -> postings |> filter(entry(t, _, _, _)) |> all-equal)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(
        es.iter().any(|e| e.contains("`t` is already in scope here (the name `all` binds")
            && e.contains("a name in a pattern always introduces a new name, and never compares")
            && e.contains("To compare, write `==` in a predicate")),
        "{es:?}"
    );
}

/// Why: a misspelt name in a pattern is a new name that matches anything; only the rule that
/// every new name must be used catches it.
#[test]
fn a_misspelt_pattern_name_that_is_never_used_is_rejected() {
    let src = variant(&payments(), ALL_EQUAL, "    Transfer |> all(t -> postings |> filter(entry(xx, _, _, _) -> true) |> all-equal)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`xx` is introduced by the pattern here but never used; write `_`")), "{es:?}");
}

/// Why: a pattern with no body (a combinator's argument) binds names nothing can use: each must
/// be `_`, or the pattern must become a predicate.
#[test]
fn a_new_name_in_a_pattern_with_no_body_is_rejected() {
    let src = variant(&payments(), ALL_EQUAL, "    Transfer |> all(t -> postings |> filter(entry(y, _, _, _)) |> all-equal and answer(key(t)) == none)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`y` is introduced by the pattern here but never used")), "{es:?}");
}

/// Why: `answered(x, _) | gave-up(y)` binds `x` on one side and `y` on the other; a body reading
/// either is meaningless on the other side.
#[test]
fn alternatives_of_a_pattern_must_introduce_the_same_names() {
    let src = variant(&payments(), ALL_EQUAL, "    Transfer |> all(t -> postings |> filter((entry(x, _, _, _) | entry(_, y, _, _)) -> x == t) |> all-equal)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("must introduce the same names")), "{es:?}");
}

/// Why: a comparison written in a predicate is elaborated as written (scoping stock-take SC-7,
/// the read-back to the old comparing pattern removed), so the flat form keeps the author's
/// predicate, not a pattern the tool made up (the corpus checks that the terms prove the same).
#[test]
fn a_comparison_written_in_a_predicate_is_kept_as_written() {
    let f = flat(&payments(), &PAYMENT_LIBRARIES);
    assert!(f.contains("filter(entry(x, _, _, _) -> x == t)"), "{f}");
    assert!(f.contains("contains(answered(x, y) -> x == t and y == a)"), "{f}");
    assert!(!f.contains("filter(entry(t, _, _, _))") && !f.contains("contains(answered(t, a))"), "{f}");
}

// ---- No shadowing (S-3) -----------------------------------------------------------------------

/// Why: a quantifier reusing a given's name silently displaced it, so `from(t)` inside meant
/// something else.
#[test]
fn shadowing_a_given_in_a_quantifier_is_rejected() {
    let src = variant(&payments(), ALL_EQUAL, "    Transfer |> all(from -> postings |> filter(entry(x, _, _, _) -> x == from) |> all-equal)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`from` is already in scope here (given `from`") && e.contains("needs a name of its own")), "{es:?}");
}

/// Why: an action's parameter named like a state silently hid the state.
#[test]
fn an_action_parameter_named_like_a_state_is_rejected() {
    let src = variant(&payments(), "  action settle\n    t -> when waiting(t)\n", "  action settle\n    waiting -> when true\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`waiting` is already in scope here (state `waiting`")), "{es:?}");
}

// ---- One name, one thing (S-2) ----------------------------------------------------------------

/// Why: two definitions with one name were both accepted and the first silently used.
#[test]
fn two_definitions_with_one_name_are_rejected() {
    let src = format!("{}\ndef twice = 1\ndef twice = 2\n", payments());
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`twice` is declared twice in one scope: as definition `twice` at")), "{es:?}");
}

/// Why: a definition and a given with one name were both accepted and the definition won.
#[test]
fn a_definition_named_like_a_given_is_rejected() {
    let src = format!("{}\ndef from(t : Transfer) = 1\n", payments());
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`from` is declared twice in one scope")), "{es:?}");
}

/// Why: two instances with one name were both accepted.
#[test]
fn two_instances_with_one_name_are_rejected() {
    let src = variant(PIPELINE, "  consumer = Consumer(inbox := q, done := done)\n", "  consumer = Consumer(inbox := q, done := done)\n  consumer = Consumer(inbox := q, done := done)\n");
    let es = errors(&src, &PIPELINE_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`consumer` is declared twice in one scope: as instance `consumer`")), "{es:?}");
}

// ---- Guards (S-6) ----------------------------------------------------------------------------

/// Why: in a `=` guard an unknown name inside a constructor bound silently, so a misspelling made
/// the action fire for any value. Only `<-` binds.
#[test]
fn an_unknown_name_in_an_equality_guard_is_an_error_not_a_binding() {
    let src = variant(&payments(), "  action settle\n    t -> when waiting(t)\n", "  action settle\n    t -> when waiting(t), answer(key(t)) == some(b)\n");
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`b` is not in scope here; a guard introduces a name only on the left of `->`")), "{es:?}");
}

// ---- Core names (S-9) ------------------------------------------------------------------------

/// Why: `def count(...)` silently displaced the combinator for the whole file.
#[test]
fn declaring_a_core_name_without_excluding_it_is_rejected() {
    let src = format!("{}\ndef count = 1\n", payments());
    let es = errors(&src, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`count` is a core name; to declare it here, exclude it first (`import core exclude [count]`)")), "{es:?}");
}

/// Why: a file may take a core name for itself once it says so; the exclusion is visible.
#[test]
fn an_excluded_core_name_may_be_declared_and_the_core_one_is_reached_qualified() {
    let base = format!("import core exclude [count]\n{}\ndef count = 1\n", payments());
    let spec = allium_surface::parse(&base).unwrap();
    assert!(allium_elab::check_scopes(&spec, &libs(&PAYMENT_LIBRARIES)).is_empty());
    // Excluded and not declared: the bare name is an error, the qualified one is not.
    let bare = "import core exclude [all-equal]\n".to_string() + &payments();
    let es = errors(&bare, &PAYMENT_LIBRARIES);
    assert!(es.iter().any(|e| e.contains("`all-equal` is excluded from the core names in this file")), "{es:?}");
}

/// Why: `core.x` must mean exactly the core `x`.
#[test]
fn a_core_name_reached_qualified_means_the_same() {
    let qualified = variant(&payments(), ALL_EQUAL, "    Transfer |> all(t -> postings |> core.filter(entry(x, _, _, _) -> x == t) |> core.all-equal)\n");
    assert_eq!(flat(&qualified, &PAYMENT_LIBRARIES), flat(&payments(), &PAYMENT_LIBRARIES));
}

// ---- Declaration order (S-4) -----------------------------------------------------------------

/// Why: the top level is a set (supersedes 2026-08-07's declare-before-use): moving a
/// declaration after its uses changes nothing the tool decides.
#[test]
fn declaration_order_at_the_top_level_does_not_change_the_composition() {
    let src = payments();
    let moved = variant(&src, "def same-currency-as(b : Account) = a -> ccy(a) == ccy(b)\n", "");
    let moved = format!("{moved}\ndef same-currency-as(b : Account) = a -> ccy(a) == ccy(b)\n");
    let a = composed(&src, &PAYMENT_LIBRARIES).unwrap();
    let b = composed(&moved, &PAYMENT_LIBRARIES).unwrap();
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter().zip(&b) {
        let ex = allium_elab::elaborate_composition(x).unwrap_or_else(|e| panic!("{e:?}"));
        let ey = allium_elab::elaborate_composition(y).unwrap_or_else(|e| panic!("{e:?}"));
        let heads = |e: &allium_elab::Elaborated| e.obligations.iter().map(|o| o.headline.clone()).collect::<Vec<_>>();
        assert_eq!(heads(&ex), heads(&ey));
        assert_eq!(ex.claims.len(), ey.claims.len());
    }
}

fn standalone_errors(src: &str) -> Vec<String> {
    match allium_elab::elaborate_source(src) {
        Ok(_) => Vec::new(),
        Err(es) => es.iter().map(|e| e.to_string()).collect(),
    }
}

/// Why: S-4 (scoping stock-take SC-11). Declaration order does not matter at the top level, so a
/// definition may use one written after it; but two definitions that use each other were caught
/// only where one was expanded, with a message naming one of them. The cycle is an error naming
/// every declaration on it; a sum naming itself (a recursive type) is not a cycle.
#[test]
fn a_cycle_among_top_level_declarations_is_an_error_naming_it() {
    let ok = "def twice(n : Natural) : Natural = add(n, n)\ndef add(a : Natural, b : Natural) : Natural = a + b\n\ncomponent C\n  state n : Natural := 0\n  action step\n    () -> when n < 2\n          then n := twice(n)\n          end\n  end\nend\n";
    let es = standalone_errors(ok);
    assert!(es.iter().all(|e| !e.contains("cycle")), "{es:?}");
    let cyclic = ok.replace("= a + b", "= twice(a) + b");
    assert_ne!(cyclic, ok);
    let es = standalone_errors(&cyclic);
    assert!(
        es.iter().any(|e| e.contains("definition `twice`, definition `add` depend on each other in a cycle: `twice` uses `add`, `add` uses `twice`")),
        "{es:?}"
    );
    let selfish = ok.replace("= a + b", "= add(a, b)");
    let es = standalone_errors(&selfish);
    assert!(es.iter().any(|e| e.contains("definition `add` refers to itself; a declaration may not depend on itself (S-4)")), "{es:?}");
    // Two types that name each other are a cycle; a sum naming itself is not.
    let types = ok.replace("def twice", "type A = a(x : B) | stop\ntype B = b(y : A)\ntype L = cons(l : L) | nil\n\ndef twice");
    let es = standalone_errors(&types);
    assert!(es.iter().any(|e| e.contains("type `A`, type `B` depend on each other in a cycle: `A` uses `B`, `B` uses `A`")), "{es:?}");
    assert!(es.iter().all(|e| !e.contains("type `L`")), "{es:?}");
}

const REPLIES: &str = "type Reply = accepted(t : Natural) | answered(t : Natural, a : Natural)\ntype Debit = debited(p : Natural, n : Natural)\n\ndef answers(h : Sequence(Reply), u : Natural) : Natural =\n  h |> filter(answered(x, _) -> x == u) |> count\n\ndef debits(h : Sequence(Debit), u : Natural) : Natural =\n  h |> filter(debited(q, _) -> q == u) |> count\n\ncomponent C\n  state n : Natural := 0\n  action step\n    () -> when n < 1\n          then n := n + 1\n          end\n  end\nend\n";

/// Why: no partial arm in `filter` (decided 2026-12-17). `filter(answered(x, _) -> x == u)` over a
/// sum with another alternative treats an `accepted` as false unseen; it is an error showing the
/// total form. An arm over a sum of one alternative matches every message and stays. The total
/// form reads, and the migration aid writes it, once.
#[test]
fn a_partial_arm_in_filter_is_an_error_showing_the_total_form() {
    let es = standalone_errors(REPLIES);
    assert!(
        es.iter().any(|e| e.contains("`filter(answered(x, _) -> x == u)`: the arm does not match every message it may be given")
            && e.contains("decided 2026-12-17: no partial arm in `filter`")
            && e.contains("`filter(m -> match m answered(x, _) -> x == u _ -> false end)`")),
        "{es:?}"
    );
    assert!(es.iter().all(|e| !e.contains("debited(q, _)")), "{es:?}");
    let (fixed, lines) = allium_elab::total_filters(REPLIES, &[]).unwrap();
    assert_eq!(lines, vec![5]);
    assert!(fixed.contains("h |> filter(m -> match m answered(x, _) -> x == u _ -> false end) |> count"), "{fixed}");
    assert!(fixed.contains("h |> filter(debited(q, _) -> q == u) |> count"), "{fixed}");
    assert_eq!(standalone_errors(&fixed), Vec::<String>::new());
    assert_eq!(allium_elab::total_filters(&fixed, &[]).unwrap().0, fixed);
    // A parenthesised or-pattern is written bare in the match arm, which reads.
    let or = REPLIES.replace("filter(answered(x, _) -> x == u)", "filter((answered(x, _) | accepted(x)) -> x == u)");
    let (fixed, _) = allium_elab::total_filters(&or, &[]).unwrap();
    assert!(fixed.contains("filter(m -> match m answered(x, _) | accepted(x) -> x == u _ -> false end)"), "{fixed}");
    assert_eq!(standalone_errors(&fixed), Vec::<String>::new());
}

/// Why: inside a composition, whether `name = value` is an instance is decided by the value's
/// type (decided 2026-12-17), never by spelling. The previous build read a capitalised call or any
/// `match` as an instance: a `match` choosing numbers was an instance, and a definition whose
/// value is a component was not.
#[test]
fn an_instance_is_decided_by_the_value_s_type() {
    let src = "component Counter(limit : Natural)\n  state n : Natural := 0\nend\n\ndef standard = Counter(limit := 2)\n\ncomponent Sys(limit : Natural)\n  a = Counter(limit := limit)\n  b = standard\n  c = a\n  half = match limit == 0\n    true -> 0\n    false -> 1\n  end\n  twice = limit + limit\nend\n";
    let mut spec = allium_surface::parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    allium_elab::instances_by_type(&mut spec, &[]);
    let allium_surface::ast::Item::Component(sys) = &spec.items[2] else { panic!() };
    let kinds: Vec<(String, &str)> = sys
        .members
        .iter()
        .filter_map(|m| match m {
            allium_surface::ast::Member::Instance(i) => Some((i.name.text.clone(), "instance")),
            allium_surface::ast::Member::Definition(d) => Some((d.name.text.clone(), "definition")),
            _ => None,
        })
        .collect();
    let want: Vec<(String, &str)> = [("a", "instance"), ("b", "instance"), ("c", "instance"), ("half", "definition"), ("twice", "definition")].iter().map(|(n, k)| (n.to_string(), *k)).collect();
    assert_eq!(kinds, want);
}

/// Why: one meaning for the dot (S-8; scoping stock-take SC-10). The composition names an
/// instance's state `pairs.n`, and an error about the instance's own action quoted it so, which
/// reads as member `n` of `pairs`. It names the state as the spec does: `n`.
#[test]
fn an_error_about_a_component_s_own_state_names_it_as_the_spec_does() {
    let src = "component Pairs(limit : Natural)\n  state n : Natural := 0\n  action tick\n    () -> when n < limit\n          then n := n - 1\n          end\n  end\nend\n\ncomponent System(limit : Natural)\n  pairs = Pairs(limit := limit)\nend\n\n@[check fast := 2]\ndef production = System(limit := 1)\n";
    let spec = allium_surface::parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let ds = compose(&spec, &[]).unwrap_or_else(|es| panic!("{}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n")));
    let es: Vec<String> = allium_elab::elaborate_composition(&ds[0]).err().expect("an error").iter().map(|e| e.to_string()).collect();
    assert!(es.iter().any(|e| e.contains("`n - 1` may be negative")), "{es:?}");
    assert!(es.iter().all(|e| !e.contains("pairs.n")), "{es:?}");
}
