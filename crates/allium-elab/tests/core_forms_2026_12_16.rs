//! The core forms of 2026-12-16 in the elaborator (allium-rnd DECISIONS.md, core forms Q2, Q3):
//! a binder's written type is checked, inside a composed library as in the spec itself.

mod common;
use allium_elab::compose::{compose, LibraryFile};
use common::*;

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

/// The errors of composing the target with `log` in place of the library's log, and elaborating
/// its first design.
fn errors_with_log(log: &str) -> Vec<String> {
    let libs = vec![
        LibraryFile { path: "log.allium".into(), spec: allium_surface::parse(log).unwrap() },
        LibraryFile { path: "store.allium".into(), spec: allium_surface::parse(STORE).unwrap() },
    ];
    let spec = allium_surface::parse(TARGET).unwrap();
    let cs = compose(&spec, &libs).unwrap_or_else(|e| panic!("{e:?}"));
    match allium_elab::elaborate_composition(&cs[0]) {
        Ok(_) => Vec::new(),
        Err(es) => es.iter().map(|e| e.to_string()).collect(),
    }
}

/// Why: the composition renames a library's `Record` to the binding's own, but it did not rename
/// a binder's written type, so the elaborator read every written type there by inference, and a
/// wrong one went unchecked.
#[test]
fn a_wrong_written_binder_type_inside_a_composed_library_is_an_error() {
    // As written: the library's `Record`, renamed with the binding, elaborates.
    assert!(errors_with_log(LOG).is_empty(), "{:?}", errors_with_log(LOG));
    let written = "implies (Record |> all(r -> acknowledged(r) implies appended(r)))";
    assert_eq!(LOG.matches(written).count(), 1);
    let wrong = LOG.replacen(written, "implies (Consumer |> all(r -> acknowledged(r) implies appended(r)))", 1);
    assert_ne!(wrong, LOG);
    let es = errors_with_log(&wrong);
    assert!(es.iter().any(|e| e.contains("`r` is `Consumer`") && e.contains("`Record` is needed")), "{es:?}");
}

// ---- Functions are total (Q6), `Finite` and `count`, effects in order (Q1) --------------------

const PAYMENTS: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const PAYMENT_LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

/// The errors of elaborating the first design of the payment intake of 2026-12-11, as `src`.
fn payment_errors(src: &str) -> Vec<String> {
    let src: String = src.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n");
    let libs: Vec<LibraryFile> = PAYMENT_LIBRARIES.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect();
    let spec = allium_surface::parse(&src).unwrap_or_else(|e| panic!("{e:?}"));
    let cs = compose(&spec, &libs).unwrap_or_else(|e| panic!("{:?}", e.iter().map(|x| x.to_string()).collect::<Vec<_>>()));
    match allium_elab::elaborate_composition(&cs[0]) {
        Ok(_) => Vec::new(),
        Err(es) => es.iter().map(|e| e.to_string()).collect(),
    }
}

/// Why: `map(answered(_, a) -> a)` over replies that may also be `accepted(t)` silently dropped
/// those; a partial map is a `filter` then a `map` (core forms Q6).
#[test]
fn a_partial_map_arm_is_rejected_unless_a_filter_of_its_shape_comes_first() {
    // As written, the filter comes first: it elaborates.
    assert!(payment_errors(PAYMENTS).is_empty(), "{:?}", payment_errors(PAYMENTS));
    let filtered = "replies |> filter(e -> match e answered(x, _) -> x == t or x == u _ -> false end) |> map(answered(_, a) -> a) |> all-equal";
    assert_eq!(PAYMENTS.matches(filtered).count(), 1);
    let partial = PAYMENTS.replace(filtered, "replies |> map(answered(_, a) -> a) |> all-equal");
    let es = payment_errors(&partial);
    assert!(
        es.iter().any(|e| e.contains("`map(answered(_, a) -> a)`: the arm `answered(_, a) -> ...` does not match every message it may be given")
            && e.contains("core forms Q6: functions are total")
            && e.contains("`s |> filter(m -> match m answered(_, _) -> true _ -> false end) |> map(answered(_, a) -> a)`")),
        "{es:?}"
    );
}

/// Why: `count` over a type is defined only where the type is finite (decided 2026-12-16,
/// `Finite`): an entity type yes, `Natural` no, with a message saying so.
#[test]
fn count_is_available_on_a_finite_type_only() {
    let anchor = "  guarantee lockstep :";
    assert_eq!(PAYMENTS.matches(anchor).count(), 1);
    let entities = PAYMENTS.replace(anchor, &format!("  guarantee few-accounts : Account |> count >= 0\n\n{anchor}"));
    assert!(payment_errors(&entities).is_empty(), "{:?}", payment_errors(&entities));
    let numbers = PAYMENTS.replace(anchor, &format!("  guarantee few-numbers : Natural |> count >= 0\n\n{anchor}"));
    let es = payment_errors(&numbers);
    assert!(
        es.iter().any(|e| e.contains("`Natural |> count`: `count` needs a finite collection, and `Natural` is not known to be finite (decided 2026-12-16: `Finite` is a library contract")),
        "{es:?}"
    );
}

/// Why: `Boolean` is a sum of two bare alternatives (`true | false`), so it is `Finite` like any
/// enumeration (decided 2026-12-16); the previous build refused `Boolean |> count`.
#[test]
fn boolean_is_finite() {
    let anchor = "  guarantee lockstep :";
    let src = PAYMENTS.replace(anchor, &format!("  guarantee two-truths : Boolean |> count == 2\n\n{anchor}"));
    let es = payment_errors(&src);
    assert!(es.is_empty(), "{es:?}");
}

/// Why: effects are in order (core forms Q1), so after `n := n + 1` the subtraction `n - 1` reads
/// `(n + 1) - 1`, never negative; the check refused it, though the guard needs to show nothing.
/// After `n := 0`, a guard about the old `n` no longer covers it.
#[test]
fn the_count_check_sees_what_earlier_effects_of_the_step_set() {
    let src = "component C\n  state n : Natural := 0\n  state m : Natural := 0\n  action step\n    () -> when n < 2\n          then n := n + 1,\n               m := n - 1\n          end\n  end\n  guarantee small : m <= n\nend\n";
    allium_elab::elaborate_source(&dated(src)).unwrap_or_else(|es| panic!("{:?}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>()));
    let reset = src.replace("    () -> when n < 2\n          then n := n + 1,", "    () -> when n >= 1\n          then n := 0,");
    let es: Vec<String> = allium_elab::elaborate_source(&dated(&reset)).err().expect("an error").iter().map(|e| e.to_string()).collect();
    assert!(es.iter().any(|e| e.contains("`n - 1` may be negative, and a count is never negative")), "{es:?}");
}
