//! Controlled unfolding (allium-rnd night plan item 23): the kernel records every definition the
//! checking of a declaration unfolded, and a definition made opaque unfolds only where the
//! declaration being checked asks for it. Opacity only refuses conversions, never adds one.

use allium_kernel::format::{parse_file, parse_term};
use allium_kernel::{Decl, Environment, Name};

const STD: &str = include_str!("std.kf");

fn env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap_or_else(|e| panic!("std: {e}"));
    env.add_source("(kernel-format 1)\n(def same (-> Prop Prop) (fun ((a Prop)) a))").unwrap();
    env
}

fn decl(src: &str) -> Decl {
    parse_file(&format!("(kernel-format 1)\n{src}")).unwrap().remove(0)
}

fn names(xs: &std::collections::BTreeSet<Name>) -> Vec<String> {
    xs.iter().map(|n| n.to_string()).collect()
}

#[test]
fn each_declaration_records_what_its_checking_unfolded() {
    let mut env = env();
    env.add(decl("(def p (same True) True.intro)")).unwrap();
    assert_eq!(names(env.unfolded_by(&Name::new("p")).unwrap()), ["same"]);
    env.add(decl("(def q True True.intro)")).unwrap();
    assert!(env.unfolded_by(&Name::new("q")).unwrap().is_empty());
}

#[test]
fn an_opaque_definition_unfolds_only_where_asked() {
    let mut env = env();
    env.mark_opaque(&Name::new("same")).unwrap();
    assert!(env.is_opaque(&Name::new("same")));
    // Not asked: `same True` and `True` are no longer convertible, so the proof is refused.
    assert!(env.add(decl("(def p (same True) True.intro)")).is_err());
    assert!(env.get(&Name::new("p")).is_none());
    // Asked: it unfolds, and the record says so.
    env.add_unfolding(decl("(def p (same True) True.intro)"), &[Name::new("same")]).unwrap();
    assert_eq!(names(env.unfolded_by(&Name::new("p")).unwrap()), ["same"]);
    // The leave lasts only while that declaration is checked.
    assert!(env.add(decl("(def r (same True) True.intro)")).is_err());
    // Only a definition can be opaque.
    assert!(env.mark_opaque(&Name::new("True")).is_err());
    let _ = parse_term("True").unwrap();
}

/// Must not prove (night plan item 26, for item 23): opacity, and leave to unfold, never make a
/// false statement provable. `f` is `False` behind an opaque definition: a proof of `True -> f`
/// is refused without leave (no conversion), with leave for the wrong definition, and with leave
/// for `f` itself (then `True` is not `False`).
#[test]
fn opacity_never_proves_what_is_false() {
    let mut env = env();
    env.add_source("(kernel-format 1)\n(def f Prop False)").unwrap();
    env.mark_opaque(&Name::new("f")).unwrap();
    let cheat = "(def x (-> True f) (fun ((h True)) h))";
    assert!(env.add(decl(cheat)).is_err());
    assert!(env.add_unfolding(decl(cheat), &[Name::new("same")]).is_err());
    assert!(env.add_unfolding(decl(cheat), &[Name::new("f")]).is_err());
    assert!(env.get(&Name::new("x")).is_none());
    // The honest statement, `f -> f`, needs no unfolding at all.
    env.add(decl("(def y (-> f f) (fun ((h f)) h))")).unwrap();
    assert!(env.unfolded_by(&Name::new("y")).unwrap().is_empty());
}
