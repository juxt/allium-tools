//! How each constant entered (allium-rnd night plan item 22): checked by the kernel, assumed (an
//! axiom), or trusted (taken without the kernel, with a permission), and what rests on the
//! trusted ones.

use allium_kernel::format::parse_term;
use allium_kernel::{Admission, Environment, Name, TrustedAdmission};

const STD: &str = include_str!("std.kf");

fn env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap_or_else(|e| panic!("std: {e}"));
    env
}

fn add(env: &mut Environment, src: &str) {
    env.add_source(&format!("(kernel-format 1)\n{src}")).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn each_constant_says_how_it_entered() {
    let mut env = env();
    add(&mut env, "(axiom h False)\n(def from-h False h)");
    assert_eq!(env.admission_of(&Name::new("Not")), Some(Admission::Checked));
    assert_eq!(env.admission_of(&Name::new("True.intro")), Some(Admission::Checked));
    assert_eq!(env.admission_of(&Name::new("h")), Some(Admission::Assumed));
    // A definition resting on an axiom was still checked; the axiom is what `axioms_of` lists.
    assert_eq!(env.admission_of(&Name::new("from-h")), Some(Admission::Checked));
    assert_eq!(env.admission_of(&Name::new("no-such")), None);
    assert!(env.trusted_of(&Name::new("from-h")).unwrap().is_empty());
}

/// A trusted definition is taken without checking its value, so a wrong one goes in; it is
/// recorded as trusted, and everything resting on it says so.
#[test]
fn a_trusted_definition_is_taken_unchecked_and_shows_in_what_rests_on_it() {
    let mut env = env();
    let (ty, value) = (parse_term("False").unwrap(), parse_term("True.intro").unwrap());
    // The kernel refuses it.
    assert!(env.add_definition("bogus", ty.clone(), value.clone()).is_err());
    let by = TrustedAdmission::grant("a test");
    env.add_trusted("bogus", ty, value, by.clone()).unwrap();
    assert_eq!(env.admission_of(&Name::new("bogus")), Some(Admission::Trusted(by.clone())));
    add(&mut env, "(def uses (-> True False) (fun ((t True)) bogus))");
    assert_eq!(env.admission_of(&Name::new("uses")), Some(Admission::Checked));
    assert_eq!(env.trusted_of(&Name::new("uses")).unwrap(), vec![(Name::new("bogus"), by)]);
    // It is not an axiom: `axioms_of` stays what it was.
    assert!(env.axioms_of(&Name::new("uses")).unwrap().is_empty());
}

#[test]
fn a_trusted_definition_still_needs_a_type_and_known_names() {
    let mut env = env();
    let by = TrustedAdmission::grant("a test");
    assert!(env.add_trusted("x", parse_term("True.intro").unwrap(), parse_term("True.intro").unwrap(), by.clone()).is_err());
    assert!(env.add_trusted("y", parse_term("True").unwrap(), parse_term("no-such").unwrap(), by.clone()).is_err());
    assert!(env.add_trusted("Not", parse_term("True").unwrap(), parse_term("True.intro").unwrap(), by).is_err());
    assert_eq!(env.admission_of(&Name::new("x")), None);
}
