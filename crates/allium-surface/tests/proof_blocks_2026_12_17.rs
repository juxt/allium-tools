//! `do` has one meaning (allium-rnd `DECISIONS.md` 2026-12-17, question 9): a block of ordered
//! steps that produce a value. Proof blocks drop it: they open with their own name and close with
//! `end` (`holds(s) ... end`), in a proof and in a component alike.

use allium_surface::ast::*;
use allium_surface::{migrate, parse, parse_with_recovery, printer};

const NEW: &str = "proof p satisfies Invariant(C, g)\n  holds(s)\n    s.n >= 0\n  end\n  step(s, e)\n    match e\n      _ -> auto\n    end\n  end\nend\n";
const OLD: &str = "proof p satisfies Invariant(C, g)\n  holds(s) do\n    s.n >= 0\n  end\n  step(s, e) do\n    match e\n      _ -> auto\n    end\n  end\nend\n";

fn no_types(_: &str, _: u32, _: u32) -> Option<String> {
    None
}

#[test]
fn a_proof_block_opens_with_its_own_name() {
    let s = parse(NEW).unwrap_or_else(|e| panic!("{e:?}"));
    let Item::Proof(p) = &s.items[0] else { panic!() };
    let names: Vec<&str> = p.blocks.iter().map(|b| b.name.text.as_str()).collect();
    assert_eq!(names, ["holds", "step"]);
    // Printed without `do`, and read back the same.
    let printed = printer::print(&s);
    assert!(!printed.contains(" do"), "{printed}");
    assert_eq!(parse(&printed).unwrap(), s);
}

#[test]
fn a_supply_in_a_component_opens_with_its_own_name() {
    let src = "component C satisfies K\n  state n : Natural := 0\n\n  same-answer\n    auto\n  end\nend\n";
    let s = parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let Item::Component(c) = &s.items[0] else { panic!() };
    assert!(c.members.iter().any(|m| matches!(m, Member::Supply(b) if b.name.text == "same-answer")), "{:?}", c.members);
}

#[test]
fn the_old_form_is_refused_with_the_new_shown() {
    let errs = parse_with_recovery(OLD).errors;
    let ms: Vec<String> = errs.iter().map(|e| e.message.clone()).collect();
    assert!(
        ms.iter().any(|m| m.contains("`do` is withdrawn from proof blocks (decided 2026-12-17, question 9: `do` has one meaning, a block of ordered steps): the block opens with its own name and closes with `end`, `holds(s) ... end`")),
        "{ms:?}"
    );
    assert!(ms.iter().any(|m| m.contains("`step(s, e) ... end`")), "{ms:?}");
}

#[test]
fn the_migration_drops_do_from_proof_blocks_and_nowhere_else() {
    let m = migrate::migrate(OLD, &no_types).unwrap();
    assert_eq!(m.text, NEW);
    // Run again, nothing changes.
    let again = migrate::migrate(&m.text, &no_types).unwrap();
    assert_eq!(again.text, NEW);
    assert!(!again.old_surface);
}

#[test]
fn a_generator_keeps_its_do() {
    let src = "component G\n  state done : Boolean := false\n\n  action flip\n    () -> when done == false\n          then do\n                 b <- bernoulli(1 / 2)\n                 done := true\n               end\n          end\n  end\nend\n";
    let r = parse_with_recovery(src);
    assert!(!r.errors.iter().any(|e| e.message.contains("question 9")), "{:?}", r.errors);
}
