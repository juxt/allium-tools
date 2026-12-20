//! A second re-check path (night plan item 25): checked declarations exported to Lean 4 and
//! checked again by Lean's kernel, which knows nothing of Allium's. Skipped, saying so, where no
//! `lean` is installed.

use allium_kernel::lean::{export, lean_name};
use allium_kernel::{Environment, Name};

const STD: &str = include_str!("std.kf");

/// Run Lean on `text`; `None` where Lean is not installed.
pub fn lean_check(text: &str, tag: &str) -> Option<Result<(), String>> {
    let dir = std::env::temp_dir().join(format!("allium-lean-export-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).ok()?;
    let file = dir.join("Export.lean");
    std::fs::write(&file, text).ok()?;
    let out = std::process::Command::new("lean").arg(&file).output().ok()?;
    let _ = std::fs::remove_dir_all(&dir);
    Some(if out.status.success() { Ok(()) } else { Err(format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))) })
}

#[test]
fn names_lean_cannot_read_bare_are_quoted_part_by_part() {
    assert_eq!(lean_name(&Name::new("Eq.refl")), "Eq.refl");
    assert_eq!(lean_name(&Name::new("PaymentIntake.receive [none].after")), "PaymentIntake.«receive [none]».after");
    assert_eq!(lean_name(&Name::new("a.end")), "a.«end»");
    assert_eq!(lean_name(&Name::new("ledger-db.x")), "«ledger-db».x");
}

#[test]
fn the_standard_library_s_proofs_check_again_in_lean() {
    let mut env = Environment::new();
    env.add_source(STD).unwrap();
    let text = export(&env, &[Name::new("two_plus_two"), Name::new("two_times_two"), Name::new("Eq.trans"), Name::new("False.elim")]).unwrap();
    // Lean's own `Nat` is used, not declared again; `Eq` is declared under `Allium.`.
    assert!(!text.contains("inductive Allium.Nat ") && text.contains("inductive Allium.Eq "), "{text}");
    match lean_check(&text, "std") {
        None => eprintln!("lean is not installed: the export was not checked again"),
        Some(r) => r.unwrap_or_else(|e| panic!("{e}\n--- export ---\n{text}")),
    }
}

/// A wrong proof never reaches Lean from Allium's kernel; written into the export by hand, Lean
/// refuses it too: the second path checks, it does not trust.
#[test]
fn lean_refuses_a_wrong_proof_written_into_the_export() {
    let mut env = Environment::new();
    env.add_source(STD).unwrap();
    let text = export(&env, &[Name::new("two_plus_two")]).unwrap();
    let wrong: String = text
        .lines()
        .map(|l| if l.starts_with("@[reducible] noncomputable def Allium.two_plus_two") { l.replace("@Allium.four) :=", "@Allium.three) :=") } else { l.to_string() })
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(wrong, text, "{text}");
    if let Some(r) = lean_check(&wrong, "wrong") {
        assert!(r.is_err(), "Lean accepted a wrong proof:\n{wrong}");
    }
}
