//! Shared by the elaborator's tests.
#![allow(dead_code)]

pub const FIXTURE: &str = include_str!("../../../allium-surface/tests/fixtures/PaymentIntake.allium");
pub const DURABLE: &str = include_str!("../fixtures/PaymentIntakeDurable.allium");
pub const DURABLE_PROOFS: &str = include_str!("../fixtures/PaymentIntakeDurable.proofs");
pub const ACKED_PROOFS: &str = include_str!("../fixtures/PaymentIntake.acked.proofs");

pub fn elaborate(src: &str) -> allium_elab::Elaborated {
    allium_elab::elaborate_source(src).unwrap_or_else(|errs| {
        let lines: Vec<String> = errs
            .iter()
            .map(|e| format!("{e} {}", e.internal.clone().unwrap_or_default()))
            .collect();
        panic!("elaboration failed:\n{}", lines.join("\n"))
    })
}

pub fn errors(src: &str) -> Vec<String> {
    match allium_elab::elaborate_source(src) {
        Ok(_) => panic!("expected elaboration to fail"),
        Err(errs) => errs.iter().map(|e| e.to_string()).collect(),
    }
}

/// `src` with `from` replaced by `to`, which must occur exactly once.
pub fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

/// Atoms in kernel-format or proof-file source: comments dropped, each quoted string one atom.
pub fn atoms(src: &str) -> usize {
    let mut out = String::new();
    let mut in_str = false;
    for line in src.lines() {
        for c in line.chars() {
            if in_str {
                if c == '"' {
                    in_str = false;
                }
                continue;
            }
            match c {
                ';' => break,
                '"' => {
                    in_str = true;
                    out.push_str(" STRING ");
                }
                _ => out.push(c),
            }
        }
        out.push('\n');
    }
    out.split(|c: char| c.is_whitespace() || c == '(' || c == ')')
        .filter(|a| !a.is_empty())
        .count()
}
