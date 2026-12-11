//! Shared by the elaborator's tests: the target spec composed with the library files.
#![allow(dead_code)]

use allium_elab::compose::{compose, Composition, LibraryFile};

pub const TARGET: &str =
    include_str!("../../../allium-surface/tests/fixtures/PaymentIntakeOnLibrary.allium");
pub const LOG: &str = include_str!("../../../allium-surface/tests/fixtures/library/log.allium");
pub const STORE: &str = include_str!("../../../allium-surface/tests/fixtures/library/store.allium");
pub const PROOFS: &str = include_str!("../fixtures/PaymentIntakeOnLibrary.proofs");
pub const ACKED_PROOFS: &str = include_str!("../fixtures/PaymentIntakeOnLibrary.acked.proofs");

pub fn libs() -> Vec<LibraryFile> {
    vec![
        LibraryFile {
            path: "log.allium".into(),
            spec: allium_surface::parse(LOG).unwrap(),
        },
        LibraryFile {
            path: "store.allium".into(),
            spec: allium_surface::parse(STORE).unwrap(),
        },
    ]
}

/// Every design of `src`, composed with the library.
pub fn designs(src: &str) -> Result<Vec<Composition>, Vec<String>> {
    let spec = allium_surface::parse(src)
        .map_err(|es| es.iter().map(|e| e.to_string()).collect::<Vec<_>>())?;
    compose(&spec, &libs()).map_err(|es| es.iter().map(|e| e.to_string()).collect())
}

/// The design with `db` bound to `store`.
pub fn design(src: &str, store: &str) -> Composition {
    designs(src)
        .unwrap_or_else(|e| panic!("composition failed:\n{}", e.join("\n")))
        .into_iter()
        .find(|c| c.choice.iter().any(|(_, p)| p == store))
        .unwrap_or_else(|| panic!("no design with {store}"))
}

pub fn elaborate(src: &str, store: &str) -> allium_elab::Elaborated {
    allium_elab::elaborate_composition(&design(src, store)).unwrap_or_else(|errs| {
        let lines: Vec<String> = errs
            .iter()
            .map(|e| format!("{e} {}", e.internal.clone().unwrap_or_default()))
            .collect();
        panic!("elaboration failed:\n{}", lines.join("\n"))
    })
}

/// The errors of composing `src`, or else of elaborating its first design.
pub fn errors(src: &str) -> Vec<String> {
    let cs = match designs(src) {
        Ok(cs) => cs,
        Err(e) => return e,
    };
    match allium_elab::elaborate_composition(&cs[0]) {
        Ok(_) => panic!("expected elaboration to fail"),
        Err(errs) => errs.iter().map(|e| e.to_string()).collect(),
    }
}

/// `src` with `from` replaced by `to`, which must occur exactly once.
pub fn variant(src: &str, from: &str, to: &str) -> String {
    assert_eq!(src.matches(from).count(), 1, "not exactly once: {from}");
    src.replacen(from, to, 1)
}

/// The 1-based line of the first line containing `needle`.
pub fn line_of(src: &str, needle: &str) -> usize {
    src.lines()
        .position(|l| l.contains(needle))
        .unwrap_or_else(|| panic!("no line with {needle}"))
        + 1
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
