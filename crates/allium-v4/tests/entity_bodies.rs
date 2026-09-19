//! Acceptance: the LITERAL tigerbeetle-ledger spec parses with its entity-body attributes present
//! in the AST as observables. Fixture is a verbatim copy of
//! examples/tigerbeetle-ledger/Ledger.allium from the allium-rnd repo.

use allium_v4::ast::{Item, ItemKind};
use allium_v4::parser::parse;

fn observable<'a>(items: &'a [Item], name: &str) -> Option<&'a Item> {
    items.iter().find(|it| it.kind == ItemKind::State && it.name.as_deref() == Some(name))
}

#[test]
fn literal_ledger_entity_attributes_are_observables() {
    let src = include_str!("fixtures/Ledger.allium");
    let r = parse(src);
    let d = r.module.decls.iter().find(|d| d.name == "Ledger").expect("Ledger component");

    // Account's attributes, present as observables f(Account) : T.
    for (n, ty) in [
        ("debits_posted", "Nat"),
        ("credits_posted", "Nat"),
        ("debits_pending", "Nat"),
        ("credits_pending", "Nat"),
    ] {
        let it = observable(&d.items, n).unwrap_or_else(|| panic!("Account attribute `{n}` missing from AST"));
        assert_eq!(it.params, vec!["Account".to_string()], "{n} ranges over Account");
        assert_eq!(it.body.unwrap().slice(src).trim(), ty, "{n} type");
    }

    // The set-enum attribute survives whole.
    let flags = observable(&d.items, "flags").expect("flags observable");
    assert!(flags.body.unwrap().slice(src).contains("DebitsMustNotExceedCredits"), "flags set-enum retained");

    // Transfer's attributes, including entity-typed and the amount.
    let da = observable(&d.items, "debit_account").expect("debit_account observable");
    assert_eq!(da.params, vec!["Transfer".to_string()]);
    assert_eq!(da.body.unwrap().slice(src).trim(), "Account");
    assert_eq!(observable(&d.items, "amount").unwrap().body.unwrap().slice(src).trim(), "Nat");
}
