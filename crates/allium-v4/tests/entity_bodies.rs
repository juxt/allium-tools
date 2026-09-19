//! Acceptance: the LITERAL tigerbeetle-ledger spec parses with its entity-body attributes present
//! in the AST as observables. Fixture is a verbatim copy of
//! examples/tigerbeetle-ledger/Ledger.allium from the allium-rnd repo.

use allium_v4::ast::{Item, ItemKind};
use allium_v4::parser::parse;

fn observable<'a>(items: &'a [Item], name: &str) -> Option<&'a Item> {
    items.iter().find(|it| it.kind == ItemKind::State && it.name.as_deref() == Some(name))
}

/// An observable keyed by (name, domain) — the overloading key.
fn observable_over<'a>(items: &'a [Item], name: &str, domain: &str) -> Option<&'a Item> {
    items.iter().find(|it| {
        it.kind == ItemKind::State
            && it.name.as_deref() == Some(name)
            && it.params.first().map(String::as_str) == Some(domain)
    })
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

#[test]
fn shared_attribute_names_overload_per_domain() {
    let src = include_str!("fixtures/Ledger.allium");
    let r = parse(src);
    let d = r.module.decls.iter().find(|d| d.name == "Ledger").expect("Ledger component");

    // id, ledger and flags are declared on BOTH Account and Transfer; all six must survive as
    // distinct observables keyed by (name, domain), with their declared types.
    for (name, dom, ty_contains) in [
        ("id", "Account", "Id"),
        ("id", "Transfer", "Id"),
        ("ledger", "Account", "LedgerId"),
        ("ledger", "Transfer", "LedgerId"),
        ("flags", "Account", "DebitsMustNotExceedCredits"),
        ("flags", "Transfer", "Pending"),
    ] {
        let it = observable_over(&d.items, name, dom)
            .unwrap_or_else(|| panic!("missing overloaded observable `{name}({dom})`"));
        assert!(
            it.body.unwrap().slice(src).contains(ty_contains),
            "{name}({dom}) type should mention `{ty_contains}`, got `{}`",
            it.body.unwrap().slice(src).trim()
        );
    }

    // And they are genuinely distinct items (six, not overwritten down to three).
    let count = |n: &str| d.items.iter().filter(|it| it.kind == ItemKind::State && it.name.as_deref() == Some(n)).count();
    assert_eq!(count("id"), 2, "id should exist for both entities");
    assert_eq!(count("ledger"), 2, "ledger should exist for both entities");
    assert_eq!(count("flags"), 2, "flags should exist for both entities");
}
