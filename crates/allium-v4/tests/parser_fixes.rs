//! Part A acceptance: bare `f(x) means …` helpers parse, inline-enum/set tags are in scope,
//! and `sum(…)` parses — so the literal Ledger.allium runs clean through analyse().
use allium_v4::ast::ItemKind;

#[test]
fn literal_ledger_no_undeclared_or_parse_diagnostics() {
    let src = include_str!("fixtures/Ledger.allium");
    let a = allium_v4::analyse(src);
    let bad: Vec<&str> = a
        .diagnostics
        .iter()
        .filter(|d| d.message.contains("not a declared name") || d.message.contains("does not parse"))
        .map(|d| d.message.as_str())
        .collect();
    assert!(bad.is_empty(), "unexpected undeclared/parse diagnostics: {bad:#?}");
}

#[test]
fn bare_means_helper_parses_and_resolves() {
    let src = "-- allium: 4\ncomponent C\n  entity T\n  observable state amt(T) : Number\n  ok(t : T) means amt(t) > 0\n  invariant i means every t : T :: ok(t)\nend\n";
    let r = allium_v4::parser::parse(src);
    let d = &r.module.decls[0];
    let helper = d.items.iter().find(|it| it.kind == ItemKind::Given && it.name.as_deref() == Some("ok"));
    assert!(helper.is_some(), "bare `ok(t) means …` should parse as a Given");
    // amt's type must not have swallowed the helper.
    let amt = d.items.iter().find(|it| it.name.as_deref() == Some("amt")).unwrap();
    assert_eq!(amt.body.unwrap().slice(src).trim(), "Number");
    // and the reference resolves (no undeclared-name diagnostic).
    let a = allium_v4::analyse(src);
    assert!(!a.diagnostics.iter().any(|x| x.message.contains("`ok` is not a declared")));
}

#[test]
fn single_tag_set_enum_is_in_scope() {
    // `set { Pending }` (no pipe) still registers `Pending` as a tag usable in membership tests.
    let src = "-- allium: 4\ncomponent C\n  entity T\n  observable state flags(T) : set { Pending }\n  invariant i means every t : T :: Pending in flags(t)\nend\n";
    let a = allium_v4::analyse(src);
    assert!(!a.diagnostics.iter().any(|d| d.message.contains("`Pending` is not a declared")),
        "single-tag set enum member should resolve: {:#?}",
        a.diagnostics.iter().map(|d| &d.message).collect::<Vec<_>>());
}

#[test]
fn parenthesised_sum_parses() {
    let (e, diags) = allium_v4::expr::parse_predicate("sum(a : Account :: bal(a)) <> total");
    assert!(diags.is_empty(), "sum(...) should parse: {diags:?}");
    assert!(format!("{e:?}").contains("Sum"), "should be a Sum aggregate, got {e:?}");
}

#[test]
fn prevent_is_parsed_without_clashing_with_the_fault() {
    let src = "-- allium: 4\ncomponent C\n  entity T\n  observable state bad(T) : bool\n  fault f(t : T) means bad(t)\n  prevent f\nend\n";
    let r = allium_v4::parser::parse(src);
    let d = &r.module.decls[0];
    let prev = d.items.iter().find(|it| it.kind == ItemKind::Prevent).expect("prevent item");
    assert_eq!(prev.witnesses, vec!["f".to_string()]);
    let a = allium_v4::analyse(src);
    assert!(!a.diagnostics.iter().any(|x| x.message.contains("more than once")), "prevent must not clash with fault name");
}
