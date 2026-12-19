//! Scopes as values, one cell from the command line, and types built by filtering (decisions of
//! 2026-12-11), on the payment intake (allium-rnd frontier/showcase/allium/PaymentIntakeOnLibrary.
//! allium; the fixture's header lists what it changes).

use allium_elab::compose::{compose, LibraryFile};
use allium_explore::exec::{Data, Machine};
use allium_explore::instance::{instances, Scope};
use allium_explore::ledger::{run_with, Ledger, LibrarySource, Options, Overrides, Request, Word};
use allium_explore::model::Model;
use allium_explore::scopes::{check_types, evaluate, resolve, ScopeValue};
use std::collections::BTreeMap;
use std::path::Path;

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-11");

/// More scopes, composed from the spec's own.
const MORE: &str = "
def deep        = quick |> deeper(20) |> with-size(IdempotencyKey, 2)
def shallower   = quick |> deeper(5)
def misspelt    = scope(sizes := { Transfr: 1 }, depth := 3)
def closed      = scope(sizes := { Answer: 2 }, depth := 3)
def none-at-all = scope(sizes := { Transfer: 0 }, depth := 3)
def shared-keys = scope(sizes := { Transfer: 2, IdempotencyKey: 1 }, depth := 3)
def one-account = scope(sizes := { Account: 1 }, depth := 3)
";

fn spec_text(extra: &str) -> String {
    let s: String = SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n");
    format!("{s}\n{extra}")
}

fn library_sources() -> Vec<LibrarySource> {
    ["log", "kafka-3-7-1", "store"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect()
}

/// The first design's model, as the explorer reads it.
fn model(src: &str) -> Model {
    let libs: Vec<LibraryFile> = library_sources().into_iter().map(|l| LibraryFile { path: l.name, spec: allium_surface::parse(&l.text).unwrap() }).collect();
    let spec = allium_surface::parse(src).unwrap();
    let ds = compose(&spec, &libs).unwrap_or_else(|e| panic!("{e:?}"));
    let e = allium_elab::elaborate_composition(&ds[0]).unwrap_or_else(|e| panic!("{e:?}"));
    Model::new(&e).unwrap()
}

fn sizes(xs: &[(&str, u32)]) -> BTreeMap<String, u32> {
    xs.iter().map(|(t, n)| (t.to_string(), *n)).collect()
}

fn options() -> Options {
    Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries: library_sources(), imports: None, record: None, no_recheck: false, failed_proofs: None }
}

fn run(req: &Request) -> Result<Ledger, Vec<String>> {
    run_with(&spec_text(""), &options(), req)
}

// ---- Scopes as values ---------------------------------------------------------------------------

#[test]
fn the_spec_s_scopes_are_values() {
    let spec = allium_surface::parse(&spec_text(MORE)).unwrap();
    assert_eq!(evaluate(&spec, "quick").unwrap(), ScopeValue { sizes: sizes(&[("Transfer", 1), ("Account", 2)]), depth: 12 });
    assert_eq!(evaluate(&spec, "two-transfers").unwrap(), ScopeValue { sizes: sizes(&[("Transfer", 2), ("Account", 2)]), depth: 9 });
    // Scopes compose with pipes.
    assert_eq!(evaluate(&spec, "deep").unwrap(), ScopeValue { sizes: sizes(&[("Transfer", 1), ("Account", 2), ("IdempotencyKey", 2)]), depth: 20 });
    let e = evaluate(&spec, "shallower").unwrap_err();
    assert!(e.ends_with("in scope `shallower`: `deeper(5)` asks for runs up to 5 steps, which is not deeper than the scope's 12"), "{e}");
    let e = evaluate(&spec, "slow").unwrap_err();
    assert!(e.starts_with("the spec defines no scope `slow`; it defines `quick`, `two-transfers`, `deep`"), "{e}");
}

#[test]
fn a_scope_naming_what_the_spec_does_not_have_is_a_type_error() {
    let src = spec_text(MORE);
    let spec = allium_surface::parse(&src).unwrap();
    let m = model(&src);
    let known: Vec<String> = m.carriers.iter().map(|c| c.name.clone()).collect();
    let check = |name: &str| check_types(&spec, &evaluate(&spec, name).unwrap().sizes, &known, &format!("scope `{name}`")).unwrap_err().join("\n");
    assert_eq!(
        check("misspelt"),
        "scope `misspelt`: `Transfr` is not an open type of the spec (its open types are `source.Record`, `source.Partition`, `source.Consumer`, `Currency`, `Account`, `IdempotencyKey`, `Transfer`)"
    );
    assert_eq!(check("closed"), "scope `closed`: `Answer` is not an open type: its 2 values are fixed by the spec, so a scope cannot size it");
    assert_eq!(check("none-at-all"), "scope `none-at-all`: `Transfer: 0` is a count the spec forbids: every instance holds at least one of each open type");
}

#[test]
fn a_count_the_spec_s_conditions_forbid_is_an_error() {
    let src = spec_text(MORE);
    let m = model(&src);
    let base = Scope::default();
    // No two transfers share a key, so two transfers need two keys.
    let e = resolve(&m, &base, &sizes(&[("Transfer", 2), ("IdempotencyKey", 1)]), 3, "scope `shared-keys`").unwrap_err().join("\n");
    assert!(
        e.starts_with("scope `shared-keys`: `Transfer: 2` is a count the spec forbids within this scope: no instance the spec's conditions admit has it, since the `where` of `key` discards every candidate that would"),
        "{e}"
    );
    // A transfer's credit account differs from its debit account.
    let e = resolve(&m, &base, &sizes(&[("Account", 1)]), 3, "scope `one-account`").unwrap_err().join("\n");
    assert!(e.starts_with("the assumptions cannot all hold together: scope `one-account` admits no instance at all"), "{e}");
    assert!(e.contains("the filter on the type of `to` discards every candidate"), "{e}");
}

#[test]
fn the_types_a_scope_leaves_out_are_derived_from_the_spec() {
    let src = spec_text("");
    let m = model(&src);
    let base = Scope::default();
    // `quick` is the scope of the earlier runs (scope A): every other type at 1.
    let r = resolve(&m, &base, &sizes(&[("Transfer", 1), ("Account", 2)]), 12, "scope `quick`").unwrap();
    assert!(r.derived.is_empty(), "{:?}", r.derived);
    assert_eq!(r.scope.options()[..4], ["--size 1", "--size Account=2", "--size Transfer=1", "--numbers 1"]);
    assert_eq!(r.scope.steps, 12);
    // `two-transfers` needs a key for each transfer.
    let r = resolve(&m, &base, &sizes(&[("Transfer", 2), ("Account", 2)]), 9, "scope `two-transfers`").unwrap();
    assert_eq!(r.derived, ["IdempotencyKey: 2, since with 1 IdempotencyKey the `where` of `key` discards every instance with 2 Transfer"]);
    // With no scope at all, one of each type, two accounts.
    let r = resolve(&m, &base, &BTreeMap::new(), 6, "the derived scope").unwrap();
    assert_eq!(r.derived, ["Account: 2, since with 1 Account the filter on the type of `to` discards every candidate"]);
}

#[test]
fn the_ledger_names_the_scope_on_every_line() {
    let req = Request { scope: Some("quick".into()), overrides: Overrides { steps: Some(3), ..Overrides::default() }, asked: vec!["--scope quick".into(), "--steps 3".into()], ..Request::default() };
    let l = run(&req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(
        l.scope,
        "scope `quick`: every instance up to 1 source.Record, 1 source.Partition, 1 source.Consumer, 1 Currency, 2 Account, 1 IdempotencyKey, 1 Transfer; numbers up to 1; runs up to 3 steps"
    );
    assert_eq!(l.scope_lines[0], "scope `quick` is the spec's `def quick = scope(sizes: { Account: 2, Transfer: 1 }, depth: 12)`");
    assert_eq!(l.asked.as_deref(), Some("--scope quick --steps 3"));
    for e in l.entries.iter().filter(|e| !e.cells.is_empty()) {
        for v in &e.cells {
            if v.word == Word::NoViolationWithin {
                assert!(v.search.contains("(scope `quick`: every instance"), "{}: {}", e.name, v.search);
            }
        }
    }
    let human = l.human();
    assert!(human.contains("  asked for with: `--scope quick --steps 3`, the same as `--size 1 --size Account=2 --size Transfer=1 --numbers 1 --steps 3 --state-cap 200000`"), "{human}");
    // The extension's check states its own sizes.
    assert!(human.contains("checked on VolatileStore's own model alone, within scope `quick` (every instance up to 2 Slot, 2 Value;"), "{human}");
}

#[test]
fn with_no_scope_the_tool_derives_one_and_says_so() {
    let req = Request { derive: true, ..Request::default() };
    let l = run(&req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.scope.starts_with("the derived scope: every instance up to 1 source.Record, 1 source.Partition, 1 source.Consumer, 1 Currency, 2 Account, 1 IdempotencyKey, 1 Transfer; numbers up to 1; runs up to 6 steps"), "{}", l.scope);
    assert_eq!(l.scope_lines[0], "no scope was named, so it is derived from the spec (the spec defines `quick`, `two-transfers`; `--scope NAME` runs one)");
    assert_eq!(
        l.scope_lines[1],
        "derived: 1 of each open type, except Account: 2, since with 1 Account the filter on the type of `to` discards every candidate; numbers up to 1; runs up to 6 steps (the tool's default depth)"
    );
}

// ---- One cell -----------------------------------------------------------------------------------

#[test]
fn one_cell_of_the_design_space() {
    let cell = vec![("ledger-db".to_string(), "VolatileStore".to_string()), ("out".into(), "Outbox".into()), ("ack-point".into(), "on-applied".into())];
    let req = Request {
        scope: Some("quick".into()),
        overrides: Overrides { steps: Some(5), ..Overrides::default() },
        cell: cell.clone(),
        asked: vec!["--scope quick".into(), "--steps 5".into(), "--cell ledger-db=VolatileStore,out=Outbox,ack-point=on-applied".into()],
        ..Request::default()
    };
    let l = run(&req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(l.cells.len(), 1);
    assert_eq!(l.cells[0].values(), ["VolatileStore", "Outbox", "on-applied"]);
    // The verdict is the one the whole design space gives that cell: lockstep fails in 5 steps.
    let lockstep = l.entries.iter().find(|e| e.name == "lockstep").unwrap();
    assert_eq!((lockstep.cells[0].word, lockstep.cells[0].trace.as_ref().map(|t| t.len)), (Word::Fails, Some(5)));
    assert!(l.human().contains("asked for with: `--scope quick --steps 5 --cell ledger-db=VolatileStore,out=Outbox,ack-point=on-applied`"));
    // Every axis is named, with an alternative it has.
    let bad = Request { cell: vec![("ledger-db".into(), "Postgres".into())], ..req.clone() };
    let e = run(&bad).unwrap_err().join("\n");
    assert!(e.contains("--cell: `ledger-db` has no alternative `Postgres` (its alternatives are VolatileStore, DurableStore, TransactionalStore)"), "{e}");
    let part = Request { cell: cell[..2].to_vec(), ..req };
    let e = run(&part).unwrap_err().join("\n");
    assert_eq!(e, "--cell names one cell: give a value for every axis; missing ack-point");
}

// ---- Types built by filtering -------------------------------------------------------------------

/// Every instance within `{ Account: 2 }` (one of everything else): how many, how many candidates
/// the filter discarded, and whether every one keeps the filter's conditions.
fn filtered(src: &str) -> (usize, usize, bool) {
    let m = model(src);
    let mut scope = Scope { default_size: 1, numbers: 1, ..Scope::default() };
    scope.sizes.insert("Account".into(), 2);
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, census) = instances(&m, &mut mach, &scope);
    let at = |name: &str| m.interpreted.iter().position(|a| a.name == name).unwrap();
    let (to, from, ccy) = (at("to"), at("from"), at("ccy"));
    let apply = |f: &Data, x: &Data| -> Data {
        let Data::Fun(pairs) = f else { panic!("{f:?}") };
        pairs.iter().find(|(k, _)| k == x).unwrap().1.clone()
    };
    let keeps = insts.iter().all(|i| {
        let Data::Fun(ts) = &i.values[to] else { panic!() };
        ts.iter().all(|(t, a)| {
            let b = apply(&i.values[from], t);
            *a != b && apply(&i.values[ccy], a) == apply(&i.values[ccy], &b)
        })
    });
    (insts.len(), census.refused.get("to.filter").copied().unwrap_or(0), keeps)
}

#[test]
fn only_values_that_pass_the_filters_are_built() {
    let as_written = filtered(&spec_text(""));
    assert_eq!(as_written, (32, 20, true));
    // Inline only.
    let inline = spec_text("").replacen(
        "  |> filter(same-currency-as(from(t)))\n  |> filter(a -> a != from(t))",
        "  |> filter(a -> ccy(a) == ccy(from(t)) and a != from(t))",
        1,
    );
    assert_ne!(inline, spec_text(""));
    assert_eq!(filtered(&inline), as_written);
    // Named only: a definition whose value is a function, and one given all but the value.
    let named = spec_text("").replacen(
        "  |> filter(a -> a != from(t))",
        "  |> filter(differs-from(from(t)))",
        1,
    ) + "\ndef differs-from(b : Account, a : Account) : Boolean = a != b\n";
    assert_eq!(filtered(&named), as_written);
    // Without the second filter, the explorer also builds transfers to the debited account.
    let open = spec_text("").replacen("\n  |> filter(a -> a != from(t))", "", 1);
    let (n, discarded, keeps) = filtered(&open);
    assert!(n > 32 && discarded < 20 && !keeps, "{n} {discarded} {keeps}");
}

#[test]
fn the_ledger_notes_the_type_built_by_filtering() {
    let req = Request { scope: Some("quick".into()), overrides: Overrides { steps: Some(2), ..Overrides::default() }, ..Request::default() };
    let l = run(&req).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(
        l.filtered,
        ["`to(t : Transfer) : Account |> filter(same-currency-as(from(t))) |> filter(a -> a != from(t))`: the explorer builds only values that pass, as facts about the value the proofs may use (`to.filter`): ccy(to(t)) == ccy(from(t)) and to(t) != from(t); 20 candidates discarded in the instance search of each design"]
    );
    assert!(l.performance[0].contains("(64 interpretations; 20 candidates discarded: 20 by the filter on the type of `to`)"), "{}", l.performance[0]);
}

/// Every instance within `{ Account: 3, Currency: 2 }` (`to`'s filter puts the two accounts of
/// the transfer in one currency; the third may differ) with `extra` (a given `partner(a : Account) : Account`
/// narrowed by a filter) added: how many, and whether `keeps(ccy(a), ccy(partner(a)), a ==
/// partner(a))` holds for every account in every one.
fn partnered(extra: &str, keeps: impl Fn(&Data, &Data, bool) -> bool) -> (usize, bool) {
    let m = model(&spec_text(extra));
    let mut scope = Scope { default_size: 1, numbers: 1, ..Scope::default() };
    scope.sizes.insert("Account".into(), 3);
    scope.sizes.insert("Currency".into(), 2);
    let mut mach = Machine::new(&m.prog, scope.numbers);
    let (insts, _) = instances(&m, &mut mach, &scope);
    let at = |name: &str| m.interpreted.iter().position(|a| a.name == name).unwrap();
    let (partner, ccy) = (at("partner"), at("ccy"));
    let apply = |f: &Data, x: &Data| -> Data {
        let Data::Fun(pairs) = f else { panic!("{f:?}") };
        pairs.iter().find(|(k, _)| k == x).unwrap().1.clone()
    };
    let all = insts.iter().all(|i| {
        let Data::Fun(ps) = &i.values[partner] else { panic!() };
        ps.iter().all(|(a, p)| keeps(&apply(&i.values[ccy], a), &apply(&i.values[ccy], p), a == p))
    });
    (insts.len(), all)
}

/// Why: the definition's binder captured the given's parameter (engine-binders-audit B1), so the
/// filter read `ccy(partner(a)) = ccy(partner(a))` and discarded nothing.
#[test]
fn a_filter_named_by_a_definition_discards_partners_in_another_currency() {
    let same = |c: &Data, d: &Data, _| c == d;
    let (n, keeps) = partnered("given partner(a : Account) : Account\n  |> filter(same-currency-as(a))", same);
    assert!(n > 0 && keeps, "{n} {keeps}");
    // Without the filter, some instance pairs accounts in different currencies.
    let (m, unfiltered) = partnered("given partner(a : Account) : Account", same);
    assert!(m > n && !unfiltered, "{m} {n}");
}

/// Why: the same capture read `partner(a) <> partner(a)`, which no instance satisfies, and the
/// explorer reported that the author's filter discards every candidate.
#[test]
fn a_filter_excluding_the_given_s_parameter_still_admits_instances() {
    let (n, keeps) = partnered("def other-than(b : Account) = a -> a != b\ngiven partner(a : Account) : Account\n  |> filter(other-than(a))", |_, _, same| !same);
    assert!(n > 0 && keeps, "{n} {keeps}");
}
