//! The forms of 2026-12-14 (the close read and the reference rewrite of race-gallery specimen
//! 04): scopes as attributes, pattern guards, and the withdrawal of `deploy` and `emitted(...)`.

use allium_surface::ast::{ExprKind, Item, Member};
use allium_surface::print;

/// Read in the surface of 2026-12-18, the one these specs are written in: commas between effects
/// and guard conditions, `asserts` (withdrawn since, night plan item 6).
fn dated<R>(f: impl FnOnce() -> R) -> R {
    allium_surface::parser::reading_surface_of(allium_surface::parser::COMMA_SURFACE, f)
}

fn parse(src: &str) -> Result<allium_surface::ast::Spec, Vec<allium_surface::ParseError>> {
    dated(|| allium_surface::parse(src))
}

fn parse_with_recovery(src: &str) -> allium_surface::Parsed {
    dated(|| allium_surface::parse_with_recovery(src))
}

const SPECIMEN_04: &str = include_str!("../../allium-explore/tests/fixtures/as-written-2026-12-14/04-timeout-late-reply.allium");

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

#[test]
fn specimen_04_parses_as_written_and_prints_back_to_the_same_tree() {
    let spec = parse(SPECIMEN_04).unwrap_or_else(|e| panic!("{}", e.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("\n")));
    let again = parse(&print(&spec)).unwrap_or_else(|e| panic!("{}\n{}", e.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("\n"), print(&spec)));
    assert_eq!(spec, again);
}

#[test]
fn an_attribute_belongs_to_the_declaration_after_it() {
    let spec = parse(SPECIMEN_04).unwrap();
    let attrs: Vec<(String, String)> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Attribute(a) => Some((a.target.text.clone(), a.args.iter().map(|x| format!("{}: {}", x.label.clone().unwrap_or_default(), allium_surface::printer::expr(&x.value))).collect::<Vec<_>>().join(", "))),
            _ => None,
        })
        .collect();
    assert_eq!(
        attrs,
        [
            ("Money".to_string(), "fast: 2, thorough: 2".to_string()),
            ("Account".into(), "fast: 2, thorough: 2".into()),
            ("Payment".into(), "fast: 1, thorough: 2".into()),
            ("production".into(), "fast: 12, thorough: 24".into()),
            // Added in the tool's copy only (2026-12-15), to run `thorough` within a budget.
            ("production".into(), "thorough: 1".into()),
        ]
    );
}

#[test]
fn several_attributes_belong_to_the_one_declaration_after_them_in_order() {
    let spec = parse("@[check fast := 1]
@[budget fast := { requests.lose: 2 }]
def d = 1
").unwrap();
    let attrs: Vec<(String, String)> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Attribute(a) => Some((a.name.text.clone(), a.target.text.clone())),
            _ => None,
        })
        .collect();
    assert_eq!(attrs, [("check".to_string(), "d".to_string()), ("budget".into(), "d".into())]);
    assert_eq!(spec, parse(&print(&spec)).unwrap());
    // Nothing after the second: each is reported.
    assert_eq!(
        errors("type T\n@[check fast := 1]\n@[budget fast := 1]\n"),
        ["2:1: `@[check ...]` belongs to the declaration that follows it; none follows", "3:1: `@[budget ...]` belongs to the declaration that follows it; none follows"]
    );
}

#[test]
fn an_attribute_with_nothing_after_it_is_an_error() {
    assert_eq!(errors("type T\n@[check fast := 1]\n"), ["2:1: `@[check ...]` belongs to the declaration that follows it; none follows"]);
}

#[test]
fn a_pattern_guard_binds_for_the_rest_of_the_action() {
    let src = "component C(window : Natural)\n  state recorded-at(k : K) : Natural? := none\n  action forget\n    k -> when recorded-at(k) |> any(t -> t >= window)\n         then recorded-at(k) := none\n         end\n  end\nend\n";
    let spec = parse(src).unwrap();
    let Item::Component(c) = &spec.items[0] else { panic!() };
    let a = c.members.iter().find_map(|m| match m { Member::Action(a) => Some(a), _ => None }).unwrap();
    assert!(matches!(&a.guard[0].kind, ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "$bind-guard") && args.len() == 2));
    // It prints as written (core forms Q9: a maybe is a collection of at most one).
    assert!(print(&spec).contains("k -> when recorded-at(k) |> any(t -> t >= window)"), "{}", print(&spec));
}

#[test]
fn deploy_is_withdrawn_in_favour_of_a_definition() {
    let errs = errors("component C\nend\n\ndeploy\n  c = C\nend\n");
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].starts_with("4:1: `deploy` is withdrawn (decided 2026-12-14)"), "{errs:?}");
    assert!(errs[0].contains("def production = PaymentSystem("), "{errs:?}");
    // A file of an older surface still reads it.
    assert!(errors("component C\nend\n\ndeploy\n  c = C\nend\n-- (surface: 2026-12-13)\n").is_empty());
}

#[test]
fn emitted_is_withdrawn_in_favour_of_published_views() {
    let src = "contract K(out : AppendLog(T))\n  guarantee g : emitted(out) |> all-equal\nend\n";
    let errs = errors(src);
    assert_eq!(errs.len(), 1, "{errs:?}");
    assert!(errs[0].contains("`emitted(...)` is withdrawn") && errs[0].contains("postings.appended"), "{errs:?}");
    assert!(errors(&format!("{src}-- (surface: 2026-12-13)\n")).is_empty());
}
