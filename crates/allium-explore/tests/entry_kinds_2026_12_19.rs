//! How each verdict entered (allium-rnd night plan item 22): checked by the proof kernel,
//! assumed (a proof resting on something weaker), or trusted (taken without the kernel: the
//! search, a computed probability, a proof search taken from the failed-proofs file). A run is
//! clean when nothing in it was trusted, and the report says so.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use allium_kernel::Admission;
use std::path::Path;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

/// A world with a partner for each account, mutual by a named assumption, and a component whose
/// guarantee is that relation.
const PARTNERS: &str = "@[check fast := 3]
entity Account
given partner(a : Account) : Account
assume partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)

component Pairs(limit : Natural)
  state n : Natural := 0

  action tick
    () -> when n < limit
          then n := n + 1
          end
  end

  guarantee mutual : Account |> all(a -> partner(partner(a)) == a)
end

component System(limit : Natural)
  pairs = Pairs(limit := limit)
end

@[check fast := 2]
def production = System(limit := 1)
";

fn run(src: &str) -> Ledger {
    let libraries = ["log"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let opts = Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, libraries, ..Options::default() };
    let req = Request { scope: Some("fast".into()), ..Request::default() };
    run_with(src, &opts, &req).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}:\n{}", l.human()));
    e.cells[0].clone()
}

fn summary(l: &Ledger) -> String {
    let h = l.human();
    h[h.find("== summary ==").unwrap()..h.find("== full detail ==").unwrap()].to_string()
}

/// A proof the kernel checked, with nothing searched beside it: checked, and the run is clean.
#[test]
fn a_run_of_proofs_alone_is_clean() {
    let defined = PARTNERS
        .replace("given partner(a : Account) : Account\n", "def partner(a : Account) : Account = a\n")
        .replace("assume partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)\n", "");
    assert_ne!(defined, PARTNERS);
    let l = run(&defined);
    let v = verdict(&l, "mutual");
    assert!(matches!(v.word, Word::Holds | Word::ProvedComputed), "{}", l.human());
    assert_eq!(v.entered, Some(Admission::Checked));
    assert!(l.clean(), "{:?}", l.trusted);
    let s = summary(&l);
    assert!(s.contains("how the verdicts entered: 1 checked by the proof kernel, 0 assumed (a proof resting on something weaker), 0 trusted (taken without the proof kernel)"), "{s}");
    assert!(s.contains("clean: nothing in this run was taken without the proof kernel"), "{s}");
    assert!(l.json().contains("\"clean\": true"), "{}", l.json());
}

/// A proof resting on a named assumption entered as assumed; the run is still clean.
#[test]
fn a_proof_resting_on_an_assumption_is_assumed() {
    let l = run(PARTNERS);
    let v = verdict(&l, "mutual");
    assert_eq!(v.word, Word::HoldsAssuming, "{}", l.human());
    assert_eq!(v.entered, Some(Admission::Assumed));
    assert!(l.clean(), "{:?}", l.trusted);
    assert!(summary(&l).contains("0 checked by the proof kernel, 1 assumed"), "{}", summary(&l));
}

/// A verdict of the search was not checked by the kernel: trusted, named in the report, and the
/// run is not clean. The verdict words are as before.
#[test]
fn a_verdict_of_the_search_is_trusted_and_the_run_is_not_clean() {
    let without = PARTNERS.replace("assume partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)\n", "");
    let l = run(&without);
    let v = verdict(&l, "mutual");
    assert_eq!(v.word, Word::Fails, "{}", l.human());
    match &v.entered {
        Some(Admission::Trusted(by)) => assert_eq!(by.why(), "the search, this run"),
        other => panic!("{other:?}"),
    }
    assert!(!l.clean());
    let s = summary(&l);
    assert!(s.contains("not clean: taken without the proof kernel:\n- the search, this run: `"), "{s}");
    assert!(s.contains("mutual`"), "{s}");
    assert!(l.json().contains("\"clean\": false") && l.json().contains("\"entered\": \"trusted\""), "{}", l.json());
}

/// A run that reaches no verdict is not called clean: there is nothing to call clean.
#[test]
fn a_run_with_no_verdict_is_not_called_clean() {
    // A spec that claims nothing: the run reaches no verdict.
    let none = PARTNERS.replace("  guarantee mutual : Account |> all(a -> partner(partner(a)) == a)\n", "");
    assert_ne!(none, PARTNERS);
    let l = run(&none);
    if l.entries.iter().flat_map(|e| &e.cells).all(|v| v.entered.is_none()) {
        let s = summary(&l);
        assert!(s.contains("how the verdicts entered: no verdict was reached"), "{s}");
        assert!(!s.contains("clean: nothing"), "{s}");
        assert!(l.json().contains("\"clean\": null"), "{}", l.json());
    } else {
        panic!("expected no verdict:\n{}", l.human());
    }
}
