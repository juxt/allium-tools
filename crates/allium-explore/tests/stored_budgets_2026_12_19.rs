//! Every stored result states its budgets and caps (night plan item 40, H9, decided 2026-12-19):
//! the report and its JSON say what the search was capped at and what budgets each proof search
//! ran with, so a result found within a budget never reads as full coverage.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, LibrarySource, Options, Request};
use std::path::Path;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

const SPEC: &str = "@[check fast := 3]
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
  guarantee bounded : n <= limit
end

component System(limit : Natural)
  pairs = Pairs(limit := limit)
end

@[check fast := 2]
def production = System(limit := 1)
";

#[test]
fn the_report_states_its_budgets_and_caps() {
    let libraries = ["log"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let scope = Scope { memory_budget: 512 << 20, time_cap: std::time::Duration::from_secs(77), ..Scope::default() };
    let opts = Options { scope, libraries, ..Options::default() };
    let l = run_with(SPEC, &opts, &Request { scope: Some("fast".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let h = l.human();
    assert!(h.contains("  within: the search: a memory budget of 512 MiB for each exploration and a time budget of 77 s for the whole search"), "{h}");
    assert!(l.budgets.iter().any(|b| b.starts_with("proof search: depth ") && b.contains(" goals, ") && b.contains(" costly moves")), "{:?}", l.budgets);
    assert!(l.json().contains("\"budgets_and_caps\": ["), "{}", l.json());
}
