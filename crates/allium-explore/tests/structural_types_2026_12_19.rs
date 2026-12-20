//! Structural matching of plain data types (night plan item 34; decided 2026-12-19, C9,
//! provisional and reversible): the same plain data type from two libraries is one type, case for
//! case and field for field; each place this is relied on is recorded, and the switch
//! (`--nominal-data-types`) turns it off, giving back the error it replaced.

use allium_explore::imports::with_nominal_data_types;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const A: &str = "library a

type Answer = paid(n : Natural) | refused(n : Natural)

component Sender(out : Outgoing(Answer))
  state sent : Natural := 0

  action send
    () -> when sent < 1
          then out.send(paid(1))
               sent := sent + 1
          end
  end
end
";

const B: &str = "library b

type Answer = paid(n : Natural) | refused(n : Natural)

component Receiver(inbox : Incoming(Answer))
  state got : Natural := 0

  on inbox.receive
    _ -> got := got + 1
  end
end
";

const SPEC: &str = "import a refer [Answer, Sender]
import b refer [Answer, Receiver]

component Bank
  q = queue(Answer, capacity := unbounded)
  s = Sender(out := q)
  r = Receiver(inbox := q)
end

def production = Bank
";

fn loaded(b: &str) -> Loaded {
    let lib = |name: &str, text: &str| LoadedLibrary { name: name.into(), version: 1, uses: Vec::new(), file: PathBuf::from(format!("{name}/{name}.allium")), text: text.into() };
    Loaded { project: PathBuf::from("."), direct: vec!["a".into(), "b".into()], libraries: vec![lib("a", A), lib("b", b)] }
}

fn run(b: &str) -> Result<allium_explore::ledger::Ledger, Vec<String>> {
    run_with(SPEC, &Options { imports: Some(loaded(b)), ..Options::default() }, &Request::default())
}

#[test]
fn the_same_plain_data_type_from_two_libraries_is_one_type_and_says_so() {
    let l = run(B).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.findings.iter().any(|f| f.contains("`Answer` from `a` and from `b` read as one type: the same plain data, case for case and field for field")), "{:?}", l.findings);
}

#[test]
fn with_the_switch_off_the_match_is_the_error_it_replaced() {
    let e = with_nominal_data_types(|| run(B)).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice: from `a`"), "{e}");
}

#[test]
fn types_that_differ_are_never_matched() {
    let more = B.replace("type Answer = paid(n : Natural) | refused(n : Natural)", "type Answer = paid(n : Natural) | refused(n : Natural) | timed-out(n : Natural)");
    assert_ne!(more, B);
    let e = run(&more).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice"), "{e}");
    let field = B.replace("refused(n : Natural)", "refused(m : Natural)");
    let e = run(&field).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice"), "{e}");
}
