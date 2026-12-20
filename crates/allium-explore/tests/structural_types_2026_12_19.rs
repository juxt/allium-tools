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
    // A case with another field name (one more case alone fits inside, as below).
    let field = B.replace("refused(n : Natural)", "refused(m : Natural)");
    let e = run(&field).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice"), "{e}");
    // Neither inside the other: each has a case the other lacks.
    let other = B.replace("refused(n : Natural)", "timed-out(n : Natural)");
    let e = run(&other).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice"), "{e}");
}

/// C9's second half: a type with fewer cases fits inside one with more. The spec reads the type
/// with more; a sender of fewer is fine, and the match is recorded.
#[test]
fn fewer_cases_fit_inside_more_when_the_receiver_handles_them_all() {
    let more = B.replace("type Answer = paid(n : Natural) | refused(n : Natural)", "type Answer = paid(n : Natural) | refused(n : Natural) | timed-out(n : Natural)");
    let l = run(&more).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.findings.iter().any(|f| f.contains("`Answer` from `a` fits inside `Answer` from `b`, which also has `timed-out(n : Natural)`")), "{:?}", l.findings);
    let e = with_nominal_data_types(|| run(&more)).map(|_| ()).unwrap_err().join("\n");
    assert!(e.contains("`Answer` is imported twice"), "{e}");
}

/// The other way: a receiver written for fewer cases than its sender sends must handle the rest.
#[test]
fn a_receiver_of_fewer_cases_than_are_sent_is_refused() {
    let sender_more = A.replace("type Answer = paid(n : Natural) | refused(n : Natural)", "type Answer = paid(n : Natural) | refused(n : Natural) | timed-out(n : Natural)");
    let receiver_matches = B.replace("    _ -> got := got + 1\n", "    paid(_)    -> got := got + 1\n    refused(_) -> ()\n");
    assert_ne!(receiver_matches, B);
    let lib = |name: &str, text: &str| LoadedLibrary { name: name.into(), version: 1, uses: Vec::new(), file: PathBuf::from(format!("{name}/{name}.allium")), text: text.into() };
    let loaded = Loaded { project: PathBuf::from("."), direct: vec!["a".into(), "b".into()], libraries: vec![lib("a", &sender_more), lib("b", &receiver_matches)] };
    let r = run_with(SPEC, &Options { imports: Some(loaded), ..Options::default() }, &Request::default());
    let e = r.map(|l| l.human()).unwrap_err().join("\n");
    assert!(e.contains("its arms do not cover `timed-out`"), "{e}");
}

/// C9's warning: a receiver's arm for a case its connected library never sends is never taken.
#[test]
fn an_arm_the_connected_library_never_sends_is_warned_of() {
    let more = B.replace("type Answer = paid(n : Natural) | refused(n : Natural)", "type Answer = paid(n : Natural) | refused(n : Natural) | timed-out(n : Natural)")
        .replace("    _ -> got := got + 1\n", "    paid(_)      -> got := got + 1\n    refused(_)   -> ()\n    timed-out(_) -> ()\n");
    let l = run(&more).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert!(l.findings.iter().any(|f| f.contains("`Receiver`'s arm `timed-out` of `on inbox.receive` is never taken: only `s` (library `a`")), "{:?}", l.findings);
    assert!(!l.findings.iter().any(|f| f.contains("arm `refused`")), "{:?}", l.findings);
}
