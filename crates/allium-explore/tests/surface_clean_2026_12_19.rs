//! The surface clean-up of night plan item 6, end to end: the new forms run as the old ones did,
//! and the tool's messages from the cold review of 2026-12-18 (R11 unused givens and assumptions,
//! H6 the owner of each mapped view, H8 how many run pairs met a premise, Q11 a pattern function
//! naming the case it leaves out).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Options, Request};
use allium_pkg::formats::LibraryManifest;
use allium_pkg::{Loaded, LoadedLibrary};
use std::path::PathBuf;

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18");

fn loaded(edit: &dyn Fn(&str, String) -> String) -> Loaded {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let file = d.join(format!("{name}.allium"));
        let text = edit(&name, std::fs::read_to_string(&file).unwrap());
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Loaded { project: PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

fn same(_: &str, t: String) -> String {
    t
}

fn run_in(src: &str, edit: &dyn Fn(&str, String) -> String, steps: u32) -> Result<String, String> {
    let options = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, imports: Some(loaded(edit)), ..Options::default() };
    let req = Request { overrides: allium_explore::ledger::Overrides { steps: Some(steps), numbers: Some(4), ..Default::default() }, asked: vec![format!("--steps {steps}"), "--numbers 4".into()], ..Request::default() };
    run_with(src, &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

fn ledger(src: &str, steps: u32) -> String {
    run_in(src, &same, steps).unwrap_or_else(|e| panic!("{e}"))
}

fn errors(src: &str, edit: &dyn Fn(&str, String) -> String) -> String {
    match run_in(src, edit, 4) {
        Ok(l) => panic!("expected errors, got a ledger:\n{l}"),
        Err(e) => e,
    }
}

/// The summary line of a claim, its words single-spaced.
fn verdict(l: &str, claim: &str) -> String {
    let summary = l.split("the whole run rests on:").next().unwrap();
    summary.lines().find(|x| x.split_whitespace().next() == Some(claim)).unwrap_or_else(|| panic!("no `{claim}` in\n{l}")).split_whitespace().collect::<Vec<_>>().join(" ")
}


/// A spec in the current surface: effects by line, `and` in guards, `assume`, `iter`.
const CURRENT: &str = "entity Account
given partner(a : Account) : Account
assume partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)

component Pairs(limit : Natural)
  state n : Natural := 0
  state marked(a : Account) : Boolean := false

  action tick
    () -> when n < limit and n >= 0
          then n := n + 1
               Account |> iter(a -> marked(a) := true)
          end
  end

  guarantee mutual : Account |> all(a -> partner(partner(a)) == a)
  guarantee bounded : n <= limit
end

component System(limit : Natural)
  pairs = Pairs(limit := limit)
end

def production = System(limit := 2)

-- (surface: 2026-12-19)
";

/// The current forms run, with the verdicts the old ones gave.
#[test]
fn a_spec_in_the_current_surface_runs_as_the_old_forms_did() {
    let new = ledger(CURRENT, 4);
    let old = ledger(&CURRENT
        .replace("when n < limit and n >= 0", "when n < limit, n >= 0")
        .replace("then n := n + 1\n               Account", "then n := n + 1,\n               Account")
        .replace("|> iter(", "|> all(")
        .replace("assume partners", "asserts partners")
        .replace("-- (surface: 2026-12-19)", "-- (surface: 2026-12-18)"), 4);
    for c in ["pairs.mutual", "pairs.bounded"] {
        assert_eq!(verdict(&new, c), verdict(&old, c), "{new}");
    }
}

const SPEC_04: &str = include_str!("fixtures/2026-12-17/04-queues-core.allium");
const QUEUES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18-queues");

fn ledger_04(steps: u32) -> String {
    run_04(SPEC_04, steps).unwrap_or_else(|e| panic!("{e}"))
}

fn run_04(src: &str, steps: u32) -> Result<String, String> {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(QUEUES).unwrap() {
        let d = entry.unwrap().path();
        let name = d.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(d.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap();
        let file = d.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    let imports = Loaded { project: PathBuf::from(QUEUES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries };
    let mut scope = Scope { state_cap: 5_000_000, ..Scope::default() };
    scope.jobs = Some(4);
    let options = Options { scope, imports: Some(imports), no_recheck: true, ..Options::default() };
    let req = Request { scope: Some("fast".into()), overrides: allium_explore::ledger::Overrides { steps: Some(steps), ..Default::default() }, asked: vec![format!("--steps {steps}")], ..Request::default() };
    run_with(src, &options, &req).map(|l| l.human()).map_err(|e| e.join("\n"))
}

/// Specimen 04 at five steps: the tool's messages from the cold review.
#[test]
fn the_tool_says_what_is_unread_whose_view_and_how_many_pairs_met_a_premise() {
    let l = ledger_04(5);
    // R11: `minor-digits` is declared and nothing reads it.
    assert!(l.contains("given `minor-digits` is declared and read by nothing"), "{l}");
    // H6: each mapped view, with whose events it holds, beside the contract's claims.
    assert!(l.contains("view: `sent` is `requests.sent`, the events of `desk` (as `PaymentDesk` satisfies `Desk`)"), "{l}");
    assert!(l.contains("view: `arrived` is `requests.received`, the events of `server`"), "{l}");
    // H8: how many pairs met `idempotent`'s condition.
    assert!(l.contains("pairs met its condition"), "{l}");
}

/// A pattern function that leaves a case out is an error naming it (2026-12-18, Q11).
#[test]
fn a_partial_pattern_function_names_the_case_it_leaves_out() {
    let src = "type Note = paid(n : Natural) | refused(n : Natural)

contract Seen(notes : Sequence(Event(Note)))
  guarantee few : notes |> map(paid(x) -> x) |> count <= 3
end

component Writer(out : Outgoing(Note))
  satisfies Seen(notes := out.sent)
  state written : Natural := 0

  action write
    () -> when written < 1
          then out.send(paid(1)),
               written := written + 1
          end
  end
end

component System(out : Queue(Note))
  writer = Writer(out := out)
end

def production = System(out := queue(Note, capacity := unbounded))
";
    let e = run_04(src, 3).err().expect("an error");
    assert!(e.contains("the arm `paid(x) -> ...` does not match every message it may be given (not covered: `refused`)"), "{e}");
}

/// `[a, b] |> merge` reads as `merge([a, b])` (2026-12-19): specimen 04's desk claim, piped.
#[test]
fn a_piped_merge_reads_as_the_call() {
    let piped = SPEC_04.replace("merge([sent, heard, outcomes])", "[sent, heard, outcomes] |> merge");
    assert_ne!(piped, SPEC_04);
    let (a, b) = (run_04(SPEC_04, 4).unwrap(), run_04(&piped, 4).unwrap_or_else(|e| panic!("{e}")));
    assert_eq!(verdict(&a, "answered-or-given-up"), verdict(&b, "answered-or-given-up"));
}

/// A receiver placed on a machine, taking from a bounded core queue.
const RECEIVER: &str = "import network refer [Site, Host, CrashingHost, Crashable, fails-with]

component Sender(out : Outgoing(Natural))
  state sent : Natural := 0

  action send
    () -> when sent < 2
          then out.send(sent)
               sent := sent + 1
          end
  end
end

component Receiver(inbox : Incoming(Natural)) satisfies Crashable
  state got : Natural := 0

  on inbox.receive
    _ -> got := got + 1
  end

  on crash
    () -> ()
  end

  guarantee few : got <= 2
end

component System(host : Host)
  q = queue(Natural, capacity := bounded(1))
  sender = Sender(out := q)
  receiver = Receiver(inbox := q) |> fails-with(host)
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine)
";

/// A stopped component's inputs wait in its queues; on a core queue a full queue makes the
/// sender wait, and the report says that case, not a refusal (2026-12-19).
#[test]
fn the_report_says_a_full_core_queue_makes_its_sender_wait() {
    let l = ledger(RECEIVER, 4);
    assert!(l.contains("its inputs wait in their queues, and a sender to a full bounded queue waits for room (a core queue takes nothing more when full)"), "{l}");
    assert!(!l.contains("or are refused when a bounded queue is full"), "{l}");
}
