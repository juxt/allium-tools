//! Checking rules from allium-rnd `DECISIONS.md` 2026-12-18 (night plan 2026-12-18, build item 4).
//! Each test names the decision it checks. On race-gallery network 6 and time 9 (tool fixture
//! `allium-pkg/tests/fixtures/library-2026-12-18`).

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

/// A worker placed on a machine, noting whether it ever works after it crashed.
const WORKER: &str = "import network refer [Site, Host, CrashingHost, Crashable, Recoverable, fails-with, recovers-with]

component Worker(limit : Natural) satisfies Crashable
  state crashed : Boolean := false
  state worked : Natural := 0

  action work
    () -> when worked < limit
          then worked := worked + 1
          end
  end

  on crash
    () -> crashed := true
  end

  guarantee within-limit : worked <= limit
end

component System(host : Host)
  worker = Worker(limit := 2) |> fails-with(host)
end

given site : Site

def machine = CrashingHost(site)

def production = System(host := machine)
";

// ---- Rule 10: a library model containing a `todo` is an error ---------------------------------

/// Using a library whose model contains a `todo` is an error, as publishing one is (2026-12-18,
/// evening tail). A placeholder is a `todo` by its earlier spelling.
#[test]
fn a_library_model_with_a_todo_is_an_error() {
    let gap = |name: &str, t: String| if name == "network" { t.replacen("then up := false", "then <placeholder: the host goes down>", 1) } else { t };
    let e = errors(WORKER, &gap);
    assert!(e.contains("uses `CrashingHost` (library network, version 6), whose model is not complete"), "{e}");
    assert!(e.contains("<placeholder: the host goes down>"), "{e}");
    assert!(e.contains("Using a library whose model contains a `todo` is an error"), "{e}");
}

/// The same with the surface's `todo`, in a step and in state. Written bare: the surface reads no
/// quoted note yet (`todo("...")` comes with the surface clean-up, night plan item 6).
#[test]
fn a_library_model_with_todo_in_a_step_or_state_is_an_error() {
    let step = |name: &str, t: String| if name == "network" { t.replacen("then up := false", "then up := todo", 1) } else { t };
    let e = errors(WORKER, &step);
    assert!(e.contains("uses `CrashingHost` (library network, version 6), whose model is not complete: it contains `todo`"), "{e}");
    let state = |name: &str, t: String| if name == "network" { t.replacen("state up : Boolean := true", "state up : Boolean := todo", 1) } else { t };
    let e = errors(WORKER, &state);
    assert!(e.contains("uses `CrashingHost` (library network, version 6), whose model is not complete: it contains `todo`"), "{e}");
}

/// A free-standing note among a model's members is not a step, state or definition: the spec
/// runs, and the note is listed as not elaborated.
#[test]
fn a_free_standing_note_in_a_library_model_is_listed_not_refused() {
    let note = |name: &str, t: String| if name == "network" { t.replacen("  state up : Boolean := true\n", "  state up : Boolean := true\n  <placeholder: a host that loses power is not modelled>\n", 1) } else { t };
    let l = run_in(WORKER, &note, 4).unwrap_or_else(|e| panic!("{e}"));
    let listed = l.split("== not elaborated (nothing silent) ==").nth(1).unwrap().split("\n==").next().unwrap();
    assert!(listed.contains("a host that loses power is not modelled"), "{l}");
}

/// Race-gallery 01 as of 2026-12-12 uses Kafka-3-7-1 version 2, whose `leader-changes` has a
/// placeholder among its effects: read now, it is refused. Its dated tests read it as before the
/// rule (`models_before_the_todo_rule`), so their ground truth stands.
#[test]
fn race_01_on_kafka_2_is_refused() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");
    let libraries = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|d| d.is_dir())
        .map(|d| {
            let l = d.file_name().unwrap().to_string_lossy().to_string();
            let path = d.join(format!("{l}.allium"));
            allium_explore::ledger::LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    let options = Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, libraries, ..Options::default() };
    let e = run_with(include_str!("fixtures/race-gallery/01-lost-update.allium"), &options, &Request::default()).err().expect("refused").join("\n");
    assert!(e.contains("uses `Kafka-3-7-1` (library kafka-3-7-1, version 2), whose model is not complete: it contains `<placeholder: every o"), "{e}");
}

/// A placeholder in a library's contract is not a gap in a model: the spec runs.
#[test]
fn a_library_contract_with_a_placeholder_still_runs() {
    let l = ledger(WORKER, 4);
    assert!(verdict(&l, "worker.within-limit").starts_with("worker.within-limit proved"), "{l}");
}

// ---- Rule 1: a world exists -------------------------------------------------------------------

/// A world with partners, mutual by a named assumption; `ASSUME` is replaced to make it
/// impossible.
const PARTNERS: &str = "entity Account
given partner(a : Account) : Account
given limit(a : Account) : Natural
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

def production = System(limit := 1)
";

/// Every check first shows a world exists (2026-12-18, cold review Q6): "the assumptions can all
/// hold together", shown as the start of a run in one world within the scope.
#[test]
fn a_world_is_shown_before_any_verdict() {
    let l = ledger(PARTNERS, 3);
    let summary = l.split("== full detail ==").next().unwrap();
    assert!(summary.contains("the assumptions can all hold together: the assumption `partners-are-mutual` (asserted, not proved), shown by the start of a run in the world "), "{l}");
}

/// No world within the scope is an error, not a pass: every verdict would hold of nothing.
#[test]
fn no_world_is_an_error_not_a_pass() {
    let src = PARTNERS.replace("partner(partner(a)) == a)\n\ncomponent", "partner(a) != partner(a))\n\ncomponent");
    assert_ne!(src, PARTNERS);
    let e = errors(&src, &same);
    assert!(e.contains("the assumptions cannot all hold together"), "{e}");
    assert!(e.contains("partners-are-mutual"), "{e}");
    assert!(!e.contains("no violation"), "{e}");
}

// ---- Rules 5 and 9: crash placement required where there is a world; none without one ---------

/// A spec with no world runs without placement, and says what is not modelled (2026-12-18: the
/// world is opt-in).
#[test]
fn a_spec_with_no_world_runs_without_placement() {
    let src = WORKER.replace("component System(host : Host)\n  worker = Worker(limit := 2) |> fails-with(host)", "component System(limit : Natural)\n  worker = Worker(limit := limit)").replace("def production = System(host := machine)", "def production = System(limit := 2)").replace("given site : Site\n\ndef machine = CrashingHost(site)\n", "");
    assert_ne!(src, WORKER);
    let l = ledger(&src, 4);
    assert!(l.contains("no world: no machine is modelled and nothing is placed on one, so nothing crashes; `worker` (Worker) can crash and is run without placement"), "{l}");
}

/// Where the design places components on machines, one that can crash and is placed on none is
/// an error (2026-12-18, cold review Q1 and Q2; `fails-alone` deleted).
#[test]
fn an_unplaced_crashable_component_is_an_error_where_there_is_a_world() {
    let src = WORKER.replace("  worker = Worker(limit := 2) |> fails-with(host)\n", "  worker = Worker(limit := 2) |> fails-with(host)\n  spare = Worker(limit := 1)\n");
    assert_ne!(src, WORKER);
    let e = errors(&src, &same);
    assert!(e.contains("`spare` (Worker) can crash and is placed on no machine"), "{e}");
    assert!(!e.contains("`worker` (Worker) can crash and is placed"), "{e}");
}

// ---- Rule 8: a component that can crash with no restart path is said so -----------------------

/// A component that takes on only `Crashable` stays down after a crash; the tool says so
/// (2026-12-18, Build B's questions; specimen 04's desk).
#[test]
fn a_crashable_component_with_no_restart_path_is_noticed() {
    let l = ledger(WORKER, 4);
    let noticed = l.split("== noticed while composing and elaborating ==").nth(1).unwrap().split("==").next().unwrap();
    assert!(noticed.contains("`worker` (Worker) can crash and has no restart path: after `machine.crashes` it stays down for the rest of the run"), "{l}");
}

/// One that can restart is not.
#[test]
fn a_recoverable_component_is_not_noticed_as_without_restart() {
    let src = WORKER
        .replace("satisfies Crashable", "satisfies Recoverable")
        .replace("  guarantee within-limit", "  on recover\n    () -> ()\n  end\n\n  guarantee within-limit")
        .replace("|> fails-with(host)", "|> fails-with(host) |> recovers-with(host)");
    let l = ledger(&src, 4);
    assert!(!l.contains("has no restart path"), "{l}");
}

// ---- Rule 11: assumptions listed as worth monitoring -------------------------------------------

/// Assumptions are also what is worth monitoring: the report lists them as such (2026-12-18,
/// evening tail), each with the claims resting on it.
#[test]
fn assumptions_are_listed_as_worth_monitoring() {
    let l = ledger(PARTNERS, 3);
    let summary = l.split("== full detail ==").next().unwrap();
    let watch = summary.split("worth monitoring in production").nth(1).unwrap_or_else(|| panic!("{l}"));
    // Worded as what a breach voids since the second cold reading of 14 (2026-12-20).
    assert!(watch.contains("- the assumption `partners-are-mutual` (asserted, not proved) (a breach voids the proof of `pairs.mutual`, which uses it)"), "{l}");
}

// ---- Rule 6: `assume` talks only about the spec's arguments ------------------------------------

/// An assumption over behaviour is an error (2026-12-18, hostile H2 and H5): it would leave only
/// the runs it allows, reported as "proved, assuming".
#[test]
fn an_assumption_over_behaviour_is_an_error() {
    let src = WORKER.replace("  guarantee within-limit", "  assume works-once : worked <= 1\n\n  guarantee within-limit");
    let e = errors(&src, &same);
    assert!(e.contains("assumption `works-once` of `Worker` talks about behaviour (`worked`, state of `Worker`)"), "{e}");
}

/// One over the component's own arguments is allowed.
#[test]
fn an_assumption_over_arguments_is_allowed() {
    let src = WORKER.replace("  guarantee within-limit", "  assume small-limit : limit <= 2\n\n  guarantee within-limit");
    let l = ledger(&src, 4);
    assert!(l.contains("small-limit"), "{l}");
}

// ---- Rule 2: behaviour-named contracts state their guarantee -----------------------------------

/// A contract with no guarantee is a shape: the report says so for each one the design takes on,
/// as the tool cannot tell from a name what it promises (2026-12-18, cold review Q5).
#[test]
fn a_contract_with_no_guarantee_is_reported_as_a_shape() {
    let src = WORKER
        .replace("component Worker(limit : Natural) satisfies Crashable", "contract Counted(n : Natural)\nend\n\ncomponent Worker(limit : Natural) satisfies Crashable, Counted(limit)");
    assert_ne!(src, WORKER);
    let l = ledger(&src, 4);
    assert!(l.contains("contract `Counted` states no guarantee: a shape, promising nothing beyond its names"), "{l}");
    // `Crashable` states what a crash does (`on crash stops`).
    assert!(!l.contains("contract `Crashable` states no guarantee"), "{l}");
}

// ---- Rule 3: one instance or a recipe -----------------------------------------------------------

/// Two workers, each placed on a host the system is given.
const TWO_HOSTS: &str = "import network refer [Site, Host, CrashingHost, Crashable, fails-with]

component Worker(limit : Natural) satisfies Crashable
  state worked : Natural := 0

  action work
    () -> when worked < limit
          then worked := worked + 1
          end
  end

  on crash
    () -> ()
  end

  guarantee within-limit : worked <= limit
end

component System(a : Host, b : Host)
  first  = Worker(limit := 1) |> fails-with(a)
  second = Worker(limit := 1) |> fails-with(b)
end

given site : Site

def machine = CrashingHost(site)
def fresh(s : Site) = CrashingHost(s)

def production = System(ARGS)
";

/// A definition without parameters is one instance, shared wherever named (2026-12-18, cold
/// review Q8): both workers are on the one machine, and fail together.
#[test]
fn a_definition_without_parameters_is_one_instance() {
    let l = ledger(&TWO_HOSTS.replace("ARGS", "a := machine, b := machine"), 3);
    let domains: std::collections::BTreeSet<&str> = l.match_indices("failure domain `").map(|(i, _)| l[i..].split('(').next().unwrap()).collect();
    assert_eq!(domains.len(), 1, "{l}");
}

/// One with parameters is a recipe, fresh on each call: two machines, failing apart.
#[test]
fn a_definition_with_parameters_is_a_recipe() {
    let l = ledger(&TWO_HOSTS.replace("ARGS", "a := fresh(site), b := fresh(site)"), 3);
    let domains: std::collections::BTreeSet<&str> = l.match_indices("failure domain `").map(|(i, _)| l[i..].split('(').next().unwrap()).collect();
    assert_eq!(domains.len(), 2, "{l}");
}

// ---- Rule 4: a deadline in the promiser's own events -------------------------------------------

const SPEC_04: &str = include_str!("fixtures/2026-12-17/04-queues-core.allium");
const QUEUES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-18-queues");

fn ledger_04(steps: u32) -> String {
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
    run_with(SPEC_04, &options, &req).map(|l| l.human()).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// Specimen 04's desk counts "within 2 sends" in its own sends (2026-12-18, cold review Q3): that
/// its frame advances is a named assumption of the claim, shown with the run in which the desk
/// stops sending, not a line of its own; and the tool says so.
#[test]
fn a_deadline_in_the_promisers_own_events_is_an_assumption_of_the_claim() {
    let l = ledger_04(5);
    assert!(!l.contains("answered-or-given-up: frame advances"), "{l}");
    assert!(l.contains("without the frame of `answered-or-given-up` advances: these events keep coming, `desk`'s own"), "{l}");
    assert!(l.contains("`answered-or-given-up` counts its deadline in the promiser's own events"), "{l}");
    let watch = l.split("worth monitoring in production").nth(1).unwrap_or_else(|| panic!("{l}"));
    assert!(watch.contains("the frame of `answered-or-given-up` advances"), "{l}");
}

/// The desk of gallery pair 08: it pays in one step and logs in the next.
const PAY_THEN_LOG: &str = r#"-- Bug: the desk pays in one step and logs in the next, counting its deadline in its own sends: a crash between them stops the count, and the log never comes.
import network refer [Site, Host, CrashingHost, Crashable, fails-with]

entity Payment

type Request = pay(p : Payment)
type Entry   = logged(p : Payment)

contract Audited(sent : Sequence(Event(Request)), logged : Sequence(Event(Entry)))
  guarantee every-payment-logged :
    Payment |> all(p -> merge([sent, logged])
      |> responds(pay(x) -> x == p, logged(x) -> x == p, within(_, 2)))
end

component Desk(requests : Outgoing(Request), audit : Outgoing(Entry))
  satisfies Audited(sent := requests.sent, logged := audit.sent), Crashable

  state stage(p : Payment) : Natural := 0

  action pay
    p -> when stage(p) == 0
         then requests.send(pay(p))
              stage(p) := 1
         end
  end

  action log
    p -> when stage(p) == 1
         then audit.send(logged(p))
              stage(p) := 2
         end
  end

  on crash
    () -> ()
  end
end

component Bank(host : Host)
  requests = queue(Request, capacity := unbounded)
  audit    = queue(Entry, capacity := unbounded)
  desk     = Desk(requests := requests, audit := audit) |> fails-with(host)
end

given site : Site

def machine = CrashingHost(site)

@[check small := 6]
def production = Bank(host := machine)
"#;

/// The frame-advance assumption names the view as the spec wrote it, `merge([sent, logged])`,
/// never the merged view's kept state (gallery pair 08, 2026-12-19).
#[test]
fn the_frame_assumption_names_the_merge_as_written() {
    let l = ledger(PAY_THEN_LOG, 6);
    assert!(l.contains("every message of `merge([sent, logged])` advances it"), "{l}");
    assert!(!l.contains("every message of `desk.$merged"), "{l}");
}

// ---- Rule 5, queues: a queue with both ends on one machine is lost with it ---------------------

/// A sender and a receiver that crash and restart, each placed on a machine.
const SAME_MACHINE: &str = "import network refer [Site, Host, CrashingHost, Recoverable, fails-with, recovers-with]

component Sender(out : Outgoing(Natural)) satisfies Recoverable
  state sent : Natural := 0

  action send
    () -> when sent < 2
          then out.send(sent)
               sent := sent + 1
          end
  end

  on crash
    () -> ()
  end

  on recover
    () -> ()
  end
end

component Receiver(inbox : Incoming(Natural)) satisfies Recoverable
  state got : Natural := 0

  on inbox.receive
    _ -> got := got + 1
  end

  on crash
    () -> ()
  end

  on recover
    () -> ()
  end
end

contract Delivery(sent : Sequence(Event(Natural)), got : Sequence(Event(Natural)))
  guarantee in-order-without-loss :
    got |> all(e -> sent |> take-while(x -> x != e) |> all(x -> got |> contains(y -> y == x)))
end

component System(a : Host, b : Host)
  satisfies Delivery(sent := q.sent, got := q.received)
  q = queue(Natural, capacity := bounded(2))
  sender = Sender(out := q) |> fails-with(a) |> recovers-with(a)
  receiver = Receiver(inbox := q) |> fails-with(b) |> recovers-with(b)
end

given site : Site

def one = CrashingHost(site)
def other = CrashingHost(site)

@[check loss := 8]
def production = System(ARGS)
";

/// The same-machine spec at its own scope (`@[check loss := 8]`: runs of eight steps).
fn ledger_at_loss(src: &str) -> String {
    let options = Options { scope: Scope { state_cap: 2_000_000, ..Scope::default() }, imports: Some(loaded(&same)), ..Options::default() };
    let req = Request { scope: Some("loss".into()), ..Request::default() };
    run_with(src, &options, &req).map(|l| l.human()).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

/// Both ends on one machine: the queue is in its memory, and a crash loses what it holds, so an
/// item is received after one sent before it was lost (decided 2026-12-18).
#[test]
fn a_queue_with_both_ends_on_one_machine_is_lost_with_it() {
    let l = ledger_at_loss(&SAME_MACHINE.replace("ARGS", "a := one, b := one"));
    assert!(l.contains("`q` (a queue with both ends on `one`, in its memory) loses what it holds"), "{l}");
    assert!(verdict(&l, "in-order-without-loss").starts_with("in-order-without-loss fails"), "{l}");
}

/// Ends on two machines: not lost with either (the link is a separate matter).
#[test]
fn a_queue_between_two_machines_is_not_lost_with_either() {
    let l = ledger_at_loss(&SAME_MACHINE.replace("ARGS", "a := one, b := other"));
    assert!(!l.contains("loses what it holds"), "{l}");
    assert!(!verdict(&l, "in-order-without-loss").contains("fails"), "{l}");
}
