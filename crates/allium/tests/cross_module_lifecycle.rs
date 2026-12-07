//! Cross-module reverse aggregation: an importer's qualified contributions to
//! an imported module's entities and triggers must be credited when both are
//! in the check set. Covers issues #62 (qualified creation), #63 (qualified
//! `provides:`), #64 (a transition witnessed across an import), and #65 (an
//! importer-owned trigger whose binding is typed to the imported entity by a
//! qualified surface context).
//!
//! The oracle throughout is the merged single-file control: the two-file pair
//! must produce exactly what the equivalent one-file spec produces. Analysing
//! the imported module alone must keep its local warnings — crediting requires
//! a real `use` import edge, not arbitrary co-supply.

use std::fs;
use std::path::Path;
use std::process::Command;

fn allium() -> Command {
    Command::new(env!("CARGO_BIN_EXE_allium"))
}

#[derive(Debug)]
struct Diag {
    code: String,
    message: String,
}

struct Finding {
    kind: String,
    summary: String,
}

fn parse_diagnostics(stdout: &str) -> Vec<Diag> {
    let mut diags = Vec::new();
    for doc in split_json_docs(stdout) {
        if let Ok(v) = serde_json::from_str::<serde_json::Value>(&doc) {
            if let Some(arr) = v["diagnostics"].as_array() {
                for d in arr {
                    if let (Some(c), Some(m)) = (d["code"].as_str(), d["message"].as_str()) {
                        diags.push(Diag { code: c.to_string(), message: m.to_string() });
                    }
                }
            }
        }
    }
    diags
}

fn parse_findings(stdout: &str) -> Vec<Finding> {
    let mut findings = Vec::new();
    for doc in split_json_docs(stdout) {
        if let Ok(v) = serde_json::from_str::<serde_json::Value>(&doc) {
            if let Some(arr) = v["findings"].as_array() {
                for f in arr {
                    let kind = f["type"].as_str().unwrap_or_default().to_string();
                    let summary = f["summary"].as_str().unwrap_or_default().to_string();
                    findings.push(Finding { kind, summary });
                }
            }
        }
    }
    findings
}

/// Split concatenated pretty-printed JSON objects.
fn split_json_docs(s: &str) -> Vec<String> {
    let mut docs = Vec::new();
    let mut depth = 0i32;
    let mut start = None;
    let mut in_str = false;
    let mut escaped = false;
    for (i, ch) in s.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => in_str = true,
            '{' => {
                if depth == 0 {
                    start = Some(i);
                }
                depth += 1;
            }
            '}' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(s_idx) = start {
                        docs.push(s[s_idx..=i].to_string());
                    }
                    start = None;
                }
            }
            _ => {}
        }
    }
    docs
}

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("allium-xmod-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }

    fn write(&self, name: &str, content: &str) {
        fs::write(self.path.join(name), content).unwrap();
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn file(&self, name: &str) -> String {
        self.path.join(name).to_string_lossy().into_owned()
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn run(cmd: &str, args: &[&str]) -> (bool, String) {
    let output = allium().arg(cmd).args(args).output().expect("spawn allium");
    (output.status.success(), String::from_utf8_lossy(&output.stdout).into_owned())
}

// ===========================================================================
// Repro sources, transcribed from the issues.
// ===========================================================================

// --- #62: qualified creation ------------------------------------------------

const TICKET_62: &str = r#"-- allium: 3

entity Ticket {
    status: open | closed
}

rule CloseOpenTicket {
    when: CloseTicket(ticket)
    requires: ticket.status = open
    ensures: ticket.status = closed
}

surface TicketWorklist {
    context ticket: Ticket

    exposes:
        ticket.status

    provides:
        CloseTicket(ticket)
            when ticket.status = open
}
"#;

const CONSOLE_62: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

rule CreateTicket {
    when: OpenTicketRequested()

    ensures: tickets/Ticket.created(
        status: open
    )
}

surface TicketIntake {
    provides:
        OpenTicketRequested()
}
"#;

const MERGED_62: &str = r#"-- allium: 3

entity Ticket {
    status: open | closed
}

rule CloseOpenTicket {
    when: CloseTicket(ticket)
    requires: ticket.status = open
    ensures: ticket.status = closed
}

surface TicketWorklist {
    context ticket: Ticket

    exposes:
        ticket.status

    provides:
        CloseTicket(ticket)
            when ticket.status = open
}

rule CreateTicket {
    when: OpenTicketRequested()
    ensures: Ticket.created(status: open)
}

surface TicketIntake {
    provides:
        OpenTicketRequested()
}
"#;

// --- #63: qualified provides ------------------------------------------------

const TICKET_63: &str = r#"-- allium: 3

entity Ticket {
    status: open | closed

    transitions status {
        open -> closed
        terminal: closed
    }
}

rule CreateTicket {
    when: OpenTicket()

    ensures: Ticket.created(
        status: open
    )
}

rule CloseOpenTicket {
    when: CloseTicket(ticket)

    requires: ticket.status = open

    ensures: ticket.status = closed
}
"#;

const CONSOLE_63: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

surface TicketIntake {
    provides:
        tickets/OpenTicket()
        tickets/CloseTicket(ticket)
}
"#;

const MERGED_63: &str = r#"-- allium: 3

entity Ticket {
    status: open | closed

    transitions status {
        open -> closed
        terminal: closed
    }
}

rule CreateTicket {
    when: OpenTicket()
    ensures: Ticket.created(status: open)
}

rule CloseOpenTicket {
    when: CloseTicket(ticket)
    requires: ticket.status = open
    ensures: ticket.status = closed
}

surface TicketIntake {
    provides:
        OpenTicket()
        CloseTicket(ticket)
}
"#;

// --- #64: transition witnessed across an import -----------------------------

const TICKET_64: &str = r#"-- allium: 3

entity Ticket {
    status: closed | archived

    transitions status {
        closed -> archived
        terminal: archived
    }
}

rule CreateTicket {
    when: CreateTicketRequested()

    ensures: Ticket.created(
        status: closed
    )
}

surface TicketDesk {
    provides:
        CreateTicketRequested()
        ArchiveTicketRequested(ticket: Ticket)
            when ticket.status = closed
}
"#;

const CONSOLE_64: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

rule ArchiveClosedTicket {
    when: tickets/ArchiveTicketRequested(ticket)

    requires: ticket.status = closed

    ensures: ticket.status = archived
}
"#;

const MERGED_64: &str = r#"-- allium: 3

entity Ticket {
    status: closed | archived

    transitions status {
        closed -> archived
        terminal: archived
    }
}

rule CreateTicket {
    when: CreateTicketRequested()
    ensures: Ticket.created(status: closed)
}

rule ArchiveClosedTicket {
    when: ArchiveTicketRequested(ticket)
    requires: ticket.status = closed
    ensures: ticket.status = archived
}

surface TicketDesk {
    provides:
        CreateTicketRequested()
        ArchiveTicketRequested(ticket: Ticket)
            when ticket.status = closed
}
"#;

// ===========================================================================
// #62 — qualified imported-entity creation credited to status lifecycle
// ===========================================================================

#[test]
fn t62_qualified_creation_credits_status_in_pair() {
    let dir = TempDir::new("62-pair");
    dir.write("ticket.allium", TICKET_62);
    dir.write("operator-console.allium", CONSOLE_62);

    let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let unreachable: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.status.unreachableValue" && d.message.contains("open"))
        .collect();

    assert!(
        unreachable.is_empty(),
        "console creates Ticket with status open — 'open' must be reachable in the pair.\nDiagnostics: {:?}",
        unreachable.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    assert!(ok, "check on the pair should exit 0 once the creation is credited.\n{stdout}");
}

#[test]
fn t62_status_still_unreachable_when_ticket_checked_alone() {
    let dir = TempDir::new("62-alone");
    dir.write("ticket.allium", TICKET_62);

    let (_ok, stdout) = run("check", &[&dir.file("ticket.allium")]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.status.unreachableValue" && d.message.contains("open")),
        "checked alone, ticket.allium has no assignment of 'open' and must still warn.\n{stdout}"
    );
}

#[test]
fn t62_merged_control_is_clean() {
    let dir = TempDir::new("62-merged");
    dir.write("merged.allium", MERGED_62);

    let (ok, stdout) = run("check", &[&dir.file("merged.allium")]);
    assert!(
        !parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.status.unreachableValue"),
        "merged control must be clean (the oracle).\n{stdout}"
    );
    assert!(ok, "merged control check should exit 0.\n{stdout}");
}

// ===========================================================================
// #63 — qualified `provides: alias/Trigger` credited to trigger reachability
// ===========================================================================

#[test]
fn t63_qualified_provides_credits_triggers_in_pair() {
    let dir = TempDir::new("63-pair");
    dir.write("ticket.allium", TICKET_63);
    dir.write("operator-console.allium", CONSOLE_63);

    let (ok, stdout) = run("analyse", &[dir.path().to_str().unwrap()]);

    let unreachable: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.rule.unreachableTrigger")
        .collect();
    assert!(
        unreachable.is_empty(),
        "the console provides both triggers by qualified name — no rule should be unreachable.\nDiagnostics: {:?}",
        unreachable.iter().map(|d| &d.message).collect::<Vec<_>>()
    );

    let findings: Vec<_> = parse_findings(&stdout)
        .into_iter()
        .filter(|f| f.kind == "unreachable_trigger")
        .collect();
    assert!(
        findings.is_empty(),
        "no unreachable_trigger findings expected in the pair.\nFindings: {:?}",
        findings.iter().map(|f| &f.summary).collect::<Vec<_>>()
    );
    assert!(ok, "analyse on the pair should exit 0 once the provides are credited.\n{stdout}");
}

// #109 — qualified `ensures: alias/Trigger(...)` emissions credit reachability
// the same way a qualified `provides:` does.
const EMITTER_109: &str = r#"-- allium: 3

use "./ticket.allium" as ticket

rule Escalate {
    when: Escalated(ticket_ref)
    ensures: ticket/OpenTicket()
}

surface Desk {
    facing _: Actor
    provides:
        Escalated(ticket_ref)
}
"#;

#[test]
fn t109_qualified_emission_credits_imported_listener() {
    let dir = TempDir::new("109-pair");
    dir.write("ticket.allium", TICKET_63);
    dir.write("emitter.allium", EMITTER_109);

    let (_ok, stdout) = run("analyse", &[dir.path().to_str().unwrap()]);
    let unreachable: Vec<String> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.rule.unreachableTrigger")
        .map(|d| d.message)
        .collect();
    assert!(
        !unreachable.iter().any(|m| m.contains("CreateTicket")),
        "the emitter emits ticket/OpenTicket, so CreateTicket is reachable.\n{unreachable:?}"
    );
    // Don't overcorrect: CloseTicket is neither provided nor emitted anywhere.
    assert!(
        unreachable.iter().any(|m| m.contains("CloseOpenTicket")),
        "CloseTicket has no source, so CloseOpenTicket stays unreachable.\n{unreachable:?}"
    );
    let findings: Vec<String> = parse_findings(&stdout)
        .into_iter()
        .filter(|f| f.kind == "unreachable_trigger")
        .map(|f| f.summary)
        .collect();
    assert!(
        !findings.iter().any(|f| f.contains("'OpenTicket'")),
        "no unreachable_trigger finding for OpenTicket expected.\n{findings:?}"
    );
}

#[test]
fn t63_triggers_unreachable_when_ticket_analysed_alone() {
    let dir = TempDir::new("63-alone");
    dir.write("ticket.allium", TICKET_63);

    let (_ok, stdout) = run("analyse", &[&dir.file("ticket.allium")]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.rule.unreachableTrigger"),
        "analysed alone, ticket.allium's rules have no local provider and must warn.\n{stdout}"
    );
}

#[test]
fn t63_merged_control_is_clean() {
    let dir = TempDir::new("63-merged");
    dir.write("merged.allium", MERGED_63);

    let (ok, stdout) = run("analyse", &[&dir.file("merged.allium")]);
    assert!(
        !parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.rule.unreachableTrigger"),
        "merged control must be clean (the oracle).\n{stdout}"
    );
    assert!(
        !parse_findings(&stdout).iter().any(|f| f.kind == "unreachable_trigger"),
        "merged control must have no unreachable_trigger findings.\n{stdout}"
    );
    assert!(ok, "merged control analyse should exit 0.\n{stdout}");
}

// The same witness expressed with the `becomes` transition-trigger form, which
// #64 records as failing identically. Same semantics, different trigger syntax.
const CONSOLE_64_BECOMES: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

rule ArchiveClosedTicket {
    when: t: tickets/Ticket.status becomes closed
    ensures: t.status = archived
}
"#;

// ===========================================================================
// #64 — a declared transition witnessed by an importing rule
// ===========================================================================

#[test]
fn t64_qualified_witness_credits_transition_no_deadlock() {
    let dir = TempDir::new("64-pair");
    dir.write("ticket.allium", TICKET_64);
    dir.write("operator-console.allium", CONSOLE_64);

    let (analyse_ok, analyse_out) = run("analyse", &[dir.path().to_str().unwrap()]);
    assert!(
        !parse_findings(&analyse_out).iter().any(|f| f.kind == "deadlock"),
        "the console witnesses closed -> archived — no deadlock should be reported.\nFindings: {:?}",
        parse_findings(&analyse_out).iter().map(|f| f.summary.clone()).collect::<Vec<_>>()
    );
    assert!(analyse_ok, "analyse on the pair should exit 0.\n{analyse_out}");

    let (check_ok, check_out) = run("check", &[dir.path().to_str().unwrap()]);
    let diags = parse_diagnostics(&check_out);
    assert!(
        !diags.iter().any(|d| d.code == "allium.status.noExit" && d.message.contains("closed")),
        "closed has a witnessed exit to archived — no noExit expected.\n{check_out}"
    );
    assert!(
        !diags.iter().any(|d| d.code == "allium.status.unreachableValue" && d.message.contains("archived")),
        "archived is assigned by the witnessing rule — not unreachable.\n{check_out}"
    );
    assert!(check_ok, "check on the pair should exit 0.\n{check_out}");
}

#[test]
fn t64_becomes_form_witness_also_credits_transition() {
    let dir = TempDir::new("64-becomes");
    dir.write("ticket.allium", TICKET_64);
    dir.write("operator-console.allium", CONSOLE_64_BECOMES);

    let (analyse_ok, analyse_out) = run("analyse", &[dir.path().to_str().unwrap()]);
    assert!(
        !parse_findings(&analyse_out).iter().any(|f| f.kind == "deadlock"),
        "the becomes-form witness must credit closed -> archived just as the subscription form does.\nFindings: {:?}",
        parse_findings(&analyse_out).iter().map(|f| f.summary.clone()).collect::<Vec<_>>()
    );
    assert!(analyse_ok, "analyse on the becomes-form pair should exit 0.\n{analyse_out}");

    let (check_ok, check_out) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(check_ok, "check on the becomes-form pair should exit 0.\n{check_out}");
}

#[test]
fn t64_deadlock_when_ticket_analysed_alone() {
    let dir = TempDir::new("64-alone");
    dir.write("ticket.allium", TICKET_64);

    let (_ok, stdout) = run("analyse", &[&dir.file("ticket.allium")]);
    assert!(
        parse_findings(&stdout).iter().any(|f| f.kind == "deadlock"),
        "analysed alone, ticket.allium has no witness for closed -> archived and must deadlock.\n{stdout}"
    );
}

#[test]
fn t64_merged_control_is_clean() {
    let dir = TempDir::new("64-merged");
    dir.write("merged.allium", MERGED_64);

    let (ok, stdout) = run("analyse", &[&dir.file("merged.allium")]);
    assert!(
        !parse_findings(&stdout).iter().any(|f| f.kind == "deadlock"),
        "merged control must have no deadlock (the oracle).\n{stdout}"
    );
    assert!(ok, "merged control analyse should exit 0.\n{stdout}");
}

// ===========================================================================
// #65 — importer owns the trigger; binding typed via a qualified surface context
// ===========================================================================

const TICKET_65: &str = r#"-- allium: 3

entity Ticket {
    status: closed | archived

    transitions status {
        closed -> archived
        terminal: archived
    }
}

rule CreateTicket {
    when: CreateTicketRequested()
    ensures: Ticket.created(status: closed)
}

surface TicketDesk {
    provides:
        CreateTicketRequested()
}
"#;

const CONSOLE_65: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

surface ArchiveDesk {
    context t: tickets/Ticket
    provides:
        ArchiveTicketRequested(t)
            when t.status = closed
}

rule ArchiveClosedTicket {
    when: ArchiveTicketRequested(ticket)
    requires: ticket.status = closed
    ensures: ticket.status = archived
}
"#;

#[test]
fn t65_importer_owned_trigger_credits_transition() {
    let dir = TempDir::new("65-pair");
    dir.write("ticket.allium", TICKET_65);
    dir.write("operator-console.allium", CONSOLE_65);

    let (analyse_ok, analyse_out) = run("analyse", &[dir.path().to_str().unwrap()]);
    assert!(
        !parse_findings(&analyse_out).iter().any(|f| f.kind == "deadlock"),
        "the console witnesses closed -> archived on tickets/Ticket — no deadlock.\nFindings: {:?}",
        parse_findings(&analyse_out).iter().map(|f| f.summary.clone()).collect::<Vec<_>>()
    );
    assert!(analyse_ok, "analyse on the pair should exit 0.\n{analyse_out}");

    let (check_ok, check_out) = run("check", &[dir.path().to_str().unwrap()]);
    let diags = parse_diagnostics(&check_out);
    assert!(
        !diags.iter().any(|d| d.code == "allium.status.noExit" && d.message.contains("closed")),
        "closed has a witnessed exit — no noExit.\n{check_out}"
    );
    assert!(
        !diags.iter().any(|d| d.code == "allium.status.unreachableValue" && d.message.contains("archived")),
        "archived is assigned by the witnessing rule — not unreachable.\n{check_out}"
    );
    assert!(check_ok, "check on the pair should exit 0.\n{check_out}");
}

#[test]
fn t65_deadlock_when_ticket_analysed_alone() {
    let dir = TempDir::new("65-alone");
    dir.write("ticket.allium", TICKET_65);

    let (_ok, stdout) = run("analyse", &[&dir.file("ticket.allium")]);
    assert!(
        parse_findings(&stdout).iter().any(|f| f.kind == "deadlock"),
        "analysed alone, ticket.allium has no witness for closed -> archived and must deadlock.\n{stdout}"
    );
}

// ===========================================================================
// #70 — split-invariance: a spec as one file produces the same reports as the
// same spec split across a `use` edge. The transition-trigger start state must
// be credited locally, not only across the module boundary. This is the #66
// oracle I asserted in prose but never tested, which is how the regression got
// in.
// ===========================================================================

const T70_SINGLE: &str = r#"-- allium: 3

entity Ticket {
    status: closed | archived
    transitions status { closed -> archived  terminal: archived }
}

rule CreateTicket {
    when: CreateTicketRequested()
    ensures: Ticket.created(status: closed)
}

rule ArchiveClosedTicket {
    when: t: Ticket.status becomes closed
    ensures: t.status = archived
}

surface TicketDesk {
    provides:
        CreateTicketRequested()
}
"#;

const T70_DOMAIN: &str = r#"-- allium: 3

entity Ticket {
    status: closed | archived
    transitions status { closed -> archived  terminal: archived }
}

rule CreateTicket {
    when: CreateTicketRequested()
    ensures: Ticket.created(status: closed)
}

surface TicketDesk {
    provides:
        CreateTicketRequested()
}
"#;

const T70_CONSOLE: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

rule ArchiveClosedTicket {
    when: t: tickets/Ticket.status becomes closed
    ensures: t.status = archived
}
"#;

/// A comparable report set (code + message for diagnostics, kind + summary for
/// findings), independent of which file a report lands in.
fn report_set(stdout: &str) -> Vec<String> {
    let mut rows: Vec<String> = parse_diagnostics(stdout)
        .into_iter()
        .map(|d| format!("D {} {}", d.code, d.message))
        .collect();
    rows.extend(
        parse_findings(stdout)
            .into_iter()
            .map(|f| format!("F {} {}", f.kind, f.summary)),
    );
    rows.sort();
    rows
}

#[test]
fn t70_single_file_matches_split_for_becomes_trigger() {
    let single = TempDir::new("70-single");
    single.write("ticket.allium", T70_SINGLE);
    let split = TempDir::new("70-split");
    split.write("ticket.allium", T70_DOMAIN);
    split.write("operator-console.allium", T70_CONSOLE);

    for cmd in ["check", "analyse"] {
        let (_o1, single_out) = run(cmd, &[&single.file("ticket.allium")]);
        let (_o2, split_out) = run(cmd, &[split.path().to_str().unwrap()]);
        assert_eq!(
            report_set(&single_out),
            report_set(&split_out),
            "{cmd}: the one-file spec and its split must produce the same reports.\nsingle: {:?}\nsplit: {:?}",
            report_set(&single_out),
            report_set(&split_out)
        );
    }
}

// A generator-driven version of the split-invariance oracle, so it covers the
// matrix (both trigger forms, varied entity/state names) rather than one cell.
// Seeded SplitMix64, pure std. The CLI is spawned per case, so the seed count is
// modest.

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1))
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// One logical spec in two shapes: as a single file, and split into a domain
/// module plus a console module that owns the transition-trigger rule and
/// refers to the entity by qualified name.
fn gen_single_and_split(seed: u64) -> (String, String, String) {
    let mut r = Rng::new(seed);
    let name = format!("E{}", r.below(10000));
    let s0 = format!("a{}", r.below(1000));
    let s1 = format!("b{}", r.below(1000));
    let trig = if r.below(2) == 0 { "becomes" } else { "transitions_to" };

    let entity = format!(
        "entity {name} {{\n    status: {s0} | {s1}\n    transitions status {{ {s0} -> {s1}  terminal: {s1} }}\n}}\n"
    );
    let create = format!(
        "rule Create{name} {{\n    when: Create{name}Requested()\n    ensures: {name}.created(status: {s0})\n}}\n"
    );
    let surface = format!(
        "surface {name}Desk {{\n    provides:\n        Create{name}Requested()\n}}\n"
    );
    let advance_local = format!(
        "rule Advance{name} {{\n    when: t: {name}.status {trig} {s0}\n    ensures: t.status = {s1}\n}}\n"
    );
    let advance_qualified = format!(
        "rule Advance{name} {{\n    when: t: dom/{name}.status {trig} {s0}\n    ensures: t.status = {s1}\n}}\n"
    );

    let single = format!("-- allium: 3\n\n{entity}\n{create}\n{advance_local}\n{surface}");
    let domain = format!("-- allium: 3\n\n{entity}\n{create}\n{surface}");
    let console = format!("-- allium: 3\n\nuse \"./domain.allium\" as dom\n\n{advance_qualified}");
    (single, domain, console)
}

#[test]
fn prop_single_file_matches_split_for_transition_trigger() {
    for seed in 0..16u64 {
        let (single_src, domain_src, console_src) = gen_single_and_split(seed);
        let sdir = TempDir::new(&format!("splitinv-s{seed}"));
        sdir.write("spec.allium", &single_src);
        let pdir = TempDir::new(&format!("splitinv-p{seed}"));
        pdir.write("domain.allium", &domain_src);
        pdir.write("console.allium", &console_src);

        for cmd in ["check", "analyse"] {
            let (_a, single_out) = run(cmd, &[&sdir.file("spec.allium")]);
            let (_b, split_out) = run(cmd, &[pdir.path().to_str().unwrap()]);
            assert_eq!(
                report_set(&single_out),
                report_set(&split_out),
                "seed {seed} {cmd}: one-file spec and its split diverge.\nSINGLE:\n{single_src}\n-> {:?}\n\nSPLIT domain:\n{domain_src}\nconsole:\n{console_src}\n-> {:?}",
                report_set(&single_out),
                report_set(&split_out)
            );
        }
    }
}

// ===========================================================================
// #72 — an unresolvable qualified provides entry is diagnosed at the entry,
// not only as a misleading downstream unreachableTrigger on the imported module.
// ===========================================================================

const TICKET_72: &str = r#"-- allium: 3

entity Ticket {
    status: open | closed
    transitions status { open -> closed  terminal: closed }
}

rule CreateTicket {
    when: OpenTicket()
    ensures: Ticket.created(status: open)
}

rule CloseOpenTicket {
    when: CloseTicket(ticket)
    requires: ticket.status = open
    ensures: ticket.status = closed
}
"#;

const CONSOLE_72_BAD_ALIAS: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

surface TicketIntake {
    provides:
        tickets/OpenTicket()
        nosuch/CloseTicket(ticket)
}
"#;

const CONSOLE_72_BAD_TRIGGER: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

surface TicketIntake {
    provides:
        tickets/OpenTicket()
        tickets/AbsentTrigger()
}
"#;

const CONSOLE_72_OK: &str = r#"-- allium: 3

use "./ticket.allium" as tickets

surface TicketIntake {
    provides:
        tickets/OpenTicket()
        tickets/CloseTicket(ticket)
}
"#;

#[test]
fn t72_unknown_provides_alias_diagnosed_at_entry() {
    let dir = TempDir::new("72-bad-alias");
    dir.write("ticket.allium", TICKET_72);
    dir.write("console.allium", CONSOLE_72_BAD_ALIAS);

    let (_ok, out) = run("check", &[dir.path().to_str().unwrap()]);
    let diags = parse_diagnostics(&out);
    assert!(
        diags.iter().any(|d| d.message.contains("nosuch")),
        "the unresolvable provides alias 'nosuch' must be diagnosed at the entry. Diags: {:?}",
        diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
    );
}

#[test]
fn t72_unknown_provides_trigger_diagnosed_at_entry() {
    let dir = TempDir::new("72-bad-trigger");
    dir.write("ticket.allium", TICKET_72);
    dir.write("console.allium", CONSOLE_72_BAD_TRIGGER);

    let (_ok, out) = run("check", &[dir.path().to_str().unwrap()]);
    let diags = parse_diagnostics(&out);
    assert!(
        diags.iter().any(|d| d.message.contains("AbsentTrigger")),
        "the unknown provides trigger 'AbsentTrigger' must be diagnosed at the entry. Diags: {:?}",
        diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
    );
}

#[test]
fn t72_well_formed_provides_draws_no_resolution_diagnostic() {
    let dir = TempDir::new("72-ok");
    dir.write("ticket.allium", TICKET_72);
    dir.write("console.allium", CONSOLE_72_OK);

    let (_ok, out) = run("check", &[dir.path().to_str().unwrap()]);
    let diags = parse_diagnostics(&out);
    assert!(
        !diags.iter().any(|d| d.code.contains("undefinedImportedAlias")
            || d.code.contains("unknownTrigger")),
        "well-formed qualified provides must not draw resolution diagnostics. Diags: {:?}",
        diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
    );
    // And it stays credited: no rule reads unreachable.
    assert!(
        !diags.iter().any(|d| d.code == "allium.rule.unreachableTrigger"),
        "well-formed provides must keep the domain's rules reachable. Diags: {:?}",
        diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
    );
}

// Anchoring property: corrupting one provides entry (its alias or its trigger
// name) draws a resolution diagnostic naming the bad token, which the
// well-formed variant does not. Generator-driven so it covers varied names.

fn gen_provides_case(seed: u64) -> (String, String, String, String, String, String) {
    let mut r = Rng::new(seed);
    let e = format!("E{}", r.below(10000));
    let t1 = format!("T{}a", r.below(10000));
    let t2 = format!("T{}b", r.below(10000));
    let alias = format!("dom{}", r.below(1000));
    let absent = format!("Absent{}", r.below(10000));

    let domain = format!(
        "-- allium: 3\n\nentity {e} {{\n    status: open | closed\n    transitions status {{ open -> closed  terminal: closed }}\n}}\n\nrule R1 {{\n    when: {t1}()\n    ensures: {e}.created(status: open)\n}}\n\nrule R2 {{\n    when: {t2}(x)\n    requires: x.status = open\n    ensures: x.status = closed\n}}\n"
    );
    let head = format!("-- allium: 3\n\nuse \"./domain.allium\" as {alias}\n\nsurface S {{\n    provides:\n");
    let ok = format!("{head}        {alias}/{t1}()\n        {alias}/{t2}(x)\n}}\n");
    let bad_alias = format!("{head}        {alias}/{t1}()\n        nosuch/{t2}(x)\n}}\n");
    let bad_trigger = format!("{head}        {alias}/{t1}()\n        {alias}/{absent}()\n}}\n");
    (domain, ok, bad_alias, bad_trigger, t2, absent)
}

#[test]
fn prop_malformed_provides_entry_is_anchored() {
    for seed in 0..12u64 {
        let (domain, ok, bad_alias, bad_trigger, _t2, absent) = gen_provides_case(seed);

        let run_case = |label: &str, console: &str| -> Vec<Diag> {
            let dir = TempDir::new(&format!("anchor-{label}-{seed}"));
            dir.write("domain.allium", &domain);
            dir.write("console.allium", console);
            let (_ok, out) = run("check", &[dir.path().to_str().unwrap()]);
            parse_diagnostics(&out)
        };

        let ok_diags = run_case("ok", &ok);
        assert!(
            !ok_diags.iter().any(|d| d.code == "allium.reference.undefinedImportedAlias"
                || d.code == "allium.reference.unknownName"),
            "seed {seed}: well-formed provides drew a resolution diagnostic.\n{:?}",
            ok_diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
        );

        let alias_diags = run_case("badalias", &bad_alias);
        assert!(
            alias_diags.iter().any(|d| d.code == "allium.reference.undefinedImportedAlias"
                && d.message.contains("nosuch")),
            "seed {seed}: a bad provides alias must be anchored.\n{:?}",
            alias_diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
        );

        let trigger_diags = run_case("badtrigger", &bad_trigger);
        assert!(
            trigger_diags.iter().any(|d| d.code == "allium.reference.unknownName"
                && d.message.contains(&absent)),
            "seed {seed}: a bad provides trigger must be anchored.\n{:?}",
            trigger_diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
        );
    }
}

// ===========================================================================
// Gate: crediting requires a real import edge, not arbitrary co-supply
// ===========================================================================

#[test]
fn gate_no_import_edge_means_no_credit() {
    // `unrelated.allium` creates a `Ticket` by bare name but does NOT `use`
    // the domain module. The two files share a directory but no import edge,
    // so the domain's `open` must remain unreachable.
    let dir = TempDir::new("gate-no-edge");
    dir.write("ticket.allium", TICKET_62);
    dir.write(
        "unrelated.allium",
        "-- allium: 3\n\nrule Make {\n    when: Go()\n    ensures: Ticket.created(status: open)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.status.unreachableValue" && d.message.contains("open")),
        "without a `use` edge, a co-supplied file's creation must not credit the domain.\n{stdout}"
    );
}

// ===========================================================================
// #82, ALP-30: all instances of an imported entity are `alias/Ticket`, a name
// the imported module declares, so the name-membership check confirms it like
// any other. The deprecated plural `alias/Tickets` is recognised at every site
// and reported with the form to write; a name that is neither is unknown.
// ===========================================================================

const TICKETS_82: &str = "-- allium: 3\n-- tickets.allium\n\n\
    entity Ticket {\n    reference: String\n    escalated: Boolean\n}\n\n\
    rule RaiseTicket {\n    when: TicketRaised()\n    ensures: Ticket.created(reference: \"\", escalated: false)\n}\n\n\
    surface TicketDesk {\n    provides:\n        TicketRaised()\n}\n";

/// The homes of an entity's instances: a top-level invariant, a rule-level
/// `for`, a surface `let`, and the receiver of a built-in collection method
/// (#108). `{c}` is the collection as written.
const COLLECTION_SITES: [(&str, &str); 5] = [
    (
        "invariant",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         invariant EveryTicketEscalatable {\n    for t in {c}:\n        t.escalated = false or t.escalated = true\n}\n",
    ),
    (
        "rule-for",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         rule AllEscalated {\n    when: SweepRequested()\n    for t in {c}:\n        ensures: t.escalated = true\n}\n\n\
         surface Sweeper {\n    provides:\n        SweepRequested()\n}\n",
    ),
    (
        "surface-let",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         surface TicketBoard {\n    let open = {c}\n    provides:\n        BoardOpened()\n}\n",
    ),
    (
        "method-count",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         invariant AtMostTenTickets {\n    {c}.count <= 10\n}\n",
    ),
    (
        "method-any",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         invariant SomeTicketIsCalm {\n    {c}.any(t => not t.escalated)\n}\n",
    ),
];

fn check_collection_sites(collection: &str) -> Vec<(&'static str, bool, Vec<Diag>)> {
    COLLECTION_SITES
        .iter()
        .map(|(label, template)| {
            let dir = TempDir::new(&format!("i82-{label}-{}", collection.replace('/', "-")));
            dir.write("tickets.allium", TICKETS_82);
            dir.write("console.allium", &template.replace("{c}", collection));
            let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
            (*label, ok, parse_diagnostics(&stdout))
        })
        .collect()
}

#[test]
fn qualified_entity_name_means_all_its_instances_at_every_site() {
    for (label, ok, diags) in check_collection_sites("tickets/Ticket") {
        assert!(
            !diags.iter().any(|d| d.code.starts_with("allium.reference.")
                || d.code.starts_with("allium.collection.")),
            "site {label}: `tickets/Ticket` drew a diagnostic.\n{diags:?}"
        );
        assert!(ok, "site {label}: a valid qualified collection must exit 0.\n{diags:?}");
    }
}

#[test]
fn qualified_plural_is_deprecated_at_every_site_with_the_form_to_write() {
    for (label, _ok, diags) in check_collection_sites("tickets/Tickets") {
        let codes: Vec<&str> = diags.iter().map(|d| d.code.as_str()).collect();
        assert!(
            !codes.contains(&"allium.reference.unknownName"),
            "site {label}: the deprecated plural is not an unknown name.\n{diags:?}"
        );
        assert!(
            diags.iter().any(|d| d.code == "allium.collection.pluralName"
                && d.message.contains("Write `tickets/Ticket`")),
            "site {label}: the deprecated plural must be reported with its replacement.\n{diags:?}"
        );
    }
}

#[test]
fn qualified_name_the_module_does_not_declare_is_unknown_at_every_site() {
    for (label, _ok, diags) in check_collection_sites("tickets/Tikets") {
        assert!(
            diags.iter().any(|d| d.code == "allium.reference.unknownName"
                && d.message.contains("Tikets")),
            "site {label}: a misspelt collection must be reported.\n{diags:?}"
        );
    }
}

#[test]
fn missing_qualified_trigger_is_still_diagnosed() {
    // A genuinely absent qualified trigger in `provides:` is anchored too.
    let dir = TempDir::new("i82-guard-trigger");
    dir.write("tickets.allium", TICKETS_82);
    dir.write(
        "console.allium",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         surface S {\n    provides:\n        tickets/NoSuchTrigger()\n}\n",
    );
    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("NoSuchTrigger")),
        "a missing qualified trigger must still be diagnosed.\n{stdout}"
    );
}

#[test]
fn bad_alias_on_a_collection_is_still_diagnosed() {
    // A collection qualified by an unknown alias is an alias error.
    let dir = TempDir::new("i82-guard-alias");
    dir.write("tickets.allium", TICKETS_82);
    dir.write(
        "console.allium",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         invariant I {\n    for t in nosuch/Tickets:\n        t.escalated = true\n}\n",
    );
    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.undefinedImportedAlias" && d.message.contains("nosuch")),
        "an unknown alias on a collection must still be diagnosed.\n{stdout}"
    );
}

#[test]
fn bad_alias_on_a_collection_method_receiver_is_still_diagnosed() {
    let dir = TempDir::new("i108-guard-alias");
    dir.write("tickets.allium", TICKETS_82);
    dir.write(
        "console.allium",
        "-- allium: 3\nuse \"./tickets.allium\" as tickets\n\n\
         invariant I {\n    nosuch/Tickets.count <= 10\n}\n",
    );
    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.undefinedImportedAlias" && d.message.contains("nosuch")),
        "an unknown alias on a method receiver must still be diagnosed.\n{stdout}"
    );
}

// ===========================================================================
// config parameters and deferred declarations resolve through an alias
// ===========================================================================

const CONFIG_DEFERRED_PROVIDER: &str = r#"-- allium: 3
config {
    page_size: Integer = 25
}

deferred ExternalHelper    -- see: elsewhere.allium
"#;

// The config-default reference is the exact form the language reference
// documents ("Config parameter references"): a local parameter defaulting to
// an imported module's config value.
const CONFIG_DEFERRED_CONSUMER: &str = r#"-- allium: 3
use "./provider.allium" as p

config {
    local_page_size: Integer = p/config.page_size
}

surface Api {
    provides:
        Go(size)
}

rule ReadsConfigInRule {
    when: Go(size)

    requires: size > p/config.page_size

    ensures: Accepted(size: size)
}

rule UsesDeferred {
    when: Go(size)

    requires: p/ExternalHelper(size)

    ensures: Delegated(size: size)
}
"#;

#[test]
fn imported_config_and_deferred_references_resolve() {
    // `alias/config.param` is documented ("Config parameter references",
    // checker rule 46) and `alias/DeferredName` names a declaration the
    // module visibly carries; neither may warn unknownName.
    let dir = TempDir::new("config-deferred");
    dir.write("provider.allium", CONFIG_DEFERRED_PROVIDER);
    dir.write("consumer.allium", CONFIG_DEFERRED_CONSUMER);

    let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let false_positives: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.reference.unknownName")
        .collect();
    assert!(
        false_positives.is_empty(),
        "config and deferred references through an alias must resolve.\nGot: {:?}",
        false_positives.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    assert!(ok, "check on the pair should exit 0.\n{stdout}");
}

#[test]
fn a_deferred_name_the_provider_never_declares_still_warns() {
    // Don't overcorrect: a name that is neither declared, referenced,
    // deferred nor `config` still fails membership.
    let dir = TempDir::new("config-deferred-guard");
    dir.write("provider.allium", CONFIG_DEFERRED_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as p\n\n\
         surface Api {\n    provides:\n        Go(size)\n}\n\n\
         rule UsesGhost {\n    when: Go(size)\n\n    requires: p/NoSuchDeferred(size)\n\n    ensures: Done(size: size)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("NoSuchDeferred")),
        "a name the provider never mentions must still warn.\n{stdout}"
    );
}

#[test]
fn config_reference_against_a_module_without_config_still_warns() {
    // Don't overcorrect: `alias/config` resolves only when the aliased module
    // actually declares a config block.
    let dir = TempDir::new("config-absent-guard");
    dir.write(
        "provider.allium",
        "-- allium: 3\nentity Thing {\n    id: Integer\n}\n",
    );
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as p\n\n\
         surface Api {\n    provides:\n        Go(size)\n}\n\n\
         rule ReadsMissingConfig {\n    when: Go(size)\n\n    requires: size > p/config.page_size\n\n    ensures: Done(size: size)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("config")),
        "referencing config on a module with no config block must still warn.\n{stdout}"
    );
}

// The provider declares only `page_size`; the consumer names undeclared
// parameters in a config default, a `requires` clause and a temporal trigger.
const CONFIG_TYPO_CONSUMER: &str = r#"-- allium: 3
use "./provider.allium" as p

config {
    local_page_size: Integer = p/config.page_sise
}

entity Session {
    started_at: Timestamp
}

rule ExpireSession {
    when: s: Session.started_at + p/config.session_ttl <= now

    ensures: s.removed()
}

surface Api {
    provides:
        Go(size)
}

rule ReadsMissingParam {
    when: Go(size)

    requires: size > p/config.page_count

    ensures: Accepted(size: size)
}
"#;

fn undefined_config_refs(stdout: &str) -> Vec<String> {
    parse_diagnostics(stdout)
        .into_iter()
        .filter(|d| d.code == "allium.config.undefinedReference")
        .map(|d| d.message)
        .collect()
}

#[test]
fn imported_config_parameter_the_provider_does_not_declare_warns() {
    let dir = TempDir::new("config-param-typo");
    dir.write("provider.allium", CONFIG_DEFERRED_PROVIDER);
    dir.write("consumer.allium", CONFIG_TYPO_CONSUMER);

    let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let messages = undefined_config_refs(&stdout);
    assert_eq!(messages.len(), 3, "every undeclared parameter must warn.\n{stdout}");
    assert!(messages.iter().any(|m| m.contains("p/config.page_sise")), "{messages:?}");
    assert!(messages.iter().any(|m| m.contains("p/config.page_count")), "{messages:?}");
    assert!(messages.iter().any(|m| m.contains("p/config.session_ttl")), "{messages:?}");
    assert!(!ok, "check should exit non-zero on the warnings.\n{stdout}");
}

#[test]
fn imported_config_parameter_is_not_checked_when_the_provider_is_outside_the_check_set() {
    // Only the consumer is checked: the provider's config block is unknowable.
    let dir = TempDir::new("config-param-out-of-set");
    dir.write("provider.allium", CONFIG_DEFERRED_PROVIDER);
    dir.write("consumer.allium", CONFIG_TYPO_CONSUMER);

    let consumer = dir.path().join("consumer.allium");
    let (_ok, stdout) = run("check", &[consumer.to_str().unwrap()]);
    assert!(undefined_config_refs(&stdout).is_empty(), "{stdout}");
}

#[test]
fn imported_config_parameter_of_a_module_without_config_warns_only_once() {
    // A module without a config block draws unknownName on `p/config`; the
    // parameter is not reported a second time.
    let dir = TempDir::new("config-param-no-block");
    dir.write("provider.allium", "-- allium: 3\nentity Thing {\n    id: Integer\n}\n");
    dir.write("consumer.allium", CONFIG_TYPO_CONSUMER);

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(undefined_config_refs(&stdout).is_empty(), "{stdout}");
    assert!(
        parse_diagnostics(&stdout).iter().any(|d| d.code == "allium.reference.unknownName"),
        "{stdout}"
    );
}

#[test]
fn lowercase_qualified_name_the_provider_does_not_declare_warns() {
    // `alias/name` parses like a division, so it needs its own check (#141).
    let dir = TempDir::new("lowercase-qualified");
    dir.write(
        "teams.allium",
        "-- allium: 3\n\nentity Team {\n    name: String\n}\n\ndefault Team founders = { name: \"F\" }\n",
    );
    dir.write(
        "roster.allium",
        "-- allium: 3\n\nuse \"./teams.allium\" as team\n\n\
         rule Rename {\n    when: Renamed(new_name)\n    ensures: team/name = new_name\n}\n\n\
         rule Founders {\n    when: Seen(x)\n    ensures: Marked(t: team/founders)\n}\n\n\
         rule Math {\n    when: Calc(a, b)\n    ensures: Result(v: a / b)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let unknown: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.reference.unknownName")
        .collect();
    assert!(
        unknown.iter().any(|d| d.message.contains("team/name")),
        "team/name must warn.\n{stdout}"
    );
    assert_eq!(
        unknown.len(),
        1,
        "default instance `founders` and plain division must not warn.\n{stdout}"
    );
}

// ===========================================================================
// Emissions after the first ensures statement export to importers
// ===========================================================================

// A provider whose rules emit triggers in every position an ensures block
// offers: alone, first-of-two, second-of-two, and after an assignment. Plus
// one trigger emitted only through a `requires: ... otherwise:` clause.
const EMISSIONS_PROVIDER: &str = r#"-- allium: 3
surface Api {
    accepts:
        Do1(x)
        Do2(x)
        Do3(x)
        Do4(form)
}

rule ExportsFirst {
    when: Do1(x)

    ensures: AloneEmitted(value: x)
}

rule EmissionAfterEmission {
    when: Do2(x)

    ensures:
        FirstEmitted(value: x)
        SecondEmitted(value: x)
}

rule EmissionAfterAssignment {
    when: Do3(x)

    ensures:
        x.field = 1
        AfterAssignEmitted(value: x)
}

rule ValidatesForm {
    when: Do4(form)

    requires: form.name != null
        otherwise: ValidationFailed(form, "name_required")

    ensures: FormAccepted(form: form)
}
"#;

const EMISSIONS_CONSUMER: &str = r#"-- allium: 3
use "./provider.allium" as p

rule ConsumesAlone {
    when: p/AloneEmitted(value)

    ensures: R1(value: value)
}

rule ConsumesFirst {
    when: p/FirstEmitted(value)

    ensures: R2(value: value)
}

rule ConsumesSecond {
    when: p/SecondEmitted(value)

    ensures: R3(value: value)
}

rule ConsumesAfterAssign {
    when: p/AfterAssignEmitted(value)

    ensures: R4(value: value)
}

rule ConsumesOtherwise {
    when: p/ValidationFailed(form, reason)

    ensures: R5(form: form)
}
"#;

#[test]
fn triggers_emitted_after_the_first_ensures_statement_export_to_importers() {
    // The export table used to register only the first statement of each
    // ensures block, so consumers of SecondEmitted / AfterAssignEmitted drew
    // false unknownName warnings although the emissions are in the provider's
    // text. All emission statements must export.
    let dir = TempDir::new("ensures-export");
    dir.write("provider.allium", EMISSIONS_PROVIDER);
    dir.write("consumer.allium", EMISSIONS_CONSUMER);

    let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let false_positives: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| {
            (d.code == "allium.reference.unknownName"
                || d.code == "allium.rule.unreachableTrigger")
                && ["SecondEmitted", "AfterAssignEmitted", "ValidationFailed"]
                    .iter()
                    .any(|n| d.message.contains(n))
        })
        .collect();
    assert!(
        false_positives.is_empty(),
        "every emission in an ensures block (and an otherwise: emission) must export.\nGot: {:?}",
        false_positives.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    assert!(ok, "check on the pair should exit 0.\n{stdout}");
}

#[test]
fn a_trigger_the_provider_never_emits_still_warns() {
    // Don't overcorrect: widening the export table must not admit names the
    // provider never mentions anywhere.
    let dir = TempDir::new("ensures-export-guard");
    dir.write("provider.allium", EMISSIONS_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as p\n\n\
         rule ConsumesGhost {\n    when: p/NeverEmitted(value)\n\n    ensures: R(value: value)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("NeverEmitted")),
        "a trigger the provider never mentions must still warn.\n{stdout}"
    );
}

// ===========================================================================
// #107: a field read through a lifecycle-trigger binding. An importer writes
// `when: ticket: base/Ticket.created` (or `.field becomes v`,
// `.status transitions_to s`, or a temporal `.field <= now`, bare or with
// an offset) and reads `ticket.priority` in the rule body. The qualified
// spelling `base/Ticket.priority` never appears, so the qualified pass
// credited nothing and the imported module reported a field its only reader
// reads.
//
// Same oracles as above: the merged single file is the control, the imported
// module alone keeps its warning, and crediting needs a real `use` edge.
// ===========================================================================

const TICKET_107: &str = r#"-- allium: 3

entity Ticket {
    reference: String
    priority: Integer
    severity: Integer
    due_at: Timestamp
    escalated: Boolean
    owner: String
    status: open | closed
}

rule RaiseTicket {
    when: TicketRaised(reference, severity, due_at)
    ensures: Ticket.created(reference: reference, severity: severity, due_at: due_at, escalated: false, status: open)
}

rule CloseTicket {
    when: TicketClosed(ticket)
    requires: ticket.status = open
    ensures: ticket.status = closed
}

surface TicketDesk {
    facing _: Actor
    provides:
        TicketRaised(reference, severity, due_at)
        TicketClosed(ticket)
}
"#;

/// The three lifecycle-trigger forms the issue names, plus the temporal form
/// the reverse channel already types a binding from, bare and with an offset.
/// Each reads `priority` only through the bound name.
const LIFECYCLE_TRIGGERS_107: [(&str, &str); 5] = [
    ("created", "ticket: base/Ticket.created"),
    ("becomes", "ticket: base/Ticket.severity becomes 5"),
    ("transitions", "ticket: base/Ticket.status transitions_to closed"),
    ("temporal", "ticket: base/Ticket.due_at <= now"),
    ("temporal-offset", "ticket: base/Ticket.due_at + 48.hours <= now"),
];

/// The consumer's rule, reading `priority` only through the trigger binding.
fn rule_107(trigger: &str) -> String {
    format!(
        "rule EscalateUrgentTicket {{\n    when: {trigger}\n    requires: ticket.priority > 3\n    ensures: ticket.escalated = true\n}}\n"
    )
}

fn consumer_107(trigger: &str) -> String {
    format!("-- allium: 3\n\nuse \"./base.allium\" as base\n\n{}", rule_107(trigger))
}

/// The equivalent single file: the consumer's rule with the alias dropped.
fn merged_107(trigger: &str) -> String {
    format!("{TICKET_107}\n{}", rule_107(&trigger.replace("base/", "")))
}

fn unused_field_messages(stdout: &str) -> Vec<String> {
    let mut out: Vec<String> = parse_diagnostics(stdout)
        .into_iter()
        .filter(|d| d.code == "allium.field.unused")
        .map(|d| d.message)
        .collect();
    out.sort();
    out
}

#[test]
fn lifecycle_trigger_binding_read_matches_the_merged_single_file_control() {
    for (label, trigger) in LIFECYCLE_TRIGGERS_107 {
        let pair = TempDir::new(&format!("lifecycle-bound-pair-{label}"));
        pair.write("base.allium", TICKET_107);
        pair.write("consumer.allium", &consumer_107(trigger));
        let (_ok, pair_out) = run("check", &[pair.path().to_str().unwrap()]);

        let one = TempDir::new(&format!("lifecycle-bound-merged-{label}"));
        one.write("merged.allium", &merged_107(trigger));
        let (_ok, one_out) = run("check", &[&one.file("merged.allium")]);

        let from_pair = unused_field_messages(&pair_out);
        let from_one = unused_field_messages(&one_out);
        assert!(
            !from_pair.iter().any(|m| m.contains("Ticket.priority")),
            "[{label}] `ticket.priority` is read off a binding typed by `{trigger}`.\n{pair_out}"
        );
        assert_eq!(
            from_pair, from_one,
            "[{label}] the pair must report exactly what the equivalent one-file spec reports"
        );
        // Precision: the oracle is not vacuous — `owner` is read by nobody and
        // stays reported on both sides.
        assert!(
            from_pair.iter().any(|m| m.contains("Ticket.owner")),
            "[{label}] `owner` is never read and must still be reported.\n{pair_out}"
        );
    }
}

#[test]
fn lifecycle_trigger_binding_imported_module_alone_keeps_its_warning() {
    let dir = TempDir::new("lifecycle-bound-alone");
    dir.write("base.allium", TICKET_107);

    let (_ok, stdout) = run("check", &[&dir.file("base.allium")]);
    assert!(
        unused_field_messages(&stdout).iter().any(|m| m.contains("Ticket.priority")),
        "checked alone, base.allium has no reader for `priority` and must still warn.\n{stdout}"
    );
}

#[test]
fn lifecycle_trigger_binding_without_import_edge_credits_nothing() {
    // The `gate_no_import_edge_means_no_credit` guard, for the bound read: the
    // co-supplied file names `Ticket` bare and has no `use` edge.
    for (label, trigger) in LIFECYCLE_TRIGGERS_107 {
        let dir = TempDir::new(&format!("lifecycle-bound-no-edge-{label}"));
        dir.write("base.allium", TICKET_107);
        dir.write(
            "unrelated.allium",
            &format!("-- allium: 3\n\n{}", rule_107(&trigger.replace("base/", ""))),
        );

        let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
        assert!(
            unused_field_messages(&stdout).iter().any(|m| m.contains("Ticket.priority")),
            "[{label}] without a `use` edge, a co-supplied file's bound read must not credit.\n{stdout}"
        );
    }
}

// ===========================================================================
// related-surface links resolve through an alias
// ===========================================================================

const RELATED_PROVIDER: &str = r#"-- allium: 3
entity User {
    name: String
}

surface MergeWizard {
    facing admin: User

    context source: User

    exposes:
        source.name
}
"#;

// The related: entry is the documented construct for linking to another
// surface, and qualified names are the documented cross-module reference
// form; the expression selects the instance the target's context binds to.
const RELATED_CONSUMER: &str = r#"-- allium: 3
use "./provider.allium" as merge

entity Refusal {
    sso_user: merge/User?
    label: String
}

surface RefusalQueue {
    facing admin: merge/User

    context refusal: Refusal

    exposes:
        refusal.label

    related:
        merge/MergeWizard(refusal.sso_user) when refusal.sso_user != null
}
"#;

#[test]
fn qualified_related_surface_link_resolves() {
    let dir = TempDir::new("related-surface");
    dir.write("provider.allium", RELATED_PROVIDER);
    dir.write("consumer.allium", RELATED_CONSUMER);

    let (ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    let false_positives: Vec<_> = parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| {
            d.code == "allium.reference.unknownName"
                || d.code == "allium.surface.relatedUndefined"
        })
        .collect();
    assert!(
        false_positives.is_empty(),
        "a related: link to a surface the imported module declares must resolve.\nGot: {:?}",
        false_positives.iter().map(|d| &d.message).collect::<Vec<_>>()
    );
    assert!(ok, "check on the pair should exit 0.\n{stdout}");
}

#[test]
fn merged_single_file_oracle_accepts_the_related_link() {
    // The merged one-file control: the pair above must produce exactly what
    // this produces (nothing).
    let dir = TempDir::new("related-surface-oracle");
    dir.write(
        "merged.allium",
        "-- allium: 3\nentity User {\n    name: String\n}\n\n\
         entity Refusal {\n    sso_user: User?\n    label: String\n}\n\n\
         surface MergeWizard {\n    facing admin: User\n\n    context source: User\n\n    exposes:\n        source.name\n}\n\n\
         surface RefusalQueue {\n    facing admin: User\n\n    context refusal: Refusal\n\n    exposes:\n        refusal.label\n\n    related:\n        MergeWizard(refusal.sso_user) when refusal.sso_user != null\n}\n",
    );

    let (ok, stdout) = run("check", &[&dir.file("merged.allium")]);
    assert!(
        !parse_diagnostics(&stdout).iter().any(|d| {
            d.code == "allium.surface.relatedUndefined"
                || d.code == "allium.reference.unknownName"
        }),
        "the one-file control must accept the same link.\n{stdout}"
    );
    assert!(ok, "check on the merged file should exit 0.\n{stdout}");
}

#[test]
fn a_related_link_to_a_surface_the_provider_never_declares_still_warns() {
    // Don't overcorrect: membership still fails for a surface name the
    // provider never mentions.
    let dir = TempDir::new("related-surface-guard");
    dir.write("provider.allium", RELATED_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as merge\n\n\
         entity Refusal {\n    sso_user: merge/User?\n    label: String\n}\n\n\
         surface RefusalQueue {\n    facing admin: merge/User\n\n    context refusal: Refusal\n\n    exposes:\n        refusal.label\n\n    related:\n        merge/NoSuchSurface(refusal.sso_user) when refusal.sso_user != null\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("NoSuchSurface")),
        "a surface name the provider never declares must still warn.\n{stdout}"
    );
}

#[test]
fn unqualified_related_link_stays_local() {
    // The local check is untouched: an unqualified related: entry resolves
    // against this file's surfaces only, import or no import.
    let dir = TempDir::new("related-surface-local");
    dir.write("provider.allium", RELATED_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as merge\n\n\
         entity Refusal {\n    sso_user: merge/User?\n    label: String\n}\n\n\
         surface RefusalQueue {\n    facing admin: merge/User\n\n    context refusal: Refusal\n\n    exposes:\n        refusal.label\n\n    related:\n        MergeWizard(refusal.sso_user) when refusal.sso_user != null\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.surface.relatedUndefined" && d.message.contains("MergeWizard")),
        "an unqualified related: entry must still resolve locally only.\n{stdout}"
    );
}

#[test]
fn a_qualified_surface_name_outside_related_is_disclosed_behaviour() {
    // Disclosed side effect of offering surfaces: membership is a
    // name-existence check, not a kind check, so a qualified reference to a
    // surface name draws no unknownName even where a surface makes no sense
    // (here a when: subscription). A future kind-aware refinement should
    // flip this pin consciously.
    let dir = TempDir::new("related-surface-kindless");
    dir.write("provider.allium", RELATED_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as merge\n\n\
         rule ReactsToWizard {\n    when: merge/MergeWizard(user)\n\n    ensures: Logged(user: user)\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        !parse_diagnostics(&stdout)
            .iter()
            .any(|d| d.code == "allium.reference.unknownName" && d.message.contains("MergeWizard")),
        "surface names are offered by name-existence, not by kind.\n{stdout}"
    );
}

#[test]
fn a_default_typed_to_an_imported_surface_is_disclosed_behaviour() {
    // The other disclosed position: a default literal typed to an imported
    // surface loses its unknownName warning along with every other qualified
    // reference to the name, and nothing replaces it — surfaces carry no
    // field schema, so the literal's fields go unvalidated
    // (allium.default.unknownField fires only for entity-typed defaults).
    // Deferred-root-typed defaults already behave the same way. A future
    // kind-aware refinement should flip this pin consciously.
    let dir = TempDir::new("related-surface-default");
    dir.write("provider.allium", RELATED_PROVIDER);
    dir.write(
        "consumer.allium",
        "-- allium: 3\nuse \"./provider.allium\" as merge\n\n\
         default merge/MergeWizard fallback = { nam: \"typo\" }\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        !parse_diagnostics(&stdout).iter().any(|d| {
            (d.code == "allium.reference.unknownName" && d.message.contains("MergeWizard"))
                || d.code == "allium.default.unknownField"
        }),
        "a surface-typed default resolves by name and gets no field validation.\n{stdout}"
    );
}

// ===========================================================================
// A field read across the boundary through a *bound* name. A surface writes
// `context shelf: shelves/Shelf` and reads `shelf.copies`; a rule subscribing
// to a trigger that surface provides reads the same relationship off its own
// trigger binding. The qualified spelling `shelves/Shelf.copies` appears at
// neither site, so the qualified pass credits nothing and the imported module
// reports a field unused that its only reader iterates. Found downstream in
// friend-mesh, where `Group.messages` is read exactly this way.
//
// Same oracles as everywhere above: the merged single file is the control, the
// imported module alone keeps its warning, and crediting needs a real `use`
// edge.
// ===========================================================================

fn unused_fields(stdout: &str) -> Vec<String> {
    parse_diagnostics(stdout)
        .into_iter()
        .filter(|d| d.code == "allium.field.unused")
        .map(|d| d.message)
        .collect()
}

const SHELF_BOUND: &str = r#"-- allium: 3

entity Shelf {
    name: String
    copies: Copy with shelf = this
    catalogue_key: String
}

entity Copy {
    title: String
    shelf: Shelf
}
"#;

const CONSOLE_BOUND: &str = r#"-- allium: 3

use "./shelf.allium" as shelves

surface ShelfView {
    context shelf: shelves/Shelf

    exposes:
        shelf.name
        shelf.copies
}
"#;

const MERGED_BOUND: &str = r#"-- allium: 3

entity Shelf {
    name: String
    copies: Copy with shelf = this
    catalogue_key: String
}

entity Copy {
    title: String
    shelf: Shelf
}

surface ShelfView {
    context shelf: Shelf

    exposes:
        shelf.name
        shelf.copies
}
"#;

#[test]
fn bound_context_read_credits_imported_field() {
    let dir = TempDir::new("bound-pair");
    dir.write("shelf.allium", SHELF_BOUND);
    dir.write("console.allium", CONSOLE_BOUND);

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        !unused_fields(&stdout).iter().any(|m| m.contains("Shelf.copies")),
        "`shelf.copies` is read off a context binding typed to the imported entity.\n{stdout}"
    );
}

#[test]
fn bound_read_leaves_an_unreferenced_field_reported() {
    // Precision: crediting `copies` must not credit the rest of the entity.
    let dir = TempDir::new("bound-precision");
    dir.write("shelf.allium", SHELF_BOUND);
    dir.write("console.allium", CONSOLE_BOUND);

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        unused_fields(&stdout).iter().any(|m| m.contains("Shelf.catalogue_key")),
        "`catalogue_key` is read by nobody and must still be reported.\n{stdout}"
    );
}

#[test]
fn bound_read_matches_the_merged_single_file_control() {
    let pair = TempDir::new("bound-pair-oracle");
    pair.write("shelf.allium", SHELF_BOUND);
    pair.write("console.allium", CONSOLE_BOUND);
    let (_ok, pair_out) = run("check", &[pair.path().to_str().unwrap()]);

    let one = TempDir::new("bound-merged");
    one.write("merged.allium", MERGED_BOUND);
    let (_ok, one_out) = run("check", &[&one.file("merged.allium")]);

    let mut from_pair = unused_fields(&pair_out);
    let mut from_one = unused_fields(&one_out);
    from_pair.sort();
    from_one.sort();
    assert_eq!(
        from_pair, from_one,
        "the pair must report exactly what the equivalent one-file spec reports"
    );
}

#[test]
fn bound_read_imported_module_alone_keeps_its_warning() {
    let dir = TempDir::new("bound-alone");
    dir.write("shelf.allium", SHELF_BOUND);

    let (_ok, stdout) = run("check", &[&dir.file("shelf.allium")]);
    assert!(
        unused_fields(&stdout).iter().any(|m| m.contains("Shelf.copies")),
        "checked alone, shelf.allium has no reader for `copies` and must still warn.\n{stdout}"
    );
}

#[test]
fn gate_no_import_edge_means_no_field_credit() {
    // The `gate_no_import_edge_means_no_credit` guard, for the bound read.
    let dir = TempDir::new("bound-no-edge");
    dir.write("shelf.allium", SHELF_BOUND);
    dir.write(
        "unrelated.allium",
        "-- allium: 3\n\nsurface Stray {\n    context shelf: Shelf\n\n    exposes:\n        shelf.copies\n}\n",
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        unused_fields(&stdout).iter().any(|m| m.contains("Shelf.copies")),
        "without a `use` edge, a co-supplied file's bound read must not credit.\n{stdout}"
    );
}

#[test]
fn rule_trigger_binding_read_credits_imported_field() {
    // The read is in a rule: `shelf` is bound by the trigger, which the
    // importer's own surface typed by passing its `context` binding as the
    // argument. This is friend-mesh's `Group.members` shape.
    let dir = TempDir::new("bound-rule");
    dir.write("shelf.allium", SHELF_BOUND);
    dir.write(
        "console.allium",
        r#"-- allium: 3

use "./shelf.allium" as shelves

surface Desk {
    context shelf: shelves/Shelf

    provides:
        Audit(shelf)
}

rule DoAudit {
    when: Audit(shelf)

    ensures:
        for c in shelf.copies:
            Noted(copy: c)
}
"#,
    );

    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    assert!(
        !unused_fields(&stdout).iter().any(|m| m.contains("Shelf.copies")),
        "a rule binding typed by its trigger reads `shelf.copies`.\n{stdout}"
    );
}

// #141 by scope, as #137 did for `alias.Member`: `team / name` is a lowercase
// qualified reference only where no binding spelled `team` is in scope. Each
// form is a pair: with the binding the division is arithmetic and draws
// nothing; with the binding renamed, the same text names the alias and warns.
const LOWERCASE_TEAMS: &str =
    "-- allium: 3\n\nentity Team {\n    name: String\n}\n\ndefault Team founders = { name: \"F\" }\n";

const DIVISION_FORMS: [(&str, &str); 5] = [
    (
        "entity field",
        "entity Order {\n    {b}: Integer\n    size: Integer\n    share: team/size\n}\n",
    ),
    (
        "trigger parameter",
        "rule Split {\n    when: Halve({b}, size)\n    ensures: Shares(each: team/size)\n}\n",
    ),
    (
        "for binding",
        "rule Each {\n    when: Sum(orders, size)\n    for {b} in orders:\n        ensures: Seen(x: team/size)\n}\n",
    ),
    (
        "let binding",
        "rule Ratio {\n    when: Calc(a, size)\n    let {b} = a\n    ensures: Seen(x: team/size)\n}\n",
    ),
    (
        "lambda parameter",
        "rule Any {\n    when: Check(xs, size)\n    requires: xs.any({b} => team/size > 1)\n    ensures: Done()\n}\n",
    ),
];

fn lowercase_unknown_names(label: &str, body: &str) -> Vec<String> {
    let dir = TempDir::new(&format!("i141-{}", label.replace(' ', "-")));
    dir.write("teams.allium", LOWERCASE_TEAMS);
    dir.write(
        "roster.allium",
        &format!("-- allium: 3\n\nuse \"./teams.allium\" as team\n\n{body}"),
    );
    let (_ok, stdout) = run("check", &[dir.path().to_str().unwrap()]);
    parse_diagnostics(&stdout)
        .into_iter()
        .filter(|d| d.code == "allium.reference.unknownName")
        .map(|d| d.message)
        .collect()
}

#[test]
fn a_binding_spelled_like_the_alias_makes_the_slash_a_division() {
    for (form, template) in DIVISION_FORMS {
        let found = lowercase_unknown_names(form, &template.replace("{b}", "team"));
        assert!(found.is_empty(), "{form}: `team/size` divides the bound `team`: {found:?}");
    }
}

#[test]
fn without_the_binding_the_slash_names_the_alias() {
    for (form, template) in DIVISION_FORMS {
        let found = lowercase_unknown_names(form, &template.replace("{b}", "other"));
        assert!(
            found.iter().any(|m| m.contains("team/size")),
            "{form}: `team/size` can only mean the alias: {found:?}"
        );
    }
}

#[test]
fn a_spaced_slash_is_always_a_division() {
    for (form, template) in DIVISION_FORMS {
        let spaced = template.replace("{b}", "other").replace("team/size", "team / size");
        let found = lowercase_unknown_names(&format!("{form} spaced"), &spaced);
        assert!(found.is_empty(), "{form}: `team / size` reads as division: {found:?}");
    }
}
