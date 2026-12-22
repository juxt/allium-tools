//! End-to-end smoke tests for the `check`/`analyse`/`parse` commands: run the
//! real binary on a written-out spec and assert the exit-code and output-shape
//! contract. These guard the CLI surface itself (JSON envelope, exit codes),
//! which the in-process analyser tests never exercise.

use std::fs;
use std::process::Command;

fn allium() -> Command {
    Command::new(env!("CARGO_BIN_EXE_allium"))
}

/// A throwaway spec file under the OS temp dir, removed on drop.
struct SpecFile {
    path: std::path::PathBuf,
}
impl SpecFile {
    fn new(tag: &str, content: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "allium-smoke-{tag}-{}.allium",
            std::process::id()
        ));
        fs::write(&path, content).unwrap();
        Self { path }
    }
    fn arg(&self) -> String {
        self.path.to_string_lossy().into_owned()
    }
}
impl Drop for SpecFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

const VALID: &str = "-- allium: 3\n\n\
    entity Job {\n    status: pending | done\n    transitions status { pending -> done  terminal: done }\n}\n\n\
    rule CreateJob {\n    when: JobRequested()\n    ensures: Job.created(status: pending)\n}\n\n\
    rule Finish {\n    when: j: Job.status becomes pending\n    ensures: j.status = done\n}\n\n\
    surface JobIntake {\n    provides:\n        JobRequested()\n}\n";

// References an undeclared entity `Ghost`, which is an error-severity diagnostic.
const BROKEN: &str = "-- allium: 3\n\n\
    rule R {\n    when: Go()\n    ensures: Ghost.created(status: pending)\n}\n";

// Does not parse: an entity block left open at end of file.
const UNPARSEABLE: &str = "-- allium: 3\n\nentity Broken {\n";

#[test]
fn check_valid_spec_exits_zero_with_empty_reports() {
    let spec = SpecFile::new("valid", VALID);
    let out = allium().arg("check").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "expected exit 0, got {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"command\": \"check\""), "missing command envelope: {stdout}");
    assert!(stdout.contains("\"diagnostics\": []"), "expected no diagnostics: {stdout}");
    assert!(stdout.contains("\"findings\": []"), "expected no findings: {stdout}");
}

#[test]
fn check_spec_with_error_exits_one_and_names_the_offender() {
    let spec = SpecFile::new("broken", BROKEN);
    let out = allium().arg("check").arg(spec.arg()).output().expect("spawn allium");
    assert_eq!(out.status.code(), Some(1), "an error-severity diagnostic should exit 1");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("allium.rule.undefinedTypeReference"), "expected the type-ref error: {stdout}");
    assert!(stdout.contains("\"severity\": \"error\""), "expected an error severity: {stdout}");
    assert!(stdout.contains("Ghost"), "diagnostic should name the offending reference: {stdout}");
}

#[test]
fn analyse_valid_spec_emits_the_json_envelope() {
    let spec = SpecFile::new("analyse", VALID);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "expected exit 0, got {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    for key in ["\"command\"", "\"diagnostics\"", "\"findings\""] {
        assert!(stdout.contains(key), "analyse output missing {key}: {stdout}");
    }
    // Output must be a single well-formed JSON document.
    serde_json::from_str::<serde_json::Value>(stdout.trim())
        .expect("analyse stdout should be valid JSON");
}

#[test]
fn parse_valid_spec_exits_zero() {
    let spec = SpecFile::new("parse", VALID);
    let out = allium().arg("parse").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "expected exit 0 on a well-formed spec, got {:?}", out.status);
}

// Regression for #80: the single-file commands (`plan`, `model`, `parse`)
// must not launder a parse failure into a plausible-looking empty success.
// A spec that does not parse exits non-zero and surfaces the diagnostic in
// its JSON output, so a consumer cannot mistake "unparseable garbage" for
// "valid spec with nothing to report".

#[test]
fn single_file_commands_exit_nonzero_on_unparseable_spec() {
    for command in ["plan", "model", "parse"] {
        let spec = SpecFile::new(&format!("unparseable-{command}"), UNPARSEABLE);
        let out = allium().arg(command).arg(spec.arg()).output().expect("spawn allium");
        assert_eq!(
            out.status.code(),
            Some(1),
            "{command} on an unparseable spec should exit 1, got {:?}",
            out.status
        );
    }
}

#[test]
fn plan_surfaces_parse_diagnostics_in_its_json() {
    let spec = SpecFile::new("plan-unparseable", UNPARSEABLE);
    let out = allium().arg("plan").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("plan stdout should be valid JSON");
    let diags = json["diagnostics"].as_array().expect("plan output should carry a diagnostics array");
    assert!(
        diags.iter().any(|d| d["severity"] == "error"),
        "plan should surface the parse error in its diagnostics: {stdout}"
    );
    // The empty obligation set must be accompanied by the error, not stand alone.
    assert_eq!(json["obligations"].as_array().map(Vec::len), Some(0));
}

#[test]
fn plan_valid_spec_exits_zero_with_empty_diagnostics() {
    let spec = SpecFile::new("plan-valid", VALID);
    let out = allium().arg("plan").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "a valid spec should exit 0, got {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("plan stdout should be valid JSON");
    assert_eq!(
        json["diagnostics"].as_array().map(Vec::len),
        Some(0),
        "a valid spec should carry an empty diagnostics array: {stdout}"
    );
}

// ---------------------------------------------------------------------------
// v4 diagnostic format — the unified, LLM-facing shape. These lock the schema
// (code / lowercase severity / resolved location / structural fix), the
// de-duplication, the retained gate keywords, and the absence of em-dashes, so
// a later refactor cannot silently regress the format an LLM consumer relies on.
// ---------------------------------------------------------------------------

// The September v4 checker no longer runs under `check`: a file tagged `-- allium: 4` is checked by
// the v4 explorer (decided 2026-12-21, CLI1 and CLI6). Its diagnostics are still reported by
// `analyse`, so the tests below that once ran `check` on September syntax run `analyse`.
const V4_UNDECLARED: &str = "-- allium: 4\n\
    component C\n  observable state x : Number\n  invariant i means y >= 0\nend\n";

const V4_CONTRADICTION: &str = "-- allium: 4\n\
    component C\n  observable state x : Number\n\
    invariant lo means x >= 10\n  invariant hi means x <= 5\nend\n";

// `bal` is undeclared and referenced twice in one invariant (same item span),
// which previously produced two identical warnings.
const V4_DUP: &str = "-- allium: 4\n\
    component C\n  entity E\n  observable state x(E) : Number\n\
    invariant i means every p :: every q :: bal(q) = bal(p)\nend\n";

fn one_diag(stdout: &str) -> serde_json::Value {
    let json: serde_json::Value =
        serde_json::from_str(stdout.trim()).expect("v4 output should be valid JSON");
    let diags = json["diagnostics"].as_array().expect("diagnostics array");
    assert!(!diags.is_empty(), "expected at least one diagnostic: {stdout}");
    diags[0].clone()
}

#[test]
fn v4_check_diagnostic_uses_unified_shape() {
    let spec = SpecFile::new("v4-undeclared", V4_UNDECLARED);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let d = one_diag(&stdout);
    assert_eq!(d["code"], "undeclared-name", "stable code expected: {stdout}");
    assert_eq!(d["severity"], "warning", "severity must be lowercase: {stdout}");
    // location is the standard `file:line:col` string, not a sub-object
    let loc = d["location"].as_str().expect(&format!("location is a file:line:col string: {stdout}"));
    let (file, line, col) = split_location(loc);
    assert!(file.ends_with(".allium"), "location names the file: {loc}");
    assert!(line.parse::<u32>().is_ok(), "location has a line number: {loc}");
    assert!(col.parse::<u32>().is_ok(), "location has a column number: {loc}");
    assert!(d.get("location").and_then(|l| l.as_object()).is_none(), "location must not be a sub-object: {stdout}");
    assert!(d["fix"].is_string(), "a structural fix string expected: {stdout}");
    assert!(d.get("span").is_none(), "raw byte span must not appear: {stdout}");
    assert!(
        d["message"].as_str().unwrap().contains("not a declared name"),
        "message names the problem: {stdout}"
    );
}

#[test]
fn v4_contradiction_carries_code_fix_and_keeps_gate_keyword() {
    let spec = SpecFile::new("v4-contradiction", V4_CONTRADICTION);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    assert_eq!(out.status.code(), Some(1), "a contradiction must fail the gate (exit 1)");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
    let diags = json["diagnostics"].as_array().expect("diagnostics array");
    let c = diags
        .iter()
        .find(|d| d["code"] == "contradictory-invariants")
        .unwrap_or_else(|| panic!("expected a contradictory-invariants diagnostic: {stdout}"));
    assert!(c["fix"].is_string(), "contradiction should carry a structural fix: {stdout}");
    assert!(
        c["message"].as_str().unwrap().contains("CONTRADICTORY"),
        "gate keyword CONTRADICTORY must stay in the message: {stdout}"
    );
    // Component `C` is on line 2 (line 1 is the version marker). A resolved location, not the old
    // {0,0} stub that reported line 1 for every component-level contradiction.
    let (_, line, _) = split_location(c["location"].as_str().expect("location is a string"));
    assert_eq!(line, "2", "contradiction should resolve to the component's real line: {stdout}");
}

#[test]
fn v4_identical_diagnostics_are_deduplicated() {
    let spec = SpecFile::new("v4-dup", V4_DUP);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
    let diags = json["diagnostics"].as_array().expect("diagnostics array");
    let bal = diags
        .iter()
        .filter(|d| d["message"].as_str().map(|m| m.contains("`bal`")).unwrap_or(false))
        .count();
    assert_eq!(bal, 1, "the duplicate undeclared-name warning should be de-duplicated: {stdout}");
}

/// Split a `file:line:col` location into its three parts (rsplit, so a unix path with no colons is safe).
fn split_location(loc: &str) -> (String, String, String) {
    let parts: Vec<&str> = loc.rsplitn(3, ':').collect(); // [col, line, file...]
    assert_eq!(parts.len(), 3, "location must be `file:line:col`, got `{loc}`");
    (parts[2].to_string(), parts[1].to_string(), parts[0].to_string())
}

fn diags_of(command: &str, name: &str, src: &str) -> Vec<serde_json::Value> {
    let spec = SpecFile::new(name, src);
    let out = allium().arg(command).arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).unwrap_or_else(|_| panic!("valid JSON: {stdout}"));
    json["diagnostics"].as_array().cloned().unwrap_or_default()
}

#[test]
fn no_diagnostic_appears_more_than_once() {
    // exact-duplicate guard across several specs: no two diagnostics share (code, message, location).
    for (name, src, cmd) in [
        ("nodup-dup", V4_DUP, "analyse"),
        ("nodup-undecl", V4_UNDECLARED, "analyse"),
        ("nodup-contra", V4_CONTRADICTION, "analyse"),
    ] {
        let ds = diags_of(cmd, name, src);
        let mut seen = std::collections::HashSet::new();
        for d in &ds {
            let key = (d["code"].clone(), d["message"].clone(), d["location"].clone());
            assert!(seen.insert(key), "duplicate diagnostic in `{name}`: {d}");
        }
    }
}

// (unique per-test tags below: SpecFile keys its temp path by tag+pid, so tests must not share tags)

#[test]
fn every_warning_carries_a_code() {
    // regression guard for the "warnings without a code" gap: no warning may have a null/absent code.
    for (name, src, cmd) in [
        ("codes-dup", V4_DUP, "analyse"),
        ("codes-undecl", V4_UNDECLARED, "analyse"),
        ("codes-entity", V4_UNDECLARED_ENTITY, "analyse"),
        ("codes-contra", V4_CONTRADICTION, "analyse"),
    ] {
        for d in diags_of(cmd, name, src) {
            if d["severity"] == "warning" {
                assert!(
                    d["code"].as_str().map(|c| !c.is_empty()).unwrap_or(false),
                    "warning without a code in `{name}`: {d}"
                );
            }
        }
    }
}

// Two 3-entity relational invariants an action disturbs: each should be flagged at ITS OWN line, not all
// stacked on the component's line (which made distinct warnings look like duplicates).
const MULTI_REL: &str = "-- allium: 4\n\
    component M\n  entity A\n  entity B\n\
    observable state r(A, B) : bool\n  observable state s(A, B) : bool\n\
    invariant i1 means every x : A :: every y : A :: every z : B :: (r(x, z) and r(y, z)) implies x = y\n\
    invariant i2 means every x : A :: every y : A :: every z : B :: (s(x, z) and s(y, z)) implies x = y\n\
    action act(a : A, b : B) ensures r(a, b) and s(a, b)\nend\n";

#[test]
fn same_kind_warnings_get_distinct_locations() {
    let ds = diags_of("analyse", "multi-rel", MULTI_REL);
    let locs: Vec<&str> = ds
        .iter()
        .filter(|d| d["code"] == "unchecked-relational")
        .map(|d| d["location"].as_str().unwrap())
        .collect();
    assert!(locs.len() >= 2, "expected two unchecked-relational warnings: {ds:?}");
    let distinct: std::collections::HashSet<_> = locs.iter().collect();
    assert_eq!(distinct.len(), locs.len(), "each invariant's warning must point at its own line, not the component's: {locs:?}");
}

#[test]
fn location_is_a_file_line_col_string_everywhere() {
    for (name, src, cmd) in [("loc-undecl", V4_UNDECLARED, "analyse"), ("loc-contra", V4_CONTRADICTION, "analyse")] {
        for d in diags_of(cmd, name, src) {
            let loc = d["location"].as_str().unwrap_or_else(|| panic!("location must be a string in `{name}`: {d}"));
            let (_, line, col) = split_location(loc);
            assert!(line.parse::<u32>().is_ok() && col.parse::<u32>().is_ok(), "`{loc}` is not file:line:col");
        }
    }
}

#[test]
fn v4_messages_have_no_em_dashes() {
    for (tag, src, cmd) in [
        ("undeclared", V4_UNDECLARED, "analyse"),
        ("contradiction", V4_CONTRADICTION, "analyse"),
    ] {
        let spec = SpecFile::new(&format!("v4-emdash-{tag}"), src);
        let out = allium().arg(cmd).arg(spec.arg()).output().expect("spawn allium");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
        for d in json["diagnostics"].as_array().unwrap_or(&vec![]) {
            for key in ["message", "fix"] {
                if let Some(s) = d[key].as_str() {
                    assert!(!s.contains('\u{2014}'), "em-dash in {key}: {s}");
                }
            }
        }
    }
}

// A malformed predicate body (here a dangling operator) must NOT pass silently: it constrains
// nothing, so a clean check would mean nothing. It is surfaced with the `malformed-predicate` code.
const V4_MALFORMED: &str = "-- allium: 4\n\
    component C\n  observable state emi : Number\n  invariant i means emi +\nend\n";

#[test]
fn v4_malformed_predicate_is_not_silently_accepted() {
    let spec = SpecFile::new("v4-malformed", V4_MALFORMED);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
    let diags = json["diagnostics"].as_array().expect("diagnostics array");
    assert!(
        diags.iter().any(|d| d["code"] == "malformed-predicate"),
        "a dangling-operator predicate must be flagged, not accepted silently: {stdout}"
    );
}

// A state whose entity sort is undeclared (`observable state x(Ghost)` with no `entity Ghost`) is
// meaningless; it must be flagged, not accepted silently.
const V4_UNDECLARED_ENTITY: &str = "-- allium: 4\n\
    component C\n  observable state x(Ghost) : Number\n  invariant i means every p :: x(p) >= 0\nend\n";

#[test]
fn v4_undeclared_entity_sort_is_flagged() {
    let spec = SpecFile::new("v4-undeclared-entity", V4_UNDECLARED_ENTITY);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");
    assert!(
        json["diagnostics"].as_array().unwrap().iter().any(|d| d["code"] == "undeclared-entity"),
        "a state over an undeclared entity sort must be flagged: {stdout}"
    );
}

// `parse` and `model` now run the v4 pipeline on a v4 spec (not the v3 grammar): `parse` dumps the
// v4 AST, `model` extracts the v4 component/state/objective domain model. Neither emits the old
// misleading v3-grammar error ("invariant name must start with an uppercase letter").
const V4_MINIMAL: &str = "-- allium: 4\ncomponent C\n  entity E\n  observable state x(E) : Number\n  invariant i means every p :: x(p) >= 0\n  objective drained within eod\nend\n";

#[test]
fn parse_supports_v4_and_dumps_the_ast() {
    let spec = SpecFile::new("v4-parse", V4_MINIMAL);
    let out = allium().arg("parse").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "parse on a valid v4 spec should exit 0, got {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("parse v4 output should be valid JSON");
    assert_eq!(json["language_version"], 4, "should report v4: {stdout}");
    assert!(json["module"]["decls"].is_array(), "should dump the v4 module AST: {stdout}");
    assert!(!stdout.contains("uppercase letter"), "must not emit v3-grammar errors: {stdout}");
}

#[test]
fn model_supports_v4_and_extracts_the_domain_model() {
    let spec = SpecFile::new("v4-model", V4_MINIMAL);
    let out = allium().arg("model").arg(spec.arg()).output().expect("spawn allium");
    assert!(out.status.success(), "model on a valid v4 spec should exit 0, got {:?}", out.status);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("model v4 output should be valid JSON");
    assert_eq!(json["version"], 4, "should report v4: {stdout}");
    let comp = &json["components"][0];
    assert_eq!(comp["name"], "C", "component name: {stdout}");
    assert_eq!(comp["entities"][0], "E", "entity extracted: {stdout}");
    assert_eq!(comp["states"][0]["name"], "x", "state extracted: {stdout}");
    assert_eq!(comp["states"][0]["sort"], "E", "state sort extracted: {stdout}");
    assert_eq!(comp["objectives"][0]["goal"], "drained", "objective extracted: {stdout}");
    assert!(!stdout.contains("uppercase letter"), "must not emit v3-grammar errors: {stdout}");
}

// Advisories read as advisories, not warnings. `analyse` puts coverage ("what was verified, in
// which tier") in its own `coverage` field, and design advisories like vacuous-component carry
// `severity: info` so they never pollute the warning stream or affect the exit code.
const V4_ADVISORY: &str = "-- allium: 4\ncomponent Account\n  observable state reserve : Number\n  invariant nn means reserve >= 0\n  action withdraw ensures reserve = old(reserve) - 1\nend\n";

#[test]
fn analyse_reports_coverage_separately_and_advisories_as_info() {
    let spec = SpecFile::new("v4-advisory", V4_ADVISORY);
    let out = allium().arg("analyse").arg(spec.arg()).output().expect("spawn allium");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json: serde_json::Value = serde_json::from_str(stdout.trim()).expect("valid JSON");

    // Coverage is its own field, not a diagnostic.
    let coverage = json["coverage"].as_array().expect("a coverage field");
    assert!(
        coverage.iter().any(|c| c["code"] == "coverage" && c["severity"] == "info"),
        "coverage should be an info entry in the coverage field: {stdout}"
    );
    let diags = json["diagnostics"].as_array().unwrap();
    assert!(
        !diags.iter().any(|d| d["code"] == "coverage"),
        "coverage must not appear in the diagnostics stream: {stdout}"
    );
    // The vacuous-component advisory is info severity, not a warning.
    assert!(
        diags.iter().any(|d| d["code"] == "vacuous-component" && d["severity"] == "info"),
        "vacuous-component should be an advisory (info), not a warning: {stdout}"
    );
}

// Exit code gates on real problems: a warning fails the run, advisories/coverage do not.
const V4_CLEAN: &str = "-- allium: 4\ncomponent C\n  observable state n : Number\n  invariant nn means n >= 0\n  init means n = 5\n  action step\n    requires n >= 1\n    ensures n = old(n) - 1\n  objective drained within eod measure n decreasing\nend\n";

#[test]
fn v4_exit_code_gates_on_warnings_not_advisories() {
    // A clean spec whose only output is info + coverage exits 0, on both commands.
    for command in ["analyse"] {
        let spec = SpecFile::new(&format!("v4-clean-{command}"), V4_CLEAN);
        let out = allium().arg(command).arg(spec.arg()).output().expect("spawn allium");
        assert!(out.status.success(), "{command} on a clean spec (advisories/coverage only) should exit 0: {:?}", out.status);
    }
    // A spec with a warning (undeclared name) fails, on both commands.
    for command in ["analyse"] {
        let spec = SpecFile::new(&format!("v4-warn-{command}"), V4_UNDECLARED);
        let out = allium().arg(command).arg(spec.arg()).output().expect("spawn allium");
        assert_eq!(out.status.code(), Some(1), "{command} on a spec with a warning should exit 1");
    }
}
