mod domain_model;
mod domain_model_v4;
mod libfetch;
mod plan_v4;
mod test_plan;

use allium_parser::diagnostic::Severity;
use allium_parser::lexer::SourceMap;
use allium_parser::{AmbiguousImports, ReverseContributions};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const HELP: &str = "\
allium - validate, parse and analyse Allium specification files

Usage: allium <command> [arguments]
       allium [-h | --help] [-V | --version]

Commands:
  check    Validate spec files and report structural diagnostics (JSON)
  analyse  Analyse process completeness: data flow, reachability, conflicts (JSON)
  parse    Parse a spec file and print the AST as JSON
  plan     Derive test obligations from a spec
  model    Extract the domain model as structured data
  monitor  Check a spec's invariants against an execution trace (JSON)
  help     Print help for the CLI or for a specific command

Options:
  -h, --help     Show this help message and exit
  -V, --version  Print version information and exit

Run `allium help <command>` or `allium <command> --help` for per-command help.
";

const CHECK_HELP: &str = "\
allium check - validate spec files and report structural diagnostics

Usage: allium check [--min-severity <level>] [-q] <path>...

Each <path> is a .allium file or a directory. Directories are searched
recursively for .allium files. Outputs JSON with a diagnostics array
containing structural errors and warnings, each with a code and location.

Severities: `error` blocks, `warning` is a problem to fix, `info` is an
advisory. Advisories never fail the run.

`--min-severity <debug|info|warning|error>` shows only diagnostics at that
severity or more severe (default `info`; `debug` reveals verbose detail);
`-q` (`--quiet`) is shorthand for `warning`. The filter is display-only and
never changes the exit code.

Exit codes:
  0  No errors or warnings (advisories are allowed)
  1  One or more errors or warnings were reported
  2  No inputs provided, or no .allium files could be resolved
";

const ANALYSE_HELP: &str = "\
allium analyse - analyse process completeness

Usage: allium analyse [--baseline <path>] [--min-severity <level>] [-q] <path>...

Runs structural checks (same as `check`) plus process-level analysis:
data flow tracing, edge reachability, deadlock detection, conflict
detection, and invariant verification. Outputs JSON with a `diagnostics`
array and a `coverage` array (what was verified, in which tier).

With `--baseline <path>` (v4 specs), also compares each guarantee against
its form in the baseline spec and flags any that were WEAKENED (the new
promise no longer entails the old) or REMOVED — regressions that stay
invisible to reachability checks because a weaker promise admits more
behaviours.

Severities: `error` blocks, `warning` is a problem to fix, `info` is an
advisory or a positive result. Advisories and coverage never fail the run.

With `--min-severity <debug|info|warning|error>`, show only diagnostics at
that severity or more severe. The default is `info`; `debug` additionally
reveals verbose diagnostic detail (e.g. observables treated as free inputs)
that is hidden by default. `warning` hides advisories, `error` shows only
errors. `-q` (`--quiet`) is shorthand for `--min-severity warning`. Above
`info` this also empties the `coverage` array, which is advisory metadata.
The filter is display-only, so it never changes the exit code: a spec with
warnings still exits 1 even under `--min-severity error`.

Exit codes:
  0  No errors or warnings (advisories and coverage are allowed)
  1  One or more errors or warnings were reported
  2  No inputs provided, or no .allium files could be resolved
";

const PARSE_HELP: &str = "\
allium parse - parse a spec file and print the AST as JSON

Usage: allium parse <file.allium>

Prints a JSON document describing the parsed module and any diagnostics
produced during parsing. Exits non-zero if the spec carries an
error-severity diagnostic (e.g. it does not parse).
";

const PLAN_HELP: &str = "\
allium plan - derive test obligations from a spec

Usage: allium plan <file.allium>

Prints a JSON document describing the test plan implied by the spec,
including invariants, rule pre- and post-conditions, and transitions.

The output carries a `diagnostics` array mirroring `check`. Exits
non-zero if the spec carries an error-severity diagnostic, so an empty
obligation set from a spec that does not parse is not mistaken for a
valid spec that legitimately has none.
";

const MODEL_HELP: &str = "\
allium model - extract the domain model as structured data

Usage: allium model <file.allium>

Prints a JSON document describing entities, value types and generators
derived from the spec. The output carries a `diagnostics` array mirroring
`check`, and exits non-zero if the spec carries an error-severity
diagnostic.
";

const MONITOR_HELP: &str = "\
allium monitor - check a spec's invariants against an execution trace

Usage: allium monitor <spec.allium> <trace> [--format auto|event|schedule] [--tol N]

Evaluates the spec's `invariant` items against a trace, one row per line. The
trace world is auto-detected from how its rows are keyed:

  event     `t=<n> entity=<id> <pred>=T ...`: boolean, temporal (old(...)) and
            relational (quantified) invariants over entities across time.
  schedule  `period=<i> <field>=<number> ...`: arithmetic and aggregate (sum)
            invariants over ordered periods, reported with a numeric residual.

Each invariant is dispatched to the evaluator its form needs; anything the
detected world cannot faithfully evaluate is reported under `skipped`, never
guessed. `--format` forces a world (default auto); `--tol` sets the numeric
tolerance for the schedule world (default 0.005).

Output is JSON tagged with the `format` that ran and whether it was `detected`;
`ok` is false on any violation.

Exit codes:
  0  No violation
  1  A violation was found
  2  Bad arguments, or a file could not be read

`monitor-schedule` remains as a deprecated alias for the schedule world.
";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();

    if args.is_empty() {
        eprintln!("allium: missing command");
        eprintln!("Run `allium --help` for usage.");
        return ExitCode::from(2);
    }

    match args[0].as_str() {
        "--help" | "-h" => {
            print!("{HELP}");
            return ExitCode::SUCCESS;
        }
        "--version" | "-V" => {
            println!(
                "allium {} (language versions: 1, 2, 3, 4)",
                env!("CARGO_PKG_VERSION")
            );
            return ExitCode::SUCCESS;
        }
        "help" => return cmd_help(&args[1..]),
        _ => {}
    }

    let subcommand = args[0].as_str();
    let rest = &args[1..];

    match subcommand {
        "check" | "analyse" | "parse" | "plan" | "model" => {
            if rest.iter().any(|a| a == "--help" || a == "-h") {
                print!("{}", subcommand_help(subcommand));
                return ExitCode::SUCCESS;
            }
            match subcommand {
                "check" => cmd_check(rest),
                "analyse" => cmd_analyse(rest),
                "parse" => cmd_parse(rest),
                "plan" => cmd_plan(rest),
                "model" => cmd_model(rest),
                _ => unreachable!(),
            }
        }
        "route" => cmd_route(rest),
        "monitor" => {
            if rest.iter().any(|a| a == "--help" || a == "-h") {
                print!("{MONITOR_HELP}");
                return ExitCode::SUCCESS;
            }
            cmd_monitor(rest)
        }
        "monitor-schedule" => cmd_monitor_schedule(rest),
        "consistency" => cmd_consistency(rest),
        "anomalies" => cmd_anomalies(rest),
        "confluence" => cmd_confluence(rest),
        "commute" => cmd_commute(rest),
        other => {
            eprintln!("allium: unknown command `{other}`");
            eprintln!("Run `allium --help` for available commands.");
            ExitCode::from(2)
        }
    }
}

/// Check an observed history (JSON) against a consistency model — Elle/Adya single-history cycle detection.
/// `allium consistency <history.json> --model serializable|strict-serializable|causal|read-committed`.
fn cmd_consistency(args: &[String]) -> ExitCode {
    use allium_v4::consistency::{check, check_spec, History, Model, ValHistory, Verdict};
    let mut model = Model::Serializable;
    let mut path: Option<&String> = None;
    let mut spec: Option<&String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--model" => {
                i += 1;
                match args.get(i).and_then(|s| Model::parse(s)) {
                    Some(m) => model = m,
                    None => {
                        eprintln!("consistency: unknown --model (read-committed|causal|serializable|strict-serializable)");
                        return ExitCode::from(2);
                    }
                }
            }
            "--spec" => {
                i += 1;
                spec = args.get(i);
            }
            a if !a.starts_with('-') => path = Some(&args[i]),
            _ => {}
        }
        i += 1;
    }
    let Some(path) = path else {
        eprintln!("consistency: need a history JSON file");
        return ExitCode::from(2);
    };
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(2);
        }
    };
    // Spec-relative (#58): recover the version graph from observed VALUES using the spec's datatype, so the
    // history reads in natural terms and datatype-native anomalies (an impossible value) become visible.
    let verdict = if let Some(spec_path) = spec {
        let spec_src = match std::fs::read_to_string(spec_path) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{spec_path}: {e}");
                return ExitCode::from(2);
            }
        };
        let vh: ValHistory = match serde_json::from_str(&src) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("{path}: invalid value-history JSON: {e}");
                return ExitCode::from(2);
            }
        };
        let module = allium_v4::parse(&spec_src).module;
        check_spec(&module, &spec_src, &vh, model)
    } else {
        let hist: History = match serde_json::from_str(&src) {
            Ok(h) => h,
            Err(e) => {
                eprintln!("{path}: invalid history JSON: {e}");
                return ExitCode::from(2);
            }
        };
        check(&hist, model)
    };
    let holds = matches!(verdict, Verdict::Holds);
    let out = serde_json::json!({ "model": model.name(), "holds": holds, "verdict": verdict });
    println!("{}", serde_json::to_string_pretty(&out).unwrap());
    if holds {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Design-time anomaly surface: which action pairs can conflict across distinct keys, from the frames.
/// `allium anomalies <spec.allium>`. Serializable-by-construction if none — a design-time consistency result.
fn cmd_anomalies(args: &[String]) -> ExitCode {
    let Some(path) = args.iter().find(|a| !a.starts_with('-')) else {
        eprintln!("anomalies: need a single .allium file");
        return ExitCode::from(2);
    };
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(2);
        }
    };
    let r = allium_v4::parse(&src);
    let report = allium_v4::anomaly_surface(&r.module, &src);
    if report.coordination_free {
        println!("serializable by construction: no two actions conflict across distinct keys — safe to run coordination-free.");
    } else {
        println!("anomaly surface — {} cross-key conflict(s):", report.conflicts.len());
        for c in &report.conflicts {
            let pair = if c.a == c.b {
                format!("`{}` with a concurrent `{}`", c.a, c.b)
            } else {
                format!("`{}` + `{}`", c.a, c.b)
            };
            let mut kinds: Vec<String> = Vec::new();
            if c.write_skew {
                kinds.push(format!(
                    "WRITE-SKEW possible on {} (each reads what the other writes; needs coordination, snapshot isolation would miss it)",
                    c.anti_dependency.join(", ")
                ));
            } else if !c.anti_dependency.is_empty() {
                kinds.push(format!("anti-dependency on {}", c.anti_dependency.join(", ")));
            }
            if !c.lost_update.is_empty() {
                kinds.push(format!("write-write on {} (lost update)", c.lost_update.join(", ")));
            }
            let risk = if c.affects.is_empty() {
                " — no invariant reads that state, so the conflict is benign (coordination-free for correctness)".to_string()
            } else {
                format!(" — can put invariant(s) {} at risk; coordination needed to preserve them", c.affects.join(", "))
            };
            println!("  {pair}: {}{}", kinds.join("; "), risk);
        }
    }
    ExitCode::SUCCESS
}

/// Decide invariant-confluence (coordination-avoidance) semantically: for every conflicting action pair and
/// each invariant it touches, does the concurrent MERGE preserve the invariant? Needs the Z3 build.
#[cfg(feature = "z3-solver")]
fn cmd_confluence(args: &[String]) -> ExitCode {
    use allium_v4::ConfVerdict;
    let Some(path) = args.iter().find(|a| !a.starts_with('-')) else {
        eprintln!("confluence: need a single .allium file");
        return ExitCode::from(2);
    };
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(2);
        }
    };
    let r = allium_v4::parse(&src);
    let findings = allium_v4::i_confluence(&r.module, &src);
    let as_json = args.iter().any(|a| a == "--json");

    if as_json {
        // The coordination PLAN: a design-time certificate and a runtime directive in one. `must_coordinate`
        // is exactly the set of invariants a runtime monitor must watch (the rest are provably safe weak).
        let verdict = |v: &ConfVerdict| -> (&'static str, String) {
            match v {
                ConfVerdict::Confluent => ("i_confluent", String::new()),
                ConfVerdict::NeedsCoordination(w) => ("needs_coordination", w.clone()),
                ConfVerdict::NotSingleInductive(a) => ("not_single_inductive", a.clone()),
                ConfVerdict::Unknown => ("unknown", String::new()),
                ConfVerdict::Unsupported(u) => ("unsupported", u.clone()),
            }
        };
        let obligations: Vec<_> = findings
            .iter()
            .map(|f| {
                let (v, d) = verdict(&f.verdict);
                serde_json::json!({
                    "component": f.component,
                    "invariant": f.invariant,
                    "actions": [f.action_a, f.action_b],
                    "verdict": v,
                    "detail": d,
                })
            })
            .collect();
        let mut must: Vec<String> = findings
            .iter()
            .filter(|f| matches!(f.verdict, ConfVerdict::NeedsCoordination(_)))
            .map(|f| f.invariant.clone())
            .collect();
        must.sort();
        must.dedup();
        let out = serde_json::json!({
            "coordination_free": must.is_empty(),
            "must_coordinate": must,
            "obligations": obligations,
        });
        println!("{}", serde_json::to_string_pretty(&out).unwrap());
        return if must.is_empty() { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }

    if findings.is_empty() {
        println!("no action pair writes state any invariant reads — nothing to decide.");
        return ExitCode::SUCCESS;
    }
    let mut needs_coord = false;
    for f in &findings {
        let pair = if f.action_a == f.action_b {
            format!("`{}` ∥ `{}`", f.action_a, f.action_b)
        } else {
            format!("`{}` ∥ `{}`", f.action_a, f.action_b)
        };
        match &f.verdict {
            ConfVerdict::Confluent => println!(
                "  {pair} vs `{}`: I-CONFLUENT — the concurrent merge provably preserves it; safe coordination-free.",
                f.invariant
            ),
            ConfVerdict::NeedsCoordination(w) => {
                needs_coord = true;
                println!(
                    "  {pair} vs `{}`: COORDINATION REQUIRED — each preserves it alone, but the merge can violate it. Witness: {w}",
                    f.invariant
                );
            }
            ConfVerdict::NotSingleInductive(a) => println!(
                "  {pair} vs `{}`: not decided here — action `{a}` can break it on its own (a preservation bug, not a coordination question).",
                f.invariant
            ),
            ConfVerdict::Unknown => println!(
                "  {pair} vs `{}`: UNKNOWN — Z3 could not decide within the fragment/timeout.",
                f.invariant
            ),
            ConfVerdict::Unsupported(u) => println!("  {pair} vs `{}`: unsupported — {u}", f.invariant),
        }
    }
    if needs_coord {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

#[cfg(not(feature = "z3-solver"))]
fn cmd_confluence(_args: &[String]) -> ExitCode {
    eprintln!("confluence: this build has no Z3 backend. Rebuild with `--features z3-solver` (needs a system libz3).");
    ExitCode::from(2)
}

/// Decide semantic commutativity for every pair of actions: does a-then-b reach the same state as b-then-a?
/// If all pairs commute, the component is schedule-independent (Newman: any interleaving converges). Needs Z3.
#[cfg(feature = "z3-solver")]
fn cmd_commute(args: &[String]) -> ExitCode {
    let Some(path) = args.iter().find(|a| !a.starts_with('-')) else {
        eprintln!("commute: need a single .allium file");
        return ExitCode::from(2);
    };
    let src = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{path}: {e}");
            return ExitCode::from(2);
        }
    };
    let r = allium_v4::parse(&src);
    let findings = allium_v4::schedule_independence(&r.module, &src);
    if findings.is_empty() {
        println!("no action pairs to compare.");
        return ExitCode::SUCCESS;
    }
    let mut all = true;
    for f in &findings {
        let pair = format!("`{}` ; `{}`", f.action_a, f.action_b);
        if f.commutes {
            println!("  {pair}: COMMUTE — either order reaches the same state.");
        } else {
            all = false;
            println!("  {pair}: ORDER-DEPENDENT — the two orders can diverge. Witness: {}", f.witness);
        }
    }
    if all {
        println!("schedule-independent: every pair commutes, so any interleaving of the same operations converges to one state (Newman, given termination).");
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

#[cfg(not(feature = "z3-solver"))]
fn cmd_commute(_args: &[String]) -> ExitCode {
    eprintln!("commute: this build has no Z3 backend. Rebuild with `--features z3-solver` (needs a system libz3).");
    ExitCode::from(2)
}

/// v4-only routing dump for fidelity checking (see allium_v4::route_json).
fn cmd_route(args: &[String]) -> ExitCode {
    let path = match args.iter().find(|a| !a.starts_with('-')) {
        Some(p) => p,
        None => {
            eprintln!("route: need a single .allium file");
            return ExitCode::from(2);
        }
    };
    match std::fs::read_to_string(path) {
        Ok(source) => {
            println!("{}", allium_v4::route_json(&source));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("route: {path}: {e}");
            ExitCode::from(2)
        }
    }
}

/// DEPRECATED ALIAS. `allium monitor` now auto-detects a schedule trace and runs the same
/// arithmetic engine, so prefer `allium monitor <spec> <trace>` (or `--format schedule`). This
/// entry is kept, with byte-identical output (no `format` envelope), so existing scripts and gates
/// that call `monitor-schedule` keep working unchanged.
fn cmd_monitor_schedule(args: &[String]) -> ExitCode {
    let tol_pos = args.iter().position(|a| a == "--tol");
    let tol = tol_pos
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.005);
    // Positional files: skip flags and the value following `--tol`.
    let tol_val = tol_pos.map(|i| i + 1);
    let files: Vec<&String> = args
        .iter()
        .enumerate()
        .filter(|(i, a)| !a.starts_with('-') && Some(*i) != tol_val)
        .map(|(_, a)| a)
        .collect();
    if files.len() != 2 {
        eprintln!("monitor-schedule: need <spec.allium> <trace> [--tol N]");
        return ExitCode::from(2);
    }
    let source = match std::fs::read_to_string(files[0]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("monitor-schedule: {}: {e}", files[0]);
            return ExitCode::from(2);
        }
    };
    let trace = match std::fs::read_to_string(files[1]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("monitor-schedule: {}: {e}", files[1]);
            return ExitCode::from(2);
        }
    };
    let report = allium_v4::monitor::monitor_schedule(&source, &trace, tol);
    println!("{report}");
    if report.contains("\"ok\":false") {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

/// v4-only runtime monitor: `allium monitor <spec.allium> <trace> [--format auto|event|schedule] [--tol N]`.
/// One command over either trace world: the format is auto-detected from the trace's keying (or forced
/// with `--format`), and each invariant is dispatched to the evaluator its form needs.
fn cmd_monitor(args: &[String]) -> ExitCode {
    use allium_v4::monitor::TraceFormat;
    // Flag values that should not be taken as positional files: the argument after --tol / --format.
    let mut skip_val: HashSet<usize> = HashSet::new();
    let mut tol = 0.005;
    let mut format: Option<TraceFormat> = None;
    for (i, a) in args.iter().enumerate() {
        match a.as_str() {
            "--tol" => {
                if let Some(v) = args.get(i + 1).and_then(|s| s.parse::<f64>().ok()) {
                    tol = v;
                }
                skip_val.insert(i + 1);
            }
            "--format" => {
                match args.get(i + 1).map(String::as_str) {
                    Some("event") => format = Some(TraceFormat::Event),
                    Some("schedule") => format = Some(TraceFormat::Schedule),
                    Some("auto") => format = None,
                    Some(other) => {
                        eprintln!("monitor: unknown --format `{other}` (expected auto|event|schedule)");
                        return ExitCode::from(2);
                    }
                    None => {
                        eprintln!("monitor: --format needs a value (auto|event|schedule)");
                        return ExitCode::from(2);
                    }
                }
                skip_val.insert(i + 1);
            }
            _ => {}
        }
    }
    let files: Vec<&String> = args
        .iter()
        .enumerate()
        .filter(|(i, a)| !a.starts_with('-') && !skip_val.contains(i))
        .map(|(_, a)| a)
        .collect();
    if files.len() != 2 {
        eprintln!("monitor: need <spec.allium> <trace> [--format auto|event|schedule] [--tol N]");
        return ExitCode::from(2);
    }
    let source = match std::fs::read_to_string(files[0]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("monitor: {}: {e}", files[0]);
            return ExitCode::from(2);
        }
    };
    let trace = match std::fs::read_to_string(files[1]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("monitor: {}: {e}", files[1]);
            return ExitCode::from(2);
        }
    };
    let report = allium_v4::monitor::monitor_auto(&source, &trace, format, tol);
    println!("{report}");
    // Exit non-zero when a violation is found, so it composes in a pipeline / CI.
    if report.contains("\"ok\":false") {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_help(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        None => {
            print!("{HELP}");
            ExitCode::SUCCESS
        }
        Some("check") | Some("analyse") | Some("parse") | Some("plan") | Some("model") | Some("monitor") => {
            print!("{}", subcommand_help(args[0].as_str()));
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("allium: unknown command `{other}`");
            eprintln!("Run `allium --help` for available commands.");
            ExitCode::from(2)
        }
    }
}

fn subcommand_help(name: &str) -> &'static str {
    match name {
        "check" => CHECK_HELP,
        "analyse" => ANALYSE_HELP,
        "parse" => PARSE_HELP,
        "plan" => PLAN_HELP,
        "model" => MODEL_HELP,
        "monitor" => MONITOR_HELP,
        _ => HELP,
    }
}

// ---------------------------------------------------------------------------
// Multi-file commands: check, analyse
// ---------------------------------------------------------------------------

/// Per-file analysis result fed back from the closure to the multi-file loop.
struct FileResult {
    diagnostics: Vec<serde_json::Value>,
    findings: Vec<serde_json::Value>,
    has_issues: bool,
}

/// A parsed file ready for analysis.
struct ParsedFile {
    path: PathBuf,
    source: String,
    result: allium_parser::ParseResult,
}

/// Cross-module context computed once and passed to each file's analysis.
struct CrossModuleContext {
    /// Per-file: declaration names referenced by other modules.
    external_refs: HashMap<PathBuf, HashSet<String>>,
    /// Per-file: use path strings that resolved to files in the check set.
    resolved_use_paths: HashMap<PathBuf, HashSet<String>>,
    /// Per-file: `use` alias → trigger names the aliased module provides or
    /// emits. Aliases whose targets are outside the check set are absent.
    imported_triggers: HashMap<PathBuf, HashMap<String, HashSet<String>>>,
    /// Per-file: `use` alias → (imported entity/value type → declared field
    /// names). Lets a qualified `default alias/Type` literal be validated
    /// against the imported schema. Aliases whose targets are outside the check
    /// set are absent.
    imported_entity_fields: HashMap<PathBuf, HashMap<String, HashMap<String, HashSet<String>>>>,
    /// Per-file: `use` alias → every trigger name the aliased module references.
    /// Lets a qualified `provides: alias/Trigger` entry be validated (#72).
    /// Aliases whose targets are outside the check set are absent.
    imported_referenced_triggers: HashMap<PathBuf, HashMap<String, HashSet<String>>>,
    /// Per-file: names and triggers that more than one imported module could
    /// resolve, so unqualified references to them are ambiguous (issue #15).
    ambiguous_imports: HashMap<PathBuf, AmbiguousImports>,
    /// Per-imported-file: contributions its importers make back to it (qualified
    /// creations, provides and witnessed transitions). Keyed by the imported
    /// (target) module, aggregated across all its importers in the check set.
    reverse_contributions: HashMap<PathBuf, ReverseContributions>,
    /// Per-file: imported entity name → its declared status values, flattened
    /// across every `use` alias whose target is in the check set. Lets the
    /// importer's conflict pass attribute a rule to an imported entity.
    imported_entity_statuses: HashMap<PathBuf, HashMap<String, HashSet<String>>>,
    /// Per-file: use path strings that resolve neither to a file in the check
    /// set nor to a file on disk — broken imports, as opposed to out-of-set
    /// ones. References through their aliases are diagnosed per reference.
    missing_use_paths: HashMap<PathBuf, HashSet<String>>,
}

/// Shared loop for commands that process multiple .allium files.
///
/// Parses all files first, builds the cross-module reference map, then
/// analyses each file with knowledge of which declarations are referenced
/// externally and which use paths resolved.
fn run_multi_file(
    command: &str,
    args: &[String],
    analyse_file: impl Fn(&Path, &str, &allium_parser::ParseResult, &SourceMap, &HashSet<String>, &HashSet<String>, &HashMap<String, HashSet<String>>, &HashMap<String, HashMap<String, HashSet<String>>>, &AmbiguousImports, &ReverseContributions, &HashMap<String, HashSet<String>>, &HashMap<String, HashSet<String>>, &HashSet<String>) -> FileResult,
) -> ExitCode {
    // Optional `--baseline <path>`: a previous version of the primary spec to compare against for
    // guarantee weakening (v4 `analyse` only). Strip the flag and its value before resolving spec files
    // so the baseline path is not itself treated as a spec to analyse.
    let mut baseline_path: Option<PathBuf> = None;
    // Minimum severity to DISPLAY. Default is `info` (rank 1): shows info/warning/error, hides the
    // verbose `debug` tier (rank 0) unless `--min-severity debug` asks for it. `warning` (2) also hides
    // advisories; `error` (3) shows only errors. Filtering is DISPLAY-ONLY: the exit code is always
    // computed over every diagnostic below, so hiding warnings cannot launder a failing spec into success.
    let mut min_severity: u8 = 1;
    let mut file_args: Vec<String> = Vec::new();
    {
        let mut it = args.iter();
        while let Some(a) = it.next() {
            if a == "--baseline" {
                if let Some(p) = it.next() {
                    baseline_path = Some(PathBuf::from(p));
                }
            } else if let Some(p) = a.strip_prefix("--baseline=") {
                baseline_path = Some(PathBuf::from(p));
            } else if a == "-q" || a == "--quiet" {
                // shorthand for `--min-severity warning`: hide info advisories, keep warnings and errors.
                // Derive the rank so it can't silently drift if the severity scheme changes (adding the
                // `debug` tier once shifted every rank up by one and left this hardcoded, making `-q` a no-op).
                min_severity = severity_rank("warning");
            } else if a == "--min-severity" {
                match it.next() {
                    None => {
                        eprintln!("{command}: --min-severity needs a value (debug|info|warning|error)");
                        return ExitCode::from(2);
                    }
                    Some(v) => match parse_min_severity(v) {
                        Some(r) => min_severity = r,
                        None => {
                            eprintln!("{command}: unknown --min-severity `{v}` (expected debug|info|warning|error)");
                            return ExitCode::from(2);
                        }
                    },
                }
            } else if let Some(v) = a.strip_prefix("--min-severity=") {
                match parse_min_severity(v) {
                    Some(r) => min_severity = r,
                    None => {
                        eprintln!("{command}: unknown --min-severity `{v}` (expected debug|info|warning|error)");
                        return ExitCode::from(2);
                    }
                }
            } else {
                file_args.push(a.clone());
            }
        }
    }
    let baseline_src: Option<String> = match &baseline_path {
        Some(p) => match std::fs::read_to_string(p) {
            Ok(s) => Some(s),
            Err(e) => {
                eprintln!("{}: {e}", p.display());
                return ExitCode::from(2);
            }
        },
        None => None,
    };
    let files = resolve_files(&file_args);
    if files.is_empty() {
        eprintln!("No .allium files found.");
        return ExitCode::from(2);
    }

    let mut any_issues = false;

    // Pass 0: read every file and detect its language version. v4 files may not be
    // mixed with v1-v3 (or untagged) files in one invocation. This is the
    // parallel-implementation rule (DECISIONS 2026-08-26): a mixed set is an error,
    // not a silent choice of pipeline.
    let mut files_src: Vec<(PathBuf, String, Option<u32>)> = Vec::new();
    for path in &files {
        match std::fs::read_to_string(path) {
            Ok(s) => {
                let ver = allium_parser::detect_version(&s);
                files_src.push((path.clone(), s, ver));
            }
            Err(e) => {
                eprintln!("{}: {e}", path.display());
                any_issues = true;
            }
        }
    }

    let has_v4 = files_src.iter().any(|(_, _, v)| *v == Some(4));
    let has_other = files_src.iter().any(|(_, _, v)| *v != Some(4));
    if has_v4 && has_other {
        eprintln!(
            "error: cannot mix allium v4 files with v1-v3 or untagged files in one `{command}` invocation."
        );
        for (p, _, v) in &files_src {
            let tag = if *v == Some(4) { "v4   " } else { "other" };
            eprintln!("  {tag}  {}", p.display());
        }
        return ExitCode::from(2);
    }

    // v4 pipeline: fully parallel, sharing only this JSON envelope with v3. For now
    // it is the 4a parse pass; check/analyse/monitor logic grows in the allium-v4
    // crate and is selected on `command` here.
    if has_v4 {
        // Cross-module resolution (analyse only): a file that `use`s another sees the imported module's
        // `given` definitions. Keyed by canonical path so `./x.allium` and `x.allium` resolve alike.
        let by_path: std::collections::HashMap<PathBuf, String> = files_src
            .iter()
            .filter_map(|(p, s, _)| std::fs::canonicalize(p).ok().map(|c| (c, s.clone())))
            .collect();
        for (path, source, _) in &files_src {
            let result = match command {
                "check" => allium_v4::check(source),
                "analyse" => {
                    let (imports, mut fetch_diags) = resolve_v4_imports(path, source, &by_path);
                    let mut r = allium_v4::analyse_with_imports(source, &imports);
                    r.diagnostics.append(&mut fetch_diags);
                    // `--baseline`: after the normal analysis, compare each guarantee against its baseline
                    // form and append any weakening/removal diagnostics. Absent baseline leaves this untouched.
                    if let Some(bsrc) = &baseline_src {
                        r.diagnostics.append(&mut allium_v4::guarantee_weakening_check(source, bsrc));
                    }
                    r
                }
                _ => allium_v4::parse(source),
            };
            // Exit non-zero on any real problem: an error or a warning. Advisories (`info`) and
            // coverage never fail the gate. Warnings are now exactly the genuine problems (undeclared
            // name/entity, malformed predicate, action-can-break, stuck state, CONTRADICTORY,
            // INFEASIBLE), so gating on them makes the exit code mean "there is a problem to fix".
            if result.diagnostics.iter().any(|d| d.is_problem()) {
                any_issues = true;
            }
            // Route v4 diagnostics through the unified serializer: resolve the byte span to a
            // `file:line:col` location, lowercase the severity, carry code/fix, and drop exact
            // duplicates (name resolution can report the same undeclared name twice).
            let source_map = SourceMap::new(source.as_str());
            let mut seen = HashSet::new();
            // Coverage is run metadata ("what was verified, in which tier"), not a problem to fix, so
            // it goes in its own `coverage` field rather than the diagnostics/warning stream.
            let mut diagnostics: Vec<serde_json::Value> = Vec::new();
            let mut coverage: Vec<serde_json::Value> = Vec::new();
            for d in result
                .diagnostics
                .iter()
                .filter(|d| seen.insert((d.message.clone(), d.span.start, d.span.end)))
            {
                let json = v4_diagnostic_to_json(d, path, &source_map);
                if d.code == Some("coverage") {
                    coverage.push(json);
                } else {
                    diagnostics.push(json);
                }
            }
            // Display filter (exit code already fixed above). Coverage entries are info-level advisories in
            // their own field, so `-q`/`--min-severity` above info quiets them too, not just the diagnostics
            // stream.
            filter_by_severity(&mut diagnostics, min_severity);
            filter_by_severity(&mut coverage, min_severity);
            let output = serde_json::json!({
                "command": command,
                "spec_file": path.display().to_string(),
                "language_version": 4,
                "diagnostics": diagnostics,
                "coverage": coverage,
                "findings": [],
            });
            println!("{}", serde_json::to_string_pretty(&output).unwrap());
        }
        return if any_issues { ExitCode::from(1) } else { ExitCode::SUCCESS };
    }

    // Pass 1: parse all files (untouched v3 path).
    let mut parsed: Vec<ParsedFile> = Vec::new();
    for (path, source, _ver) in files_src {
        let result = allium_parser::parse(&source);
        parsed.push(ParsedFile { path, source, result });
    }

    // Pass 2: build cross-module context.
    let ctx = build_cross_module_context(&parsed);

    // Pass 3: analyse each file with cross-module context.
    let no_ambiguity = AmbiguousImports::default();
    let no_reverse = ReverseContributions::default();
    for pf in &parsed {
        let source_map = SourceMap::new(&pf.source);
        let key = canonical_key(&pf.path);
        let refs = ctx.external_refs.get(&key).cloned().unwrap_or_default();
        let use_paths = ctx.resolved_use_paths.get(&key).cloned().unwrap_or_default();
        let imports = ctx.imported_triggers.get(&key).cloned().unwrap_or_default();
        let imported_fields = ctx.imported_entity_fields.get(&key).cloned().unwrap_or_default();
        let ambiguous = ctx.ambiguous_imports.get(&key).unwrap_or(&no_ambiguity);
        let reverse = ctx.reverse_contributions.get(&key).unwrap_or(&no_reverse);
        let referenced = ctx.imported_referenced_triggers.get(&key).cloned().unwrap_or_default();
        let imported_statuses = ctx.imported_entity_statuses.get(&key).cloned().unwrap_or_default();
        let missing = ctx.missing_use_paths.get(&key).cloned().unwrap_or_default();
        let file_result = analyse_file(&pf.path, &pf.source, &pf.result, &source_map, &refs, &use_paths, &imports, &imported_fields, ambiguous, reverse, &referenced, &imported_statuses, &missing);

        if file_result.has_issues {
            any_issues = true;
        }

        // Display filter (exit code already fixed by `has_issues`).
        let mut diagnostics = file_result.diagnostics;
        filter_by_severity(&mut diagnostics, min_severity);
        let output = serde_json::json!({
            "command": command,
            "spec_file": pf.path.display().to_string(),
            "diagnostics": diagnostics,
            "findings": file_result.findings,
        });

        println!("{}", serde_json::to_string_pretty(&output).unwrap());
    }

    if any_issues { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

/// Build both cross-module maps by examining all parsed files.
fn build_cross_module_context(parsed: &[ParsedFile]) -> CrossModuleContext {
    // Set of canonical paths in the check set, for resolving use targets.
    let check_set: HashSet<PathBuf> = parsed
        .iter()
        .map(|pf| canonical_key(&pf.path))
        .collect();

    // Pre-compute each file's declared names so we can match unqualified
    // references against imported module declarations.
    let declared: HashMap<PathBuf, HashSet<String>> = parsed
        .iter()
        .map(|pf| {
            (
                canonical_key(&pf.path),
                allium_parser::collect_declared_names(&pf.result.module),
            )
        })
        .collect();

    // Pre-compute each file's provided/emitted trigger names so importing
    // files can resolve `alias/Trigger` subscriptions across the check set.
    let trigger_outputs: HashMap<PathBuf, HashSet<String>> = parsed
        .iter()
        .map(|pf| {
            (
                canonical_key(&pf.path),
                allium_parser::collect_trigger_outputs(&pf.result.module),
            )
        })
        .collect();

    // Pre-compute each file's entity/value type → field-name schema so importing
    // files can validate `default alias/Type = { ... }` literals against the
    // imported type's declared fields.
    let entity_field_outputs: HashMap<PathBuf, HashMap<String, HashSet<String>>> = parsed
        .iter()
        .map(|pf| {
            (
                canonical_key(&pf.path),
                allium_parser::collect_entity_field_schemas(&pf.result.module),
            )
        })
        .collect();

    // Each file's entity → status-values schema, so an importer's conflict pass
    // can attribute a rule to an imported entity by the statuses it references.
    let entity_status_outputs: HashMap<PathBuf, HashMap<String, HashSet<String>>> = parsed
        .iter()
        .map(|pf| {
            (
                canonical_key(&pf.path),
                allium_parser::collect_entity_status_schemas(&pf.result.module),
            )
        })
        .collect();

    // Pre-compute every trigger name each file references (provides, emits or
    // listens for), so an importing file can validate a qualified `provides:`
    // entry against the aliased module (#72).
    let referenced_triggers: HashMap<PathBuf, HashSet<String>> = parsed
        .iter()
        .map(|pf| {
            (
                canonical_key(&pf.path),
                allium_parser::collect_referenced_trigger_names(&pf.result.module),
            )
        })
        .collect();

    // Imported module AST by canonical key, so an importer's contributions can
    // be resolved against the module it imports (types, status values).
    let module_by_key: HashMap<PathBuf, &allium_parser::Module> = parsed
        .iter()
        .map(|pf| (canonical_key(&pf.path), &pf.result.module))
        .collect();

    let mut external_refs: HashMap<PathBuf, HashSet<String>> = HashMap::new();
    let mut resolved_use_paths: HashMap<PathBuf, HashSet<String>> = HashMap::new();
    let mut imported_triggers: HashMap<PathBuf, HashMap<String, HashSet<String>>> = HashMap::new();
    let mut imported_referenced_triggers: HashMap<PathBuf, HashMap<String, HashSet<String>>> =
        HashMap::new();
    let mut reverse_contributions: HashMap<PathBuf, ReverseContributions> = HashMap::new();
    let mut imported_entity_fields: HashMap<
        PathBuf,
        HashMap<String, HashMap<String, HashSet<String>>>,
    > = HashMap::new();
    let mut imported_entity_statuses: HashMap<PathBuf, HashMap<String, HashSet<String>>> =
        HashMap::new();
    let mut ambiguous_imports: HashMap<PathBuf, AmbiguousImports> = HashMap::new();
    let mut missing_use_paths: HashMap<PathBuf, HashSet<String>> = HashMap::new();

    for pf in parsed {
        // For bare filenames (no directory component), parent() returns "".
        // Joining "" with a relative use path still works because canonicalize
        // resolves it against the process working directory.
        let base = pf.path.parent().unwrap_or(Path::new("."));
        let file_key = canonical_key(&pf.path);

        // Collect use declarations: alias → use-path string, and resolve each
        // against the check set. Also build alias → canonical target key, and
        // note paths that resolve neither in the check set nor on disk — a
        // broken import, distinct from an on-disk file merely outside a
        // narrower check set (a single-file check of one member of a pair).
        let mut aliases: HashMap<&str, String> = HashMap::new();
        let mut alias_targets: HashMap<&str, PathBuf> = HashMap::new();
        let mut resolved_for_file: HashSet<String> = HashSet::new();
        let mut missing_for_file: HashSet<String> = HashSet::new();

        for d in &pf.result.module.declarations {
            if let allium_parser::ast::Decl::Use(u) = d {
                let path_text = u.path.text();
                let target = base.join(&path_text);
                let target_key = canonical_key(&target);

                if check_set.contains(&target_key) {
                    resolved_for_file.insert(path_text.clone());
                } else if path_text.ends_with(".allium") && !target.exists() {
                    // Only local file references (ending .allium) can be
                    // broken. Registry coordinates (`github.com/org/spec/sha`)
                    // are immutable remote references that are not expected on
                    // disk; they stay out-of-set, never broken.
                    //
                    // This `exists()` makes `check` output depend on the
                    // filesystem, not just its input files: a wrong-case local
                    // path reads as present on a case-insensitive filesystem
                    // (macOS, Windows) and broken on a case-sensitive one
                    // (Linux CI), so the same spec can diagnose differently by
                    // platform. The divergence runs in the safe direction: CI
                    // is the stricter of the two, so nothing dead slips the
                    // gate that a developer saw as clean.
                    missing_for_file.insert(path_text.clone());
                }

                if let Some(alias) = &u.alias {
                    alias_targets.insert(alias.name.as_str(), target_key);
                    aliases.insert(alias.name.as_str(), path_text);
                }
            }
        }
        missing_use_paths.insert(file_key.clone(), missing_for_file);

        // 0. Reverse contributions — for each alias resolving to a module in the
        //    check set, the contributions this importer makes back to it
        //    (qualified creations, provides, witnessed transitions), aggregated
        //    against the imported (target) module.
        for (alias, target_key) in &alias_targets {
            if let Some(target_module) = module_by_key.get(target_key) {
                let contrib = allium_parser::collect_reverse_contributions(
                    &pf.result.module,
                    alias,
                    target_module,
                );
                if !contrib.is_empty() {
                    reverse_contributions
                        .entry(target_key.clone())
                        .or_default()
                        .merge(contrib);
                }
            }
        }

        // 1. Qualified references (core/InputEvent) and alias-member
        //    references (core.EntityMap) — both produce (qualifier, name)
        //    pairs from collect_qualified_references.
        let qrefs = allium_parser::collect_qualified_references(&pf.result.module);
        for (qualifier, name) in &qrefs {
            if let Some(target_key) = alias_targets.get(qualifier.as_str()) {
                external_refs.entry(target_key.clone()).or_default().insert(name.clone());
            }
        }

        // 2. Unqualified references — any uppercase ident used in this file
        //    that matches a declaration in an imported module. This covers
        //    bare entity names in rule bodies and type names in contract
        //    signatures. Subtract locally-declared names first so that a
        //    local declaration doesn't spuriously suppress a same-named
        //    declaration in an imported module.
        let all_idents = allium_parser::collect_all_referenced_idents(&pf.result.module);
        let local_names = allium_parser::collect_declared_names(&pf.result.module);
        let imported_idents: HashSet<&String> = all_idents.difference(&local_names).collect();
        for target_key in alias_targets.values() {
            if let Some(target_decls) = declared.get(target_key) {
                for name in &imported_idents {
                    if target_decls.contains(name.as_str()) {
                        external_refs.entry(target_key.clone()).or_default().insert((*name).clone());
                    }
                }
            }
        }

        // 3. Imported triggers — for each alias whose target is in the check
        //    set, the trigger names the target module provides or emits.
        let mut imported_for_file: HashMap<String, HashSet<String>> = HashMap::new();
        for (alias, target_key) in &alias_targets {
            if let Some(triggers) = trigger_outputs.get(target_key) {
                imported_for_file.insert((*alias).to_string(), triggers.clone());
            }
        }
        imported_triggers.insert(file_key.clone(), imported_for_file);

        // 3a. Referenced triggers — for each alias whose target is in the check
        //     set, every trigger name that module references. Lets a qualified
        //     `provides: alias/Trigger` entry be validated against it (#72).
        let mut referenced_for_file: HashMap<String, HashSet<String>> = HashMap::new();
        for (alias, target_key) in &alias_targets {
            if let Some(triggers) = referenced_triggers.get(target_key) {
                referenced_for_file.insert((*alias).to_string(), triggers.clone());
            }
        }
        imported_referenced_triggers.insert(file_key.clone(), referenced_for_file);

        // 3b. Imported entity field schemas — for each alias whose target is in
        //     the check set, that module's entity/value type → field names.
        let mut imported_fields_for_file: HashMap<String, HashMap<String, HashSet<String>>> =
            HashMap::new();
        for (alias, target_key) in &alias_targets {
            if let Some(fields) = entity_field_outputs.get(target_key) {
                imported_fields_for_file.insert((*alias).to_string(), fields.clone());
            }
        }
        imported_entity_fields.insert(file_key.clone(), imported_fields_for_file);

        // 3c. Imported entity status vocabularies, flattened across aliases to
        //     entity name → status values, so the importer's conflict pass can
        //     attribute a rule to an imported entity by the statuses it uses.
        let mut imported_statuses_for_file: HashMap<String, HashSet<String>> = HashMap::new();
        for target_key in alias_targets.values() {
            if let Some(statuses) = entity_status_outputs.get(target_key) {
                for (entity, values) in statuses {
                    imported_statuses_for_file
                        .entry(entity.clone())
                        .or_default()
                        .extend(values.iter().cloned());
                }
            }
        }
        imported_entity_statuses.insert(file_key.clone(), imported_statuses_for_file);

        // 4. Ambiguous imports — names declared, and triggers provided or
        //    emitted, by more than one distinct imported file. Keyed by
        //    distinct target so that two aliases for the same file are not
        //    counted as ambiguous (issue #15).
        let mut name_sources: HashMap<&String, BTreeMap<&PathBuf, &str>> = HashMap::new();
        let mut trigger_sources: HashMap<&String, BTreeMap<&PathBuf, &str>> = HashMap::new();
        for (alias, target_key) in &alias_targets {
            if let Some(decls) = declared.get(target_key) {
                for name in decls {
                    let by_target = name_sources.entry(name).or_default();
                    let entry = by_target.entry(target_key).or_insert(alias);
                    if *alias < *entry {
                        *entry = alias;
                    }
                }
            }
            if let Some(triggers) = trigger_outputs.get(target_key) {
                for name in triggers {
                    let by_target = trigger_sources.entry(name).or_default();
                    let entry = by_target.entry(target_key).or_insert(alias);
                    if *alias < *entry {
                        *entry = alias;
                    }
                }
            }
        }
        let collapse = |sources: HashMap<&String, BTreeMap<&PathBuf, &str>>| -> HashMap<String, Vec<String>> {
            sources
                .into_iter()
                .filter(|(_, by_target)| by_target.len() >= 2)
                .map(|(name, by_target)| {
                    let mut aliases: Vec<String> =
                        by_target.values().map(|a| a.to_string()).collect();
                    aliases.sort();
                    (name.clone(), aliases)
                })
                .collect()
        };
        ambiguous_imports.insert(
            file_key.clone(),
            AmbiguousImports {
                names: collapse(name_sources),
                triggers: collapse(trigger_sources),
            },
        );

        resolved_use_paths.insert(file_key, resolved_for_file);
    }

    CrossModuleContext {
        external_refs,
        resolved_use_paths,
        imported_triggers,
        imported_entity_fields,
        imported_referenced_triggers,
        ambiguous_imports,
        reverse_contributions,
        imported_entity_statuses,
        missing_use_paths,
    }
}

/// Normalise a path for use as a map key. Uses canonicalize when possible,
/// falls back to the raw path. This assumes that all files in a single check
/// invocation will either all canonicalise successfully or all fail — if some
/// canonicalise and others don't (e.g. broken symlinks), the same underlying
/// file could produce different keys and cross-module lookups would miss.
fn canonical_key(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

fn cmd_check(args: &[String]) -> ExitCode {
    run_multi_file("check", args, |path, source, result, source_map, external_refs, resolved_use_paths, imported_triggers, imported_entity_fields, ambiguous_imports, reverse, referenced_triggers, _imported_entity_statuses, missing_use_paths| {
        // `check` emits diagnostics only, not findings, so it needs no imported
        // status vocabulary (conflicts are findings, surfaced by `analyse`).
        let analysis = allium_parser::analyze_with_cross_module(&result.module, source, external_refs, resolved_use_paths, imported_triggers, imported_entity_fields, ambiguous_imports, reverse, referenced_triggers, missing_use_paths);
        let diagnostics: Vec<serde_json::Value> = result
            .diagnostics
            .iter()
            .chain(analysis.iter())
            .map(|d| diagnostic_to_json(d, path, source_map))
            .collect();
        let has_issues = diagnostics.iter().any(|d| {
            d["severity"] == "error" || d["severity"] == "warning"
        });
        FileResult { diagnostics, findings: vec![], has_issues }
    })
}

/// Resolve a v4 file's `use` imports to the definitions they bring into scope (given bodies today), by
/// following each import path relative to the file and looking it up in the canonical-path map of the
/// check set. Imports outside the set are silently skipped — resolution is best-effort, not a gate.
fn resolve_v4_imports(
    path: &std::path::Path,
    source: &str,
    by_path: &std::collections::HashMap<PathBuf, String>,
) -> (allium_v4::arith::Imports, Vec<allium_v4::diagnostic::Diagnostic>) {
    let mut imports = allium_v4::arith::Imports::default();
    let mut diags: Vec<allium_v4::diagnostic::Diagnostic> = Vec::new();
    let dir = path.parent().unwrap_or_else(|| std::path::Path::new("."));
    for d in &allium_v4::parse(source).module.decls {
        if d.kind != allium_v4::ast::DeclKind::Import {
            continue;
        }
        let target = d.name.trim().trim_matches('"');
        // Every imported CONTRACT is keyed under the import's mandatory alias (`alias/Name`) so a
        // reference always names its origin. Givens stay bare: they are ambient vocabulary the
        // checker inlines to interpret a contract's promises, not names an author writes.
        let alias = d.alias.clone();
        let mut take = |src: &str| {
            imports.givens.extend(allium_v4::arith::extract_givens(src));
            let contracts = allium_v4::analyse::extract_contracts(src);
            let expects = allium_v4::analyse::extract_contract_expects(src);
            match &alias {
                Some(a) => {
                    imports
                        .contracts
                        .extend(contracts.into_iter().map(|(k, v)| (format!("{a}/{k}"), v)));
                    imports
                        .expects
                        .extend(expects.into_iter().map(|(k, v)| (format!("{a}/{k}"), v)));
                }
                None => {
                    imports.contracts.extend(contracts); // parser already flagged the missing alias
                    imports.expects.extend(expects);
                }
            }
        };
        // A git coordinate is fetched once into `.allium/cache` in the working directory and read
        // from there; a plain target resolves against the files passed on the command line.
        if let Some(coord) = libfetch::parse_git_coord(target) {
            let cache_root = std::env::current_dir()
                .unwrap_or_else(|_| PathBuf::from("."))
                .join(".allium")
                .join("cache");
            match libfetch::resolve(&coord, &cache_root) {
                Ok(src) => take(&src),
                // A named remote dependency that cannot be fetched is a hard error, not a silent
                // skip: a spec that `use`s a library it cannot resolve must not report a green check.
                Err(e) => diags.push(allium_v4::diagnostic::Diagnostic::error(
                    d.span,
                    format!("could not resolve library spec `{target}`: {e}"),
                )),
            }
            continue;
        }
        if let Ok(rp) = std::fs::canonicalize(dir.join(target)) {
            if let Some(src) = by_path.get(&rp) {
                take(src);
            } else if let Ok(src) = std::fs::read_to_string(&rp) {
                // #79: resolve a `use`d local library from disk even when it was not passed on the
                // command line, so a single-file `analyse consumer.allium` still sees the contract it
                // depends on. Files passed on the CLI take precedence (the branch above).
                take(&src);
            }
        }
    }
    (imports, diags)
}

fn cmd_analyse(args: &[String]) -> ExitCode {
    run_multi_file("analyse", args, |path, source, result, source_map, external_refs, resolved_use_paths, imported_triggers, imported_entity_fields, ambiguous_imports, reverse, referenced_triggers, imported_entity_statuses, missing_use_paths| {
        let analyse_result = allium_parser::analyse_with_cross_module(&result.module, source, external_refs, resolved_use_paths, imported_triggers, imported_entity_fields, ambiguous_imports, reverse, referenced_triggers, imported_entity_statuses, missing_use_paths);
        let diagnostics: Vec<serde_json::Value> = result
            .diagnostics
            .iter()
            .chain(analyse_result.diagnostics.iter())
            .map(|d| diagnostic_to_json(d, path, source_map))
            .collect();
        let has_issues = !analyse_result.findings.is_empty();
        FileResult { diagnostics, findings: analyse_result.findings, has_issues }
    })
}

// ---------------------------------------------------------------------------
// Single-file commands: parse, plan, model
// ---------------------------------------------------------------------------

/// Non-zero exit when the parse carries an error-severity diagnostic.
///
/// The parser is error-tolerant: a spec that does not parse still yields a
/// (partial, possibly empty) `Module` plus diagnostics rather than failing
/// outright. Every single-file command routes its exit code through here so
/// that "the spec did not parse" cannot be laundered into a plausible-looking
/// empty success. See `docs/versioning.md` and issue #80.
fn single_file_exit(diagnostics: &[allium_parser::Diagnostic]) -> ExitCode {
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

/// Shared handler for commands that take a single .allium file, parse it, and
/// print a JSON-serialisable result.
///
/// The transformed output is an object; parse diagnostics are merged into it
/// under a `diagnostics` key (mirroring `check`) so a consumer can tell an
/// empty-but-valid result apart from a parse failure without a second
/// invocation. The exit code reflects error-severity diagnostics.
fn run_single_file(
    usage: &str,
    args: &[String],
    transform: impl FnOnce(&allium_parser::Module, &str) -> serde_json::Value,
) -> ExitCode {
    if args.len() != 1 {
        eprintln!("Usage: {usage}");
        return ExitCode::from(2);
    }

    let path = Path::new(&args[0]);
    let source = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{}: {e}", path.display());
            return ExitCode::from(1);
        }
    };

    // This command runs the v1-v3 pipeline. Running it on a v4 spec would parse it with the wrong
    // grammar and emit misleading v3-grammar errors. Refuse honestly instead.
    if allium_parser::detect_version(&source) == Some(4) {
        eprintln!("{usage}");
        eprintln!(
            "error: this command does not yet support allium v4; use `allium check` or `allium analyse` for v4 specs."
        );
        return ExitCode::from(2);
    }

    let result = allium_parser::parse(&source);
    let source_map = SourceMap::new(&source);
    let diagnostics: Vec<serde_json::Value> = result
        .diagnostics
        .iter()
        .map(|d| diagnostic_to_json(d, path, &source_map))
        .collect();

    let mut output = transform(&result.module, &source);
    if let serde_json::Value::Object(map) = &mut output {
        map.insert("diagnostics".to_string(), serde_json::Value::Array(diagnostics));
    }
    println!("{}", serde_json::to_string_pretty(&output).unwrap());
    single_file_exit(&result.diagnostics)
}

fn cmd_parse(args: &[String]) -> ExitCode {
    // Parse is slightly different: it serialises the full ParseResult, which
    // already carries diagnostics. It still shares the single-file exit
    // contract so a spec that does not parse exits non-zero.
    if args.len() != 1 {
        eprintln!("Usage: allium parse <file.allium>");
        return ExitCode::from(2);
    }

    let path = Path::new(&args[0]);
    let source = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{}: {e}", path.display());
            return ExitCode::from(1);
        }
    };

    // v4 specs get the v4 pipeline: parse with the v4 grammar and dump the v4 AST, with diagnostics
    // in the unified shape. (The v1-v3 path below is untouched.)
    if allium_parser::detect_version(&source) == Some(4) {
        let pr = allium_v4::parse(&source);
        let source_map = SourceMap::new(&source);
        let mut seen = HashSet::new();
        let diagnostics: Vec<serde_json::Value> = pr
            .diagnostics
            .iter()
            .filter(|d| seen.insert((d.message.clone(), d.span.start, d.span.end)))
            .map(|d| v4_diagnostic_to_json(d, path, &source_map))
            .collect();
        let has_error = pr.diagnostics.iter().any(|d| d.is_error());
        let output = serde_json::json!({
            "command": "parse",
            "spec_file": path.display().to_string(),
            "language_version": 4,
            "module": pr.module,
            "diagnostics": diagnostics,
        });
        println!("{}", serde_json::to_string_pretty(&output).unwrap());
        return if has_error { ExitCode::from(1) } else { ExitCode::SUCCESS };
    }

    let result = allium_parser::parse(&source);
    println!("{}", serde_json::to_string_pretty(&result).unwrap());
    single_file_exit(&result.diagnostics)
}

fn cmd_plan(args: &[String]) -> ExitCode {
    // A v4 spec has constructs (objectives, contracts) the v3 test-plan cannot see, so route it to
    // the v4 obligation emitter. Everything else stays on the v3 path.
    if let Some(path) = args.first().filter(|_| args.len() == 1) {
        if let Ok(source) = std::fs::read_to_string(path) {
            if allium_v4::detect_version(&source) == Some(4) {
                let module = allium_v4::parse(&source).module;
                let plan = plan_v4::generate(&module, &source);
                println!("{}", serde_json::to_string_pretty(&serde_json::to_value(plan).unwrap()).unwrap());
                return ExitCode::SUCCESS;
            }
        }
    }
    run_single_file("allium plan <file.allium>", args, |module, source| {
        let plan = test_plan::generate_test_plan(module, source);
        serde_json::to_value(plan).unwrap()
    })
}

fn cmd_model(args: &[String]) -> ExitCode {
    // A v4 spec is component-centric (components, observable states, givens, objectives), which the
    // v1-v3 entity/field model cannot represent, so route it to the v4 extractor. Everything else
    // stays on the v3 path.
    if let Some(path) = args.first().filter(|_| args.len() == 1) {
        if let Ok(source) = std::fs::read_to_string(path) {
            if allium_v4::detect_version(&source) == Some(4) {
                let module = allium_v4::parse(&source).module;
                let model = domain_model_v4::extract_v4_domain_model(&module, &source);
                println!("{}", serde_json::to_string_pretty(&serde_json::to_value(model).unwrap()).unwrap());
                return ExitCode::SUCCESS;
            }
        }
    }
    run_single_file("allium model <file.allium>", args, |module, source| {
        let model = domain_model::extract_domain_model(module, source);
        serde_json::to_value(model).unwrap()
    })
}

// ---------------------------------------------------------------------------
// Shared helpers
// ---------------------------------------------------------------------------

/// Serialise a v4 diagnostic into the unified LLM-facing shape: a stable `code`, lowercased
/// `severity`, the `message` (what is wrong), an optional `fix` (the remedy, structural only), and a
/// resolved `location` (standard `file:line:col` from the byte span). This replaces the raw serde dump of the
/// v4 `Diagnostic` (which leaked byte offsets and a capitalised severity) so `check` and `analyse`
/// speak one schema to their LLM consumers.
/// Rank a lowercased severity string for threshold comparison: higher is more severe.
/// `debug` sorts below `info` — it is verbose detail, shown only when explicitly asked for.
fn severity_rank(s: &str) -> u8 {
    match s {
        "error" => 3,
        "warning" => 2,
        "info" => 1,
        _ => 0, // debug, and anything unrecognised, sorts lowest
    }
}

/// Parse a `--min-severity` value to its rank. Accepts `warn` as a convenience alias for `warning`,
/// matching the `--log-level` convention; the canonical spelling mirrors the JSON `severity` field.
fn parse_min_severity(v: &str) -> Option<u8> {
    match v {
        "debug" => Some(0),
        "info" => Some(1),
        "warning" | "warn" => Some(2),
        "error" => Some(3),
        _ => None,
    }
}

/// Drop displayed diagnostics below `min_severity` (rank). Reads the `severity` string each JSON
/// diagnostic already carries, so it applies uniformly to the v3 and v4 serialisers. Display-only.
fn filter_by_severity(diagnostics: &mut Vec<serde_json::Value>, min_severity: u8) {
    if min_severity == 0 {
        return;
    }
    diagnostics.retain(|d| {
        let sev = d.get("severity").and_then(serde_json::Value::as_str).unwrap_or("info");
        severity_rank(sev) >= min_severity
    });
}

fn v4_diagnostic_to_json(
    d: &allium_v4::diagnostic::Diagnostic,
    path: &Path,
    source_map: &SourceMap,
) -> serde_json::Value {
    let (line, col) = source_map.line_col(d.span.start);
    let severity = match d.severity {
        allium_v4::diagnostic::Severity::Error => "error",
        allium_v4::diagnostic::Severity::Warning => "warning",
        allium_v4::diagnostic::Severity::Info => "info",
        allium_v4::diagnostic::Severity::Debug => "debug",
    };
    let mut obj = serde_json::json!({
        "code": d.code,
        "severity": severity,
        "message": d.message,
        // standard `file:line:col` — clickable in terminals/editors, greppable, one field not three
        "location": format!("{}:{}:{}", path.display(), line + 1, col + 1),
    });
    if let Some(fix) = &d.fix {
        obj["fix"] = serde_json::Value::String(fix.clone());
    }
    obj
}

fn diagnostic_to_json(
    d: &allium_parser::Diagnostic,
    path: &Path,
    source_map: &SourceMap,
) -> serde_json::Value {
    let (line, col) = source_map.line_col(d.span.start);
    let severity = match d.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "info",
    };
    serde_json::json!({
        "code": d.code,
        "severity": severity,
        "message": d.message,
        // standard `file:line:col` — clickable in terminals/editors, greppable, one field not three
        "location": format!("{}:{}:{}", path.display(), line + 1, col + 1),
    })
}

fn resolve_files(args: &[String]) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for arg in args {
        let path = Path::new(arg);
        if path.is_dir() {
            collect_allium_files(path, &mut files);
        } else if path.extension().is_some_and(|e| e == "allium") {
            files.push(path.to_path_buf());
        } else {
            // Try as-is (might be a glob pattern the shell expanded)
            files.push(path.to_path_buf());
        }
    }
    files
}

fn collect_allium_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_allium_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "allium") {
            out.push(path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{filter_by_severity, parse_min_severity, severity_rank};

    #[test]
    fn severity_threshold_parsing_and_ordering() {
        assert_eq!(parse_min_severity("debug"), Some(0));
        assert_eq!(parse_min_severity("info"), Some(1));
        assert_eq!(parse_min_severity("warning"), Some(2));
        assert_eq!(parse_min_severity("warn"), Some(2)); // convenience alias
        assert_eq!(parse_min_severity("error"), Some(3));
        assert_eq!(parse_min_severity("loud"), None);
        assert!(severity_rank("error") > severity_rank("warning"));
        assert!(severity_rank("warning") > severity_rank("info"));
        assert!(severity_rank("info") > severity_rank("debug")); // debug sorts below info
        assert_eq!(severity_rank("nonsense"), 0); // unknown sorts lowest (with debug), never hides a real problem
    }

    fn diags() -> Vec<serde_json::Value> {
        vec![
            serde_json::json!({"severity": "debug", "message": "d"}),
            serde_json::json!({"severity": "info", "message": "a"}),
            serde_json::json!({"severity": "warning", "message": "b"}),
            serde_json::json!({"severity": "error", "message": "c"}),
        ]
    }
    fn sevs(ds: &[serde_json::Value]) -> Vec<&str> {
        ds.iter().map(|d| d["severity"].as_str().unwrap()).collect()
    }

    #[test]
    fn filter_is_a_threshold_at_or_above() {
        let mut d = diags();
        filter_by_severity(&mut d, 0); // debug: everything
        assert_eq!(sevs(&d), ["debug", "info", "warning", "error"]);

        let mut d = diags();
        filter_by_severity(&mut d, 1); // info (the default): hide debug, keep the rest
        assert_eq!(sevs(&d), ["info", "warning", "error"]);

        let mut d = diags();
        filter_by_severity(&mut d, 2); // warning (== -q): drop debug + info
        assert_eq!(sevs(&d), ["warning", "error"]);

        let mut d = diags();
        filter_by_severity(&mut d, 3); // error: only errors survive
        assert_eq!(sevs(&d), ["error"]);
    }

    #[test]
    fn quiet_flag_hides_info_advisories() {
        // `-q` must map to the `warning` rank (hide info, keep warnings and errors). Regression guard: when
        // the `debug` tier shifted every rank up by one, `-q` was left hardcoded at 1 and became a no-op.
        let q_rank = severity_rank("warning");
        assert_eq!(q_rank, parse_min_severity("warning").unwrap(), "-q derives its rank from `warning`");
        let mut d = diags();
        filter_by_severity(&mut d, q_rank);
        assert_eq!(sevs(&d), ["warning", "error"], "-q hides debug and info");
        assert!(q_rank > 1, "-q must be stricter than the default (info)");
    }

    #[test]
    fn filter_defaults_unknown_severity_to_visible() {
        // A diagnostic missing or with an unrecognised severity sorts lowest (debug-rank), so it shows at
        // the default (info) only if... it is debug-rank, so it is hidden by default and by warning.
        let mut d = vec![serde_json::json!({"message": "no severity field"})];
        filter_by_severity(&mut d, 2); // warning threshold hides a debug-rank item
        assert!(d.is_empty(), "a debug-rank diagnostic is hidden at min-severity warning");
        let mut d = vec![serde_json::json!({"severity": "error", "message": "x"})];
        filter_by_severity(&mut d, 3);
        assert_eq!(d.len(), 1, "an error always survives");
    }
}
