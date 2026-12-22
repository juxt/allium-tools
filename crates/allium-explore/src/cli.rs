//! The explorer's command line, shared by the `allium-explore` binary and `allium check` (CLI1).
//! `allium-explore SPEC [options]`: print the spec's verdict ledger. See [`help`] for the options.

#![forbid(unsafe_code)]

use crate::instance::Scope;
use crate::ledger::{run_with_engine, LibrarySource, Options, ProofSource, RecordOptions, Request};
use std::process::ExitCode;
use std::time::Duration;

/// The `--help` text. The default scope is read from [`Scope::default`], so it cannot drift.
fn help() -> String {
    let d = Scope::default();
    format!(
        "\
allium-explore SPEC [options]

Prints the verdict ledger of SPEC: for every claim, in every cell of the design space, a proof
for every size, a shortest counterexample, or no violation within a stated scope together with
what would raise confidence (a proof, with the obligations still open, or a wider scope).

Proof first (2026-12-11): for each claim, in each cell, the tool tries to prove it for every size
(its own proof search, then any stored proofs given with --proofs, every proof checked by the
proof kernel) and searches the scope for a counterexample. The search runs in full where a proof
holds too; a proved claim the search refutes is reported as a soundness bug. Most design mistakes
show up in small instances; a proof covers every size.

Bounded response (2026-12-13): `view |> responds(trigger, outcomes, within(frame, n))` is a safety
claim (the shortest run in which the bound passes with no outcome fails it); `eventually` is an error
pointing to it. That each frame advances is checked as a search for a run ending in a loop in which an
obligation waits for ever, fair to the promising component's own actions of the kind its fairness
promise names (`fair(weak)`, `fair(strong)`; weak where none is written); where states never repeat
within the bound, the verdict is inconclusive, never `no violation`. Finite probability: a claim about
the program's own choices (`probability(d, x) = 1 / 36`) is decided by computation in the kernel,
proved or refuted; `probability(C) <= r` is computed exactly over the scope, the least and greatest
over schedulers. Where a queue is a pull rendezvous, the ledger adds a deadlock check (a send waits
for a take nobody makes). A write to state keyed by a number beyond --numbers cuts the run there, and
the ledger says so.

Scopes are values in the spec (2026-12-11): `def quick = scope(sizes: {{ Transfer: 1, Account: 2 }},
depth: 12)`, composed with `|> deeper(n)` and `|> with-size(T, n)`. The types a scope leaves out
take the least size the spec's conditions admit, from 1; the ledger says what was derived.
  --scope NAME       run at the spec's scope NAME; --size, --numbers and --steps given as well
                     are applied over it

With no --scope and no --size or --steps, the scope is derived from the spec: 1 of each open type,
raised only where the spec's conditions admit no instance, numbers up to {numbers}, runs up to {steps} steps.

One cell of the design space:
  --cell B=ALT,...   only the cell with these alternatives, one for every binding with
                     alternatives and every setting left open (commas inside an alternative's
                     parentheses belong to it)
                     (`--cell ledger-db=VolatileStore,out=Outbox,ack-point=on-applied`)

The scope as engine options (ask for a wider one explicitly):
  --size N           largest size of every open type (default {size})
  --size Type=N      largest size of one open type, by the name the ledger's scope line uses
                     (`--size Transfer=3`, `--size source.Record=1`); any number of these
  --numbers N        largest number an instance or a step chooses: amounts, opening balances,
                     windows (default {numbers})
  --steps N          longest run explored, in steps (default {steps})
  --budget N         each provider's own action (a queue's `lose`, a host's `crashes`) at most
                     N times per run; none by default (unbounded). Inputs and the spec's own
                     components' actions are never budgeted. Every verdict but a failure then
                     holds only within the budget, and says so
  --budget ACTION=N,...
                     a budget for named actions (`requests.lose=2,desk-machine.crashes=1`), over
                     --budget N and over the spec's `@[budget RUN := ...]` for the run asked for

Room for the search (the ledger says when either cut a search short):
  --memory-budget MB the memory each exploration may keep its states in, in MiB (default {memory})
  --time-cap SECS    the time budget: wall-clock limit for the search of each design (default {time_cap})
  --recheck-time SECS  time the re-checks without each assumption may take together (default:
                     what the search itself took, at least 2 s)

What a contract promises (a query, not a check):
  --contract NAME [--libraries DIR] FILE...
                     the events contract NAME publishes, with their shapes, and its guarantees,
                     read from the files given; its state, if it declares any, is shown as a
                     description, not a promise (`satisfies` checks only what is published)

Migration (a tool, not language):
  --migrate [--libraries DIR] [--surface DATE] [--types FILE] FILE...
  --recheck-in-lean [--libraries DIR] [--claim NAME] FILE
                     print each kernel-checked verdict's statement and check it again in Lean
                     rewrite each file from the core forms withdrawn on 2026-12-16 into the decided
                     ones, in place, printing every change: `==` and `!=`, `label := value`, a state's
                     start `:=`, `end` closing every match, `T |> all(x -> ...)` for `every x.`
                     (the type the elaborator infers, reading the libraries in DIR), actions as arms,
                     `m |> any(t -> ...)` for a pattern guard, import lists in `[...]`, `p.key`. A
                     rewrite that does not read back the same is refused; what the aid cannot rewrite
                     with certainty is listed and fails the run. `--surface DATE` reads the files in an
                     earlier surface; `--types FILE` gives types by hand (`PATH:LINE:COL NAME TYPE`)
  --parse-errors FILE...
                     the number of parse errors of each file in the old core forms and in the decided ones
  --reads-after-writes FILE...
                     list every effect that reads what an earlier effect of its step writes

Inputs:
  --library PATH     a library file, or a directory of them (`*.allium`); any number
  --proofs FILE      a proof file; any number. Checked by the proof kernel on every run
  --proof-record FILE
                     the proof record: what automation used for each obligation of a `proof`
                     that satisfies `Invariant` (default: in the cache directory `.allium/` at the
                     project root, or the spec's folder with no project; a SPEC.proofs beside the
                     spec, from before, is moved there once). Each
                     run replays it first and reports any difference; it is written only to add
                     what is missing, or with --accept-proofs (provisional, 2026-12-12)
  --accept-proofs    where a recorded proof no longer replays, take the one automation finds
  --recheck-proofs   run automation with every fact even where a recorded proof replays, and
                     report any difference (provisional, 2026-12-16)
  --no-proof-record  keep no proof record
  --no-cache         read and write no stored proof-search failures (every search runs)
  --elaborate-only   parse, type check and elaborate the spec with its libraries, and show that a
                     world exists within the scope; no proof or search (what the save hook runs,
                     CLI2). Exit 0, or 1 with the errors
  --nominal-data-types  treat a plain data type from two libraries as two types, as before
                     2026-12-19 (structural matching off; each match it would rely on is listed)
  --project DIR      the project whose allium.lock provides the spec's imports (default: the
                     nearest directory, from the spec's own upwards, holding allium.project)
  --cache DIR        the package cache (default: $ALLIUM_CACHE, or ~/.allium/cache)
  --libraries DIR    read the spec's imports from DIR, one directory per library with its
                     allium.library and NAME.allium, drafts included, in place of a project
                     (a draft is never published, decided 2026-12-17; its author checks against it)

A spec's `import LIBRARY refer NAME` lines are read through the project's allium.lock, from the
cache, never from the network; the lock is never changed (`allium-pkg lock` writes it).

Output:
  --json             the machine-readable ledger: per cell `verdict`, `bound`, `trust`
                     (proof | counterexample | search-within-scope | none | not-claimed) and
                     `to_raise_confidence` (proof route with obligations open, search options,
                     what the search shows); `scope_options`, `scope_is_default`,
                     `cells_by_trust` and `timing_ms` at the top

Reductions (the ledger's scope line records any that differs from the default):
  --no-symmetry      explore every instance, and every state of it, not one per class of
                     renamings of the elements of an open type (on by default; no verdict
                     changes)
  --por              partial-order reduction: from a state, fire only a stubborn set of steps
                     invisible to the claims; steps it fires do not count against --steps, so no
                     violation within the bound is lost, but a counterexample may be longer than
                     the shortest (the ledger says so). Off by default: on the payment intake
                     it costs more than it saves
  --no-por           no partial-order reduction (the default)

How the search runs (never what it finds; the ledger's run details say how it ran):
  --jobs N           explore instances on up to N threads (default: one per core, at most 32;
                     `--jobs 1` keeps to one). The ledger is the same whatever N is
  --memo-check       run every step and claim the memo answers again, and stop on any
                     disagreement (a check of the footprints the memo rests on; slower)
  --no-memo          run every step and claim by the machine, remembering none

Random runs (reported separately, never as a verdict within the scope):
  --random-runs N    after the search, make N runs from the start in every instance, each step
                     chosen at random among those enabled, checking every claim at every state
  --depth D          the length of each random run (default: the scope's --steps)
  -h, --help         this text

Exit status (checking a spec):
  0  no claim fails, and every claim the run was asked to settle is settled within the scope
     (proved, or no violation within it)
  1  the spec or a library cannot be read or elaborated (nothing was checked)
  2  the command line is not understood
  3  a claim fails: a counterexample, a run ending in a loop, a refutation, or a team's assertion
     about a provider contradicted (whatever else is unknown)
  4  no claim fails, but one is unknown within the scope or inconclusive, or the search was cut
     short; a claim left out by --only does not count
",
        size = d.default_size,
        numbers = d.numbers,
        steps = d.steps,
        memory = d.memory_budget >> 20,
        time_cap = d.time_cap.as_secs(),
    )
}

/// Where the proof record of `spec` lives (CLI5): `.allium/` at the project root (the nearest
/// directory, from the spec's own upwards, holding `allium.project`) or, with no project, in the
/// spec's folder; the record keeps the spec's path below that root, with `.proofs` added. The
/// directory is made with a `.gitignore` that ignores everything in it. A `SPEC.proofs` (and its
/// `.failed`) beside the spec, from before, is moved into it, and the move is said on stderr.
fn cache_record_path(spec: &str) -> Result<String, String> {
    use std::path::{Path, PathBuf};
    let spec_path = Path::new(spec);
    let abs = std::fs::canonicalize(spec_path).map_err(|e| format!("cannot read {spec}: {e}"))?;
    let folder = abs.parent().map(Path::to_path_buf).unwrap_or_else(|| PathBuf::from("."));
    let root = allium_pkg::find_project(&folder).unwrap_or_else(|| folder.clone());
    let rel = abs.strip_prefix(&root).map(Path::to_path_buf).unwrap_or_else(|_| PathBuf::from(abs.file_name().unwrap_or_default()));
    let cache = root.join(".allium");
    let record = cache.join(format!("{}.proofs", rel.display()));
    if let Some(dir) = record.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot make the cache directory {}: {e}", dir.display()))?;
    }
    let ignore = cache.join(".gitignore");
    if !ignore.exists() {
        std::fs::write(&ignore, "# Allium's cache of proof records and failed proof searches (decided 2026-12-21, CLI5).\n*\n")
            .map_err(|e| format!("cannot write {}: {e}", ignore.display()))?;
    }
    for (old, new) in [(format!("{spec}.proofs"), record.clone()), (format!("{spec}.proofs.failed"), PathBuf::from(format!("{}.failed", record.display())))] {
        let old_path = Path::new(&old);
        if old_path.exists() && !new.exists() {
            std::fs::rename(old_path, &new).or_else(|_| std::fs::copy(old_path, &new).map(|_| ()).and_then(|_| std::fs::remove_file(old_path)))
                .map_err(|e| format!("cannot move {old} to {}: {e}", new.display()))?;
            eprintln!("moved {old} to {} (proof records live in the cache directory now)", new.display());
        }
    }
    Ok(record.display().to_string())
}

/// The language version a file states on its first line that is not blank (`-- allium: 4`), as
/// the `allium` command reads it.
pub fn language_tag(text: &str) -> Option<u32> {
    let line = text.lines().find(|l| !l.trim().is_empty())?;
    line.trim().strip_prefix("--")?.trim().strip_prefix("allium:")?.trim().parse().ok()
}

/// `a=x,b=F(p: q, r: s)` split at the commas outside parentheses.
fn top_level_parts(v: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (i, c) in v.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&v[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&v[start..]);
    out
}

fn usage() -> ExitCode {
    eprintln!("usage: allium-explore SPEC [--library FILE|DIR]... [--proofs FILE]... [--project DIR] [--cache DIR] [--scope NAME] [--cell B=ALT,...] [--size N | --size Type=N]... [--numbers N] [--steps N] [--budget N | --budget ACTION=N,...]... [--memory-budget MB] [--time-cap SECS] [--recheck-time SECS] [--no-recheck] [--only CLAIM,...] [--no-symmetry] [--por | --no-por] [--jobs N] [--memo-check | --no-memo] [--random-runs N [--depth D]] [--proof-record FILE | --no-proof-record] [--no-cache] [--accept-proofs] [--recheck-proofs] [--json]");
    eprintln!("       allium-explore --migrate FILE...");
    eprintln!("       allium-explore --help");
    ExitCode::from(2)
}

/// `allium-explore --migrate [--libraries DIR] FILE...`: rewrite each file from the core forms
/// withdrawn on 2026-12-16, then those withdrawn on 2026-12-17 and 2026-12-18 (commas between
/// effects and guard conditions, `asserts`), into today's, in place (a tool, not language),
/// printing every change. `--libraries DIR` (a directory of libraries, each in its own directory with its
/// `allium.library`) is what the files import, read to infer the type of each quantified name the
/// rewrite must show. A file that does not read back the same, or that holds a form the aid cannot
/// rewrite with certainty, is left as it was, and the run fails, listing what to do by hand.
fn migrate(args: &[String]) -> ExitCode {
    let mut files = Vec::new();
    let mut opts = Options::default();
    let mut surface: Option<u32> = None;
    let mut by_hand: Vec<(String, u32, u32, String, String)> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        // `--types FILE`: types given by hand, one per line, `PATH:LINE:COLUMN NAME TYPE`, for a
        // quantified name the elaborator could not reach.
        if args[i] == "--types" {
            let Some(t) = args.get(i + 1).and_then(|p| std::fs::read_to_string(p).ok()) else { return usage() };
            for l in t.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
                let mut parts = l.splitn(3, ' ');
                let (Some(at), Some(n), Some(ty)) = (parts.next(), parts.next(), parts.next().map(str::trim)) else { continue };
                let mut it = at.rsplitn(3, ':');
                let (Some(c), Some(ln), Some(path)) = (it.next(), it.next(), it.next()) else { continue };
                if let (Ok(ln), Ok(c)) = (ln.parse::<u32>(), c.parse::<u32>()) {
                    by_hand.push((path.to_string(), ln, c, n.to_string(), ty.to_string()));
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--surface" {
            let Some(d) = args.get(i + 1).and_then(|d| d.replace('-', "").parse::<u32>().ok()) else { return usage() };
            surface = Some(d);
            i += 2;
            continue;
        }
        if args[i] == "--libraries" {
            let Some(dir) = args.get(i + 1) else { return usage() };
            match loaded_from(std::path::Path::new(dir)) {
                Ok(l) => opts.imports = Some(l),
                Err(e) => {
                    eprintln!("{dir}: {e}");
                    return ExitCode::FAILURE;
                }
            }
            i += 2;
            continue;
        }
        files.push(args[i].clone());
        i += 1;
    }
    let mut ok = true;
    // Every file is read before any is written: a library migrated in the same run is still
    // read in the old forms while the files importing it are elaborated.
    let mut out: Vec<(String, String, String)> = Vec::new();
    for f in &files {
        let src = match std::fs::read_to_string(f) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{f}: {e}");
                ok = false;
                continue;
            }
        };
        // Read in the surface asked for, or that of 2026-12-18 (the last that reads every form this
        // aid rewrites; the commas and `asserts` are rewritten after).
        let in_surface = |f: &mut dyn FnMut()| allium_surface::parser::reading_surface_of(surface.unwrap_or(allium_surface::parser::COMMA_SURFACE), f);
        let mut inferred = Vec::new();
        in_surface(&mut || inferred = crate::ledger::inferred_binder_types(&src, &opts));
        let types = |name: &str, line: u32, column: u32| {
            let found: std::collections::BTreeSet<&String> = inferred.iter().filter(|(n, l, c, _)| n == name && *l == line && *c == column).map(|(_, _, _, t)| t).collect();
            if let Some((.., t)) = by_hand.iter().find(|(p, l, c, n, _)| f.ends_with(p.as_str()) && *l == line && *c == column && n == name) {
                return Some(t.clone());
            }
            (found.len() == 1).then(|| found.into_iter().next().unwrap().clone())
        };
        let mut result = Err(String::new());
        in_surface(&mut || result = allium_surface::migrate::migrate(&src, &types));
        match result {
            Ok(m) => {
                for n in &m.notes {
                    println!("{f}: {n}");
                }
                if m.notes.iter().any(|n| n.contains("NOT rewritten")) {
                    ok = false;
                }
                // No partial arm in `filter` (decided 2026-12-17): each written out as a total test.
                let libs: Vec<allium_elab::compose::LibraryFile> = opts
                    .imports
                    .iter()
                    .flat_map(|l| l.libraries.iter())
                    .filter_map(|l| allium_surface::parse(&l.text).ok().map(|spec| allium_elab::compose::LibraryFile { path: l.file.display().to_string(), spec }))
                    .collect();
                let mut total = Err(String::new());
                in_surface(&mut || total = allium_elab::total_filters(&m.text, &libs));
                let text = match total {
                    Ok((t, lines)) => {
                        for l in lines {
                            println!("{f}: line {l}: a partial arm in `filter` written out as a total test (`x -> match x ... _ -> false end`)");
                        }
                        t
                    }
                    Err(e) => {
                        eprintln!("{f}: partial arms in `filter` not rewritten: {e}");
                        ok = false;
                        m.text
                    }
                };
                // Then the forms withdrawn on 2026-12-17 and 2026-12-18 (night plan item 29): commas
                // between effects and guard conditions, `asserts`.
                let text = match allium_surface::migrate::withdrawn_forms(&text) {
                    Ok(w) => {
                        for n in &w.notes {
                            println!("{f}: {n}");
                        }
                        w.text
                    }
                    Err(e) => {
                        eprintln!("{f}: commas and `asserts` not rewritten: {e}");
                        ok = false;
                        text
                    }
                };
                out.push((f.clone(), src, text));
            }
            Err(e) => {
                eprintln!("{f}: {e}");
                ok = false;
            }
        }
    }
    for (f, src, text) in out {
        if text != src {
            if let Err(e) = std::fs::write(&f, &text) {
                eprintln!("{f}: {e}");
                ok = false;
            }
        }
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// `allium-explore --contract NAME [--libraries DIR] FILE...`: the contract's public surface.
fn contract(args: &[String]) -> ExitCode {
    let Some(name) = args.first() else { return usage() };
    let mut files: Vec<(String, allium_surface::ast::Spec)> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        let texts: Vec<(String, String)> = if args[i] == "--libraries" {
            let Some(dir) = args.get(i + 1) else { return usage() };
            i += 2;
            match loaded_from(std::path::Path::new(dir)) {
                Ok(l) => l.libraries.iter().map(|x| (x.file.display().to_string(), x.text.clone())).collect(),
                Err(e) => {
                    eprintln!("{dir}: {e}");
                    return ExitCode::from(2);
                }
            }
        } else {
            let f = args[i].clone();
            i += 1;
            match std::fs::read_to_string(&f) {
                Ok(t) => vec![(f, t)],
                Err(e) => {
                    eprintln!("cannot read {f}: {e}");
                    return ExitCode::from(2);
                }
            }
        };
        for (f, t) in texts {
            files.push((f, allium_surface::parse_with_recovery(&t).spec));
        }
    }
    match crate::public_surface::contract_surface(&files, name) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

/// The libraries in `dir`, one directory each with its `allium.library` and `NAME.allium`.
fn loaded_from(dir: &std::path::Path) -> Result<allium_pkg::Loaded, String> {
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(|e| e.to_string())? {
        let d = entry.map_err(|e| e.to_string())?.path();
        let Ok(manifest) = std::fs::read_to_string(d.join("allium.library")) else { continue };
        let m = allium_pkg::formats::LibraryManifest::parse("allium.library", &manifest).map_err(|e| format!("{}: {e:?}", d.display()))?;
        let name = d.file_name().unwrap_or_default().to_string_lossy().to_string();
        let file = d.join(format!("{name}.allium"));
        let Ok(text) = std::fs::read_to_string(&file) else { continue };
        libraries.push(allium_pkg::LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(allium_pkg::Loaded { project: dir.to_path_buf(), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries })
}

/// `allium-explore --recheck-in-lean [--libraries DIR] [--claim NAME] FILE`: a second re-check path
/// (night plan item 25). Every verdict the kernel checked (or the one asked for) is printed as the
/// statement the kernel proved, for a person to compare with the intended claim, then exported
/// with everything it rests on as a Lean 4 file and checked again by Lean, where `lean` is
/// installed. The files are kept beside the spec, `FILE.lean/<design> <claim>.lean`.
fn recheck_in_lean(args: &[String]) -> ExitCode {
    let mut opts = Options::default();
    let mut claim: Option<String> = None;
    let mut file: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--libraries" => {
                let Some(dir) = args.get(i + 1) else { return usage() };
                match loaded_from(std::path::Path::new(dir)) {
                    Ok(l) => opts.imports = Some(l),
                    Err(e) => {
                        eprintln!("{dir}: {e}");
                        return ExitCode::FAILURE;
                    }
                }
                i += 2;
            }
            "--claim" => {
                claim = args.get(i + 1).cloned();
                i += 2;
            }
            f => {
                file = Some(f.to_string());
                i += 1;
            }
        }
    }
    let Some(file) = file else { return usage() };
    let Ok(src) = std::fs::read_to_string(&file) else {
        eprintln!("{file}: cannot read it");
        return ExitCode::FAILURE;
    };
    let designs = match crate::ledger::prove_only(&src, &opts, &Request::default(), &Default::default()) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("{}", e.join("\n"));
            return ExitCode::FAILURE;
        }
    };
    let out_dir = std::path::PathBuf::from(format!("{file}.lean"));
    let _ = std::fs::create_dir_all(&out_dir);
    let mut ok = true;
    let mut any = false;
    for d in &designs {
        for r in &d.runs {
            for v in &r.verdicts {
                let (Some(decl), true) = (&v.checked, claim.as_ref().is_none_or(|c| c == &v.guarantee)) else { continue };
                any = true;
                let name = allium_kernel::Name::new(decl);
                let Some(info) = d.e.core.env.get(&name) else { continue };
                println!("{} ({}): the kernel checked `{decl}`, a proof of:", v.guarantee, d.tag);
                println!("  {}", allium_kernel::lean::lean_term(&info.ty, 0).unwrap_or_else(|e| format!("(cannot print: {e})")));
                let text = match allium_kernel::lean::export(&d.e.core.env, &[name.clone()]) {
                    Ok(t) => t,
                    Err(e) => {
                        println!("  not exported: {e}");
                        ok = false;
                        continue;
                    }
                };
                let path = out_dir.join(format!("{} {}.lean", d.tag, v.guarantee));
                if let Err(e) = std::fs::write(&path, &text) {
                    println!("  not written: {e}");
                    ok = false;
                    continue;
                }
                match std::process::Command::new("lean").arg(&path).output() {
                    Err(_) => println!("  exported to {}; lean is not installed, so it was not checked again", path.display()),
                    Ok(o) if o.status.success() => println!("  checked again by Lean: accepted ({})", path.display()),
                    Ok(o) => {
                        ok = false;
                        println!("  Lean REFUSED it ({}):\n{}{}", path.display(), String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
                    }
                }
            }
        }
    }
    if !any {
        println!("no verdict the kernel checked{}", claim.map(|c| format!(" for `{c}`")).unwrap_or_default());
    }
    if ok { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// The explorer's command line (`allium-explore ARGS`, and `allium check SPEC ARGS` for a spec
/// whose language version is 4, decided 2026-12-21, CLI1 and CLI6): `args` without the program
/// name.
pub fn run(args: Vec<String>) -> ExitCode {
    if args.first().map(String::as_str) == Some("--migrate") {
        return migrate(&args[1..]);
    }
    if args.first().map(String::as_str) == Some("--recheck-in-lean") {
        return recheck_in_lean(&args[1..]);
    }
    // What a contract promises (decided 2026-12-17: `satisfies` means only what is published must
    // match; the tool shows the public surface on request).
    if args.first().map(String::as_str) == Some("--contract") {
        return contract(&args[1..]);
    }
    // The parse errors of each file, read in the core forms withdrawn on 2026-12-16 and in the
    // decided ones (a tool for the migration, not language).
    if args.first().map(String::as_str) == Some("--parse-errors") {
        for f in &args[1..] {
            let src = std::fs::read_to_string(f).unwrap_or_default();
            let old = allium_surface::parser::reading_old_core_forms(|| allium_surface::parse_with_recovery(&src)).errors;
            let new = allium_surface::parse_with_recovery(&src).errors;
            println!("{f}: old {} new {}", old.len(), new.len());
            if std::env::var_os("SHOW_OLD").is_some() {
                for e in &old {
                    println!("  old {e}");
                }
            }
            if std::env::var_os("SHOW").is_some() {
                for e in &new {
                    println!("  {e}");
                }
            }
        }
        return ExitCode::SUCCESS;
    }
    // Every effect that reads what an earlier effect of its step writes (effects in order,
    // 2026-12-16): to review a file, changing nothing.
    if args.first().map(String::as_str) == Some("--reads-after-writes") {
        for f in &args[1..] {
            let src = std::fs::read_to_string(f).unwrap_or_default();
            for c in allium_surface::migrate::changed_effects(&src) {
                println!("{f}:{}: `{}` reads `{}`, set by `{}` (line {}){}", c.line, c.text, c.place, c.writer, c.writer_line, if c.definite { "" } else { " on some paths" });
            }
        }
        return ExitCode::SUCCESS;
    }
    let mut opts = Options::default();
    let mut spec = None;
    let mut json = false;
    let mut project: Option<std::path::PathBuf> = None;
    let mut cache: Option<std::path::PathBuf> = None;
    let mut random_depth = None;
    let mut req = Request::default();
    let mut sized = false;
    let mut record_path: Option<String> = None;
    let mut keep_record = true;
    let mut no_cache = false;
    let mut elaborate_only = false;
    let mut nominal = false;
    let mut accept = false;
    let mut recheck = false;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let mut value = || {
            i += 1;
            args.get(i).cloned()
        };
        match a {
            "-h" | "--help" => {
                print!("{}", help());
                return ExitCode::SUCCESS;
            }
            "--json" => json = true,
            "--proof-record" => {
                let Some(p) = value() else { return usage() };
                record_path = Some(p);
            }
            "--accept-proofs" => accept = true,
            "--recheck-proofs" => recheck = true,
            "--no-proof-record" => keep_record = false,
            "--no-cache" => no_cache = true,
            "--nominal-data-types" => nominal = true,
            "--scope" => {
                let Some(n) = value() else { return usage() };
                req.asked.push(format!("--scope {n}"));
                req.scope = Some(n);
            }
            "--cell" => {
                let Some(v) = value() else { return usage() };
                req.asked.push(format!("--cell {v}"));
                for part in top_level_parts(&v) {
                    let Some((k, alt)) = part.split_once('=') else {
                        eprintln!("--cell takes `binding=alternative` pairs separated by commas; found `{part}`");
                        return ExitCode::from(2);
                    };
                    req.cell.push((k.trim().to_string(), alt.trim().to_string()));
                }
            }
            "--no-symmetry" => {
                opts.scope.symmetry = false;
                opts.scope.state_symmetry = false;
            }
            "--no-por" => opts.scope.por = false,
            "--memo-check" => opts.scope.memo = crate::memo::MemoMode::Check,
            "--no-memo" => opts.scope.memo = crate::memo::MemoMode::Off,
            "--jobs" => {
                let Some(n) = value().and_then(|v| v.parse::<usize>().ok()).filter(|n| *n > 0) else { return usage() };
                opts.scope.jobs = Some(n);
            }
            "--por" => opts.scope.por = true,
            // Leave out the re-check of each claim without each assumption (R1), for runs that
            // measure the search alone.
            "--no-recheck" => opts.no_recheck = true,
            "--elaborate-only" => elaborate_only = true,
            "--library" => {
                let Some(p) = value() else { return usage() };
                let path = std::path::Path::new(&p);
                let mut files = Vec::new();
                if path.is_dir() {
                    match std::fs::read_dir(path) {
                        Ok(rd) => {
                            for e in rd.flatten() {
                                let f = e.path();
                                if f.extension().is_some_and(|x| x == "allium") {
                                    files.push(f);
                                }
                            }
                        }
                        Err(e) => {
                            eprintln!("cannot read {p}: {e}");
                            return ExitCode::from(2);
                        }
                    }
                    files.sort();
                } else {
                    files.push(path.to_path_buf());
                }
                for f in files {
                    match std::fs::read_to_string(&f) {
                        Ok(text) => opts.libraries.push(LibrarySource { name: f.display().to_string(), text }),
                        Err(e) => {
                            eprintln!("cannot read {}: {e}", f.display());
                            return ExitCode::from(2);
                        }
                    }
                }
            }
            "--project" => {
                let Some(p) = value() else { return usage() };
                project = Some(std::path::PathBuf::from(p));
            }
            // Libraries read straight from a directory, drafts included (decided 2026-12-17,
            // question 7: a draft is never published, but its author checks specs against it).
            "--libraries" => {
                let Some(p) = value() else { return usage() };
                match loaded_from(std::path::Path::new(&p)) {
                    Ok(l) => opts.imports = Some(l),
                    Err(e) => {
                        eprintln!("{p}: {e}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--cache" => {
                let Some(p) = value() else { return usage() };
                cache = Some(std::path::PathBuf::from(p));
            }
            "--proofs" => {
                let Some(p) = value() else { return usage() };
                match std::fs::read_to_string(&p) {
                    Ok(text) => opts.proofs.push(ProofSource { name: p, text }),
                    Err(e) => {
                        eprintln!("cannot read {p}: {e}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--size" => {
                let Some(v) = value() else { return usage() };
                sized = true;
                req.asked.push(format!("--size {v}"));
                match v.split_once('=') {
                    Some((ty, n)) => match n.parse() {
                        Ok(n) => {
                            opts.scope.sizes.insert(ty.to_string(), n);
                            req.overrides.sizes.push((ty.to_string(), n));
                        }
                        Err(_) => return usage(),
                    },
                    None => match v.parse() {
                        Ok(n) => {
                            opts.scope.default_size = n;
                            req.overrides.default_size = Some(n);
                        }
                        Err(_) => return usage(),
                    },
                }
            }
            "--budget" => {
                let Some(v) = value() else { return usage() };
                match crate::budget::Asked::parse_flag(&v) {
                    Ok(b) => opts.scope.budget = opts.scope.budget.with(&b),
                    Err(e) => {
                        eprintln!("{e}");
                        return ExitCode::from(2);
                    }
                }
                req.asked.push(format!("--budget {v}"));
            }
            "--only" => {
                let Some(v) = value() else { return usage() };
                req.asked.push(format!("{a} {v}"));
                opts.scope.only = Some(v.split(',').map(|x| x.trim().to_string()).collect());
            }
            "--recheck-time" => {
                let Some(v) = value() else { return usage() };
                let Ok(n) = v.parse::<u64>() else { return usage() };
                req.asked.push(format!("{a} {n}"));
                opts.scope.recheck_time = Some(Duration::from_secs(n));
            }
            "--numbers" | "--steps" | "--memory-budget" | "--time-cap" | "--random-runs" | "--depth" => {
                let Some(v) = value() else { return usage() };
                let Ok(n) = v.parse::<u64>() else { return usage() };
                req.asked.push(format!("{a} {n}"));
                match a {
                    "--numbers" => {
                        opts.scope.numbers = n;
                        req.overrides.numbers = Some(n);
                    }
                    "--steps" => {
                        sized = true;
                        opts.scope.steps = n as u32;
                        req.overrides.steps = Some(n as u32);
                    }
                    "--memory-budget" => opts.scope.memory_budget = (n as usize).saturating_mul(1 << 20),
                    "--random-runs" => opts.scope.random_runs = n,
                    "--depth" => random_depth = Some(n as u32),
                    _ => opts.scope.time_cap = Duration::from_secs(n),
                }
            }
            s if s.starts_with("--") => return usage(),
            s => {
                if spec.is_some() {
                    return usage();
                }
                spec = Some(s.to_string());
            }
        }
        i += 1;
    }
    let Some(spec) = spec else { return usage() };
    if random_depth.is_some() && opts.scope.random_runs == 0 {
        return usage();
    }
    opts.scope.random_depth = random_depth.unwrap_or(opts.scope.steps);
    req.derive = req.scope.is_none() && !sized;
    // The options are recorded only where a scope or a cell is named; otherwise the ledger states
    // the scope as the options that ask for it.
    if req.scope.is_none() && req.cell.is_empty() && !req.derive {
        req.asked.clear();
    }
    for f in ["--no-symmetry", "--por", "--memo-check", "--no-memo"] {
        if args.iter().any(|a| a == f) && !req.asked.is_empty() {
            req.asked.push(f.to_string());
        }
    }
    if let (Some(n), false) = (opts.scope.jobs, req.asked.is_empty()) {
        req.asked.push(format!("--jobs {n}"));
    }
    let src = match std::fs::read_to_string(&spec) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {spec}: {e}");
            return ExitCode::from(2);
        }
    };
    if let Err(code) = read_imports(&spec, &src, project, cache, &mut opts) {
        return code;
    }
    // A spec and everything it imports share one language version (decided 2026-12-21, CLI1 and
    // CLI6: `-- allium: 4` on the first line of every file of this language). A spec that states
    // its version and a library that states another, or none, is an error naming each file.
    if let Some(v) = language_tag(&src) {
        let mut files: Vec<(String, Option<u32>)> = vec![(spec.clone(), Some(v))];
        if let Some(loaded) = &opts.imports {
            files.extend(loaded.libraries.iter().map(|l| (l.file.display().to_string(), language_tag(&l.text))));
        }
        files.extend(opts.libraries.iter().map(|l| (l.name.clone(), language_tag(&l.text))));
        if files.iter().any(|(_, t)| *t != Some(v)) {
            eprintln!("{spec}: a spec and every library it is given share one language version (`-- allium: N` on each file's first line); these differ:");
            for (f, t) in &files {
                eprintln!("  {}  {f}", t.map(|t| format!("allium {t}")).unwrap_or_else(|| "untagged".into()));
            }
            return ExitCode::FAILURE;
        }
    }
    // The proof record and the failed searches live in a cache directory, `.allium/` at the project
    // root (or the spec's folder where there is no project), ignored by git (decided 2026-12-21,
    // CLI5). A record found beside the spec, where earlier runs kept it, is moved there once.
    let record_path = match record_path {
        Some(p) => p,
        None if !keep_record || elaborate_only => format!("{spec}.proofs"),
        None => match cache_record_path(&spec) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        },
    };
    if keep_record {
        // The record's header names the spec it belongs to: its own file name without `.proofs`.
        let spec_name = std::path::Path::new(&record_path)
            .file_name()
            .map(|f| f.to_string_lossy().trim_end_matches(".proofs").to_string())
            .unwrap_or_else(|| spec.clone());
        let text = std::fs::read_to_string(&record_path).unwrap_or_default();
        opts.record = Some(RecordOptions { spec_name, text, accept, recheck });
        // Proof searches that found nothing, beside the record (2026-12-19): skipped on a rerun
        // with every input unchanged.
        // `--no-cache`: none is read or written, so every proof search runs (for a verdict of
        // record, and the regression gate, which never uses one).
        if !no_cache {
            opts.failed_proofs = Some(std::fs::read_to_string(format!("{record_path}.failed")).unwrap_or_default());
        }
    }
    // Tracing the proof search is for developers, from the environment (the library reads none).
    let engine = allium_elab::engine::EngineSettings {
        trace: allium_elab::engine::TraceRequest {
            search: std::env::var("ALLIUM_TRACE_SEARCH").ok(),
            facts: std::env::var_os("ALLIUM_TRACE_FACTS").is_some(),
            dead_hyps: std::env::var_os("ALLIUM_TRACE_DEAD_HYPS").is_some(),
            open: std::env::var_os("ALLIUM_DEBUG_PROOF").is_some(),
        },
        ..Default::default()
    };
    // CLI2 (2026-12-21): what the save hook runs. Parse, types, composition, and a world that can
    // exist; no proof, no search, no record.
    if elaborate_only {
        return match crate::ledger::elaborate_only(&src, &opts, &req) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(errs) => {
                for e in errs {
                    if e.starts_with(|c: char| c.is_ascii_digit()) {
                        eprintln!("{spec}:{e}");
                    } else {
                        eprintln!("{spec}: {e}");
                    }
                }
                ExitCode::FAILURE
            }
        };
    }
    let ran = if nominal { crate::imports::with_nominal_data_types(|| run_with_engine(&src, &opts, &req, &engine)) } else { run_with_engine(&src, &opts, &req, &engine) };
    match ran {
        Ok(ledger) => {
            print!("{}", if json { ledger.json() } else { ledger.printed() });
            if let Some(text) = &ledger.record_text {
                if let Err(e) = std::fs::write(&record_path, text) {
                    eprintln!("cannot write the proof record {record_path}: {e}");
                    return ExitCode::FAILURE;
                }
                eprintln!("proof record written: {record_path}");
            }
            if let Some(text) = &ledger.failed_proofs_text {
                let path = format!("{record_path}.failed");
                if std::fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
                    if let Err(e) = std::fs::write(&path, text) {
                        eprintln!("cannot write the failed proof searches {path}: {e}");
                    }
                }
            }
            ExitCode::from(ledger.exit_status())
        }
        Err(errs) => {
            for e in errs {
                if e.starts_with("note: ") {
                    eprintln!("{e}");
                } else if e.starts_with(|c: char| c.is_ascii_digit()) {
                    eprintln!("{spec}:{e}");
                } else {
                    eprintln!("{spec}: {e}");
                }
            }
            ExitCode::FAILURE
        }
    }
}

/// When the spec imports, find its project and read the lock's libraries from the cache.
fn read_imports(
    spec: &str,
    src: &str,
    project: Option<std::path::PathBuf>,
    cache: Option<std::path::PathBuf>,
    opts: &mut Options,
) -> Result<(), ExitCode> {
    let parsed = allium_surface::parse_with_recovery(src);
    if opts.imports.is_some() || !parsed.spec.items.iter().any(|i| matches!(i, allium_surface::ast::Item::Import(x) if !x.is_core())) {
        return Ok(());
    }
    let here = std::path::Path::new(spec).parent().map(|p| if p.as_os_str().is_empty() { std::path::Path::new(".") } else { p }).unwrap_or(std::path::Path::new("."));
    let Some(project) = project.or_else(|| allium_pkg::find_project(here)) else {
        // The run reports the missing project at the first import.
        return Ok(());
    };
    let cache = cache.unwrap_or_else(allium_pkg::cache::Cache::default_root);
    let ctx = allium_pkg::Context::new(project.clone(), cache.clone());
    match allium_pkg::load(&ctx) {
        Ok(loaded) => {
            let names: Vec<String> = loaded.libraries.iter().map(|l| format!("{} {}", l.name, l.version)).collect();
            eprintln!(
                "libraries: {}, read through {} from the cache {}",
                names.join(", "),
                project.join("allium.lock").display(),
                cache.display()
            );
            opts.imports = Some(loaded);
            Ok(())
        }
        Err(errs) => {
            for e in errs {
                eprintln!("{spec}: {e}");
            }
            Err(ExitCode::FAILURE)
        }
    }
}
