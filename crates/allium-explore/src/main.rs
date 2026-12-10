//! `allium-explore SPEC [options]`: print the spec's verdict ledger.
//!
//! Options (engine configuration, kept apart from the spec):
//!   --library PATH    a library file, or a directory of them (`*.allium`); any number
//!   --proofs FILE      a proof file for the elaborator (any number)
//!   --size N           largest size of every open type (default 2)
//!   --size Type=N      largest size of one open type
//!   --numbers N        largest number an instance or a step chooses (default 2)
//!   --steps N          longest run explored (default 5)
//!   --state-cap N      most states in one exploration (default 20000)
//!   --time-cap SECS    wall-clock limit for the search (default 300)
//!   --no-symmetry      explore every instance, not one per class of renamings
//!   --json             print the machine-readable ledger instead

#![forbid(unsafe_code)]

use allium_explore::ledger::{run, LibrarySource, Options, ProofSource};
use std::process::ExitCode;
use std::time::Duration;

fn usage() -> ExitCode {
    eprintln!("usage: allium-explore SPEC [--library FILE|DIR]... [--proofs FILE]... [--size N | --size Type=N]... [--numbers N] [--steps N] [--state-cap N] [--time-cap SECS] [--no-symmetry] [--json]");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut opts = Options::default();
    let mut spec = None;
    let mut json = false;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let mut value = || {
            i += 1;
            args.get(i).cloned()
        };
        match a {
            "--json" => json = true,
            "--no-symmetry" => opts.scope.symmetry = false,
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
                match v.split_once('=') {
                    Some((ty, n)) => match n.parse() {
                        Ok(n) => {
                            opts.scope.sizes.insert(ty.to_string(), n);
                        }
                        Err(_) => return usage(),
                    },
                    None => match v.parse() {
                        Ok(n) => opts.scope.default_size = n,
                        Err(_) => return usage(),
                    },
                }
            }
            "--numbers" | "--steps" | "--state-cap" | "--time-cap" => {
                let Some(v) = value() else { return usage() };
                let Ok(n) = v.parse::<u64>() else { return usage() };
                match a {
                    "--numbers" => opts.scope.numbers = n,
                    "--steps" => opts.scope.steps = n as u32,
                    "--state-cap" => opts.scope.state_cap = n as usize,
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
    let src = match std::fs::read_to_string(&spec) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cannot read {spec}: {e}");
            return ExitCode::from(2);
        }
    };
    match run(&src, &opts) {
        Ok(ledger) => {
            print!("{}", if json { ledger.json() } else { ledger.human() });
            ExitCode::SUCCESS
        }
        Err(errs) => {
            for e in errs {
                if e.starts_with("note: ") {
                    eprintln!("{e}");
                } else {
                    eprintln!("{spec}:{e}");
                }
            }
            ExitCode::FAILURE
        }
    }
}
