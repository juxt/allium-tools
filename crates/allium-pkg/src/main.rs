//! `allium-pkg`: a thin command line over the library functions. See [`HELP`].

#![forbid(unsafe_code)]

use allium_pkg::cache::Cache;
use allium_pkg::formats::Tap;
use allium_pkg::{Context, Report};
use std::path::PathBuf;
use std::process::ExitCode;

const HELP: &str = "\
allium-pkg COMMAND [options]   (provisional; every command and file name is a working name)

Commands, run in a project directory (one holding allium.project):
  init [--tap NAME URL]...     write allium.project, reading the taps given
  add LIBRARY [VERSION]        use LIBRARY at VERSION or later (default: the highest a tap lists)
  lock                         resolve by minimal version selection, fetch, write allium.lock
  check                        resolve again and compare with allium.lock; never writes it
  fetch                        fetch every locked version into the cache, checking commit and hash

Publishing, run anywhere:
  publish LIBRARY-DIR --tap TAP-DIR [--repository URL]
                               tag the committed library as NAME/vN and add its entry, with the
                               content hash, to the tap (a git repository), committing it

Options:
  --project DIR                the project directory (default: the current directory)
  --cache DIR                  the cache (default: $ALLIUM_CACHE, or ~/.allium/cache)
  -h, --help                   this text
";

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("init") {
        return init(&args[1..]);
    }
    let mut take = |flag: &str| -> Result<Option<String>, ()> {
        match args.iter().position(|a| a == flag) {
            None => Ok(None),
            Some(i) if i + 1 < args.len() => {
                let v = args.remove(i + 1);
                args.remove(i);
                Ok(Some(v))
            }
            Some(_) => Err(()),
        }
    };
    let (Ok(project), Ok(cache), Ok(tap_dir), Ok(repository)) = (take("--project"), take("--cache"), take("--tap"), take("--repository")) else {
        return usage();
    };
    let project = project.map(PathBuf::from).unwrap_or_else(|| PathBuf::from("."));
    let cache = cache.map(PathBuf::from).unwrap_or_else(Cache::default_root);
    let ctx = Context::new(project.clone(), cache);
    let words: Vec<&str> = args.iter().map(String::as_str).collect();
    let report: Report = match words.as_slice() {
        [] | ["-h"] | ["--help"] | ["help"] => {
            print!("{HELP}");
            return ExitCode::SUCCESS;
        }
        ["add", library] => allium_pkg::add(&ctx, library, None),
        ["add", library, version] => match version.parse() {
            Ok(v) => allium_pkg::add(&ctx, library, Some(v)),
            Err(_) => return usage(),
        },
        ["lock"] => allium_pkg::lock(&ctx),
        ["check"] => allium_pkg::check(&ctx),
        ["fetch"] => allium_pkg::fetch(&ctx),
        ["publish", dir] => match &tap_dir {
            Some(tap) => allium_pkg::publish(&PathBuf::from(dir), &PathBuf::from(tap), repository.as_deref()),
            None => return usage(),
        },
        _ => return usage(),
    };
    finish(report)
}

/// `init [--project DIR] [--tap NAME URL]...`.
fn init(args: &[String]) -> ExitCode {
    let mut project = PathBuf::from(".");
    let mut taps = Vec::new();
    let mut rest: &[String] = args;
    loop {
        match rest {
            [] => break,
            [flag, name, url, more @ ..] if flag == "--tap" => {
                taps.push(Tap { name: name.clone(), url: url.clone() });
                rest = more;
            }
            [flag, dir, more @ ..] if flag == "--project" => {
                project = PathBuf::from(dir);
                rest = more;
            }
            _ => return usage(),
        }
    }
    finish(allium_pkg::init(&project, &taps))
}

fn finish(report: Report) -> ExitCode {
    match report {
        Ok(lines) => {
            for l in lines {
                println!("{l}");
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("allium-pkg: {e}");
            ExitCode::FAILURE
        }
    }
}

fn usage() -> ExitCode {
    eprint!("{HELP}");
    ExitCode::from(2)
}
