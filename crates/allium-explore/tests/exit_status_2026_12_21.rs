//! The command line's exit status follows the verdicts (2026-12-21, the port-plan audit: a checker
//! that cannot gate CI is a bug): 0 when nothing fails and nothing asked for is unknown, 3 when a
//! claim fails, 4 when one is unknown within the scope, 1 when the spec cannot be read, 2 for a
//! command line not understood.

use std::process::Command;

fn status(spec: &str, args: &[&str]) -> i32 {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!("allium-exit-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("spec.allium");
    std::fs::write(&file, spec).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(args).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    out.status.code().unwrap()
}

const COUNTER: &str = "component Counter
  state c : Natural := 0

  action up
    () -> when c < 3
          then c := c + 1
          end
  end

  guarantee small : c <= LIMIT
end

@[check small := 4]
def production = Counter
";

#[test]
fn a_failing_claim_exits_three() {
    assert_eq!(status(&COUNTER.replace("LIMIT", "1"), &["--scope", "small", "--no-recheck"]), 3);
}

#[test]
fn a_run_with_nothing_failing_or_unknown_exits_zero() {
    assert_eq!(status(&COUNTER.replace("LIMIT", "3"), &["--scope", "small", "--no-recheck"]), 0);
}

/// A queue holding a number beyond the scope's numbers cuts the search: unknown within.
#[test]
fn an_unknown_within_exits_four() {
    let spec = "type Reading = reading(at : Natural)

component ReadClock(readings : Outgoing(Reading))
  state count-now : Natural := 0

  action ticks
    () -> then count-now := count-now + 1
               readings.send(reading(count-now))
          end
  end
end

component Reader(clock : Incoming(Reading))
  state heard : Natural := 0

  on clock.receive
    reading(_) -> heard := heard + 1
  end

  guarantee few : heard <= 30
end

component Site
  readings = queue(Reading, capacity := unbounded)
  clock = ReadClock(readings := readings)
  reader = Reader(clock := readings)
end

@[check small := 6]
def production = Site
";
    assert_eq!(status(spec, &["--scope", "small", "--numbers", "1", "--no-recheck"]), 4);
}

#[test]
fn a_spec_that_cannot_be_read_exits_one_and_a_bad_command_line_two() {
    assert_eq!(status("component Broken\n  state\nend\n", &[]), 1);
    assert_eq!(status(&COUNTER.replace("LIMIT", "3"), &["--no-such-option"]), 2);
}

/// CLI5 (2026-12-21): proof records live in `.allium/` in the spec's folder (with no project),
/// with a `.gitignore`; one beside the spec from before is moved there with a message; a run
/// that reuses the failed searches is not clean, and `--no-cache` gives a clean run.
#[test]
fn proof_records_live_in_the_cache_directory() {
    let dir = std::env::temp_dir().join(format!("allium-cache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("spec.allium");
    // A claim no proof covers (it fails), so its failed proof search is stored and reused.
    std::fs::write(&file, COUNTER.replace("LIMIT", "1")).unwrap();
    std::fs::write(dir.join("spec.allium.proofs.failed"), "").unwrap();
    let run = |args: &[&str]| Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(args).args(["--scope", "small", "--no-recheck"]).output().unwrap();
    let first = run(&[]);
    assert!(String::from_utf8_lossy(&first.stderr).contains("moved"), "{}", String::from_utf8_lossy(&first.stderr));
    assert!(!dir.join("spec.allium.proofs.failed").exists());
    assert!(dir.join(".allium/spec.allium.proofs.failed").exists());
    assert_eq!(std::fs::read_to_string(dir.join(".allium/.gitignore")).unwrap().lines().last(), Some("*"));
    let second = String::from_utf8_lossy(&run(&[]).stdout).to_string();
    let clean = String::from_utf8_lossy(&run(&["--no-cache"]).stdout).to_string();
    assert!(clean.contains("\nclean: "), "{clean}");
    // The rerun reuses the failed search the first run stored, and says it is not clean.
    assert!(!std::fs::read_to_string(dir.join(".allium/spec.allium.proofs.failed")).unwrap().trim().is_empty());
    assert!(second.contains("not clean"), "{second}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// CLI2 (2026-12-21): `--elaborate-only` parses, type checks, elaborates and shows a world exists,
/// with no proof, search or cache: it exits 0 on a spec whose claim fails (nothing is checked),
/// and 1 where no world can exist.
#[test]
fn elaborate_only_checks_the_spec_and_not_its_claims() {
    let dir = std::env::temp_dir().join(format!("allium-elab-only-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("spec.allium");
    std::fs::write(&file, COUNTER.replace("LIMIT", "1")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(["--scope", "small", "--elaborate-only"]).output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("a world exists") && text.contains("no proof or search was run"), "{text}");
    assert!(!dir.join(".allium").exists());
    // Gallery pair 01's bug: no account can exist.
    let impossible = "entity Account
given limit(a : Account) : Natural
assume limits-are-set : Account |> all(a -> limit(a) > 2 and limit(a) < 1)

component Teller(cap : Natural)
  state served : Natural := 0

  action serve
    () -> when served < cap
          then served := served + 1
          end
  end

  guarantee within-cap : served <= cap
end

component Branch(cap : Natural)
  teller = Teller(cap := cap)
end

@[check small := 4]
def production = Branch(cap := 2)
";
    std::fs::write(&file, impossible).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(["--scope", "small", "--elaborate-only"]).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let _ = std::fs::remove_dir_all(&dir);
}
