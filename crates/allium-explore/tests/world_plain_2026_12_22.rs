//! A spec of one plain component keeps the world written outside it (2026-12-22, the CLI2 note's
//! oddity): its entities, givens and named assumptions are checked as in a composition, so an
//! assumption no world can meet is refused here as it is in gallery 01.

use std::process::Command;

const SPEC: &str = "-- allium: 4
entity Account
given limit(a : Account) : Natural
assume limits-are-set : Account |> all(a -> CONDITION)

component Counter
  state c : Natural := 0

  action up
    () -> when c < 1
          then c := c + 1
          end
  end

  guarantee small : c <= 1
end

@[check small := 4]
def production = Counter
";

fn run(condition: &str, extra: &[&str]) -> (i32, String) {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!("allium-world-plain-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("spec.allium");
    std::fs::write(&file, SPEC.replace("CONDITION", condition)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(["--scope", "small", "--no-cache"]).args(extra).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    (out.status.code().unwrap(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

#[test]
fn an_assumption_no_world_meets_beside_one_component_is_refused() {
    for extra in [&[][..], &["--elaborate-only"][..]] {
        let (code, out) = run("limit(a) > 2 and limit(a) < 1", extra);
        assert_eq!(code, 1, "{extra:?}: {out}");
        assert!(out.contains("the assumptions cannot all hold together") && out.contains("`limits-are-set`"), "{extra:?}: {out}");
    }
}

#[test]
fn an_assumption_a_world_meets_beside_one_component_is_shown_and_sized() {
    let (code, out) = run("limit(a) > 0", &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("the assumptions can all hold together: the assumption `limits-are-set`"), "{out}");
    assert!(out.contains("every instance up to 1 Account"), "{out}");
}

/// A value parameter of a component deployed by itself: the error says to hold the component in a
/// composition that gives the value (2026-12-22).
#[test]
fn a_value_parameter_of_a_component_deployed_by_itself_says_what_to_write() {
    let spec = "-- allium: 4
component Counter(cap : Natural)
  state c : Natural := 0

  action up
    () -> when c < cap
          then c := c + 1
          end
  end
end

@[check small := 4]
def production = Counter(cap := 1)
";
    let dir = std::env::temp_dir().join(format!("allium-world-plain-cap-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("spec.allium");
    std::fs::write(&file, spec).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_allium-explore")).arg(&file).args(["--scope", "small", "--no-cache"]).output().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    let err = String::from_utf8_lossy(&out.stderr).into_owned() + &String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("`cap` is a parameter of `Counter`") && err.contains("`counter = Counter(cap := ...)` inside `component System ... end`"), "{err}");
}
