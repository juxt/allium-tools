//! A second re-check path (night plan item 25): verdicts of the payment intake, checked by
//! Allium's kernel, exported with everything they rest on and checked again by Lean's kernel.
//! Skipped, saying so, where no `lean` is installed.

mod common;
use allium_explore::ledger::{prove_only, Options, Request};

fn lean_accepts(text: &str, tag: &str) -> Option<Result<(), String>> {
    let dir = std::env::temp_dir().join(format!("allium-lean-recheck-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).ok()?;
    let file = dir.join("Export.lean");
    std::fs::write(&file, text).ok()?;
    let out = std::process::Command::new("lean").arg(&file).output().ok()?;
    let _ = std::fs::remove_dir_all(&dir);
    Some(if out.status.success() { Ok(()) } else { Err(format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))) })
}

#[test]
fn the_intake_s_proved_verdicts_check_again_in_lean() {
    let opts = Options { libraries: common::libraries(), proofs: common::proofs(), ..Options::default() };
    let designs = prove_only(common::TARGET, &opts, &Request::default(), &Default::default()).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    let mut checked = 0;
    for d in designs.iter().take(2) {
        for r in &d.runs {
            for v in r.verdicts.iter().filter(|v| v.checked.is_some()).take(2) {
                let name = allium_kernel::Name::new(v.checked.as_ref().unwrap());
                let text = allium_kernel::lean::export(&d.e.core.env, &[name]).unwrap_or_else(|e| panic!("{}: {e}", v.guarantee));
                match lean_accepts(&text, &format!("{checked}")) {
                    None => {
                        eprintln!("lean is not installed: not checked again");
                        return;
                    }
                    Some(r) => r.unwrap_or_else(|e| panic!("{} ({}): Lean refused it:\n{e}", v.guarantee, d.tag)),
                }
                checked += 1;
            }
        }
    }
    assert!(checked > 0, "no verdict the kernel checked");
}
