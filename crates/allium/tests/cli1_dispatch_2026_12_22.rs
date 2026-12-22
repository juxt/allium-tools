//! CLI1 and CLI6 (decided 2026-12-21): a spec whose first line is `-- allium: 4` is checked by the
//! v4 explorer under `allium check`; a spec and the libraries it is given share one version.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const GALLERY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-explore/tests/fixtures/gallery-2026-12-19");
static N: AtomicUsize = AtomicUsize::new(0);

fn allium(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_allium")).current_dir(dir).args(args).output().expect("spawn allium");
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

fn scratch() -> PathBuf {
    let d = std::env::temp_dir().join(format!("allium-cli1-{}-{}", std::process::id(), N.fetch_add(1, Ordering::SeqCst)));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        let t = to.join(e.file_name());
        if e.file_type().unwrap().is_dir() { copy_dir(&e.path(), &t) } else { std::fs::copy(e.path(), t).unwrap(); }
    }
}

#[test]
fn a_version_4_spec_is_checked_by_the_explorer_with_its_exit_status() {
    let dir = Path::new(GALLERY).join("01-world-cannot-exist");
    let (code, out, _) = allium(&dir, &["check", "fixed.allium", "--scope", "small"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("in all: composing and elaborating"), "the explorer's ledger: {out}");
    let (code, out, err) = allium(&dir, &["check", "bug.allium", "--scope", "small"]);
    assert_ne!(code, 0, "{out}{err}");
    assert!(format!("{out}{err}").contains("admits no instance at all"), "{out}{err}");
}

#[test]
fn a_library_of_another_version_is_an_error_naming_each_file() {
    let d = scratch();
    copy_dir(&Path::new(GALLERY).join("libraries"), &d.join("libraries"));
    std::fs::copy(Path::new(GALLERY).join("07-queue-lost-with-machine/fixed.allium"), d.join("spec.allium")).unwrap();
    let net = d.join("libraries/network/network.allium");
    let text = std::fs::read_to_string(&net).unwrap();
    std::fs::write(&net, text.splitn(2, '\n').nth(1).unwrap()).unwrap();
    let (code, out, err) = allium(&d, &["check", "spec.allium", "--libraries", "libraries", "--scope", "small"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(err.contains("allium 4  spec.allium") && err.contains("untagged  libraries/network/network.allium"), "{err}");
    assert!(out.is_empty(), "no verdict is printed: {out}");
}

#[test]
fn a_folder_of_version_4_files_is_refused_naming_each() {
    let (code, _, err) = allium(Path::new(GALLERY), &["check", "libraries"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("network.allium") && err.contains("connection.allium"), "{err}");
}
