//! Single-file `use`-resolution (#79) and the obligation reveal.
//!
//! A consumer that `use`s a local library must resolve that library's contract
//! from disk when only the consumer is passed on the command line — the
//! package-manager flow, not the two-file control. And a failing `satisfies`
//! must REVEAL the promise's predicate, the vocabulary it is over, and a
//! structural fix, so a consumer that never reads the library source can still
//! model the obligation and reach SATISFIES.

use std::fs;
use std::process::Command;

fn allium() -> Command {
    Command::new(env!("CARGO_BIN_EXE_allium"))
}

struct TempDir {
    path: std::path::PathBuf,
}

impl TempDir {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("allium-use-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }
    fn write(&self, name: &str, content: &str) {
        fs::write(self.path.join(name), content).unwrap();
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

fn analyse(file: &str) -> String {
    let out = allium().arg("analyse").arg(file).output().expect("spawn allium");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const STORE: &str = r#"-- allium: 4
contract LoanPostingStore
  entity Post
  observable state committed(Post) : bool
  observable state version_checked(Post) : bool
  guarantee commit_checks_version means committed(p) implies version_checked(p)
end
"#;

#[test]
fn single_file_resolves_use_and_reveals_obligation() {
    let td = TempDir::new("reveal");
    td.write("store.allium", STORE);
    // Mismatched vocabulary: the consumer models `seen_version`, not the contract's
    // `version_checked`. It never reads the store source.
    td.write(
        "consumer.allium",
        "-- allium: 4\nuse \"store.allium\" as store\ncomponent LoanPosting satisfies (s : store/LoanPostingStore)\n  entity Post\n  observable state committed(Post) : bool\n  observable state seen_version(Post) : bool\n  invariant a means committed(p) implies seen_version(p)\nend\n",
    );
    // Single file only — proves the `use` resolves the contract from disk (#79),
    // not the two-file control.
    let out = analyse(&td.file("consumer.allium"));
    assert!(!out.contains("no such contract is declared"), "use resolved from disk: {out}");
    assert!(out.contains("Obligation: `committed(p) implies version_checked(p)`"), "reveals predicate: {out}");
    assert!(out.contains("does not model: version_checked"), "names missing observable: {out}");
    assert!(out.contains("given version_checked means"), "suggests the fix: {out}");
}

#[test]
fn following_the_reveal_reaches_satisfies() {
    let td = TempDir::new("close");
    td.write("store.allium", STORE);
    // The consumer applied the reveal's fix: it declares the contract's observable.
    td.write(
        "consumer.allium",
        "-- allium: 4\nuse \"store.allium\" as store\ncomponent LoanPosting satisfies (s : store/LoanPostingStore)\n  entity Post\n  observable state committed(Post) : bool\n  observable state version_checked(Post) : bool\n  invariant a means committed(p) implies version_checked(p)\nend\n",
    );
    let out = analyse(&td.file("consumer.allium"));
    assert!(out.contains("SATISFIES contract `store/LoanPostingStore`"), "loop closes: {out}");
}
