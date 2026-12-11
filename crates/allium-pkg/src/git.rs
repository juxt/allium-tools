//! The distributed version-control system, reached through the system `git` executable.
//!
//! Provisional: the single-binary rule means a release must either require `git` on the path or
//! carry its own client for the HTTP transport (a decision for the language authority). Every
//! use goes through this module, so that choice changes one file.

use std::path::Path;
use std::process::Command;

/// Run `git` with `args`, in `dir` if given; the standard output on success, the standard error
/// (or why `git` could not be started) on failure.
pub fn run(dir: Option<&Path>, args: &[&str]) -> Result<Vec<u8>, String> {
    let mut cmd = Command::new("git");
    if let Some(d) = dir {
        cmd.arg("-C").arg(d);
    }
    // Never ask for credentials on a terminal: a fetch either works or says why.
    cmd.args(args).env("GIT_TERMINAL_PROMPT", "0");
    let out = cmd.output().map_err(|e| format!("could not run `git` ({e}); this tool needs `git` on the path for now"))?;
    if out.status.success() {
        Ok(out.stdout)
    } else {
        let err = String::from_utf8_lossy(&out.stderr).trim().to_string();
        Err(if err.is_empty() { format!("`git {}` failed", args.join(" ")) } else { err })
    }
}

/// [`run`], with the output as trimmed text.
pub fn text(dir: Option<&Path>, args: &[&str]) -> Result<String, String> {
    run(dir, args).map(|o| String::from_utf8_lossy(&o).trim().to_string())
}

/// The commit a tag points at in `repository` (a URL or a path), peeling an annotated tag;
/// `Ok(None)` when the repository is reachable but has no such tag.
pub fn remote_tag(repository: &str, tag: &str) -> Result<Option<String>, String> {
    let full = format!("refs/tags/{tag}");
    let peeled = format!("{full}^{{}}");
    let out = text(None, &["ls-remote", "--tags", repository, &full, &peeled])?;
    let mut direct = None;
    for line in out.lines() {
        let mut parts = line.split_whitespace();
        let (Some(sha), Some(name)) = (parts.next(), parts.next()) else { continue };
        if name == peeled {
            return Ok(Some(sha.to_string()));
        }
        if name == full {
            direct = Some(sha.to_string());
        }
    }
    Ok(direct)
}

/// Every file in the tree of `commit`, in a repository at `git_dir`, as (path, content), sorted
/// by path. Read from the object store, never from a working tree, so what is hashed is exactly
/// what was committed.
pub fn tree_files(git_dir: &Path, commit: &str) -> Result<Vec<(String, Vec<u8>)>, String> {
    let listing = run(Some(git_dir), &["ls-tree", "-r", "-z", "--full-tree", commit])?;
    let mut files = Vec::new();
    for entry in listing.split(|b| *b == 0).filter(|e| !e.is_empty()) {
        let entry = String::from_utf8_lossy(entry);
        let (meta, path) = entry.split_once('\t').ok_or_else(|| format!("unexpected `git ls-tree` line: {entry}"))?;
        let mut meta = meta.split_whitespace();
        let (_mode, kind, object) = (meta.next(), meta.next(), meta.next());
        if kind != Some("blob") {
            return Err(format!("`{path}` is not a file (a library holds only files)"));
        }
        let object = object.ok_or_else(|| format!("unexpected `git ls-tree` line: {entry}"))?;
        files.push((path.to_string(), run(Some(git_dir), &["cat-file", "blob", object])?));
    }
    files.sort();
    Ok(files)
}
