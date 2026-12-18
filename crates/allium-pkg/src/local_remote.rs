//! A local remote for tests and demonstrations: a tap and library repositories as ordinary git
//! repositories in one directory, reached by `file://` URLs.

use crate::cache::file_url;
use crate::formats::Tap;
use crate::git;
use std::path::{Path, PathBuf};

pub struct LocalRemote {
    pub root: PathBuf,
}

impl LocalRemote {
    /// A fresh remote under `root` (emptied first), with an empty tap named `official`.
    pub fn create(root: &Path) -> Result<LocalRemote, String> {
        let _ = std::fs::remove_dir_all(root);
        std::fs::create_dir_all(root).map_err(|e| format!("cannot create {}: {e}", root.display()))?;
        let root = root.canonicalize().map_err(|e| e.to_string())?;
        let r = LocalRemote { root };
        let tap = r.tap_dir();
        write_files(&tap, &[("README", "An Allium tap: libraries/<name> lists each library's published versions.\n")])?;
        init_and_commit(&tap, "a new tap")?;
        Ok(r)
    }

    pub fn tap_dir(&self) -> PathBuf {
        self.root.join("tap")
    }

    pub fn tap(&self) -> Tap {
        Tap { name: "official".into(), url: file_url(&self.tap_dir()) }
    }

    pub fn repo_dir(&self, library: &str) -> PathBuf {
        self.root.join("repos").join(library)
    }

    /// Create (or update) the repository of `library` with `files` and commit them.
    pub fn commit_library(&self, library: &str, files: &[(&str, &str)], message: &str) -> Result<PathBuf, String> {
        let dir = self.repo_dir(library);
        write_files(&dir, files)?;
        init_and_commit(&dir, message)?;
        Ok(dir)
    }

    /// Copy every file of a directory (a library as it sits in a source tree) into the library's
    /// repository, and commit.
    pub fn commit_library_from(&self, library: &str, source: &Path) -> Result<PathBuf, String> {
        let files = crate::content::read_dir(source)?;
        let dir = self.repo_dir(library);
        crate::content::write_dir(&dir, &files)?;
        init_and_commit(&dir, "library files")?;
        Ok(dir)
    }

    /// Publish the library's committed state to this remote's tap.
    pub fn publish(&self, library: &str) -> crate::Report {
        crate::publish(&self.repo_dir(library), &self.tap_dir(), None)
    }

    /// Seed the tap with a version published before 2026-12-17, when a published library could
    /// still hold placeholders (the dated test fixtures): every other check of [`crate::publish`]
    /// applies. A version published since must pass [`LocalRemote::publish`].
    pub fn seed_published_before_the_placeholder_rule(&self, library: &str) -> crate::Report {
        crate::publish_checked(&self.repo_dir(library), &self.tap_dir(), None, false)
    }
}

fn write_files(dir: &Path, files: &[(&str, &str)]) -> Result<(), String> {
    let owned: Vec<(String, Vec<u8>)> = files.iter().map(|(p, t)| (p.to_string(), t.as_bytes().to_vec())).collect();
    crate::content::write_dir(dir, &owned)
}

fn init_and_commit(dir: &Path, message: &str) -> Result<(), String> {
    if !dir.join(".git").exists() {
        git::run(Some(dir), &["init", "--quiet"])?;
    }
    git::run(Some(dir), &["add", "--all"])?;
    git::run(Some(dir), &["commit", "--quiet", "--allow-empty", "-m", message])?;
    Ok(())
}
