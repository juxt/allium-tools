//! The local cache: a mirror of every repository read, and every library version fetched, as
//! plain files. Checks read only the cache and never open a connection.
//!
//! ```text
//! <cache>/git/<16 hex digits of the URL's hash>/       a bare mirror of one repository or tap
//! <cache>/libraries/<name>/<version>/files/...        the library's files at its tag
//! <cache>/libraries/<name>/<version>/origin           where they came from: repository, tag, commit, hash
//! ```
//!
//! A library version is written to the cache only after its content hash has been checked, and
//! every read of it checks the hash again, so an edited cached file is refused, never used.

use crate::content;
use crate::formats::{Locked, Tap, TapEntry};
use crate::git;
use crate::sha256;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Cache {
    pub root: PathBuf,
}

/// Where a cached version came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    pub repository: String,
    pub tag: String,
    pub commit: String,
    pub hash: String,
}

/// What the fetched content must match: a tap's entry (resolving), or the lock file (fetching
/// for a locked project, where the commit must match too).
pub enum Expect<'a> {
    Tap { tap: &'a Tap, entry: &'a TapEntry },
    Lock(&'a Locked),
}

impl Expect<'_> {
    fn hash(&self) -> &str {
        match self {
            Expect::Tap { entry, .. } => &entry.hash,
            Expect::Lock(l) => &l.hash,
        }
    }

    fn source(&self) -> String {
        match self {
            Expect::Tap { tap, .. } => format!("the tap `{}`", tap.name),
            Expect::Lock(_) => "allium.lock".to_string(),
        }
    }
}

/// A library version in the cache, checked.
#[derive(Clone, Debug)]
pub struct Fetched {
    pub origin: Origin,
    pub dir: PathBuf,
    /// Said when the cached copy was used because the repository could not be reached.
    pub note: Option<String>,
}

impl Cache {
    pub fn new(root: impl Into<PathBuf>) -> Cache {
        Cache { root: root.into() }
    }

    /// `$ALLIUM_CACHE`, or `~/.allium/cache`.
    pub fn default_root() -> PathBuf {
        if let Some(c) = std::env::var_os("ALLIUM_CACHE") {
            return PathBuf::from(c);
        }
        let home = std::env::var_os("HOME").map(PathBuf::from).unwrap_or_else(|| PathBuf::from("."));
        home.join(".allium").join("cache")
    }

    /// The directory holding one version's files and origin.
    pub fn version_dir(&self, library: &str, version: u32) -> PathBuf {
        self.root.join("libraries").join(library).join(version.to_string())
    }

    pub fn files_dir(&self, library: &str, version: u32) -> PathBuf {
        self.version_dir(library, version).join("files")
    }

    /// A bare mirror for `url`, created empty if new.
    pub fn mirror(&self, url: &str) -> Result<PathBuf, String> {
        let dir = self.root.join("git").join(&sha256::hex(url.as_bytes())[..16]);
        if !dir.join("HEAD").exists() {
            std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create the cache at {}: {e}", dir.display()))?;
            git::run(Some(&dir), &["init", "--bare", "--quiet"])?;
        }
        Ok(dir)
    }

    pub fn origin(&self, library: &str, version: u32) -> Option<Origin> {
        let text = std::fs::read_to_string(self.version_dir(library, version).join("origin")).ok()?;
        let field = |k: &str| text.lines().find_map(|l| l.strip_prefix(k).map(|v| v.trim().to_string()));
        Some(Origin { repository: field("repository ")?, tag: field("tag ")?, commit: field("commit ")?, hash: field("hash ")? })
    }

    /// The cached copy's files, if its recorded origin and its recomputed hash both match.
    /// `Err` says why the copy cannot be used.
    pub fn verified(&self, library: &str, version: u32, commit: Option<&str>, hash: &str) -> Result<PathBuf, String> {
        let dir = self.files_dir(library, version);
        let Some(origin) = self.origin(library, version) else {
            return Err(format!("the cache holds no copy of it ({})", self.version_dir(library, version).display()));
        };
        if let Some(c) = commit {
            if origin.commit != c {
                return Err(format!("the cached copy is of commit {}, not {c}", short(&origin.commit)));
            }
        }
        let actual = content::hash(&content::read_dir(&dir)?);
        if actual != hash {
            return Err(format!(
                "the cached copy at {} has been changed: its content hash is {actual}, not {hash}. Remove {} and run `allium-pkg fetch`",
                dir.display(),
                self.version_dir(library, version).display()
            ));
        }
        Ok(dir)
    }

    /// Fetch one version from its repository into the cache, checking the commit (against the
    /// lock) and the content hash (against the tap or the lock). If the repository cannot be
    /// reached, a checked cached copy is used, and the result says so.
    pub fn fetch(&self, library: &str, version: u32, repository: &str, tag: &str, expect: Expect) -> Result<Fetched, String> {
        let who = format!("library `{library}` version {version}");
        let locked_commit = match &expect {
            Expect::Lock(l) => Some(l.commit.as_str()),
            Expect::Tap { .. } => None,
        };
        let commit = match git::remote_tag(repository, tag) {
            Err(e) => {
                let reason = e.lines().next().unwrap_or("").to_string();
                return match self.verified(library, version, locked_commit, expect.hash()) {
                    Ok(dir) => Ok(Fetched {
                        origin: self.origin(library, version).expect("verified"),
                        dir: dir.clone(),
                        note: Some(format!(
                            "{who}: its repository {repository} could not be reached ({reason}); using the cached copy in {}, which matches {}",
                            dir.display(),
                            expect.source()
                        )),
                    }),
                    Err(why) => Err(format!("{who}: its repository {repository} could not be reached ({reason}), and {why}")),
                };
            }
            Ok(None) => return Err(format!("{who} is missing: the repository {repository} has no tag `{tag}`")),
            Ok(Some(c)) => c,
        };
        if let Some(expected) = locked_commit {
            if commit != expected {
                return Err(format!(
                    "{who} was re-tagged: the tag `{tag}` in {repository} now points at commit {}, but allium.lock records commit {}. \
                     A published version must never change; refusing it",
                    short(&commit),
                    short(expected)
                ));
            }
        }
        let mirror = self.mirror(repository)?;
        let refspec = format!("+refs/tags/{tag}:refs/tags/{tag}");
        git::run(Some(&mirror), &["fetch", "--quiet", "--no-tags", "--force", repository, &refspec])?;
        let fetched = git::text(Some(&mirror), &["rev-parse", &format!("refs/tags/{tag}^{{commit}}")])?;
        if fetched != commit {
            return Err(format!("{who}: the tag `{tag}` in {repository} moved while it was being fetched; try again"));
        }
        let files = git::tree_files(&mirror, &commit)?;
        let actual = content::hash(&files);
        if actual != expect.hash() {
            return Err(format!(
                "{who} does not match {}: the content at tag `{tag}` of {repository} (commit {}) has hash {actual}, but {} records {}. Refusing it",
                expect.source(),
                short(&commit),
                expect.source(),
                expect.hash()
            ));
        }
        let origin = Origin { repository: repository.to_string(), tag: tag.to_string(), commit, hash: actual };
        if self.verified(library, version, Some(&origin.commit), &origin.hash).is_err() {
            self.store(library, version, &origin, &files)?;
        }
        Ok(Fetched { origin, dir: self.files_dir(library, version), note: None })
    }

    /// Write a checked version into the cache, replacing whatever was there.
    fn store(&self, library: &str, version: u32, origin: &Origin, files: &[(String, Vec<u8>)]) -> Result<(), String> {
        let dir = self.version_dir(library, version);
        let staging = dir.with_extension("incoming");
        let _ = std::fs::remove_dir_all(&staging);
        content::write_dir(&staging.join("files"), files)?;
        let origin_text = format!("repository {}\ntag {}\ncommit {}\nhash {}\n", origin.repository, origin.tag, origin.commit, origin.hash);
        std::fs::write(staging.join("origin"), origin_text).map_err(|e| format!("cannot write the cache: {e}"))?;
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::rename(&staging, &dir).map_err(|e| format!("cannot write the cache at {}: {e}", dir.display()))
    }
}

/// The taps of a project, each fetched once into its mirror.
pub struct Taps {
    taps: Vec<(Tap, PathBuf)>,
}

const TAP_REF: &str = "refs/heads/tap";

impl Taps {
    pub fn open(cache: &Cache, taps: &[Tap]) -> Result<Taps, String> {
        if taps.is_empty() {
            return Err("allium.project lists no tap, so no library can be found: add a line `tap NAME URL`".into());
        }
        let mut out = Vec::new();
        for t in taps {
            let mirror = cache.mirror(&t.url)?;
            git::run(Some(&mirror), &["fetch", "--quiet", "--no-tags", "--force", &t.url, &format!("+HEAD:{TAP_REF}")])
                .map_err(|e| format!("the tap `{}` ({}) could not be read: {}", t.name, t.url, e.lines().next().unwrap_or("")))?;
            out.push((t.clone(), mirror));
        }
        Ok(Taps { taps: out })
    }

    pub fn names(&self) -> String {
        self.taps.iter().map(|(t, _)| format!("`{}`", t.name)).collect::<Vec<_>>().join(", ")
    }

    /// Every configured tap, in order.
    pub fn all(&self) -> impl Iterator<Item = &Tap> {
        self.taps.iter().map(|(t, _)| t)
    }

    /// The versions one tap lists for `library`; empty when it does not list it.
    pub fn entries(&self, tap: &Tap, library: &str) -> Result<Vec<TapEntry>, String> {
        let (_, mirror) = self.taps.iter().find(|(t, _)| t == tap).expect("a configured tap");
        let path = format!("{TAP_REF}:libraries/{library}");
        if git::run(Some(mirror), &["cat-file", "-e", &path]).is_err() {
            return Ok(Vec::new());
        }
        let text = git::text(Some(mirror), &["show", &path])?;
        TapEntry::parse_all(&format!("libraries/{library} in the tap `{}`", tap.name), &text).map_err(|e| e.to_string())
    }
}

pub fn short(commit: &str) -> &str {
    &commit[..commit.len().min(12)]
}

/// A file URL for a local path.
pub fn file_url(path: &Path) -> String {
    format!("file://{}", path.display())
}
