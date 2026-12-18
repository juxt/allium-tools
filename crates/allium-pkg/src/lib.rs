//! Allium's first package process (provisional; every command, file and word is a working name).
//!
//! The model (decisions of 2026-12-08 to 2026-12-11, allium-rnd
//! `frontier/increments/package-management.md`):
//!
//! * A **library** has a name (a real system's version is part of it: `kafka-3-7-1`) and one
//!   integer version, 1, 2, 3, ... It lives in an ordinary git repository; each version is a tag
//!   `NAME/vN` (as Go modules tag modules). Its manifest, `allium.library`, names what it uses.
//! * A **tap** (as in Homebrew) is a repository listing libraries: per version, the repository,
//!   the tag and the content hash. A project may read several taps.
//! * A **project** lists its taps and the libraries it uses, each with a minimum version, in
//!   `allium.project`. Specs import names without versions: `import log refer DurableLog`.
//! * **Resolution** is minimal version selection ([`resolve`]). The **lock file**,
//!   `allium.lock`, records per library the tap, repository, tag, commit and content hash. Only
//!   `allium-pkg lock` writes it; checks read it and never change it.
//! * The **cache** ([`cache`]) holds every fetched version; checks read only the cache, and check
//!   every file's hash against the lock on every read.
//!
//! Hooks for what comes later are marked LATER: refinement certificates between versions,
//! signatures, the checksum log, retraction, and two versions side by side (decision F1).

#![forbid(unsafe_code)]

pub mod cache;
pub mod content;
pub mod formats;
pub mod git;
pub mod local_remote;
pub mod resolve;
pub mod sha256;

use cache::{file_url, Cache, Expect};
use formats::{tag_for, LibraryManifest, Lock, Project, Tap, TapEntry, LIBRARY_FILE, LOCK_FILE, PROJECT_FILE};
use std::path::{Path, PathBuf};

/// What a command reports, one line each; an `Err` is the reason it refused.
pub type Report = Result<Vec<String>, String>;

/// A project directory and the cache it uses.
#[derive(Clone, Debug)]
pub struct Context {
    pub project: PathBuf,
    pub cache: Cache,
}

impl Context {
    pub fn new(project: impl Into<PathBuf>, cache: impl Into<PathBuf>) -> Context {
        Context { project: project.into(), cache: Cache::new(cache) }
    }

    fn read_project(&self) -> Result<Project, String> {
        let path = self.project.join(PROJECT_FILE);
        let text = std::fs::read_to_string(&path)
            .map_err(|_| format!("no {PROJECT_FILE} in {}: create one with `allium-pkg init`", self.project.display()))?;
        Project::parse(&text).map_err(|e| e.to_string())
    }

    fn read_lock(&self) -> Result<Lock, String> {
        let path = self.project.join(LOCK_FILE);
        let text = std::fs::read_to_string(&path)
            .map_err(|_| format!("no {LOCK_FILE} in {}: run `allium-pkg lock` to resolve and write it", self.project.display()))?;
        Lock::parse(&text).map_err(|e| e.to_string())
    }
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    std::fs::write(path, text).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

// ── init ────────────────────────────────────────────────────────────────────────────────────

/// Create `allium.project` listing `taps`.
pub fn init(project: &Path, taps: &[Tap]) -> Report {
    let path = project.join(PROJECT_FILE);
    if path.exists() {
        return Err(format!("{} already exists", path.display()));
    }
    write(&path, &Project::new_text(taps))?;
    Ok(vec![format!("wrote {}", path.display())])
}

// ── publish ─────────────────────────────────────────────────────────────────────────────────

/// Publish the version of the library in `library_dir` (a git repository whose committed tree
/// holds `allium.library` and `NAME.allium`): tag the commit `NAME/vN`, and add an entry with
/// the content hash to the tap in `tap_dir` (a git repository), committing it.
///
/// `repository` is the URL consumers fetch from; by default the library directory's `file://`
/// URL (the local remote). Publishing to a real remote would push the tag and the tap commit.
///
/// LATER: compute the refinement certificate "N refines N-1" here and record it in the entry;
/// sign the entry; append it to the checksum log.
pub fn publish(library_dir: &Path, tap_dir: &Path, repository: Option<&str>) -> Report {
    publish_checked(library_dir, tap_dir, repository, true)
}

/// Publish as [`publish`] does, with `placeholders` false only for a version published before
/// the rule that a published library contains no placeholders (2026-12-17): a published version
/// never changes, so those stand. Only the local remote's seeding of the dated test fixtures asks
/// for this.
pub(crate) fn publish_checked(library_dir: &Path, tap_dir: &Path, repository: Option<&str>, placeholders: bool) -> Report {
    let library_dir = library_dir.canonicalize().map_err(|e| format!("cannot read {}: {e}", library_dir.display()))?;
    let status = git::text(Some(&library_dir), &["status", "--porcelain"])?;
    if !status.is_empty() {
        return Err(format!(
            "{} has changes that are not committed: publishing takes the committed tree, the one that is hashed and tagged. Commit them first",
            library_dir.display()
        ));
    }
    let commit = git::text(Some(&library_dir), &["rev-parse", "HEAD^{commit}"])?;
    let files = git::tree_files(&library_dir, &commit)?;
    let manifest_text = files
        .iter()
        .find(|(p, _)| p == LIBRARY_FILE)
        .map(|(_, b)| String::from_utf8_lossy(b).to_string())
        .ok_or_else(|| format!("the committed tree has no {LIBRARY_FILE}, the library's manifest"))?;
    let m = LibraryManifest::parse(LIBRARY_FILE, &manifest_text).map_err(|e| e.to_string())?;
    if m.draft {
        return Err(format!(
            "library `{}` version {} is marked `draft` in {LIBRARY_FILE}: a draft is never published (decided 2026-12-17, question 7: a published library contains no placeholders). Complete its placeholders, remove the `draft` line, and publish again",
            m.name, m.version
        ));
    }
    check_library_file(&m, &files, placeholders)?;
    let tag = tag_for(&m.name, m.version);
    if git::run(Some(&library_dir), &["rev-parse", "--verify", "--quiet", &format!("refs/tags/{tag}")]).is_ok() {
        return Err(format!(
            "library `{}` version {} is already published (tag `{tag}`); a published version never changes. Raise `version` in {LIBRARY_FILE}",
            m.name, m.version
        ));
    }
    let index = tap_dir.join("libraries").join(&m.name);
    let existing = match std::fs::read_to_string(&index) {
        Ok(t) => TapEntry::parse_all(&format!("libraries/{}", m.name), &t).map_err(|e| e.to_string())?,
        Err(_) => Vec::new(),
    };
    if let Some(max) = existing.iter().map(|e| e.version).max() {
        if m.version <= max {
            return Err(format!(
                "the tap already lists library `{}` up to version {max}; versions only grow, so publish version {} or later",
                m.name,
                max + 1
            ));
        }
    }
    let repository = repository.map(str::to_string).unwrap_or_else(|| file_url(&library_dir));
    let entry = TapEntry { version: m.version, repository, tag: tag.clone(), hash: content::hash(&files), extra: Vec::new() };
    git::run(Some(&library_dir), &["tag", &tag, &commit])?;
    let mut text = if existing.is_empty() {
        format!("-- library {}: one line per published version (provisional format)\n", m.name)
    } else {
        std::fs::read_to_string(&index).unwrap_or_default()
    };
    if !text.ends_with('\n') {
        text.push('\n');
    }
    text.push_str(&entry.line());
    text.push('\n');
    std::fs::create_dir_all(tap_dir.join("libraries")).map_err(|e| format!("cannot write the tap: {e}"))?;
    write(&index, &text)?;
    let rel = format!("libraries/{}", m.name);
    git::run(Some(tap_dir), &["add", &rel])?;
    git::run(Some(tap_dir), &["commit", "--quiet", "-m", &format!("{} {}", m.name, m.version)])?;
    Ok(vec![
        format!("tagged {} as `{tag}` in {}", cache::short(&commit), library_dir.display()),
        format!("added to the tap {}: {}", tap_dir.display(), entry.line()),
    ])
}

/// The library's spec file `NAME.allium` must read, say `library NAME` (without a version: that
/// lives in the manifest), and import only libraries the manifest uses.
fn check_library_file(m: &LibraryManifest, files: &[(String, Vec<u8>)], placeholders: bool) -> Result<(), String> {
    use allium_surface::ast::Item;
    let file = format!("{}.allium", m.name);
    let text = files
        .iter()
        .find(|(p, _)| *p == file)
        .map(|(_, b)| String::from_utf8_lossy(b).to_string())
        .ok_or_else(|| format!("the committed tree has no {file}: a library `{}` keeps its spec in {file}", m.name))?;
    let spec = allium_surface::parse(&text)
        .map_err(|es| format!("{file} does not read: {}", es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; ")))?;
    let library = spec.items.iter().find_map(|i| match i {
        Item::Library(l) => Some(l),
        _ => None,
    });
    match library {
        None => return Err(format!("{file} must declare which library it belongs to: `library {}`", m.name)),
        Some(l) if l.name.text != m.name => {
            return Err(format!("{file} says `library {}`, but {LIBRARY_FILE} says `library {}`", l.name.text, m.name))
        }
        Some(l) if l.version.is_some() => {
            return Err(format!("{file} writes a version on its `library` line; a library's version lives only in {LIBRARY_FILE}"))
        }
        Some(_) => {}
    }
    // A published library contains no placeholders (decided 2026-12-17, question 7): others build
    // on it knowing nothing of its internals, so its contracts must be complete.
    let (tokens, _) = allium_surface::lexer::lex(&text);
    let open: Vec<String> = tokens
        .iter()
        .filter_map(|t| match &t.tok {
            allium_surface::lexer::Tok::Placeholder(p) => Some(format!("{}:{}: <placeholder: {}>", t.span.line, t.span.column, short(p))),
            _ => None,
        })
        .collect();
    if placeholders && !open.is_empty() {
        return Err(format!(
            "{file} contains {} placeholder(s), and a published library contains none (decided 2026-12-17, question 7: others build on it knowing nothing of its internals, so its contracts must be complete). Complete them, or keep the version a draft (`draft` in {LIBRARY_FILE}) and do not publish it: {}",
            open.len(),
            open.join("; ")
        ));
    }
    for item in &spec.items {
        if let Item::Import(i) = item {
            if i.is_core() {
                continue;
            }
            if !m.uses.iter().any(|u| u.library == i.library.text) {
                return Err(format!(
                    "{file} imports from `{}`, which {LIBRARY_FILE} does not use: add `uses {} N`",
                    i.library.text, i.library.text
                ));
            }
        }
    }
    Ok(())
}

/// A placeholder's text, cut to its first words for a message.
fn short(p: &str) -> String {
    let words: Vec<&str> = p.split_whitespace().collect();
    if words.len() <= 8 {
        words.join(" ")
    } else {
        format!("{} ...", words[..8].join(" "))
    }
}

// ── add, lock, check, fetch ─────────────────────────────────────────────────────────────────

/// Add `uses library version` to the manifest (or change the existing line). Without a version,
/// the highest the taps list. Run `lock` afterwards.
pub fn add(ctx: &Context, library: &str, version: Option<u32>) -> Report {
    if !formats::valid_name(library) {
        return Err(format!("`{library}` is not a library name"));
    }
    let project = ctx.read_project()?;
    let taps = cache::Taps::open(&ctx.cache, &project.taps)?;
    let mut listed = Vec::new();
    for t in taps.all() {
        for e in taps.entries(t, library)? {
            listed.push((t.name.clone(), e.version));
        }
    }
    if listed.is_empty() {
        return Err(format!("no tap lists library `{library}` (taps read: {})", taps.names()));
    }
    let version = match version {
        Some(v) if listed.iter().any(|(_, x)| *x == v) => v,
        Some(v) => {
            let vs: Vec<String> = listed.iter().map(|(t, x)| format!("{x} (tap `{t}`)")).collect();
            return Err(format!("library `{library}` version {v} is missing: the taps list {}", vs.join(", ")));
        }
        None => listed.iter().map(|(_, x)| *x).max().expect("non-empty"),
    };
    let before = project.uses.iter().find(|u| u.library == library).map(|u| u.min);
    write(&ctx.project.join(PROJECT_FILE), &project.with_uses(library, version))?;
    Ok(vec![
        match before {
            Some(b) => format!("{PROJECT_FILE}: uses {library} {version} (was {b})"),
            None => format!("{PROJECT_FILE}: uses {library} {version}"),
        },
        "run `allium-pkg lock` to resolve and write allium.lock".into(),
    ])
}

/// Resolve the manifest by minimal version selection, fetching every version reached into the
/// cache, and write `allium.lock`.
pub fn lock(ctx: &Context) -> Report {
    let project = ctx.read_project()?;
    let r = resolve::resolve(&ctx.cache, &project)?;
    let path = ctx.project.join(LOCK_FILE);
    let old = std::fs::read_to_string(&path).ok();
    let text = r.lock.text();
    let mut out = r.notes;
    out.push("selected (minimal version selection):".into());
    out.extend(r.reasons.iter().map(|x| format!("  {x}")));
    if old.as_deref() == Some(text.as_str()) {
        out.push(format!("{LOCK_FILE} is up to date"));
    } else {
        write(&path, &text)?;
        out.push(format!("wrote {}", path.display()));
    }
    Ok(out)
}

/// Resolve again and compare with `allium.lock`, never writing it: the lock must be exactly what
/// the manifest resolves to today.
pub fn check(ctx: &Context) -> Report {
    let project = ctx.read_project()?;
    let lock = ctx.read_lock()?;
    let r = resolve::resolve(&ctx.cache, &project)?;
    if r.lock == lock {
        let mut out = r.notes;
        out.push(format!("{LOCK_FILE} is what {PROJECT_FILE} resolves to"));
        return Ok(out);
    }
    let mut diffs = Vec::new();
    for l in &r.lock.libraries {
        match lock.get(&l.library) {
            None => diffs.push(format!("`{}` {} is not in the lock", l.library, l.version)),
            Some(x) if x != l => diffs.push(format!("`{}`: the lock has version {} ({}), resolution gives {} ({})", l.library, x.version, cache::short(&x.commit), l.version, cache::short(&l.commit))),
            Some(_) => {}
        }
    }
    for x in &lock.libraries {
        if r.lock.get(&x.library).is_none() {
            diffs.push(format!("`{}` is in the lock but nothing uses it", x.library));
        }
    }
    Err(format!("{LOCK_FILE} does not match {PROJECT_FILE}: {}. Run `allium-pkg lock` to update it", diffs.join("; ")))
}

/// Fetch every locked version into the cache, checking its commit and content hash against the
/// lock. A repository that cannot be reached is answered from a checked cached copy, and the
/// report says so.
pub fn fetch(ctx: &Context) -> Report {
    let lock = ctx.read_lock()?;
    let mut out = Vec::new();
    for l in &lock.libraries {
        let f = ctx.cache.fetch(&l.library, l.version, &l.repository, &l.tag, Expect::Lock(l))?;
        out.push(match f.note {
            Some(n) => n,
            None => format!("{} {}: commit {}, {} (checked)", l.library, l.version, cache::short(&l.commit), l.hash),
        });
    }
    Ok(out)
}

// ── load: what a checker reads ──────────────────────────────────────────────────────────────

/// A locked library as a checker reads it, from the cache.
#[derive(Clone, Debug)]
pub struct LoadedLibrary {
    pub name: String,
    pub version: u32,
    /// The libraries its manifest uses.
    pub uses: Vec<String>,
    /// Its spec file, `NAME.allium`, in the cache.
    pub file: PathBuf,
    pub text: String,
}

/// Everything a project's lock provides, checked.
#[derive(Clone, Debug, Default)]
pub struct Loaded {
    pub project: PathBuf,
    /// The libraries the project's manifest uses directly: a spec may import only from these.
    pub direct: Vec<String>,
    pub libraries: Vec<LoadedLibrary>,
}

impl Loaded {
    pub fn get(&self, name: &str) -> Option<&LoadedLibrary> {
        self.libraries.iter().find(|l| l.name == name)
    }
}

/// Read the project's libraries through its lock file, from the cache, opening no connection
/// and writing nothing. Refused when the lock does not cover the manifest (every `uses`, the
/// project's and each locked library's, must be met by a locked version at least as high, and
/// nothing unused may be locked), when a version is not cached, or when a cached file's content
/// hash differs from the lock's.
pub fn load(ctx: &Context) -> Result<Loaded, Vec<String>> {
    let project = ctx.read_project().map_err(|e| vec![e])?;
    let lock = ctx.read_lock().map_err(|e| vec![e])?;
    let mut errors = Vec::new();
    let mut loaded = Loaded { project: ctx.project.clone(), direct: project.uses.iter().map(|u| u.library.clone()).collect(), libraries: Vec::new() };
    let stale = |what: String| format!("{what}: {LOCK_FILE} is out of date; run `allium-pkg lock`");
    let mut needs: Vec<(String, u32, String)> = project.uses.iter().map(|u| (u.library.clone(), u.min, "the project".to_string())).collect();
    for l in &lock.libraries {
        let who = format!("library `{}` version {}", l.library, l.version);
        let dir = match ctx.cache.verified(&l.library, l.version, Some(&l.commit), &l.hash) {
            Ok(d) => d,
            Err(why) => {
                let fix = if why.contains("allium-pkg fetch") { String::new() } else { ". Run `allium-pkg fetch`".to_string() };
                errors.push(format!("{who} cannot be used: {why}{fix}"));
                continue;
            }
        };
        let m = match resolve::read_manifest(&dir, &l.library, l.version) {
            Ok(m) => m,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        needs.extend(m.uses.iter().map(|u| (u.library.clone(), u.min, format!("{} {}", l.library, l.version))));
        let file = dir.join(format!("{}.allium", l.library));
        match std::fs::read_to_string(&file) {
            Ok(text) => loaded.libraries.push(LoadedLibrary {
                name: l.library.clone(),
                version: l.version,
                uses: m.uses.iter().map(|u| u.library.clone()).collect(),
                file,
                text,
            }),
            Err(_) => errors.push(format!("{who} has no file {}.allium", l.library)),
        }
    }
    for (library, min, asker) in &needs {
        match lock.get(library) {
            None => errors.push(stale(format!("{asker} uses `{library}` {min}, which is not locked"))),
            Some(l) if l.version < *min => errors.push(stale(format!("{asker} uses `{library}` {min}, but version {} is locked", l.version))),
            Some(_) => {}
        }
    }
    for l in &lock.libraries {
        if !needs.iter().any(|(n, _, _)| *n == l.library) {
            errors.push(stale(format!("`{}` is locked but nothing uses it", l.library)));
        }
    }
    if errors.is_empty() {
        Ok(loaded)
    } else {
        Err(errors)
    }
}

/// The directory holding `allium.project`: `start` or the nearest directory above it.
pub fn find_project(start: &Path) -> Option<PathBuf> {
    let start = start.canonicalize().ok()?;
    start.ancestors().find(|d| d.join(PROJECT_FILE).is_file()).map(Path::to_path_buf)
}
