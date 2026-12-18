//! The four small files of the package process, each a plain line format (provisional; every
//! file name and word here is a working name, recorded in allium-rnd
//! `frontier/increments/provisional-names.md`).
//!
//! * `allium.project`, a project's manifest: the taps it reads and the libraries it uses.
//! * `allium.library`, a library's manifest: its name, its one integer version, what it uses.
//! * `libraries/<name>` in a tap: one line per published version of the library.
//! * `allium.lock`, written by `allium-pkg lock`: exactly what a project rests on.
//!
//! In every one, `--` starts a comment and blank lines are ignored. Fields are separated by
//! spaces, so a URL must not contain one.

use std::fmt;

/// A problem in one of the files, with where it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatError {
    pub file: String,
    pub line: usize,
    pub message: String,
}

impl fmt::Display for FormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.file, self.line, self.message)
    }
}

/// A line's number and its words.
type Line<'a> = (usize, Vec<&'a str>);

/// The meaningful lines of `text`: (1-based line number, words), comments and blanks removed.
fn lines(text: &str) -> Vec<Line<'_>> {
    text.lines()
        .enumerate()
        .filter_map(|(i, l)| {
            let l = match l.find("--") {
                Some(j) if j == 0 || l[..j].ends_with(char::is_whitespace) => &l[..j],
                _ => l,
            };
            let words: Vec<&str> = l.split_whitespace().collect();
            (!words.is_empty()).then_some((i + 1, words))
        })
        .collect()
}

fn version(file: &str, line: usize, word: &str) -> Result<u32, FormatError> {
    match word.parse::<u32>() {
        Ok(v) if v >= 1 => Ok(v),
        _ => Err(FormatError { file: file.into(), line, message: format!("expected a version (a whole number from 1), found `{word}`") }),
    }
}

/// A library or tap name: a letter, then letters, digits and single `-` between them
/// (`kafka-3-7-1`). Names become directory and tag names, so nothing else is allowed.
pub fn valid_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
        && !name.ends_with('-')
        && !name.contains("--")
}

fn name(file: &str, line: usize, word: &str) -> Result<String, FormatError> {
    if valid_name(word) {
        Ok(word.to_string())
    } else {
        fail(file, line, format!("`{word}` is not a library name: letters, digits and single `-` between them, starting with a letter"))
    }
}

fn fail<T>(file: &str, line: usize, message: impl Into<String>) -> Result<T, FormatError> {
    Err(FormatError { file: file.into(), line, message: message.into() })
}

/// `uses NAME VERSION [from TAP]`: the library `NAME`, at version `VERSION` or later. Minimal
/// version selection takes the highest such minimum anywhere in the graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Uses {
    pub library: String,
    pub min: u32,
    /// Which tap to read it from, when more than one lists it (a project manifest only).
    pub from: Option<String>,
    pub line: usize,
}

/// Two `uses` lines for one library. Decision F1 (2026-12-08) allows two versions of one library
/// side by side only when they describe two independent things, each named distinctly; this
/// first package process does not support that yet, and never merges them silently.
fn check_f1(file: &str, uses: &[Uses]) -> Result<(), FormatError> {
    for (i, u) in uses.iter().enumerate() {
        if let Some(first) = uses[..i].iter().find(|p| p.library == u.library) {
            return fail(
                file,
                u.line,
                format!(
                    "`{lib}` is used twice (version {a} on line {la}, version {b} here). Two versions of one library may be used together \
                     only when they describe two independent things, each named distinctly (decision F1, 2026-12-08); this tool does \
                     not support that yet, and it never merges them silently. Keep one `uses {lib}` line: resolution takes the \
                     highest minimum anywhere in the graph",
                    lib = u.library,
                    a = first.min,
                    la = first.line,
                    b = u.min
                ),
            );
        }
    }
    Ok(())
}

fn uses(file: &str, n: usize, w: &[&str], allow_from: bool) -> Result<Uses, FormatError> {
    match w {
        ["uses", lib, v] => Ok(Uses { library: name(file, n, lib)?, min: version(file, n, v)?, from: None, line: n }),
        ["uses", lib, v, "from", tap] if allow_from => {
            Ok(Uses { library: name(file, n, lib)?, min: version(file, n, v)?, from: Some(tap.to_string()), line: n })
        }
        _ if allow_from => fail(file, n, "expected `uses LIBRARY VERSION` or `uses LIBRARY VERSION from TAP`"),
        _ => fail(file, n, "expected `uses LIBRARY VERSION`"),
    }
}

// ── allium.project ──────────────────────────────────────────────────────────────────────────

pub const PROJECT_FILE: &str = "allium.project";

/// A tap: a repository holding the index of libraries, by a local name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tap {
    pub name: String,
    pub url: String,
}

/// A project's manifest.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Project {
    pub taps: Vec<Tap>,
    pub uses: Vec<Uses>,
    /// The file's lines as written, so `add` can change one line and keep the rest.
    pub text: Vec<String>,
}

impl Project {
    pub fn parse(text: &str) -> Result<Project, FormatError> {
        let f = PROJECT_FILE;
        let mut p = Project { text: text.lines().map(str::to_string).collect(), ..Project::default() };
        for (n, w) in lines(text) {
            match w.as_slice() {
                ["tap", tap, url] => {
                    if p.taps.iter().any(|t| t.name == *tap) {
                        return fail(f, n, format!("the tap `{tap}` is named twice"));
                    }
                    p.taps.push(Tap { name: name(f, n, tap)?, url: url.to_string() });
                }
                ["tap", ..] => return fail(f, n, "expected `tap NAME URL`"),
                ["uses", ..] => p.uses.push(uses(f, n, &w, true)?),
                [other, ..] => return fail(f, n, format!("expected `tap` or `uses`, found `{other}`")),
                [] => {}
            }
        }
        for u in &p.uses {
            if let Some(t) = &u.from {
                if !p.taps.iter().any(|x| &x.name == t) {
                    return fail(f, u.line, format!("`uses {} {} from {t}` names a tap this file does not list", u.library, u.min));
                }
            }
        }
        check_f1(f, &p.uses)?;
        Ok(p)
    }

    /// A new manifest listing `taps`.
    pub fn new_text(taps: &[Tap]) -> String {
        let mut s = String::from(
            "-- allium.project: the taps this project reads and the libraries it uses (provisional format)\n\
             -- `uses NAME N`: library NAME, version N or later; resolution takes the highest minimum in the graph\n",
        );
        for t in taps {
            s.push_str(&format!("tap {} {}\n", t.name, t.url));
        }
        s
    }

    /// The text with `uses library min` set: the existing line changed, or a line added.
    pub fn with_uses(&self, library: &str, min: u32) -> String {
        let mut text = self.text.clone();
        match self.uses.iter().find(|u| u.library == library) {
            Some(u) => {
                let from = u.from.as_ref().map(|t| format!(" from {t}")).unwrap_or_default();
                text[u.line - 1] = format!("uses {library} {min}{from}");
            }
            None => text.push(format!("uses {library} {min}")),
        }
        let mut s = text.join("\n");
        s.push('\n');
        s
    }
}

// ── allium.library ──────────────────────────────────────────────────────────────────────────

pub const LIBRARY_FILE: &str = "allium.library";

/// A library's manifest: `library NAME`, `version N`, a `uses` line per dependency, and `draft`
/// where the version is not to be published (decided 2026-12-17, question 7: a published library
/// contains no placeholders; one that still does is a draft; the word is provisional).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryManifest {
    pub name: String,
    pub version: u32,
    pub uses: Vec<Uses>,
    pub draft: bool,
}

impl LibraryManifest {
    pub fn parse(file: &str, text: &str) -> Result<LibraryManifest, FormatError> {
        let (mut lib, mut ver, mut us, mut draft) = (None, None, Vec::new(), false);
        for (n, w) in lines(text) {
            match w.as_slice() {
                ["draft"] if !draft => draft = true,
                ["draft", ..] => return fail(file, n, "expected one `draft` line, alone"),
                ["library", x] if lib.is_none() => lib = Some(name(file, n, x)?),
                ["version", v] if ver.is_none() => ver = Some(version(file, n, v)?),
                ["library", ..] | ["version", ..] => return fail(file, n, "expected one `library NAME` line and one `version N` line"),
                ["uses", ..] => us.push(uses(file, n, &w, false)?),
                [other, ..] => return fail(file, n, format!("expected `library`, `version`, `uses` or `draft`, found `{other}`")),
                [] => {}
            }
        }
        check_f1(file, &us)?;
        match (lib, ver) {
            (Some(name), Some(version)) => Ok(LibraryManifest { name, version, uses: us, draft }),
            _ => fail(file, 1, "a library manifest needs a `library NAME` line and a `version N` line"),
        }
    }
}

// ── a tap's index ───────────────────────────────────────────────────────────────────────────

/// One published version, as a tap lists it:
/// `version 1  repository URL  tag log/v1  hash sha256:...`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TapEntry {
    pub version: u32,
    pub repository: String,
    pub tag: String,
    pub hash: String,
    /// Fields this tool does not read yet, kept in order. The hook for what comes later:
    /// a refinement certificate, a signature, a retraction.
    pub extra: Vec<(String, String)>,
}

impl TapEntry {
    pub fn line(&self) -> String {
        let mut s = format!("version {}  repository {}  tag {}  hash {}", self.version, self.repository, self.tag, self.hash);
        for (k, v) in &self.extra {
            s.push_str(&format!("  {k} {v}"));
        }
        s
    }

    /// The entries of the index file for one library.
    pub fn parse_all(file: &str, text: &str) -> Result<Vec<TapEntry>, FormatError> {
        let mut out: Vec<TapEntry> = Vec::new();
        for (n, w) in lines(text) {
            if w.len() % 2 != 0 {
                return fail(file, n, "expected pairs of words: `version N  repository URL  tag TAG  hash HASH`");
            }
            let (mut ver, mut repo, mut tag, mut hash, mut extra) = (None, None, None, None, Vec::new());
            for pair in w.chunks(2) {
                match pair[0] {
                    "version" => ver = Some(version(file, n, pair[1])?),
                    "repository" => repo = Some(pair[1].to_string()),
                    "tag" => tag = Some(pair[1].to_string()),
                    "hash" => hash = Some(pair[1].to_string()),
                    k => extra.push((k.to_string(), pair[1].to_string())),
                }
            }
            let (Some(version), Some(repository), Some(tag), Some(hash)) = (ver, repo, tag, hash) else {
                return fail(file, n, "an entry needs `version`, `repository`, `tag` and `hash`");
            };
            if out.iter().any(|e| e.version == version) {
                return fail(file, n, format!("version {version} is listed twice"));
            }
            out.push(TapEntry { version, repository, tag, hash, extra });
        }
        Ok(out)
    }
}

/// The tag a version is published under, as Go modules name tags in a repository: `log/v1`.
pub fn tag_for(library: &str, version: u32) -> String {
    format!("{library}/v{version}")
}

// ── allium.lock ─────────────────────────────────────────────────────────────────────────────

pub const LOCK_FILE: &str = "allium.lock";

/// What a project rests on, for one library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Locked {
    pub library: String,
    pub version: u32,
    pub tap: Tap,
    pub repository: String,
    pub tag: String,
    pub commit: String,
    pub hash: String,
}

/// The lock file: one block per library, sorted by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Lock {
    pub libraries: Vec<Locked>,
}

impl Lock {
    pub fn get(&self, library: &str) -> Option<&Locked> {
        self.libraries.iter().find(|l| l.library == library)
    }

    pub fn text(&self) -> String {
        let mut s = String::from(
            "-- allium.lock: what this project rests on, written by `allium-pkg lock` (provisional format).\n\
             -- Checks never rewrite it. Do not edit it by hand.\n",
        );
        for l in &self.libraries {
            s.push_str(&format!(
                "\nlibrary {}\n  version    {}\n  tap        {} {}\n  repository {}\n  tag        {}\n  commit     {}\n  hash       {}\n",
                l.library, l.version, l.tap.name, l.tap.url, l.repository, l.tag, l.commit, l.hash
            ));
        }
        s
    }

    pub fn parse(text: &str) -> Result<Lock, FormatError> {
        let f = LOCK_FILE;
        let mut blocks: Vec<(usize, String, Vec<Line>)> = Vec::new();
        for (n, w) in lines(text) {
            match w.as_slice() {
                ["library", lib] => blocks.push((n, name(f, n, lib)?, Vec::new())),
                _ => match blocks.last_mut() {
                    Some(b) => b.2.push((n, w)),
                    None => return fail(f, n, "expected `library NAME` to start an entry"),
                },
            }
        }
        let mut lock = Lock::default();
        for (n, library, fields) in blocks {
            if lock.get(&library).is_some() {
                // Two entries for one library would be two versions side by side (decision F1).
                return fail(f, n, format!("`{library}` is locked twice; two versions of one library side by side are not supported yet (decision F1)"));
            }
            let (mut ver, mut tap, mut repo, mut tag, mut commit, mut hash) = (None, None, None, None, None, None);
            for (m, w) in fields {
                match w.as_slice() {
                    ["version", v] => ver = Some(version(f, m, v)?),
                    ["tap", name, url] => tap = Some(Tap { name: name.to_string(), url: url.to_string() }),
                    ["repository", r] => repo = Some(r.to_string()),
                    ["tag", t] => tag = Some(t.to_string()),
                    ["commit", c] => commit = Some(c.to_string()),
                    ["hash", h] => hash = Some(h.to_string()),
                    [other, ..] => return fail(f, m, format!("unexpected `{other}` in the entry for `{library}`")),
                    [] => {}
                }
            }
            let (Some(version), Some(tap), Some(repository), Some(tag), Some(commit), Some(hash)) = (ver, tap, repo, tag, commit, hash) else {
                return fail(f, n, format!("the entry for `{library}` needs `version`, `tap`, `repository`, `tag`, `commit` and `hash`"));
            };
            lock.libraries.push(Locked { library, version, tap, repository, tag, commit, hash });
        }
        Ok(lock)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_lock_round_trips() {
        let lock = Lock {
            libraries: vec![Locked {
                library: "log".into(),
                version: 2,
                tap: Tap { name: "official".into(), url: "file:///t".into() },
                repository: "file:///r/log".into(),
                tag: "log/v2".into(),
                commit: "abc".into(),
                hash: "sha256:00".into(),
            }],
        };
        assert_eq!(Lock::parse(&lock.text()).unwrap(), lock);
    }

    #[test]
    fn a_tap_entry_keeps_fields_it_does_not_read() {
        let line = "version 1  repository file:///r  tag log/v1  hash sha256:00  signature ed25519:ab";
        let e = &TapEntry::parse_all("t", line).unwrap()[0];
        assert_eq!(e.extra, vec![("signature".to_string(), "ed25519:ab".to_string())]);
        assert_eq!(e.line(), line);
    }

    #[test]
    fn comments_and_names_with_dashes() {
        let m = LibraryManifest::parse("allium.library", "-- c\nlibrary kafka-3-7-1   -- the name\nversion 1\nuses log 1\n").unwrap();
        assert_eq!((m.name.as_str(), m.version, m.uses[0].library.as_str()), ("kafka-3-7-1", 1, "log"));
    }
}
