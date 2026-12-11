//! Minimal version selection (Russ Cox, "Minimal Version Selection", 2018; Go modules).
//!
//! Every `uses NAME N` states a minimum. Starting from the project's manifest, every version any
//! manifest asks for is reached, its library manifest read, and its own `uses` followed. For
//! each library the selected version is the highest minimum asked for anywhere in that graph.
//! There is no solver and one answer, and a version published tomorrow changes nothing: nobody
//! has asked for it yet.
//!
//! LATER (package-management note, section 2): check that the selected version refines every
//! lower version asked for, from the refinement certificates in the tap; until then the
//! selection says which minimums it raised, so the reader can see every merge.

use crate::cache::{Cache, Expect, Taps};
use crate::formats::{LibraryManifest, Lock, Locked, Project, Tap, TapEntry, LIBRARY_FILE};
use std::collections::{BTreeMap, VecDeque};

/// One version reached in the graph.
struct Reached {
    tap: Tap,
    entry: TapEntry,
    commit: String,
}

/// The lock the project's manifest resolves to, and one line per library saying why.
pub struct Resolution {
    pub lock: Lock,
    pub reasons: Vec<String>,
    pub notes: Vec<String>,
}

pub fn resolve(cache: &Cache, project: &Project) -> Result<Resolution, String> {
    let taps = Taps::open(cache, &project.taps)?;
    let mut queue: VecDeque<(String, u32, String, Option<String>)> =
        project.uses.iter().map(|u| (u.library.clone(), u.min, "the project".to_string(), u.from.clone())).collect();
    let mut tap_of: BTreeMap<String, Tap> = BTreeMap::new();
    let mut asked: BTreeMap<String, Vec<(String, u32)>> = BTreeMap::new();
    let mut reached: BTreeMap<(String, u32), Reached> = BTreeMap::new();
    let mut notes = Vec::new();
    while let Some((library, version, asker, from)) = queue.pop_front() {
        asked.entry(library.clone()).or_default().push((asker.clone(), version));
        if reached.contains_key(&(library.clone(), version)) {
            continue;
        }
        let tap = match tap_of.get(&library) {
            Some(t) => t.clone(),
            None => {
                let t = choose_tap(&taps, &library, from.as_deref(), &asker)?;
                tap_of.insert(library.clone(), t.clone());
                t
            }
        };
        let entries = taps.entries(&tap, &library)?;
        let Some(entry) = entries.iter().find(|e| e.version == version).cloned() else {
            let listed: Vec<String> = entries.iter().map(|e| e.version.to_string()).collect();
            return Err(format!(
                "library `{library}` version {version} is missing: {asker} asks for it, but the tap `{}` lists {}",
                tap.name,
                match listed.len() {
                    0 => "no version of it".to_string(),
                    1 => format!("only version {}", listed[0]),
                    _ => format!("versions {}", listed.join(", ")),
                }
            ));
        };
        let fetched = cache.fetch(&library, version, &entry.repository, &entry.tag, Expect::Tap { tap: &tap, entry: &entry })?;
        notes.extend(fetched.note.clone());
        let manifest = read_manifest(&fetched.dir, &library, version)?;
        for u in &manifest.uses {
            queue.push_back((u.library.clone(), u.min, format!("{library} {version}"), None));
        }
        reached.insert((library, version), Reached { tap, entry, commit: fetched.origin.commit });
    }
    let mut lock = Lock::default();
    let mut reasons = Vec::new();
    for (library, asks) in &asked {
        let version = asks.iter().map(|(_, v)| *v).max().expect("asked at least once");
        let r = &reached[&(library.clone(), version)];
        let who: Vec<String> = asks.iter().map(|(a, v)| format!("{a} asks for {v}")).collect();
        let raised = asks.iter().any(|(_, v)| *v < version);
        reasons.push(format!(
            "{library} {version}: {}{}",
            who.join("; "),
            if raised { " (the highest minimum is taken)" } else { "" }
        ));
        lock.libraries.push(Locked {
            library: library.clone(),
            version,
            tap: r.tap.clone(),
            repository: r.entry.repository.clone(),
            tag: r.entry.tag.clone(),
            commit: r.commit.clone(),
            hash: r.entry.hash.clone(),
        });
    }
    Ok(Resolution { lock, reasons, notes })
}

/// The tap to read `library` from: the one named with `from`, or the only one that lists it.
fn choose_tap(taps: &Taps, library: &str, from: Option<&str>, asker: &str) -> Result<Tap, String> {
    if let Some(name) = from {
        let tap = taps.all().find(|t| t.name == name).expect("checked when the manifest was read").clone();
        return Ok(tap);
    }
    let mut listing = Vec::new();
    for t in taps.all() {
        if !taps.entries(t, library)?.is_empty() {
            listing.push(t.clone());
        }
    }
    match listing.as_slice() {
        [t] => Ok(t.clone()),
        [] => Err(format!("no tap lists library `{library}`, which {asker} uses (taps read: {})", taps.names())),
        many => Err(format!(
            "library `{library}` is listed by more than one tap ({}): say which in allium.project, `uses {library} N from TAP`",
            many.iter().map(|t| format!("`{}`", t.name)).collect::<Vec<_>>().join(", ")
        )),
    }
}

/// A fetched version's manifest, which must name the library and version it was fetched as.
pub fn read_manifest(dir: &std::path::Path, library: &str, version: u32) -> Result<LibraryManifest, String> {
    let file = format!("{LIBRARY_FILE} of library `{library}` version {version}");
    let text = std::fs::read_to_string(dir.join(LIBRARY_FILE))
        .map_err(|_| format!("library `{library}` version {version} has no {LIBRARY_FILE} (its manifest)"))?;
    let m = LibraryManifest::parse(&file, &text).map_err(|e| e.to_string())?;
    if m.name != library || m.version != version {
        return Err(format!(
            "library `{library}` version {version}: its {LIBRARY_FILE} says `library {}` version {}; the tag and the manifest disagree",
            m.name, m.version
        ));
    }
    Ok(m)
}
