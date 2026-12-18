//! The package process against a local remote: real git repositories for a tap and for each
//! library, reached by `file://` URLs, built fresh in a temporary directory by each test.
//!
//! The happy path, then the failure cases: a tampered file, a re-tagged version, a missing
//! version, a library removed from the remote, minimal version selection across a diamond, two
//! versions of one library (decision F1), and a check that never writes the lock.

use allium_pkg::formats::{Lock, LOCK_FILE, PROJECT_FILE};
use allium_pkg::local_remote::LocalRemote;
use allium_pkg::{add, check, fetch, git, load, lock, Context};
use std::path::{Path, PathBuf};
use std::sync::Once;

const FIXTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/library");

/// Git must not read the user's configuration (signing, hooks), and needs an identity.
fn hermetic_git() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        for (k, v) in [
            ("GIT_CONFIG_GLOBAL", "/dev/null"),
            ("GIT_CONFIG_NOSYSTEM", "1"),
            ("GIT_AUTHOR_NAME", "Allium test"),
            ("GIT_AUTHOR_EMAIL", "test@example.invalid"),
            ("GIT_COMMITTER_NAME", "Allium test"),
            ("GIT_COMMITTER_EMAIL", "test@example.invalid"),
        ] {
            std::env::set_var(k, v);
        }
    });
}

struct World {
    remote: LocalRemote,
    ctx: Context,
}

impl World {
    /// A fresh remote with `log`, `kafka-3-7-1` and `store` (frontier/library) published at
    /// version 1, and a project reading its tap.
    fn new(test: &str) -> World {
        hermetic_git();
        let root = std::env::temp_dir().join(format!("allium-pkg-tests-{}", std::process::id())).join(test);
        let remote = LocalRemote::create(&root.join("remote")).unwrap();
        for l in ["log", "kafka-3-7-1", "store"] {
            remote.commit_library_from(l, &Path::new(FIXTURES).join(l)).unwrap();
            // Published on 2026-12-11, before a published library had to be free of placeholders.
            remote.seed_published_before_the_placeholder_rule(l).unwrap();
        }
        let project = root.join("project");
        let _ = std::fs::remove_dir_all(&project);
        std::fs::create_dir_all(&project).unwrap();
        allium_pkg::init(&project, &[remote.tap()]).unwrap();
        let ctx = Context::new(project, root.join("cache"));
        World { remote, ctx }
    }

    fn uses(&self, lines: &str) {
        let path = self.ctx.project.join(PROJECT_FILE);
        let mut text = std::fs::read_to_string(&path).unwrap();
        text.push_str(lines);
        std::fs::write(path, text).unwrap();
    }

    fn lock_text(&self) -> String {
        std::fs::read_to_string(self.ctx.project.join(LOCK_FILE)).unwrap()
    }

    fn cached_file(&self, library: &str, version: u32) -> PathBuf {
        self.ctx.cache.files_dir(library, version).join(format!("{library}.allium"))
    }

    /// A small library that uses `log` at `log_min`.
    fn publish_user_of_log(&self, name: &str, version: u32, log_min: u32) {
        let manifest = format!("library {name}\nversion {version}\nuses log {log_min}\n");
        let spec = format!("library {name}\nimport log refer [DurableLog]\n\ncontract Audit-{version}\nend\n");
        self.remote.commit_library(name, &[("allium.library", &manifest), (&format!("{name}.allium"), &spec)], "audit").unwrap();
        self.remote.publish(name).unwrap();
    }

    /// Publish `log` version 2 (a comment added).
    fn publish_log_2(&self) {
        let dir = self.remote.repo_dir("log");
        let spec = std::fs::read_to_string(dir.join("log.allium")).unwrap() + "\n-- version 2: a comment\n";
        self.remote.commit_library("log", &[("allium.library", "library log\nversion 2\n"), ("log.allium", &spec)], "log 2").unwrap();
        self.remote.publish("log").unwrap();
    }
}

fn show(what: &str, r: &Result<Vec<String>, String>) {
    match r {
        Ok(lines) => println!("{what}:\n  {}", lines.join("\n  ")),
        Err(e) => println!("{what}: REFUSED: {e}"),
    }
}

#[test]
fn publish_tags_and_lists_with_the_content_hash() {
    let w = World::new("publish");
    let index = std::fs::read_to_string(w.remote.tap_dir().join("libraries/log")).unwrap();
    println!("tap entry, libraries/log:\n{index}");
    let line = index.lines().find(|l| l.starts_with("version 1")).unwrap();
    assert!(line.contains(&format!("repository file://{}", w.remote.repo_dir("log").display())));
    assert!(line.contains("tag log/v1  hash sha256:"));
    assert!(git::text(Some(&w.remote.repo_dir("log")), &["tag", "--list"]).unwrap().contains("log/v1"));
    // A published version never changes.
    let again = w.remote.publish("log");
    show("publishing log 1 again", &again);
    assert!(again.unwrap_err().contains("library `log` version 1 is already published (tag `log/v1`)"));
}

#[test]
fn publish_refuses_a_file_that_states_its_version_or_imports_unused_libraries() {
    let w = World::new("publish-checks");
    w.remote
        .commit_library("bad", &[("allium.library", "library bad\nversion 1\n"), ("bad.allium", "library bad version 1\n")], "bad")
        .unwrap();
    let r = w.remote.publish("bad");
    show("publish bad", &r);
    assert!(r.unwrap_err().contains("bad.allium writes a version on its `library` line; a library's version lives only in allium.library"));
    w.remote
        .commit_library("bad", &[("bad.allium", "library bad\nimport log refer [DurableLog]\n")], "bad")
        .unwrap();
    let r = w.remote.publish("bad");
    show("publish bad", &r);
    assert!(r.unwrap_err().contains("bad.allium imports from `log`, which allium.library does not use: add `uses log N`"));
}

#[test]
fn add_lock_fetch_and_load() {
    let w = World::new("happy");
    for l in ["log", "kafka-3-7-1", "store"] {
        show(&format!("add {l}"), &add(&w.ctx, l, None));
    }
    let r = lock(&w.ctx);
    show("lock", &r);
    let text = w.lock_text();
    println!("{text}");
    let parsed = Lock::parse(&text).unwrap();
    let names: Vec<(&str, u32)> = parsed.libraries.iter().map(|l| (l.library.as_str(), l.version)).collect();
    assert_eq!(names, [("kafka-3-7-1", 1), ("log", 1), ("store", 1)]);
    let log = parsed.get("log").unwrap();
    assert_eq!(log.tag, "log/v1");
    assert_eq!(log.commit.len(), 40);
    assert_eq!(log.commit, git::text(Some(&w.remote.repo_dir("log")), &["rev-parse", "log/v1^{commit}"]).unwrap());
    // Locking again changes nothing.
    assert!(lock(&w.ctx).unwrap().contains(&"allium.lock is up to date".to_string()));
    show("fetch", &fetch(&w.ctx));
    assert!(check(&w.ctx).is_ok());
    let loaded = load(&w.ctx).unwrap();
    assert_eq!(loaded.direct, ["log", "kafka-3-7-1", "store"]);
    assert_eq!(loaded.get("kafka-3-7-1").unwrap().uses, ["log"]);
}

#[test]
fn a_tampered_cached_file_is_refused() {
    let w = World::new("tampered-cache");
    w.uses("uses log 1\n");
    lock(&w.ctx).unwrap();
    let f = w.cached_file("log", 1);
    let text = std::fs::read_to_string(&f).unwrap().replace("guarantees kept", "guarantees kept-maybe");
    std::fs::write(&f, text).unwrap();
    let e = load(&w.ctx).unwrap_err();
    println!("load after editing the cached log.allium: {e:?}");
    assert_eq!(e.len(), 1);
    assert!(e[0].starts_with("library `log` version 1 cannot be used: the cached copy at "));
    assert!(e[0].contains("has been changed: its content hash is sha256:"));
    // Fetching again restores it from the remote, checked.
    fetch(&w.ctx).unwrap();
    assert!(load(&w.ctx).is_ok());
}

#[test]
fn content_that_does_not_match_the_tap_is_refused() {
    let w = World::new("tampered-remote");
    // Someone changes log.allium and moves the tag log/v1 to the new commit, before this
    // project ever locked it: the content no longer matches the hash the tap recorded.
    let dir = w.remote.repo_dir("log");
    std::fs::write(dir.join("log.allium"), std::fs::read_to_string(dir.join("log.allium")).unwrap().replace("kept", "lost")).unwrap();
    git::run(Some(&dir), &["commit", "--quiet", "-am", "tamper"]).unwrap();
    git::run(Some(&dir), &["tag", "--force", "log/v1"]).unwrap();
    w.uses("uses log 1\n");
    let r = lock(&w.ctx);
    show("lock", &r);
    let e = r.unwrap_err();
    assert!(e.starts_with("library `log` version 1 does not match the tap `official`: the content at tag `log/v1` of file://"), "{e}");
    assert!(e.ends_with("Refusing it"));
    assert!(!w.ctx.project.join(LOCK_FILE).exists());
}

#[test]
fn a_re_tagged_version_is_refused() {
    let w = World::new("re-tagged");
    w.uses("uses log 1\n");
    lock(&w.ctx).unwrap();
    let dir = w.remote.repo_dir("log");
    std::fs::write(dir.join("NOTES"), "moved\n").unwrap();
    git::run(Some(&dir), &["add", "NOTES"]).unwrap();
    git::run(Some(&dir), &["commit", "--quiet", "-m", "retag"]).unwrap();
    git::run(Some(&dir), &["tag", "--force", "log/v1"]).unwrap();
    let r = fetch(&w.ctx);
    show("fetch", &r);
    let e = r.unwrap_err();
    assert!(e.starts_with("library `log` version 1 was re-tagged: the tag `log/v1` in file://"), "{e}");
    let locked = Lock::parse(&w.lock_text()).unwrap().get("log").unwrap().commit[..12].to_string();
    assert!(e.ends_with(&format!("but allium.lock records commit {locked}. A published version must never change; refusing it")), "{e}");
}

#[test]
fn a_missing_version_is_named() {
    let w = World::new("missing");
    let r = add(&w.ctx, "log", Some(7));
    show("add log 7", &r);
    assert_eq!(r.unwrap_err(), "library `log` version 7 is missing: the taps list 1 (tap `official`)");
    w.uses("uses log 7\n");
    let r = lock(&w.ctx);
    show("lock", &r);
    assert_eq!(r.unwrap_err(), "library `log` version 7 is missing: the project asks for it, but the tap `official` lists only version 1");
    let r = add(&w.ctx, "ledger", None);
    show("add ledger", &r);
    assert_eq!(r.unwrap_err(), "no tap lists library `ledger` (taps read: `official`)");
}

#[test]
fn a_library_removed_from_the_remote_still_works_from_the_cache_and_says_so() {
    let w = World::new("removed");
    w.uses("uses kafka-3-7-1 1\n");
    lock(&w.ctx).unwrap();
    std::fs::remove_dir_all(w.remote.repo_dir("log")).unwrap();
    let r = fetch(&w.ctx);
    show("fetch", &r);
    let lines = r.unwrap();
    let note = lines.iter().find(|l| l.starts_with("library `log` version 1:")).unwrap();
    assert!(note.contains("could not be reached"));
    assert!(note.contains("using the cached copy in "));
    assert!(note.ends_with(", which matches allium.lock"));
    assert!(load(&w.ctx).is_ok());
    // With no cached copy either, it fails, and says both.
    std::fs::remove_dir_all(w.ctx.cache.version_dir("log", 1)).unwrap();
    let r = fetch(&w.ctx);
    show("fetch without a cached copy", &r);
    let e = r.unwrap_err();
    assert!(e.contains("could not be reached") && e.contains("and the cache holds no copy of it"), "{e}");
}

#[test]
fn minimal_version_selection_takes_the_highest_minimum_across_a_diamond() {
    let w = World::new("diamond");
    w.publish_log_2();
    // project → kafka-3-7-1 1 → log 1;  project → audit 1 → log 2.
    w.publish_user_of_log("audit", 1, 2);
    w.uses("uses kafka-3-7-1 1\nuses audit 1\n");
    let r = lock(&w.ctx);
    show("lock", &r);
    let lines = r.unwrap();
    assert!(lines.contains(&"  log 2: kafka-3-7-1 1 asks for 1; audit 1 asks for 2 (the highest minimum is taken)".to_string()), "{lines:?}");
    let lock = Lock::parse(&w.lock_text()).unwrap();
    assert_eq!(lock.get("log").unwrap().version, 2);
    assert_eq!(lock.get("log").unwrap().tag, "log/v2");
    // Publishing log 3 changes nothing: nobody asks for it.
    let dir = w.remote.repo_dir("log");
    let spec = std::fs::read_to_string(dir.join("log.allium")).unwrap();
    w.remote.commit_library("log", &[("allium.library", "library log\nversion 3\n"), ("log.allium", &spec)], "log 3").unwrap();
    w.remote.publish("log").unwrap();
    assert!(check(&w.ctx).is_ok());
}

#[test]
fn two_versions_of_one_library_are_refused_with_decision_f1() {
    let w = World::new("f1");
    w.publish_log_2();
    w.uses("uses log 1\nuses log 2\n");
    let r = lock(&w.ctx);
    show("lock", &r);
    let e = r.unwrap_err();
    assert!(e.starts_with("allium.project:5: `log` is used twice (version 1 on line 4, version 2 here). Two versions of one library may be used together only when they describe two independent things, each named distinctly (decision F1, 2026-12-08)"), "{e}");
}

#[test]
fn check_compares_and_never_writes_the_lock() {
    let w = World::new("check");
    w.publish_log_2();
    w.uses("uses log 1\n");
    lock(&w.ctx).unwrap();
    let before = w.lock_text();
    std::fs::write(w.ctx.project.join(PROJECT_FILE), std::fs::read_to_string(w.ctx.project.join(PROJECT_FILE)).unwrap().replace("uses log 1", "uses log 2")).unwrap();
    let r = check(&w.ctx);
    show("check", &r);
    assert!(r.unwrap_err().starts_with("allium.lock does not match allium.project: `log`: the lock has version 1"));
    let e = load(&w.ctx).unwrap_err();
    println!("load: {e:?}");
    assert_eq!(e, ["the project uses `log` 2, but version 1 is locked: allium.lock is out of date; run `allium-pkg lock`"]);
    assert_eq!(w.lock_text(), before);
}

/// Decided 2026-12-17 (question 7): a published library contains no placeholders; a library that
/// still holds one is a draft, marked `draft` in its manifest, and is never published.
#[test]
fn publish_refuses_a_library_with_a_placeholder_and_a_draft() {
    let w = World::new("publish-placeholders");
    let open = "library open\n\ncontract Gate\n  action opens\n\n  guarantee once :\n    <placeholder: opens happens at most once>\nend\n";
    w.remote.commit_library("open", &[("allium.library", "library open\nversion 1\n"), ("open.allium", open)], "open").unwrap();
    let r = w.remote.publish("open");
    show("publish open", &r);
    let e = r.unwrap_err();
    assert!(e.contains("open.allium contains 1 placeholder(s), and a published library contains none (decided 2026-12-17, question 7"), "{e}");
    assert!(e.contains("7:5: <placeholder: opens happens at most once>"), "{e}");
    // A placeholder in a comment is not one.
    let commented = open.replace("    <placeholder: opens happens at most once>\n", "    opens |> count <= 1 -- was <placeholder: at most once>\n");
    w.remote.commit_library("open", &[("open.allium", &commented)], "open").unwrap();
    let r = w.remote.publish("open");
    show("publish open, completed", &r);
    assert!(r.is_ok(), "{r:?}");
    // A draft is never published, whatever it holds.
    w.remote.commit_library("open", &[("allium.library", "library open\nversion 2\ndraft\n")], "open 2 draft").unwrap();
    let r = w.remote.publish("open");
    show("publish open 2, a draft", &r);
    assert!(r.unwrap_err().contains("library `open` version 2 is marked `draft` in allium.library: a draft is never published"));
}

#[test]
fn a_draft_manifest_reads_and_says_so() {
    let m = allium_pkg::formats::LibraryManifest::parse("allium.library", "library time\nversion 7\ndraft\nuses network 4\n").unwrap();
    assert!(m.draft);
    assert_eq!(m.version, 7);
    let m = allium_pkg::formats::LibraryManifest::parse("allium.library", "library time\nversion 7\n").unwrap();
    assert!(!m.draft);
}
