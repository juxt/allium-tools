//! The target spec read through the package process: its libraries published to a local remote
//! (real git repositories, `file://` URLs), resolved and locked by `allium-pkg`, and imported with
//! `import ... refer ...` lines instead of `--library`.

mod common;
use allium_explore::imports;
use allium_explore::ledger::{run, Options, Word};
use allium_pkg::local_remote::LocalRemote;
use allium_pkg::{Context, Loaded};
use allium_surface::ast::{DeployMember, ExprKind, Item};
use common::*;
use std::path::Path;
use std::sync::{Once, OnceLock};

const IMPORTS: &str = "import log refer [DurableLog]
import kafka-3-7-1 refer [Kafka-3-7-1]
import store refer [VolatileStore, DurableStore, TransactionalStore]
";
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library");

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

/// A project using `uses` (each at version 1), locked against a fresh local remote.
fn project(name: &str, uses: &[&str]) -> Loaded {
    hermetic_git();
    let root = std::env::temp_dir().join(format!("allium-explore-imports-{}", std::process::id())).join(name);
    let remote = LocalRemote::create(&root.join("remote")).unwrap();
    for l in ["log", "kafka-3-7-1", "store"] {
        remote.commit_library_from(l, &Path::new(LIBRARIES).join(l)).unwrap();
        // Published on 2026-12-11, before a published library had to be free of placeholders.
        remote.seed_published_before_the_placeholder_rule(l).unwrap();
    }
    let dir = root.join("project");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    allium_pkg::init(&dir, &[remote.tap()]).unwrap();
    let ctx = Context::new(&dir, root.join("cache"));
    for u in uses {
        allium_pkg::add(&ctx, u, Some(1)).unwrap();
    }
    allium_pkg::lock(&ctx).unwrap();
    allium_pkg::load(&ctx).unwrap()
}

fn full() -> &'static Loaded {
    static L: OnceLock<Loaded> = OnceLock::new();
    L.get_or_init(|| project("full", &["log", "kafka-3-7-1", "store"]))
}

fn with_imports(imports: &str) -> String {
    format!("{imports}\n{TARGET}")
}

fn errors(src: &str, loaded: Option<&Loaded>) -> Vec<String> {
    let opts = Options { scope: small(1), imports: loaded.cloned(), ..Options::default() };
    let e = run(src, &opts).expect_err("an error");
    println!("{}", e.join("\n"));
    e
}

#[test]
fn the_target_runs_through_its_imports() {
    let src = with_imports(IMPORTS);
    let opts = Options { scope: small(3), imports: Some(full().clone()), ..Options::default() };
    let l = run(&src, &opts).unwrap_or_else(|e| panic!("{e:?}"));
    let h = l.human();
    println!("{h}");
    // The providers carry the library and the version the lock selected.
    assert!(h.contains("source = Kafka-3-7-1 (library kafka-3-7-1, version 1)"), "{h}");
    assert!(h.contains("db = TransactionalStore (library store, version 1)"), "{h}");
    // The same verdicts as with --library (gate.rs): acknowledged before applied, under on-take.
    for store in ["VolatileStore", "DurableStore", "TransactionalStore"] {
        let a = cell(&l, "acked-means-applied", store, "on-take");
        assert_eq!((a.word, a.trace.as_ref().map(|t| t.len)), (Word::Fails, Some(3)), "{store}");
    }
    assert_eq!(cell(&l, "conserved", "VolatileStore", "on-applied").word, Word::Fails);
}

#[test]
fn an_unknown_imported_name() {
    let e = errors(&with_imports("import log refer [DurableLog, Kafka-3-7-1]\n"), Some(full()));
    assert!(e.contains(&"1:31: library `log` (version 1) has no `Kafka-3-7-1`; it declares `DurableLog`".to_string()), "{e:?}");
    // The binding that uses it is not reported again as "not imported".
    assert!(!e.iter().any(|x| x.contains("`Kafka-3-7-1` is declared in library")), "{e:?}");
}

#[test]
fn a_name_imported_twice() {
    let e = errors(&with_imports(&format!("{IMPORTS}import store refer [DurableStore]\n")), Some(full()));
    assert_eq!(e.len(), 1);
    assert!(e.contains(&"4:21: `DurableStore` is imported twice: from `store` at 3:36 and from `store` here; give one a local name with `as`".to_string()), "{e:?}");
}

#[test]
fn a_name_used_but_not_imported() {
    let e = errors(&with_imports("import log refer [DurableLog]\nimport kafka-3-7-1 refer [Kafka-3-7-1]\nimport store refer [VolatileStore, DurableStore]\n"), Some(full()));
    assert!(e.iter().any(|x| x.ends_with("`TransactionalStore` is declared in library `store`, which is not imported here: add `import store refer [TransactionalStore]`")), "{e:?}");
}

#[test]
fn a_library_the_project_does_not_use_directly() {
    let loaded = project("indirect", &["kafka-3-7-1", "store"]);
    let e = errors(&with_imports(IMPORTS), Some(&loaded));
    assert_eq!(e.len(), 1, "{e:?}");
    assert_eq!(e[0], "1:8: `log` is locked only because another library uses it; add it to allium.project (`allium-pkg add log`, then `allium-pkg lock`) to import from it");
}

#[test]
fn imports_without_a_project() {
    let e = errors(&with_imports(IMPORTS), None);
    assert!(e[0].starts_with("1:8: this spec imports from `log`, but no project was found"), "{e:?}");
}

#[test]
fn a_local_name_becomes_the_library_name() {
    let src = with_imports(IMPORTS).replace("TransactionalStore]\n", "TransactionalStore as Tx]\n").replace("| TransactionalStore", "| Tx");
    let mut spec = allium_surface::parse(&src).unwrap();
    let libs = imports::resolve(&mut spec, Some(full())).unwrap();
    let names: Vec<&str> = libs.iter().map(|l| l.path.as_str()).collect();
    assert_eq!(names, ["kafka-3-7-1.allium (library kafka-3-7-1, version 1)", "log.allium (library log, version 1)", "store.allium (library store, version 1)"]);
    let deploy = spec.items.iter().find_map(|i| if let Item::Deploy(d) = i { Some(d) } else { None }).unwrap();
    let heads: Vec<String> = deploy
        .members
        .iter()
        .filter_map(|m| if let DeployMember::Binding(b) = m { Some(b) } else { None })
        .flat_map(|b| b.alternatives.iter())
        .filter_map(|a| if let ExprKind::Name(n) = &a.kind { Some(n.clone()) } else { None })
        .collect();
    assert!(heads.contains(&"TransactionalStore".to_string()) && !heads.contains(&"Tx".to_string()), "{heads:?}");
}
