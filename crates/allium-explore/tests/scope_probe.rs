//! A migration aid for the scoping rules of 2026-12-16, not a test of behaviour (both ignored):
//! `probe` lists the scope errors of every `.allium` file under `PROBE_ROOTS` (colon-separated),
//! taking constructors from the files under a `library` directory, and with `PROBE_FIX=1`
//! rewrites each file with `allium_elab::fix_scopes`; `probe_04` prints the fast ledger of the
//! spec at `PROBE_SPEC` against the 2026-12-14 libraries.
use allium_elab::compose::LibraryFile;

#[test]
#[ignore]
fn probe() {
    let roots = std::env::var("PROBE_ROOTS").unwrap();
    let mut libs = Vec::new();
    let mut files = Vec::new();
    for root in roots.split(':') {
        for e in walk(std::path::Path::new(root)) {
            files.push(e);
        }
    }
    for f in &files {
        if f.to_string_lossy().contains("/library") || f.to_string_lossy().contains("/libraries/") {
            if let Ok(spec) = allium_surface::parse(&std::fs::read_to_string(f).unwrap()) {
                libs.push(LibraryFile { path: f.to_string_lossy().into(), spec });
            }
        }
    }
    for f in &files {
        let text = std::fs::read_to_string(f).unwrap();
        let Ok(mut spec) = allium_surface::parse(&text) else { println!("== {} (does not parse)", f.display()); continue };
        if std::env::var("PROBE_FIX").is_ok() && !f.to_string_lossy().contains("/library") {
            let fixed = allium_elab::fix_scopes(&text, &libs).unwrap();
            if fixed != text {
                std::fs::write(f, &fixed).unwrap();
                spec = allium_surface::parse(&fixed).unwrap();
            }
        }
        let errs = allium_elab::check_scopes(&spec, &libs);
        println!("== {} : {}", f.display(), errs.len());
        for e in errs { println!("   {e}"); }
    }
}

fn walk(p: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    if p.is_file() { if p.extension().is_some_and(|x| x == "allium") { out.push(p.to_path_buf()); } return out; }
    let Ok(rd) = std::fs::read_dir(p) else { return out };
    let mut v: Vec<_> = rd.map(|e| e.unwrap().path()).collect();
    v.sort();
    for x in v { out.extend(walk(&x)); }
    out
}

const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-14");

fn loaded() -> allium_pkg::Loaded {
    use allium_pkg::formats::LibraryManifest;
    let mut libraries = Vec::new();
    for entry in std::fs::read_dir(LIBRARIES).unwrap() {
        let dir = entry.unwrap().path();
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let manifest = std::fs::read_to_string(dir.join("allium.library")).unwrap();
        let m = LibraryManifest::parse("allium.library", &manifest).unwrap();
        let file = dir.join(format!("{name}.allium"));
        let text = std::fs::read_to_string(&file).unwrap();
        libraries.push(allium_pkg::LoadedLibrary { name: m.name, version: m.version, uses: m.uses.iter().map(|u| u.library.clone()).collect(), file, text });
    }
    libraries.sort_by(|a, b| a.name.cmp(&b.name));
    allium_pkg::Loaded { project: std::path::PathBuf::from(LIBRARIES), direct: libraries.iter().map(|l| l.name.clone()).collect(), libraries }
}

#[test]
#[ignore]
fn probe_04() {
    use allium_explore::ledger::{run_with, Options, Request};
    let spec = std::fs::read_to_string(std::env::var("PROBE_SPEC").unwrap()).unwrap();
    let scope = allium_explore::instance::Scope { state_cap: 50_000_000, ..Default::default() };
    let opts = Options { scope, imports: Some(loaded()), ..Options::default() };
    let req = Request { scope: Some(std::env::var("PROBE_SCOPE").unwrap_or("fast".into())), ..Request::default() };
    match run_with(&spec, &opts, &req) {
        Ok(l) => println!("{}", l.human()),
        Err(e) => println!("ERRORS:\n{}", e.join("\n")),
    }
}
