//! The tripwire for taking anything without the kernel (allium-rnd night plan item 22, after
//! AnTT's `devloop.sh` check): every place in the workspace's sources that grants a
//! `TrustedAdmission` is listed here, with how many grants it makes. A new place, or a new grant
//! in a listed place, fails this test, so a way round the kernel is always a reviewed change.
//! Tests are not scanned: they may grant freely.

use std::collections::BTreeMap;
use std::path::Path;

/// Each file that may grant, with its number of grants and what each is for.
const ALLOWED: &[(&str, usize, &str)] = &[
    ("allium-explore/src/ledger.rs", 2, "the search's verdicts (claims about a provider included) and the probabilities the explorer computes, this run: none checked by the kernel"),
    ("allium-elab/src/proofs.rs", 1, "a proof search not run again: the failed-proofs file says it found nothing on exactly these inputs"),
];

fn scan(dir: &Path, root: &Path, out: &mut BTreeMap<String, usize>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let p = entry.unwrap().path();
        if p.is_dir() {
            scan(&p, root, out);
        } else if p.extension().is_some_and(|e| e == "rs") {
            let text = std::fs::read_to_string(&p).unwrap();
            let rel = p.strip_prefix(root).unwrap().to_string_lossy().replace('\\', "/");
            // An alias would hide a grant from the count.
            assert!(!text.contains("TrustedAdmission as"), "{rel}: `TrustedAdmission` imported under another name");
            let n = text.lines().filter(|l| !l.trim_start().starts_with("//")).map(|l| l.matches("TrustedAdmission::grant(").count()).sum::<usize>();
            if n > 0 {
                out.insert(rel, n);
            }
        }
    }
}

#[test]
fn only_the_listed_places_take_anything_without_the_kernel() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut found = BTreeMap::new();
    for entry in std::fs::read_dir(crates).unwrap() {
        let src = entry.unwrap().path().join("src");
        if src.is_dir() {
            scan(&src, crates, &mut found);
        }
    }
    let allowed: BTreeMap<String, usize> = ALLOWED.iter().map(|(f, n, _)| (f.to_string(), *n)).collect();
    assert_eq!(found, allowed, "a place granting `TrustedAdmission` was added, removed or changed: review it, then update ALLOWED with what it is for");
}
