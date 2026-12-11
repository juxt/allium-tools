//! The content hash of a library version: what the tap records at publish, the lock file pins,
//! and every fetch and every load checks.
//!
//! The hash is over the files alone, never over where they came from: for each file, sorted by
//! path, the line `<sha256 of its bytes>  <path>`; the content hash is the SHA-256 of those
//! lines (the shape of Go's `h1` module hash, in hexadecimal). It is written `sha256:<hex>`.

use crate::sha256;
use std::path::Path;

/// The content hash of `files` (path, bytes); the order given does not matter.
pub fn hash(files: &[(String, Vec<u8>)]) -> String {
    let mut sorted: Vec<&(String, Vec<u8>)> = files.iter().collect();
    sorted.sort_by(|a, b| a.0.cmp(&b.0));
    let mut summary = String::new();
    for (path, bytes) in sorted {
        summary.push_str(&format!("{}  {path}\n", sha256::hex(bytes)));
    }
    format!("sha256:{}", sha256::hex(summary.as_bytes()))
}

/// Every file under `dir`, with paths relative to it and `/` between parts.
pub fn read_dir(dir: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut out = Vec::new();
    walk(dir, "", &mut out)?;
    out.sort();
    Ok(out)
}

fn walk(dir: &Path, prefix: &str, out: &mut Vec<(String, Vec<u8>)>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().to_string();
        let rel = if prefix.is_empty() { name.clone() } else { format!("{prefix}/{name}") };
        let path = entry.path();
        if path.is_dir() {
            walk(&path, &rel, out)?;
        } else {
            let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            out.push((rel, bytes));
        }
    }
    Ok(())
}

/// Write `files` under `dir`, creating it.
pub fn write_dir(dir: &Path, files: &[(String, Vec<u8>)]) -> Result<(), String> {
    for (rel, bytes) in files {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
        std::fs::write(&path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::hash;

    #[test]
    fn order_does_not_matter_and_content_does() {
        let a = vec![("a".to_string(), b"1".to_vec()), ("b".to_string(), b"2".to_vec())];
        let b = vec![("b".to_string(), b"2".to_vec()), ("a".to_string(), b"1".to_vec())];
        assert_eq!(hash(&a), hash(&b));
        let c = vec![("a".to_string(), b"1".to_vec()), ("b".to_string(), b"3".to_vec())];
        assert_ne!(hash(&a), hash(&c));
        assert!(hash(&a).starts_with("sha256:"));
    }
}
