//! A fast, non-cryptographic hasher for the explorer's own tables (the set of states seen, the
//! table of interned values).
//!
//! The standard library's default hasher resists collision attacks, which costs time on every
//! state the search meets. Nothing here hashes untrusted input, so the explorer uses the
//! multiply-and-add scheme of the Rust compiler's own `FxHasher` (as in `rustc-hash` 2): fold
//! each word into the hash by adding it and multiplying by an odd constant, and rotate at the
//! end so that the high bits, which the hash table reads first, depend on every word.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default, Clone, Copy)]
pub struct FxHasher {
    hash: u64,
}

const K: u64 = 0xf135_7aea_2e62_a9c5;

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = self.hash.wrapping_add(word).wrapping_mul(K);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            self.add(u64::from_le_bytes(c.try_into().expect("a chunk of eight bytes")));
        }
        let rest = chunks.remainder();
        if !rest.is_empty() {
            let mut buf = [0u8; 8];
            buf[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(buf));
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(i as u64);
    }

    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add(i as u64);
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(i as u64);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash.rotate_left(26)
    }
}

pub type FxBuild = BuildHasherDefault<FxHasher>;
pub type FxHashMap<K, V> = HashMap<K, V, FxBuild>;

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{BuildHasher, Hash};

    fn h<T: Hash + ?Sized>(x: &T) -> u64 {
        FxBuild::default().hash_one(x)
    }

    #[test]
    fn equal_values_hash_equal_and_small_changes_move_the_hash() {
        let a: Vec<u32> = vec![1, 2, 3, 4, 5];
        assert_eq!(h(&a), h(&a.clone()));
        assert_ne!(h(&a), h(&vec![1u32, 2, 3, 4, 6]));
        assert_ne!(h(&a), h(&vec![1u32, 2, 3, 4]));
        // Bytes that do not fill a word still count.
        assert_ne!(h(&[1u8, 2, 3][..]), h(&[1u8, 2, 4][..]));
    }
}
