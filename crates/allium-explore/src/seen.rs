//! The states an exploration keeps, end to end in one block, with an exact index (2026-12-15).
//!
//! Every search keeps each state it reaches, to expand it later and to show the run to it, and
//! asks of every successor whether it was reached before. Kept one allocation per state (an
//! `Rc<[u32]>` in a list and again as the key of a hash map), a state of 27 atoms cost about
//! 300 bytes before the search's own bookkeeping, most of it headers, pointers and the
//! allocator's rounding. [`States`] keeps the rows end to end in one `Vec<u32>` (the row's own
//! 4 bytes an atom, nothing else) and indexes them with an open-addressing table of state
//! numbers, each with 32 bits of its row's hash so that a probe compares rows only where those
//! agree: 8 bytes a slot, at most three quarters full. The table decides by comparing rows, not
//! hashes, so it is exact: two different states are never taken for one, and there is no probability of
//! a collision to report (TLC stores 64-bit fingerprints instead and reports one; it needs them
//! because it keeps no rows in memory, where every search here needs the row of every state it
//! keeps, to expand it and to show a run).

/// Rows of one width, numbered in the order kept, with an exact index.
pub struct States {
    width: usize,
    rows: Vec<u32>,
    len: usize,
    /// Open addressing, linear probing: 0 is empty, otherwise the state's number plus one (low
    /// 32 bits) and the low 32 bits of its row's hash (high 32 bits).
    slots: Vec<u64>,
    /// `64 - log2(slots.len())`: a hash's top bits give its first slot.
    shift: u32,
}

/// The hash of a row: the multiply-and-add of [`crate::fx`], two atoms a word. The table reads
/// its top bits, which depend on every atom.
fn hash(row: &[u32]) -> u64 {
    const K: u64 = 0xf135_7aea_2e62_a9c5;
    let mut h: u64 = row.len() as u64;
    let mut pairs = row.chunks_exact(2);
    for p in &mut pairs {
        h = h.wrapping_add(u64::from(p[0]) | (u64::from(p[1]) << 32)).wrapping_mul(K);
    }
    if let [a] = pairs.remainder() {
        h = h.wrapping_add(u64::from(*a)).wrapping_mul(K);
    }
    h
}

impl States {
    pub fn new(width: usize) -> States {
        States { width, rows: Vec::new(), len: 0, slots: vec![0; 1024], shift: 64 - 10 }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The row of state `id`.
    pub fn row(&self, id: u32) -> &[u32] {
        let at = id as usize * self.width;
        &self.rows[at..at + self.width]
    }

    /// Every row, in the order kept.
    pub fn iter(&self) -> impl Iterator<Item = &[u32]> {
        self.rows.chunks_exact(self.width.max(1)).take(self.len)
    }

    /// The slot where `row` is, or the empty slot where it would go; and the row's hash.
    fn probe(&self, row: &[u32]) -> (usize, Option<u32>, u64) {
        let mask = self.slots.len() - 1;
        let h = hash(row);
        let tag = h << 32;
        let mut i = (h >> self.shift) as usize;
        loop {
            match self.slots[i] {
                0 => return (i, None, h),
                s if s & !0xffff_ffff == tag && self.row((s as u32) - 1) == row => return (i, Some((s as u32) - 1), h),
                _ => i = (i + 1) & mask,
            }
        }
    }

    /// The number of the state `row`, where it is kept.
    pub fn find(&self, row: &[u32]) -> Option<u32> {
        self.probe(row).1
    }

    /// The number of the state `row`, keeping it if it is new; and whether it was new.
    pub fn insert(&mut self, row: &[u32]) -> (u32, bool) {
        debug_assert_eq!(row.len(), self.width, "a row of another width");
        let (slot, found, h) = self.probe(row);
        if let Some(id) = found {
            return (id, false);
        }
        let id = self.len as u32;
        self.rows.extend_from_slice(row);
        self.len += 1;
        self.slots[slot] = (h << 32) | u64::from(id + 1);
        if self.len * 4 > self.slots.len() * 3 {
            self.grow();
        }
        (id, true)
    }

    /// Keep `row` as a new state without indexing it: for a run that keeps every state it
    /// passes, repeats included. Such a store is never searched.
    pub fn push(&mut self, row: &[u32]) -> u32 {
        debug_assert_eq!(row.len(), self.width, "a row of another width");
        self.rows.extend_from_slice(row);
        self.len += 1;
        self.len as u32 - 1
    }

    fn grow(&mut self) {
        let mut slots = vec![0u64; self.slots.len() * 2];
        let mask = slots.len() - 1;
        self.shift -= 1;
        for id in 0..self.len as u32 {
            let h = hash(self.row(id));
            let mut i = (h >> self.shift) as usize;
            while slots[i] != 0 {
                i = (i + 1) & mask;
            }
            slots[i] = (h << 32) | u64::from(id + 1);
        }
        self.slots = slots;
    }

    /// Bytes held: the rows and the index.
    pub fn bytes(&self) -> usize {
        self.rows.capacity() * 4 + self.slots.len() * 8
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_row_is_found_again_and_different_rows_are_kept_apart() {
        let mut s = States::new(3);
        let mut ids = Vec::new();
        for a in 0..3000u32 {
            let (id, new) = s.insert(&[a % 7, a / 7, a]);
            assert!(new);
            ids.push(id);
        }
        assert_eq!(s.len(), 3000);
        for a in 0..3000u32 {
            let row = [a % 7, a / 7, a];
            assert_eq!(s.find(&row), Some(ids[a as usize]));
            assert_eq!(s.insert(&row), (ids[a as usize], false));
            assert_eq!(s.row(ids[a as usize]), &row);
        }
        assert_eq!(s.find(&[0, 0, 1]), None);
        assert_eq!(s.iter().count(), 3000);
    }
}
