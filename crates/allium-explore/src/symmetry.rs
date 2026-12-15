//! Symmetry reduction within an instance: states that differ only by renaming interchangeable
//! elements are explored once.
//!
//! The technique is the classical one of Ip and Dill (Murφ, "Better verification through
//! symmetry", 1996) and of Emerson and Sistla ("Symmetry and model checking", 1996): find a group
//! of permutations of the state space that maps the transition relation and every claim to
//! themselves, and replace each state by a canonical representative of its orbit. Here the
//! representative is the least row of the orbit (full canonicalisation by enumerating the
//! group), so two states are merged exactly when one is a renaming of the other.
//!
//! **Which renamings.** The spec cannot name an element of an open type: steps and claims reach
//! elements only through quantifiers, equality and the instance's interpretation of the givens
//! (see [`crate::instance`]). So a renaming of elements maps runs to runs and keeps every claim's
//! truth value exactly when it maps the instance to itself: every given (`key`, `from`,
//! `opening-balance`, `source.me`, offsets) and the settings must be unchanged by it. The group
//! is the instance's automorphism group, found by trying every renaming of the carriers and
//! keeping those that fix the interpretation. Elements the givens tell apart are never swapped:
//! two accounts with different opening balances, or two records at different offsets, stay
//! distinct; two transfers are interchangeable only together with their keys, records and
//! accounts, when every given agrees.
//!
//! The instances themselves are already enumerated up to renaming ([`crate::instance`]); this is
//! the same argument applied inside one instance, to its states.

use crate::exec::{Data, Machine};
use crate::instance::{rename, Instance};
use crate::model::Model;
use crate::state::{Codec, Row};
use crate::fx::FxHashMap;
use std::rc::Rc;

/// A renaming: for each carrier, the image of each element.
pub type Perm = Vec<Vec<u32>>;

/// Most renamings tried when looking for the automorphisms of an instance. Beyond it the search
/// keeps those found so far: canonicalising over a subset of the group still merges only states
/// that are renamings of each other (sound), only fewer of them.
const TRIES: usize = 200_000;

pub struct Symmetry {
    /// The automorphisms other than the identity.
    elems: Vec<Perm>,
    /// Per automorphism: where each position of a row goes.
    slot_maps: Vec<Vec<u32>>,
    /// Per automorphism: the image of each atom met so far (filled as atoms are met).
    atom_maps: Vec<Vec<u32>>,
    /// Whether the search for automorphisms was cut short.
    pub partial: bool,
    scratch: Vec<u32>,
    best: Vec<u32>,
}

/// The renamings other than the identity that fix every given of the instance and the settings,
/// and whether the search for them was cut short ([`TRIES`]).
pub fn automorphisms(inst: &Instance, cfg: &Data) -> (Vec<Perm>, bool) {
    let mut elems = Vec::new();
    let per: Vec<Vec<Vec<u32>>> = inst.sizes.iter().map(|n| permutations(*n)).collect();
    if per.iter().all(|p| p.len() <= 1) {
        return (elems, false);
    }
    let mut idx = vec![0usize; per.len()];
    let mut tries = 0;
    loop {
        let perm: Perm = per.iter().zip(&idx).map(|(ps, i)| ps[*i].clone()).collect();
        let identity = perm.iter().all(|p| p.iter().enumerate().all(|(i, x)| *x == i as u32));
        if !identity && inst.values.iter().all(|d| rename(d, &perm) == *d) && rename(cfg, &perm) == *cfg {
            elems.push(perm);
        }
        tries += 1;
        if tries >= TRIES {
            return (elems, true);
        }
        // The next tuple of permutations.
        let mut j = 0;
        loop {
            if j == per.len() {
                break;
            }
            idx[j] += 1;
            if idx[j] < per[j].len() {
                break;
            }
            idx[j] = 0;
            j += 1;
        }
        if j == per.len() {
            return (elems, false);
        }
    }
}

impl Symmetry {
    /// No reduction.
    pub fn none() -> Symmetry {
        Symmetry { elems: Vec::new(), slot_maps: Vec::new(), atom_maps: Vec::new(), partial: false, scratch: Vec::new(), best: Vec::new() }
    }

    /// The automorphisms of an instance under some settings, acting on the rows of `codec`.
    pub fn of(codec: &Codec, inst: &Instance, cfg: &Data) -> Symmetry {
        let mut s = Symmetry::none();
        (s.elems, s.partial) = automorphisms(inst, cfg);
        if s.elems.is_empty() {
            return s;
        }
        let paths = codec.slot_paths();
        let at: FxHashMap<(usize, Vec<Data>), u32> = paths.iter().enumerate().map(|(i, p)| (p.clone(), i as u32)).collect();
        let mut keep = Vec::new();
        for g in &s.elems {
            let map: Option<Vec<u32>> = paths
                .iter()
                .map(|(f, path)| at.get(&(*f, path.iter().map(|k| rename(k, g)).collect())).copied())
                .collect();
            // A renaming that does not map the layout to itself (never expected) is not used.
            if let Some(map) = map {
                s.slot_maps.push(map);
                s.atom_maps.push(Vec::new());
                keep.push(g.clone());
            }
        }
        s.elems = keep;
        s
    }

    pub fn is_trivial(&self) -> bool {
        self.elems.is_empty()
    }

    /// The order of the group (the identity included).
    pub fn order(&self) -> usize {
        self.elems.len() + 1
    }

    /// The renaming numbered `g` (0 is the identity).
    pub fn perm(&self, g: u32) -> Option<&Perm> {
        if g == 0 {
            None
        } else {
            self.elems.get(g as usize - 1)
        }
    }

    fn atom_image(&mut self, codec: &mut Codec, mach: &Machine, g: usize, a: u32) -> u32 {
        while self.atom_maps[g].len() <= a as usize {
            let next = self.atom_maps[g].len() as u32;
            let d = rename(codec.atom(next), &self.elems[g]);
            let img = codec.intern(mach, d);
            self.atom_maps[g].push(img);
        }
        self.atom_maps[g][a as usize]
    }

    /// The canonical representative of a row's orbit (its least renaming), and the renaming that
    /// gives it (0 for the identity).
    pub fn canon(&mut self, codec: &mut Codec, mach: &Machine, row: Row) -> (Row, u32) {
        if self.elems.is_empty() {
            return (row, 0);
        }
        self.best.clear();
        self.best.extend_from_slice(&row);
        let mut best_g = 0u32;
        for g in 0..self.elems.len() {
            self.scratch.clear();
            self.scratch.resize(row.len(), 0);
            for (j, a) in row.iter().enumerate() {
                let img = self.atom_image(codec, mach, g, *a);
                self.scratch[self.slot_maps[g][j] as usize] = img;
            }
            if self.scratch < self.best {
                std::mem::swap(&mut self.scratch, &mut self.best);
                best_g = g as u32 + 1;
            }
        }
        if best_g == 0 {
            (row, 0)
        } else {
            (Rc::from(self.best.as_slice()), best_g)
        }
    }

    /// The renamings, in the spec's terms: `t1 ↔ t2, k1 ↔ k2`.
    pub fn describe(&self, m: &Model) -> Vec<String> {
        self.elems
            .iter()
            .map(|g| {
                let mut parts = Vec::new();
                for (c, p) in g.iter().enumerate() {
                    let pre = m.carriers.get(c).map_or("x", |c| c.prefix.as_str());
                    let mut seen = vec![false; p.len()];
                    for i in 0..p.len() {
                        if seen[i] || p[i] as usize == i {
                            continue;
                        }
                        let mut cycle = Vec::new();
                        let mut j = i;
                        while !seen[j] {
                            seen[j] = true;
                            cycle.push(format!("{pre}{}", j + 1));
                            j = p[j] as usize;
                        }
                        parts.push(cycle.join(" → "));
                    }
                }
                parts.join(", ")
            })
            .collect()
    }
}

/// `a ∘ b`: rename by `b`, then by `a`.
pub fn compose(a: &Perm, b: &Perm) -> Perm {
    a.iter().zip(b).map(|(pa, pb)| pb.iter().map(|x| pa[*x as usize]).collect()).collect()
}

pub fn inverse(a: &Perm) -> Perm {
    a.iter()
        .map(|p| {
            let mut inv = vec![0; p.len()];
            for (i, x) in p.iter().enumerate() {
                inv[*x as usize] = i as u32;
            }
            inv
        })
        .collect()
}

pub fn identity(sizes: &[u32]) -> Perm {
    sizes.iter().map(|n| (0..*n).collect()).collect()
}

fn permutations(n: u32) -> Vec<Vec<u32>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for p in permutations(n - 1) {
        for pos in 0..=p.len() {
            let mut q = p.clone();
            q.insert(pos, n - 1);
            out.push(q);
        }
    }
    out
}
