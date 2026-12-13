//! Arbitrary-precision natural numbers, for the kernel's number literals (trusted).
//!
//! A natural is held as a machine `u64` while it fits, and as a vector of 32-bit limbs (least
//! significant first) only past `u64::MAX`. Every operation takes the `u64` path when both
//! operands are small and the result cannot overflow (checked arithmetic decides), and the limb
//! path otherwise. The representation is canonical, so derived equality and hashing are equality
//! of numbers: `Large` holds only values above `u64::MAX`, with no high zero limb.
//!
//! Why this shape rather than a limb vector throughout: almost every number the kernel and the
//! explorer meet is small, and the `u64` path allocates nothing. Why not `u128` alone: literals
//! must be unbounded (a stored proof may name any number), so a bounded type would need a
//! failure mode the kernel's rules do not have. The limb path is schoolbook arithmetic, small
//! enough to read in full, and tested against the `u64` path and against the unary definitions.
//!
//! Only what the kernel needs is here: successor and predecessor (to convert a literal to a
//! constructor), addition, multiplication, truncated subtraction and comparison (the native operations; see
//! [`crate::nat`]), and decimal reading and printing (the textual format).

use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Natural {
    Small(u64),
    /// A value above `u64::MAX`: limbs, least significant first, the last one non-zero.
    Large(Rc<[u32]>),
}

impl Natural {
    pub const ZERO: Natural = Natural::Small(0);

    pub fn is_zero(&self) -> bool {
        matches!(self, Natural::Small(0))
    }

    /// The value as a `u64`, if it fits.
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Natural::Small(n) => Some(*n),
            Natural::Large(_) => None,
        }
    }

    pub fn succ(&self) -> Natural {
        self.add(&Natural::Small(1))
    }

    /// `n - 1`, or `None` for zero.
    pub fn pred(&self) -> Option<Natural> {
        if self.is_zero() {
            None
        } else {
            Some(self.sub_truncated(&Natural::Small(1)))
        }
    }

    pub fn add(&self, other: &Natural) -> Natural {
        if let (Natural::Small(a), Natural::Small(b)) = (self, other) {
            if let Some(s) = a.checked_add(*b) {
                return Natural::Small(s);
            }
        }
        Natural::from_limbs(limbs::add(&self.limbs(), &other.limbs()))
    }

    /// `self - other`, or zero when `other` is the larger.
    pub fn sub_truncated(&self, other: &Natural) -> Natural {
        if let (Natural::Small(a), Natural::Small(b)) = (self, other) {
            return Natural::Small(a.saturating_sub(*b));
        }
        if self <= other {
            return Natural::ZERO;
        }
        Natural::from_limbs(limbs::sub(&self.limbs(), &other.limbs()))
    }

    /// `self * other`.
    pub fn mul(&self, other: &Natural) -> Natural {
        if let (Natural::Small(a), Natural::Small(b)) = (self, other) {
            if let Some(p) = a.checked_mul(*b) {
                return Natural::Small(p);
            }
        }
        Natural::from_limbs(limbs::mul(&self.limbs(), &other.limbs()))
    }

    /// Read a decimal numeral: digits only, no sign, no leading zero (except `0` itself), so
    /// that each number has exactly one spelling.
    pub fn from_decimal(s: &str) -> Option<Natural> {
        if s.is_empty()
            || !s.bytes().all(|b| b.is_ascii_digit())
            || (s.len() > 1 && s.starts_with('0'))
        {
            return None;
        }
        if let Ok(n) = s.parse::<u64>() {
            return Some(Natural::Small(n));
        }
        let mut acc = Vec::new();
        for b in s.bytes() {
            limbs::mul_small_add(&mut acc, 10, u32::from(b - b'0'));
        }
        Some(Natural::from_limbs(acc))
    }

    /// The limbs of the value, least significant first (empty for zero).
    fn limbs(&self) -> Vec<u32> {
        match self {
            Natural::Small(n) => {
                let mut v = vec![*n as u32, (*n >> 32) as u32];
                limbs::trim(&mut v);
                v
            }
            Natural::Large(l) => l.to_vec(),
        }
    }

    /// The canonical natural with these limbs.
    fn from_limbs(mut l: Vec<u32>) -> Natural {
        limbs::trim(&mut l);
        match l.len() {
            0 => Natural::ZERO,
            1 => Natural::Small(u64::from(l[0])),
            2 => Natural::Small(u64::from(l[0]) | (u64::from(l[1]) << 32)),
            _ => Natural::Large(l.into()),
        }
    }
}

impl From<u64> for Natural {
    fn from(n: u64) -> Natural {
        Natural::Small(n)
    }
}

impl Ord for Natural {
    fn cmp(&self, other: &Natural) -> Ordering {
        match (self, other) {
            (Natural::Small(a), Natural::Small(b)) => a.cmp(b),
            // A large value exceeds every small one.
            (Natural::Small(_), Natural::Large(_)) => Ordering::Less,
            (Natural::Large(_), Natural::Small(_)) => Ordering::Greater,
            (Natural::Large(a), Natural::Large(b)) => limbs::cmp(a, b),
        }
    }
}

impl PartialOrd for Natural {
    fn partial_cmp(&self, other: &Natural) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Natural::Small(n) => write!(f, "{n}"),
            Natural::Large(l) => {
                // Peel off nine decimal digits at a time, least significant first.
                let mut rest = l.to_vec();
                let mut chunks = Vec::new();
                while !rest.is_empty() {
                    chunks.push(limbs::div_small(&mut rest, 1_000_000_000));
                }
                let mut out = chunks.pop().unwrap_or(0).to_string();
                for c in chunks.iter().rev() {
                    out.push_str(&format!("{c:09}"));
                }
                f.write_str(&out)
            }
        }
    }
}

impl fmt::Debug for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Schoolbook arithmetic on little-endian limb vectors without high zero limbs.
mod limbs {
    use std::cmp::Ordering;

    pub fn trim(v: &mut Vec<u32>) {
        while v.last() == Some(&0) {
            v.pop();
        }
    }

    pub fn cmp(a: &[u32], b: &[u32]) -> Ordering {
        a.len()
            .cmp(&b.len())
            .then_with(|| a.iter().rev().cmp(b.iter().rev()))
    }

    pub fn add(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
        let mut carry = 0u64;
        for i in 0..a.len().max(b.len()) {
            let s = u64::from(*a.get(i).unwrap_or(&0)) + u64::from(*b.get(i).unwrap_or(&0)) + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }

    /// `a - b`, where `a >= b`.
    pub fn sub(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, x) in a.iter().enumerate() {
            let mut d = i64::from(*x) - i64::from(*b.get(i).unwrap_or(&0)) - borrow;
            borrow = 0;
            if d < 0 {
                d += 1 << 32;
                borrow = 1;
            }
            out.push(d as u32);
        }
        debug_assert_eq!(borrow, 0, "subtraction of a larger number");
        trim(&mut out);
        out
    }

    /// `a * b`, schoolbook.
    pub fn mul(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, x) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, y) in b.iter().enumerate() {
                let cur = u64::from(out[i + j]) + u64::from(*x) * u64::from(*y) + carry;
                out[i + j] = cur as u32;
                carry = cur >> 32;
            }
            let mut k = i + b.len();
            while carry > 0 {
                let cur = u64::from(out[k]) + carry;
                out[k] = cur as u32;
                carry = cur >> 32;
                k += 1;
            }
        }
        trim(&mut out);
        out
    }

    /// `v := v * m + c`.
    pub fn mul_small_add(v: &mut Vec<u32>, m: u32, c: u32) {
        let mut carry = u64::from(c);
        for x in v.iter_mut() {
            let p = u64::from(*x) * u64::from(m) + carry;
            *x = p as u32;
            carry = p >> 32;
        }
        if carry > 0 {
            v.push(carry as u32);
        }
    }

    /// `v := v / d`; returns `v % d`.
    pub fn div_small(v: &mut Vec<u32>, d: u32) -> u32 {
        let mut rem = 0u64;
        for x in v.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*x);
            *x = (cur / u64::from(d)) as u32;
            rem = cur % u64::from(d);
        }
        trim(v);
        rem as u32
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(s: &str) -> Natural {
        Natural::from_decimal(s).unwrap()
    }

    #[test]
    fn decimal_round_trip_across_the_u64_boundary() {
        for s in [
            "0",
            "1",
            "18446744073709551615",
            "18446744073709551616",
            "340282366920938463463374607431768211456",
            "1000000000000000000000000000000000000001",
        ] {
            assert_eq!(n(s).to_string(), s);
        }
        assert_eq!(n("18446744073709551615"), Natural::Small(u64::MAX));
        assert!(matches!(n("18446744073709551616"), Natural::Large(_)));
    }

    #[test]
    fn only_canonical_numerals_are_read() {
        for bad in ["", "007", "00", "-1", "+1", "1a", "1_000", " 1", "1.0"] {
            assert_eq!(Natural::from_decimal(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn large_arithmetic_returns_to_small_when_it_fits() {
        let max = Natural::from(u64::MAX);
        let over = max.succ();
        assert_eq!(over.to_string(), "18446744073709551616");
        assert_eq!(over.pred(), Some(max.clone()));
        assert_eq!(over.sub_truncated(&max), Natural::from(1));
        assert_eq!(max.sub_truncated(&over), Natural::ZERO);
        assert_eq!(over.add(&over).to_string(), "36893488147419103232");
        assert!(max < over && over > Natural::ZERO);
        let big = n("340282366920938463463374607431768211456"); // 2^128
        assert_eq!(
            big.sub_truncated(&n("340282366920938463463374607431768211455")),
            Natural::from(1)
        );
        assert_eq!(big.add(&big).sub_truncated(&big), big);
    }

    #[test]
    fn small_and_limb_paths_agree() {
        // Every pair from a spread of values, computed once in u128 and once by `Natural`.
        let vals: Vec<u128> = vec![
            0,
            1,
            2,
            4_294_967_295,
            4_294_967_296,
            u64::MAX as u128 - 1,
            u64::MAX as u128,
            u64::MAX as u128 + 1,
            1 << 70,
            (1 << 100) + 12345,
        ];
        let nat = |v: u128| n(&v.to_string());
        for &a in &vals {
            for &b in &vals {
                assert_eq!(nat(a).add(&nat(b)), nat(a + b), "{a} + {b}");
                assert_eq!(
                    nat(a).sub_truncated(&nat(b)),
                    nat(a.saturating_sub(b)),
                    "{a} - {b}"
                );
                assert_eq!(nat(a).cmp(&nat(b)), a.cmp(&b), "{a} <=> {b}");
                if let Some(p) = a.checked_mul(b) {
                    assert_eq!(nat(a).mul(&nat(b)), nat(p), "{a} * {b}");
                }
            }
        }
        // Past u128: (2^100 + 1)^2 = 2^200 + 2^101 + 1, and back down by subtraction.
        let x = nat((1 << 100) + 1);
        let sq = x.mul(&x);
        let two_200 = nat(1 << 100).mul(&nat(1 << 100));
        assert_eq!(sq.sub_truncated(&two_200), nat((1 << 101) + 1));
    }
}
