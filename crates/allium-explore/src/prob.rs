//! Exact probabilities on a finite scope (decided 2026-12-13: probabilistic fairness in scope).
//!
//! An action that draws (`do x <- d ... end`) is a probabilistic choice: the composition gives
//! the step a parameter for each drawn value, possible where the distribution gives it weight,
//! and a guard condition `Drawn w` holding that weight ([`allium_elab::compose::Basis::draws`]).
//! Everything else that is left open (which step happens next, which arguments, the providers'
//! faults) is nondeterminism: an adversary, the scheduler. The design within the scope is then a
//! Markov decision process (Puterman 1994; Baier and Katoen, *Principles of Model Checking*,
//! ch. 10), and this module is its own small engine for it (PRISM and Storm cannot go in the
//! single binary).
//!
//! What it computes: for a claim `probability(C) <= r` (one argument, provisional, 2026-12-13),
//! the probability that a run of at most the scope's steps reaches a state where `C` holds, as
//! the least and the greatest over schedulers. A scheduler picks, in each state, one action (a
//! step with all its choices but the drawn values fixed) among those that can happen; the drawn
//! values then follow their weights. A run ends where no step can happen or at the bound. The
//! values are exact rationals, by backward induction over the steps left (finite horizon), so no
//! iteration to a tolerance: a number the computation cannot hold exactly is an error, never a
//! rounding.
//!
//! Each action's weights must sum to one (each distribution drawn from is proper); where they do
//! not, the computation says so and gives no number.

use crate::exec::{Data, Machine, R, V};
use crate::explore::Choice;
use crate::fx::FxHashMap;
use crate::model::Model;
use crate::state::{Codec, Row};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::collections::VecDeque;

/// An exact non-negative rational, in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    pub n: u128,
    pub d: u128,
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The full product of two 128-bit numbers, as (high, low) halves.
fn wide(a: u128, b: u128) -> (u128, u128) {
    let (a1, a0) = (a >> 64, a & u64::MAX as u128);
    let (b1, b0) = (b >> 64, b & u64::MAX as u128);
    let lo = a0 * b0;
    let mid1 = a1 * b0;
    let mid2 = a0 * b1;
    let (mid, carry_mid) = mid1.overflowing_add(mid2);
    let hi = a1 * b1 + (mid >> 64) + if carry_mid { 1u128 << 64 } else { 0 };
    let (lo, carry_lo) = lo.overflowing_add(mid << 64);
    (hi + carry_lo as u128, lo)
}

const TOO_BIG: &str = "a probability whose numerator or denominator does not fit in 128 bits (the computation keeps exact fractions and never rounds)";

impl Q {
    pub const ZERO: Q = Q { n: 0, d: 1 };
    pub const ONE: Q = Q { n: 1, d: 1 };

    pub fn new(n: u128, d: u128) -> R<Q> {
        if d == 0 {
            return Err("a weight with denominator zero".into());
        }
        let g = gcd(n, d).max(1);
        Ok(Q { n: n / g, d: d / g })
    }

    pub fn plus(self, o: Q) -> R<Q> {
        let g = gcd(self.d, o.d).max(1);
        let l = (self.d / g).checked_mul(o.d).ok_or(TOO_BIG)?;
        let a = self.n.checked_mul(l / self.d).ok_or(TOO_BIG)?;
        let b = o.n.checked_mul(l / o.d).ok_or(TOO_BIG)?;
        Q::new(a.checked_add(b).ok_or(TOO_BIG)?, l)
    }

    pub fn times(self, o: Q) -> R<Q> {
        let g1 = gcd(self.n, o.d).max(1);
        let g2 = gcd(o.n, self.d).max(1);
        let n = (self.n / g1).checked_mul(o.n / g2).ok_or(TOO_BIG)?;
        let d = (self.d / g2).checked_mul(o.d / g1).ok_or(TOO_BIG)?;
        Q::new(n, d)
    }

    /// `a/b` against `c/d`: `a*d` against `c*b`, exactly, in 256 bits.
    pub fn compare(self, o: Q) -> std::cmp::Ordering {
        wide(self.n, o.d).cmp(&wide(o.n, self.d))
    }

    pub fn min(self, o: Q) -> Q {
        if self.compare(o).is_le() { self } else { o }
    }

    pub fn max(self, o: Q) -> Q {
        if self.compare(o).is_ge() { self } else { o }
    }
}

impl std::fmt::Display for Q {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}

/// An exact probability: a u128 fraction where it fits, an arbitrary-precision one (num-rational,
/// pure Rust) where it does not (2026-12-19: the spike measured u128 overflowing past about 38
/// digits). Never rounded either way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exact {
    Small(Q),
    Big(BigRational),
}

impl Exact {
    fn big(&self) -> BigRational {
        match self {
            Exact::Small(q) => BigRational::new(BigInt::from(q.n), BigInt::from(q.d)),
            Exact::Big(b) => b.clone(),
        }
    }

    /// Against another exact value.
    pub fn compare(&self, o: &Exact) -> std::cmp::Ordering {
        match (self, o) {
            (Exact::Small(a), Exact::Small(b)) => a.compare(*b),
            _ => self.big().cmp(&o.big()),
        }
    }

    /// Against a u128 fraction (a claim's bound).
    pub fn compare_q(&self, q: Q) -> std::cmp::Ordering {
        self.compare(&Exact::Small(q))
    }

    pub fn min(self, o: Exact) -> Exact {
        if self.compare(&o).is_le() { self } else { o }
    }

    pub fn max(self, o: Exact) -> Exact {
        if self.compare(&o).is_ge() { self } else { o }
    }

    /// This value divided by `q` (`q` not zero), exactly.
    pub fn over(&self, q: Q) -> Exact {
        if let Exact::Small(a) = self {
            if let (Some(n), Some(d)) = (a.n.checked_mul(q.d), a.d.checked_mul(q.n)) {
                if let Ok(r) = Q::new(n, d) {
                    return Exact::Small(r);
                }
            }
        }
        Exact::Big(self.big() / BigRational::new(BigInt::from(q.n), BigInt::from(q.d)))
    }
}

impl std::fmt::Display for Exact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Exact::Small(q) => write!(f, "{q}"),
            Exact::Big(b) => {
                if b.denom() == &BigInt::from(1) {
                    write!(f, "{}", b.numer())
                } else {
                    write!(f, "{}/{}", b.numer(), b.denom())
                }
            }
        }
    }
}

/// The least and greatest probability over schedulers, in one exploration, and the probability
/// under a uniformly random scheduler (each action enabled in a state equally likely: an
/// assumption, stated wherever the figure is shown; decided 2026-12-19, T7).
#[derive(Clone, Debug)]
pub struct Range {
    pub min: Exact,
    pub max: Exact,
    pub uniform: Uniform,
}

/// The figure under a uniformly random scheduler: exact where u128 fractions hold it, otherwise
/// in floating point with a bound on its error. It is a typical figure, labelled an assumption,
/// and never decides a verdict, so it need not cost what the exact worst and best cost (decided
/// 2026-12-19 with the team lead: the exact big-number pass made large odds five times slower).
#[derive(Clone, Debug)]
pub enum Uniform {
    Exact(Exact),
    Float { value: f64, error: f64 },
}

impl Uniform {
    fn as_f64(&self) -> f64 {
        match self {
            Uniform::Exact(e) => {
                use num_traits::ToPrimitive;
                e_big(e).to_f64().unwrap_or(f64::NAN)
            }
            Uniform::Float { value, .. } => *value,
        }
    }

    fn compare(&self, o: &Uniform) -> std::cmp::Ordering {
        match (self, o) {
            (Uniform::Exact(a), Uniform::Exact(b)) => a.compare(b),
            _ => self.as_f64().partial_cmp(&o.as_f64()).unwrap_or(std::cmp::Ordering::Equal),
        }
    }

    pub fn min(self, o: Uniform) -> Uniform {
        if o.compare(&self).is_lt() { o } else { self }
    }

    pub fn max(self, o: Uniform) -> Uniform {
        if o.compare(&self).is_gt() { o } else { self }
    }

    pub fn same(&self, o: &Uniform) -> bool {
        self.compare(o).is_eq()
    }
}

fn e_big(e: &Exact) -> BigRational {
    match e {
        Exact::Small(q) => BigRational::new(BigInt::from(q.n), BigInt::from(q.d)),
        Exact::Big(b) => b.clone(),
    }
}

impl std::fmt::Display for Uniform {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Uniform::Exact(e) => write!(f, "{e}"),
            Uniform::Float { value, error } => write!(f, "about {} (in floating point, error under {error:.0e})", short_float(*value)),
        }
    }
}

/// The uniform scheduler's figure in floating point, where u128 fractions overflow, with a bound
/// on its error: every value lies in [0, 1], and each state's sum over its `t` successors adds at
/// most `t + 2` roundings of relative size 2^-52 to the error it inherits, so after `steps` steps
/// the error is at most `steps * (T + 2) * 2^-52`, `T` the most successors any state has.
fn induce_float(at: &[bool], depth: &[u32], actions: &[Vec<Action>], steps: u32) -> Uniform {
    let n = at.len();
    let mut un: Vec<f64> = at.iter().map(|&b| if b { 1.0 } else { 0.0 }).collect();
    let mut most = 0usize;
    for k in 1..=steps {
        let mut un2 = un.clone();
        for s in 0..n {
            if at[s] || depth[s] + k > steps || actions[s].is_empty() {
                continue;
            }
            let share = 1.0 / actions[s].len() as f64;
            let mut u = 0.0;
            let mut terms = 0;
            for a in &actions[s] {
                for (to, w) in a {
                    u += share * (w.n as f64 / w.d as f64) * un[*to as usize];
                    terms += 1;
                }
            }
            most = most.max(terms);
            un2[s] = u;
        }
        un = un2;
    }
    Uniform::Float { value: un[0], error: (steps as f64) * (most as f64 + 2.0) * f64::EPSILON }
}

/// A number the backward induction runs on: u128 fractions (an error on overflow) or big ones.
trait Num: Clone {
    fn zero() -> Self;
    fn one() -> Self;
    fn of(q: Q) -> Self;
    fn add(&self, o: &Self) -> R<Self>;
    fn mul(&self, o: &Self) -> R<Self>;
    fn less(&self, o: &Self) -> bool;
    fn exact(self) -> Exact;
}

impl Num for Q {
    fn zero() -> Self {
        Q::ZERO
    }
    fn one() -> Self {
        Q::ONE
    }
    fn of(q: Q) -> Self {
        q
    }
    fn add(&self, o: &Self) -> R<Self> {
        self.plus(*o)
    }
    fn mul(&self, o: &Self) -> R<Self> {
        self.times(*o)
    }
    fn less(&self, o: &Self) -> bool {
        self.compare(*o).is_lt()
    }
    fn exact(self) -> Exact {
        Exact::Small(self)
    }
}

impl Num for BigRational {
    fn zero() -> Self {
        BigRational::from_integer(BigInt::from(0))
    }
    fn one() -> Self {
        BigRational::from_integer(BigInt::from(1))
    }
    fn of(q: Q) -> Self {
        BigRational::new(BigInt::from(q.n), BigInt::from(q.d))
    }
    fn add(&self, o: &Self) -> R<Self> {
        Ok(self + o)
    }
    fn mul(&self, o: &Self) -> R<Self> {
        Ok(self * o)
    }
    fn less(&self, o: &Self) -> bool {
        self < o
    }
    fn exact(self) -> Exact {
        // Back to u128 where the value fits (most do), so equal values print and compare alike.
        use num_traits::ToPrimitive;
        match (self.numer().to_u128(), self.denom().to_u128()) {
            (Some(n), Some(d)) => Q::new(n, d).map(Exact::Small).unwrap_or(Exact::Big(self)),
            _ => Exact::Big(self),
        }
    }
}

/// The backward induction in whole numbers, where u128 fractions overflow: every weight is
/// written over one common denominator `D` (the least common multiple of the weights'), so the
/// values with `k` steps left are whole numbers over `D^k` and each step is a sum of products,
/// with no greatest common divisor computed until the end. Exact, and much cheaper than
/// arbitrary-precision fractions, which reduce at every addition (2026-12-19: 55 s against the
/// whole numbers' few seconds on 42 258 states at odds of 1/1000).
fn induce_scaled(at: &[bool], depth: &[u32], actions: &[Vec<Action>], steps: u32, uniform: bool) -> (Exact, Exact, Exact) {
    let mut d = BigInt::from(1);
    for acts in actions {
        for a in acts {
            for (_, q) in a {
                let qd = BigInt::from(q.d);
                let g = num_integer::Integer::gcd(&d, &qd);
                d = &d / &g * qd;
            }
        }
    }
    let scaled: Vec<Vec<Vec<(u32, BigInt)>>> = actions
        .iter()
        .map(|acts| acts.iter().map(|a| a.iter().map(|(t, q)| (*t, BigInt::from(q.n) * (&d / BigInt::from(q.d)))).collect()).collect())
        .collect();
    let n = at.len();
    let one = BigInt::from(1);
    let zero = BigInt::from(0);
    let mut lo: Vec<BigInt> = at.iter().map(|&b| if b { one.clone() } else { zero.clone() }).collect();
    let mut hi = lo.clone();
    let mut un = lo.clone();
    // The uniform scheduler weighs each of a state's `m` actions `1/m`: over `L`, the least common
    // multiple of every state's count, that is the whole number `L/m`.
    let mut l = BigInt::from(1);
    for acts in actions {
        if !acts.is_empty() {
            let m = BigInt::from(acts.len());
            let g = num_integer::Integer::gcd(&l, &m);
            l = &l / &g * m;
        }
    }
    let dl = &d * &l;
    // The denominators of the values so far: D^k, and (D L)^k for the uniform figure.
    let mut den = one.clone();
    let mut den_u = one.clone();
    for k in 1..=steps {
        // One pass computes either the least and greatest or the uniform figure, never both.
        let (mut lo2, mut hi2, mut un2): (Vec<BigInt>, Vec<BigInt>, Vec<BigInt>) = if uniform {
            (Vec::new(), Vec::new(), un.iter().map(|x| x * &dl).collect())
        } else {
            (lo.iter().map(|x| x * &d).collect(), hi.iter().map(|x| x * &d).collect(), Vec::new())
        };
        for s in 0..n {
            if at[s] || depth[s] + k > steps {
                continue;
            }
            let acts = &scaled[s];
            if acts.is_empty() {
                continue;
            }
            if uniform {
                let share = &l / BigInt::from(acts.len());
                let mut u = zero.clone();
                for a in acts {
                    for (to, w) in a {
                        u += &share * w * &un[*to as usize];
                    }
                }
                un2[s] = u;
                continue;
            }
            let mut best: Option<(BigInt, BigInt)> = None;
            for a in acts {
                let (mut lw, mut h) = (zero.clone(), zero.clone());
                for (to, w) in a {
                    lw += w * &lo[*to as usize];
                    h += w * &hi[*to as usize];
                }
                best = Some(match best {
                    None => (lw, h),
                    Some((bl, bh)) => (if lw < bl { lw } else { bl }, if bh < h { h } else { bh }),
                });
            }
            let (lw, h) = best.unwrap();
            lo2[s] = lw;
            hi2[s] = h;
        }
        if uniform {
            un = un2;
            den_u *= &dl;
        } else {
            lo = lo2;
            hi = hi2;
            den *= &d;
        }
    }
    let exact = |x: &BigInt, den: &BigInt| Num::exact(BigRational::new(x.clone(), den.clone()));
    (exact(&lo[0], &den), exact(&hi[0], &den), exact(&un[0], &den_u))
}

/// Backward induction over `steps` steps from the states where the event holds: the least and
/// greatest probability, over schedulers, of reaching one from the start.
fn induce<N: Num>(at: &[bool], depth: &[u32], actions: &[Vec<Action>], steps: u32, uniform: bool) -> R<(Exact, Exact, Exact)> {
    let n = at.len();
    let w: Vec<Vec<Vec<(u32, N)>>> = actions.iter().map(|acts| acts.iter().map(|a| a.iter().map(|(t, q)| (*t, N::of(*q))).collect()).collect()).collect();
    let mut lo: Vec<N> = at.iter().map(|&b| if b { N::one() } else { N::zero() }).collect();
    let mut hi = lo.clone();
    let mut un = lo.clone();
    for k in 1..=steps {
        // One pass computes either the least and greatest or the uniform figure, never both.
        let (mut lo2, mut hi2, mut un2) = if uniform { (Vec::new(), Vec::new(), un.clone()) } else { (lo.clone(), hi.clone(), Vec::new()) };
        for s in 0..n {
            if at[s] || depth[s] + k > steps {
                continue;
            }
            let acts = &w[s];
            if acts.is_empty() {
                continue;
            }
            if uniform {
                let share = N::of(Q::new(1, acts.len() as u128)?);
                let mut u = N::zero();
                for a in acts {
                    for (to, wt) in a {
                        u = u.add(&share.mul(&wt.mul(&un[*to as usize])?)?)?;
                    }
                }
                un2[s] = u;
                continue;
            }
            let mut best: Option<(N, N)> = None;
            for a in acts {
                let (mut l, mut h) = (N::zero(), N::zero());
                for (to, wt) in a {
                    l = l.add(&wt.mul(&lo[*to as usize])?)?;
                    h = h.add(&wt.mul(&hi[*to as usize])?)?;
                }
                best = Some(match best {
                    None => (l, h),
                    Some((bl, bh)) => (if l.less(&bl) { l } else { bl }, if bh.less(&h) { h } else { bh }),
                });
            }
            let (l, h) = best.unwrap();
            lo2[s] = l;
            hi2[s] = h;
        }
        if uniform {
            un = un2;
        } else {
            lo = lo2;
            hi = hi2;
        }
    }
    Ok((lo[0].clone().exact(), hi[0].clone().exact(), un[0].clone().exact()))
}

/// One action in a state: the successors and their weights.
type Action = Vec<(u32, Q)>;

/// An action being collected: who takes it and with which arguments, the first step, and the
/// successors.
type Group = ((String, Vec<Data>), (usize, Action));

/// The weight of a draw: `Drawn w`, with `w` a `Rat.make n d`.
fn weight(mach: &mut Machine, w: &V) -> R<Q> {
    match mach.to_data_untyped(w)? {
        Data::Ctor(_, f) => match f.as_slice() {
            [Data::Nat(n), Data::Nat(d)] => Q::new(*n as u128, *d as u128),
            _ => Err("a weight that is not a fraction of two numbers".into()),
        },
        _ => Err("a weight that is not a fraction".into()),
    }
}

/// Compute, for each probability claim of the model, the range over schedulers of the
/// probability of reaching its event within `steps` steps, in one exploration (one instance,
/// one choice of settings). Also the number of states.
#[allow(clippy::too_many_arguments)]
pub fn compute(m: &Model, mach: &mut Machine, codec: &mut Codec, cfg: &V, steps: u32, cap: usize, deadline: std::time::Instant) -> R<(Vec<Range>, usize)> {
    let step_choices: Vec<Vec<Choice>> = m
        .steps
        .iter()
        .map(|s| crate::explore::choices(mach, &m.prog.type_code(s.ctor).unwrap(), s.n_params + s.n_hidden, s.n_params, cfg))
        .collect::<R<_>>()?;
    let drawn = m.prog.id("Drawn");
    let start_v = mach.named(&format!("{}.start", m.component));
    let start = codec.encode(mach, &start_v, None)?;
    let mut rows: Vec<Row> = vec![start.clone()];
    let mut depth: Vec<u32> = vec![0];
    let mut actions: Vec<Vec<Action>> = vec![Vec::new()];
    let mut index: FxHashMap<Row, u32> = FxHashMap::default();
    index.insert(start, 0);
    let mut queue: VecDeque<u32> = VecDeque::from([0]);
    while let Some(id) = queue.pop_front() {
        if depth[id as usize] >= steps {
            continue;
        }
        if id % 16 == 0 && std::time::Instant::now() > deadline {
            return Err("the time budget stopped the building of the states for the probabilities".into());
        }
        let row = rows[id as usize].clone();
        let (sv, fields) = codec.decode(&row);
        // One action: a component's action (whichever arm of it fires) or a step, with every
        // argument but the drawn values; hidden choices are not part of it, so a step choosing
        // freely besides its draws weighs more than one and is reported, never averaged.
        let mut groups: Vec<Group> = Vec::new();
        for (si, step) in m.steps.iter().enumerate() {
            'choice: for c in &step_choices[si] {
                // The guard, condition by condition, reading the weight of each draw.
                let mut t = mach.inst(&c.rest, sv.clone());
                let mut w = Q::ONE;
                for h in 0..step.n_hyps {
                    let V::Pi(dom, clo) = t else { return Err("a step with fewer guard conditions than expected".into()) };
                    let is_draw = step.draws.contains(&h);
                    if is_draw {
                        let V::Head(k, sp) = &*dom else { return Err(format!("`{}`: a draw whose weight cannot be read", step.signature)) };
                        if Some(*k) != drawn || sp.len() != 1 {
                            return Err(format!("`{}`: a draw whose weight cannot be read", step.signature));
                        }
                        let wq = weight(mach, &sp[0]).map_err(|e| format!("`{}`: {e}", step.signature))?;
                        if wq.n == 0 {
                            continue 'choice;
                        }
                        w = w.times(wq)?;
                    } else if !mach.decide(&dom).map_err(|e| format!("cannot run `{}`: {e}", step.signature))? {
                        continue 'choice;
                    }
                    t = mach.inst(&clo, V::Proof);
                }
                let V::Head(_, sp) = &t else { return Err("a step whose result is not a transition".into()) };
                let post = sp[3].clone();
                let next = codec.encode(mach, &post, Some((&row, &fields)))?;
                let to = match index.get(&next) {
                    Some(&t) => t,
                    None => {
                        if rows.len() >= cap {
                            return Err(format!("the memory budget ({cap} states of this width) stopped the building of the states for the probabilities"));
                        }
                        let t = rows.len() as u32;
                        rows.push(next.clone());
                        depth.push(depth[id as usize] + 1);
                        actions.push(Vec::new());
                        index.insert(next, t);
                        queue.push_back(t);
                        t
                    }
                };
                let who = match &step.owner {
                    Some((o, a)) => format!("{o}.{a}"),
                    None => format!("#{si}"),
                };
                let params = c.params_data.clone()?;
                let kept: Vec<Data> = params.into_iter().enumerate().filter(|(i, _)| !step.draw_params.contains(i)).map(|(_, d)| d).collect();
                let key = (who, kept);
                match groups.iter_mut().find(|(k, _)| *k == key) {
                    Some((_, (_, a))) => a.push((to, w)),
                    None => groups.push((key, (si, vec![(to, w)]))),
                }
            }
        }
        for (_, (si, a)) in &groups {
            let mut total = Q::ZERO;
            for (_, w) in a {
                total = total.plus(*w)?;
            }
            if total != Q::ONE {
                return Err(format!(
                    "the draws of `{}` weigh {total} in all, not one: a distribution it draws from is not proper (`uniform` of an empty list, or `bernoulli` of more than one)",
                    m.steps[*si].signature
                ));
            }
        }
        actions[id as usize] = groups.into_iter().map(|(_, (_, a))| a).collect();
    }
    // The event of each claim, in each state.
    let n = rows.len();
    let mut out = Vec::new();
    for pm in &m.probs {
        let f = mach.constant(m.claims[pm.event].cid);
        let ev = mach.apply(f, cfg.clone());
        let mut at = Vec::with_capacity(n);
        for row in &rows {
            let (sv, _) = codec.decode(row);
            let p = mach.apply(ev.clone(), sv);
            at.push(mach.decide(&p).map_err(|e| format!("cannot evaluate `{}`: {e}", pm.name))?);
        }
        // Backward induction: the value with k steps left, from k = 0 up; in u128 fractions,
        // again in big ones where a value outgrows them (never rounded).
        // The least and greatest, then the uniform scheduler's figure, each in u128 fractions
        // first: the uniform figure's denominators grow faster, so one overflowing must not send
        // the other to big numbers too.
        let (min, max, _) = match induce::<Q>(&at, &depth, &actions, steps, false) {
            Err(e) if e == TOO_BIG => induce_scaled(&at, &depth, &actions, steps, false),
            r => r?,
        };
        // The uniform scheduler's figure in floating point, its error stated: a typical figure,
        // never a verdict, so it need not cost what the exact pass does (an exact u128 pass first
        // cost a third more on small odds; 2026-12-19).
        let uniform = induce_float(&at, &depth, &actions, steps);
        out.push(Range { min, max, uniform });
    }
    Ok((out, n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions_are_exact() {
        let third = Q::new(1, 3).unwrap();
        assert_eq!(third.plus(third).unwrap().plus(third).unwrap(), Q::ONE);
        assert_eq!(Q::new(2, 36).unwrap(), Q::new(1, 18).unwrap());
        assert_eq!(Q::new(2, 36).unwrap().times(Q::new(2, 36).unwrap()).unwrap(), Q::new(1, 324).unwrap());
        assert!(Q::new(1, 0).is_err());
    }

    #[test]
    fn comparison_needs_no_rounding_past_128_bits() {
        // Two fractions whose cross products overflow 128 bits and differ in the last place.
        let big = u128::MAX / 3;
        let a = Q { n: big, d: big - 1 };
        let b = Q { n: big + 1, d: big };
        // big/(big-1) > (big+1)/big, since big^2 > big^2 - 1.
        assert_eq!(a.compare(b), std::cmp::Ordering::Greater);
        assert_eq!(b.compare(a), std::cmp::Ordering::Less);
        assert_eq!(a.compare(a), std::cmp::Ordering::Equal);
        assert_eq!(wide(u128::MAX, u128::MAX), (u128::MAX - 1, 1));
    }
}

/// A probability in floating point, as people read one: six significant digits, in plain form
/// where that is short (`0.416667`), else in exponent form (`2.96012e-4`).
fn short_float(v: f64) -> String {
    if v == 0.0 || (1e-3..1e6).contains(&v.abs()) {
        let s = format!("{v:.6}");
        s.trim_end_matches('0').trim_end_matches('.').to_string()
    } else {
        format!("{v:.5e}")
    }
}
