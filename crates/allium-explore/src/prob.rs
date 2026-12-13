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

/// The least and greatest probability over schedulers, in one exploration.
#[derive(Clone, Copy, Debug)]
pub struct Range {
    pub min: Q,
    pub max: Q,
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
        if id % 1024 == 0 && std::time::Instant::now() > deadline {
            return Err("the time cap was hit while building the states for the probabilities".into());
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
                            return Err(format!("the state cap ({cap}) was hit while building the states for the probabilities"));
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
        // Backward induction: the value with k steps left, from k = 0 up.
        let mut lo: Vec<Q> = at.iter().map(|&b| if b { Q::ONE } else { Q::ZERO }).collect();
        let mut hi = lo.clone();
        for k in 1..=steps {
            let mut lo2 = lo.clone();
            let mut hi2 = hi.clone();
            for s in 0..n {
                if at[s] || depth[s] + k > steps {
                    continue;
                }
                let acts = &actions[s];
                if acts.is_empty() {
                    continue;
                }
                let mut best: Option<(Q, Q)> = None;
                for a in acts {
                    let (mut l, mut h) = (Q::ZERO, Q::ZERO);
                    for (to, w) in a {
                        l = l.plus(w.times(lo[*to as usize])?)?;
                        h = h.plus(w.times(hi[*to as usize])?)?;
                    }
                    best = Some(match best {
                        None => (l, h),
                        Some((bl, bh)) => (bl.min(l), bh.max(h)),
                    });
                }
                let (l, h) = best.unwrap();
                lo2[s] = l;
                hi2[s] = h;
            }
            lo = lo2;
            hi = hi2;
        }
        out.push(Range { min: lo[0], max: hi[0] });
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
