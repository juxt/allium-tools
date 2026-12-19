//! Claims decided by computation in the kernel (2026-12-13): a claim that does not depend on the
//! state (it speaks of the program's own choices, `every ch : Alphanumeric. probability(character,
//! ch) = 1 / 36`) is true or false once and for all. Where every part of it computes (numbers,
//! fractions, a finite distribution, a quantifier over an enumeration), this module builds a proof
//! of it or of its negation, and the kernel checks that proof as a declaration of its own. The
//! verdict is a proof either way, and states what it rests on: the axioms the kernel finds behind
//! the declaration (none, for a probability over an enumeration).
//!
//! The proof follows the claim's shape: `True` by its constructor; an equation between two
//! numbers by reflexivity where they compute to the same numeral, and by `Nat.ne-of-lt` (or `gt`)
//! where they do not (the comparison itself computes to `True`); `and`, `or` and `implies` by their
//! parts; `every x : T.` over an enumeration by cases (`T.rec`), refuted by the first case that
//! fails, which is the witness. Anything else is not decided here, and nothing is claimed.

use crate::core::{self, Ex, E};
use crate::Elaborated;
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;

/// What computing a claim gave.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Computed {
    /// Proved: the kernel checked a proof of the claim.
    Proved,
    /// Refuted: the kernel checked a proof of its negation; the values that refute it, in
    /// order of the quantifiers (`ch = q`).
    Refuted { at: Vec<String> },
}

/// A claim decided by computation, with the declaration the kernel checked.
#[derive(Clone, Debug)]
pub struct ComputedVerdict {
    pub claim: String,
    pub outcome: Computed,
    /// The kernel declaration holding the proof (`each-character-equally-likely.$refuted`).
    pub declaration: String,
    /// The axioms the kernel finds the declaration depends on.
    pub axioms: Vec<String>,
    /// What the declaration rests on that the kernel took without checking, each with why.
    pub trusted: Vec<(String, allium_kernel::TrustedAdmission)>,
}

/// A proof of the goal, or of its negation with the witnesses that refute it.
enum Decided {
    Yes(Ex),
    No(Ex, Vec<String>),
}

impl Elaborated {
    /// Decide by computation each claim that mentions neither the state nor the settings, and
    /// have the kernel check each proof. Claims that do not compute are left out.
    pub fn compute_claims(&mut self) -> Vec<ComputedVerdict> {
        let mut out = Vec::new();
        let claims: Vec<(String, Ex, u32, u32)> = self
            .claims
            .iter()
            .filter(|c| c.role == crate::ClaimRole::Guarantee && c.assuming.is_empty() && c.after.is_none())
            .map(|c| (c.name.clone(), c.body.clone(), c.cfg, c.s))
            .collect();
        for (name, body, cfg, s) in claims {
            let body = self.core.zonk(&body);
            if !closed(&body) {
                let _ = (cfg, s);
                continue;
            }
            let mut budget = 200_000u32;
            let Some(d) = decide(&mut self.core, &body, &mut budget) else { continue };
            let (decl, ty, value, outcome) = match d {
                Decided::Yes(p) => (format!("{name}.$computed"), body.clone(), p, Computed::Proved),
                Decided::No(r, at) => (format!("{name}.$refuted"), core::app(core::cnst("Not"), body.clone()), r, Computed::Refuted { at }),
            };
            let (kty, kvalue) = (self.core.to_kernel(&ty), self.core.to_kernel(&value));
            let added = allium_prover::gate::gate(&mut self.core.env, &decl, kty.clone(), kvalue.clone());
            self.record_declaration(&decl, &kty, &kvalue, added.is_ok());
            match added {
                Ok(proved) => {
                    let axioms = proved.rests_on(&self.core.env).map(|v| v.iter().map(|n| n.to_string()).collect()).unwrap_or_default();
                    let trusted = proved.trusted(&self.core.env).map(|v| v.into_iter().map(|(n, by)| (n.to_string(), by)).collect()).unwrap_or_default();
                    out.push(ComputedVerdict { claim: name, outcome, declaration: proved.decl().to_string(), axioms, trusted });
                }
                Err(r) => self.internal.push(format!("engine bug: {}: the kernel rejected a proof by computation: {}", r.decl, r.kernel)),
            }
        }
        out
    }
}

/// No locals and no metavariables: a statement about nothing that changes.
fn closed(e: &Ex) -> bool {
    fn walk(e: &Ex, bound: &mut Vec<u32>) -> bool {
        match &**e {
            E::Local(x) => bound.contains(x),
            E::BVar(_) => true,
            E::Meta(_) => false,
            E::App(f, a) => walk(f, bound) && walk(a, bound),
            E::Lam(_, t, b) | E::Pi(_, t, b) => {
                if !walk(t, bound) {
                    return false;
                }
                walk(b, bound)
            }
            _ => true,
        }
    }
    walk(e, &mut Vec::new())
}

fn numeral(core: &mut core::Core, e: &Ex) -> Option<allium_kernel::Natural> {
    match &*core.normalise(e) {
        E::Nat(n) => Some(n.clone()),
        E::Const(c, _) if c.as_str() == "Nat.zero" => Some(allium_kernel::Natural::ZERO),
        _ => None,
    }
}

/// The constructors of an enumeration (an inductive type with no parameters whose constructors
/// carry nothing), if `ty` is one.
fn enumeration(core: &mut core::Core, ty: &Ex) -> Option<(String, Vec<Name>)> {
    let w = core.whnf(ty);
    let t = core::const_name(&w)?.to_string();
    let Some(ConstantKind::Inductive(iv)) = core.env.get(&Name::new(&t)).map(|c| c.kind.clone()) else { return None };
    if iv.nparams != 0 || iv.nindices != 0 {
        return None;
    }
    for c in &iv.ctors {
        match core.env.get(c).map(|k| k.kind.clone()) {
            Some(ConstantKind::Constructor { nfields: 0, .. }) => {}
            _ => return None,
        }
    }
    Some((t, iv.ctors.clone()))
}

fn decide(core: &mut core::Core, goal: &Ex, budget: &mut u32) -> Option<Decided> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    let w = core.whnf(goal);
    let (head, args) = core::spine(&w);
    let c = |n: &str| core::cnst(n);
    match (core::const_name(&head), args.as_slice()) {
        (Some("True"), []) => return Some(Decided::Yes(c("True.intro"))),
        (Some("False"), []) => {
            let h = core.fresh_local("h", c("False"));
            return Some(Decided::No(core.lam(h, core::local(h)), Vec::new()));
        }
        (Some("Eq"), [a, x, y]) => {
            let at = core.whnf(a);
            if core::const_name(&at) == Some("Nat") {
                let (m, n) = (numeral(core, x)?, numeral(core, y)?);
                if m == n {
                    return Some(Decided::Yes(core::apps(c("Eq.refl"), [c("Nat"), x.clone()])));
                }
                let lemma = if m < n { "Nat.ne-of-lt" } else { "Nat.ne-of-gt" };
                return Some(Decided::No(core::apps(c(lemma), [x.clone(), y.clone(), c("True.intro")]), Vec::new()));
            }
            let (nx, ny) = (core.normalise(x), core.normalise(y));
            if nx == ny {
                return Some(Decided::Yes(core::apps(c("Eq.refl"), [a.clone(), x.clone()])));
            }
            return None;
        }
        (Some("And"), [a, b]) => {
            let (da, db) = (decide(core, a, budget)?, decide(core, b, budget)?);
            return Some(match (da, db) {
                (Decided::Yes(pa), Decided::Yes(pb)) => Decided::Yes(core::apps(c("And.intro"), [a.clone(), b.clone(), pa, pb])),
                (Decided::No(ra, at), _) => {
                    let h = core.fresh_local("h", w.clone());
                    Decided::No(core.lam(h, core::app(ra, core::apps(c("And.left"), [a.clone(), b.clone(), core::local(h)]))), at)
                }
                (_, Decided::No(rb, at)) => {
                    let h = core.fresh_local("h", w.clone());
                    Decided::No(core.lam(h, core::app(rb, core::apps(c("And.right"), [a.clone(), b.clone(), core::local(h)]))), at)
                }
            });
        }
        (Some("Or"), [a, b]) => {
            let da = decide(core, a, budget)?;
            if let Decided::Yes(pa) = da {
                return Some(Decided::Yes(core::apps(c("Or.inl"), [a.clone(), b.clone(), pa])));
            }
            let db = decide(core, b, budget)?;
            return Some(match (da, db) {
                (_, Decided::Yes(pb)) => Decided::Yes(core::apps(c("Or.inr"), [a.clone(), b.clone(), pb])),
                (Decided::No(ra, mut at), Decided::No(rb, at2)) => {
                    at.extend(at2);
                    let h = core.fresh_local("h", w.clone());
                    Decided::No(core.lam(h, core::apps(c("Or.elim"), [a.clone(), b.clone(), c("False"), core::local(h), ra, rb])), at)
                }
                _ => unreachable!(),
            });
        }
        _ => {}
    }
    let E::Pi(x, dom, body) = &*w else { return None };
    if core.is_prop(dom) {
        // An implication.
        match decide(core, dom, budget)? {
            Decided::No(rd, _) => {
                // A false premise: from it, anything.
                let h = core.fresh_local("h", dom.clone());
                let concl = core::instantiate(x, body, &core::local(h));
                Some(Decided::Yes(core.lam(h, core::apps(c("impossible"), [concl, core::app(rd, core::local(h))]))))
            }
            Decided::Yes(pd) => {
                let concl = core::instantiate(x, body, &pd);
                match decide(core, &concl, budget)? {
                    Decided::Yes(pb) => {
                        let h = core.fresh_local("h", dom.clone());
                        Some(Decided::Yes(core.lam(h, pb)))
                    }
                    Decided::No(rb, at) => {
                        let f = core.fresh_local("f", w.clone());
                        Some(Decided::No(core.lam(f, core::app(rb, core::app(core::local(f), pd))), at))
                    }
                }
            }
        }
    } else {
        // `every x : T.` over an enumeration: by cases.
        let (t, ctors) = enumeration(core, dom)?;
        let mut proofs = Vec::new();
        for k in &ctors {
            let v = core::cnst(k.as_str());
            let case = core::instantiate(x, body, &v);
            match decide(core, &case, budget)? {
                Decided::Yes(p) => proofs.push(p),
                Decided::No(r, mut at) => {
                    let shown = k.as_str().rsplit('.').next().unwrap_or(k.as_str()).to_string();
                    let bound = core.binder_name_raw(x);
                    at.insert(0, format!("{bound} = {shown}"));
                    let f = core.fresh_local("f", w.clone());
                    return Some(Decided::No(core.lam(f, core::app(r, core::app(core::local(f), v))), at));
                }
            }
        }
        let name = core.binder_name_raw(x);
        let y = core.fresh_local(&name, dom.clone());
        let (ym, motive_body) = core.open(x, dom, body);
        let motive = core.lam(ym, motive_body);
        let mut args = vec![motive];
        args.extend(proofs);
        args.push(core::local(y));
        let rec = core::apps(core::cnst_l(&format!("{t}.rec"), 0), args);
        Some(Decided::Yes(core.lam(y, rec)))
    }
}
