//! A small proof search for bookkeeping obligations.
//!
//! Most obligations a spec generates carry no argument: an action that does not touch the
//! state a guarantee reads preserves it by computation, an action whose guard contradicts the
//! settings cannot fire, and an initial state with nothing recorded satisfies the guarantees
//! trivially. This search finds those proofs. It is outside the trusted base: every term it
//! produces is checked by the kernel.
//!
//! Moves, bounded in depth and in the number of goals tried ([`SEARCH_STEPS`]): assumption (up to computation), introduction of every-value
//! statements and implications, splitting conjunctions in goals and hypotheses, either side of
//! a disjunction, reflexivity, cases on a disjunctive hypothesis, applying an implication
//! whose conclusion matches, and contradiction (a false hypothesis, or a hypothesis equating
//! two different alternatives of a choice).

use crate::core::{self, Core, Ex, E};
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;
use std::rc::Rc;

/// How many goals one proof search tries before it leaves the obligation open. The payment
/// intake's bookkeeping obligations need a few hundred at most; obligations over a log's
/// contents unfold into long chains of cases that no small search closes.
pub const SEARCH_STEPS: u64 = 1_000;

#[derive(Clone)]
struct Hyp {
    proof: Ex,
    ty: Ex,
    /// Already split by cases (so it is not split again).
    used: bool,
}

impl Core {
    /// Try to prove `goal`. The result, if any, still goes to the kernel. The search gives up
    /// after [`SEARCH_STEPS`] goals: past that, an obligation is left open, never guessed.
    pub fn auto(&mut self, goal: &Ex, depth: u32) -> Option<Ex> {
        let mut hyps = Vec::new();
        self.search_steps = SEARCH_STEPS;
        self.search(&mut hyps, goal, depth)
    }

    fn push_hyp(&mut self, hyps: &mut Vec<Hyp>, proof: Ex, ty: Ex) {
        let w = self.whnf(&ty);
        hyps.push(Hyp {
            proof: proof.clone(),
            ty,
            used: false,
        });
        let (head, args) = core::spine(&w);
        if core::const_name(&head) == Some("And") && args.len() == 2 {
            let (a, b) = (args[0].clone(), args[1].clone());
            let l = core::apps(core::cnst("And.left"), [a.clone(), b.clone(), proof.clone()]);
            let r = core::apps(core::cnst("And.right"), [a.clone(), b.clone(), proof]);
            self.push_hyp(hyps, l, a);
            self.push_hyp(hyps, r, b);
        }
    }

    fn search(&mut self, hyps: &mut Vec<Hyp>, goal: &Ex, depth: u32) -> Option<Ex> {
        if depth == 0 || self.search_steps == 0 {
            return None;
        }
        self.search_steps -= 1;
        for h in hyps.iter().rev() {
            if self.defeq(&h.ty, goal) {
                return Some(h.proof.clone());
            }
        }
        let g = self.whnf(goal);
        if let E::Pi(x, dom, cod) = &*g {
            let name = self.local_info(*x).name.clone();
            let id = self.fresh_local(&name, dom.clone());
            let mark = hyps.len();
            if self.is_prop(dom) {
                self.push_hyp(hyps, core::local(id), dom.clone());
            }
            let body_goal = self.subst(cod, *x, &core::local(id));
            let r = self.search(hyps, &body_goal, depth);
            hyps.truncate(mark);
            return r.map(|b| self.lam(id, b));
        }
        let (head, args) = core::spine(&g);
        match (core::const_name(&head), args.len()) {
            (Some("True"), 0) => return Some(core::cnst("True.intro")),
            (Some("And"), 2) => {
                let pa = self.search(hyps, &args[0], depth - 1)?;
                let pb = self.search(hyps, &args[1], depth - 1)?;
                return Some(core::apps(
                    core::cnst("And.intro"),
                    [args[0].clone(), args[1].clone(), pa, pb],
                ));
            }
            (Some("Eq"), 3) if self.defeq(&args[1], &args[2]) => {
                return Some(core::apps(
                    core::cnst("Eq.refl"),
                    [args[0].clone(), args[1].clone()],
                ));
            }
            (Some("Or"), 2) => {
                if let Some(pa) = self.search(hyps, &args[0], depth - 1) {
                    return Some(core::apps(
                        core::cnst("Or.inl"),
                        [args[0].clone(), args[1].clone(), pa],
                    ));
                }
                if let Some(pb) = self.search(hyps, &args[1], depth - 1) {
                    return Some(core::apps(
                        core::cnst("Or.inr"),
                        [args[0].clone(), args[1].clone(), pb],
                    ));
                }
            }
            _ => {}
        }
        // Contradictions among the hypotheses.
        for i in (0..hyps.len()).rev() {
            if let Some(f) = self.contradiction(&hyps[i]) {
                return Some(core::apps(core::cnst("impossible"), [goal.clone(), f]));
            }
        }
        // Apply an implication whose conclusion is the goal (or false).
        for i in (0..hyps.len()).rev() {
            let h = hyps[i].clone();
            let w = self.whnf(&h.ty);
            if let E::Pi(x, dom, cod) = &*w {
                if cod.as_ref() != &E::Local(*x) && !mentions_local(cod, *x) {
                    let concl_is_false = core::const_name(&self.whnf(cod)) == Some("False");
                    if self.defeq(cod, goal) || concl_is_false {
                        if let Some(pa) = self.search(hyps, dom, depth - 1) {
                            let p = core::app(h.proof.clone(), pa);
                            return Some(if concl_is_false && !self.defeq(cod, goal) {
                                core::apps(core::cnst("impossible"), [goal.clone(), p])
                            } else {
                                p
                            });
                        }
                    }
                }
            }
        }
        // Cases on a disjunctive hypothesis.
        for i in (0..hyps.len()).rev() {
            if hyps[i].used {
                continue;
            }
            let w = self.whnf(&hyps[i].ty);
            let (head, args) = core::spine(&w);
            if core::const_name(&head) == Some("Or") && args.len() == 2 {
                hyps[i].used = true;
                let proof = hyps[i].proof.clone();
                let mut branches = Vec::new();
                for side in &args {
                    let id = self.fresh_local("case", side.clone());
                    let mark = hyps.len();
                    self.push_hyp(hyps, core::local(id), side.clone());
                    let r = self.search(hyps, goal, depth - 1);
                    hyps.truncate(mark);
                    match r {
                        Some(b) => branches.push(self.lam(id, b)),
                        None => break,
                    }
                }
                hyps[i].used = false;
                if branches.len() == 2 {
                    let r = branches.pop().unwrap();
                    let l = branches.pop().unwrap();
                    return Some(core::apps(
                        core::cnst("Or.elim"),
                        [args[0].clone(), args[1].clone(), goal.clone(), proof, l, r],
                    ));
                }
            }
        }
        None
    }

    /// A proof of `False` from one hypothesis, if it is plainly contradictory.
    fn contradiction(&mut self, h: &Hyp) -> Option<Ex> {
        let w = self.whnf(&h.ty);
        let (head, args) = core::spine(&w);
        match (core::const_name(&head), args.len()) {
            (Some("False"), 0) => Some(h.proof.clone()),
            (Some("Eq"), 3) => self.discriminate(&args[0], &args[1], &args[2], &h.proof),
            _ => None,
        }
    }

    /// From `h : a = b`, where `a` and `b` are different alternatives of the same choice,
    /// a proof of `False`.
    fn discriminate(&mut self, ty: &Ex, a: &Ex, b: &Ex, h: &Ex) -> Option<Ex> {
        let ctor_of = |core: &mut Core, e: &Ex| -> Option<(Name, usize)> {
            let w = core.whnf(e);
            let (head, _) = core::spine(&w);
            let E::Const(n, _) = &*head else { return None };
            match &core.env.get(n)?.kind {
                ConstantKind::Constructor { index, .. } => Some((n.clone(), *index)),
                _ => None,
            }
        };
        let (_, ia) = ctor_of(self, a)?;
        let (_, ib) = ctor_of(self, b)?;
        if ia == ib {
            return None;
        }
        let w = self.whnf(ty);
        let (dhead, dparams) = core::spine(&w);
        let E::Const(dname, _) = &*dhead else { return None };
        let ConstantKind::Inductive(ind) = &self.env.get(dname)?.kind else {
            return None;
        };
        if ind.nindices != 0 || dparams.len() != ind.nparams {
            return None;
        }
        let nctors = ind.ctors.len();
        let rec = Rc::new(E::Const(
            ind.recursor.clone(),
            vec![allium_kernel::Level::of_nat(1)],
        ));
        // The discriminator: true on `a`'s alternative, false on every other.
        let x = self.fresh_local("x", ty.clone());
        let motive_x = self.fresh_local("_", ty.clone());
        let motive = self.lam(motive_x, core::prop());
        let mut d = core::apps(rec.clone(), dparams.iter().cloned());
        d = core::app(d, motive.clone());
        let mut dty = self.infer(&d).ok()?;
        for k in 0..nctors {
            let E::Pi(y, dom, cod) = &*self.whnf(&dty) else {
                return None;
            };
            let minor = self.constant_minor(dom, if k == ia { "True" } else { "False" });
            d = core::app(d, minor.clone());
            dty = self.subst(cod, *y, &minor);
        }
        let disc = self.lam(x, core::app(d, core::local(x)));
        Some(core::apps(
            core::cnst("Eq.subst"),
            [
                ty.clone(),
                disc,
                a.clone(),
                b.clone(),
                h.clone(),
                core::cnst("True.intro"),
            ],
        ))
    }

    /// `fun (fields...) => c`, over the binders of a minor premise's type.
    fn constant_minor(&mut self, ty: &Ex, c: &str) -> Ex {
        match &**ty {
            E::Pi(y, dom, cod) => {
                let name = self.local_info(*y).name.clone();
                let id = self.fresh_local(&name, dom.clone());
                let cod = self.subst(cod, *y, &core::local(id));
                let body = self.constant_minor(&cod, c);
                self.lam(id, body)
            }
            _ => core::cnst(c),
        }
    }
}

fn mentions_local(e: &Ex, x: u32) -> bool {
    match &**e {
        E::Local(y) => *y == x,
        E::Sort(_) | E::Const(..) | E::Meta(_) | E::Nat(_) => false,
        E::App(f, a) => mentions_local(f, x) || mentions_local(a, x),
        E::Lam(_, t, b) | E::Pi(_, t, b) => mentions_local(t, x) || mentions_local(b, x),
    }
}
