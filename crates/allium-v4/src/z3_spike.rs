//! SPIKE (throwaway): can we pull Z3 into the CLI and discharge the TigerBeetle ledger's
//! `overdrawn` preservation VC — quantified, mixed enum(set-membership)+arithmetic — as a
//! single-action preservation check, producing UNSAT (proved) when guarded and SAT + a concrete
//! counterexample when the guard is dropped?
//!
//! Standalone: hand-encoded against the Z3 API, touches none of lra/sat/arith/analyse.
//! Not wired to the v4 AST — that is the next step, not this spike.

#![allow(dead_code)]

use z3::ast::{Ast, Bool, Dynamic, Int};
use z3::{Config, Context, FuncDecl, SatResult, Solver, Sort, Symbol};

#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    /// UNSAT of the negated goal = the fault is unreachable in one step = invariant preserved.
    Proved,
    /// SAT = a counterexample state exists; carries a human-readable witness.
    Refuted(String),
    Unknown,
}

// ---------------------------------------------------------------------------
// Step 0 — linking sanity
// ---------------------------------------------------------------------------

/// Find x with x*x = 144. Returns the model value.
fn sanity_square() -> Option<i64> {
    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);
    let x = Int::new_const(&ctx, "x");
    let onefortyfour = Int::from_i64(&ctx, 144);
    solver.assert(&(&x * &x)._eq(&onefortyfour));
    match solver.check() {
        SatResult::Sat => solver.get_model().and_then(|m| m.eval(&x, true)).and_then(|v| v.as_i64()),
        _ => None,
    }
}

/// An unsatisfiable formula must report Unsat.
fn sanity_unsat() -> bool {
    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);
    let x = Int::new_const(&ctx, "x");
    let zero = Int::from_i64(&ctx, 0);
    let one = Int::from_i64(&ctx, 1);
    solver.assert(&x.gt(&zero));
    solver.assert(&x.lt(&one)); // 0 < x < 1 over the integers: unsat
    solver.check() == SatResult::Unsat
}

// ---------------------------------------------------------------------------
// Step 1a — GROUNDED encoding (fixed set of accounts). Reliable baseline.
// d = account 0, c = account 1, account 2 untouched (frame witness).
// ---------------------------------------------------------------------------

pub fn overdraft_vc_grounded(guarded: bool) -> Verdict {
    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);

    const N: usize = 3;
    let dp: Vec<Int> = (0..N).map(|i| Int::new_const(&ctx, format!("dp{i}"))).collect();
    let dpo: Vec<Int> = (0..N).map(|i| Int::new_const(&ctx, format!("dpo{i}"))).collect();
    let cp: Vec<Int> = (0..N).map(|i| Int::new_const(&ctx, format!("cp{i}"))).collect();
    let flag: Vec<Bool> = (0..N).map(|i| Bool::new_const(&ctx, format!("flag{i}"))).collect();
    let amt = Int::new_const(&ctx, "amt");
    let zero = Int::from_i64(&ctx, 0);

    // Nat + amt > 0
    for i in 0..N {
        solver.assert(&dp[i].ge(&zero));
        solver.assert(&dpo[i].ge(&zero));
        solver.assert(&cp[i].ge(&zero));
    }
    solver.assert(&amt.gt(&zero));

    // Pre-state: no account overdrawn.  overdrawn(i) = flag_i & dp_i + dpo_i > cp_i
    for i in 0..N {
        let od = Bool::and(&ctx, &[&flag[i], &(&dp[i] + &dpo[i]).gt(&cp[i])]);
        solver.assert(&od.not());
    }

    // Guard on the debit account d = 0 (the only writer that can raise its debits).
    if guarded {
        let would = Bool::and(&ctx, &[&flag[0], &(&(&dp[0] + &dpo[0]) + &amt).gt(&cp[0])]);
        solver.assert(&would.not());
    }

    // Effect + frame: dpo'_0 = dpo_0 + amt ; cp'_1 = cp_1 + amt ; everything else unchanged.
    let dpo_post: Vec<Int> =
        (0..N).map(|i| if i == 0 { &dpo[0] + &amt } else { dpo[i].clone() }).collect();
    let cp_post: Vec<Int> =
        (0..N).map(|i| if i == 1 { &cp[1] + &amt } else { cp[i].clone() }).collect();
    // dp and flag unchanged by the frame.

    // Negated goal: some account is overdrawn in the post-state.
    let mut post_bad = Vec::new();
    for i in 0..N {
        let od = Bool::and(&ctx, &[&flag[i], &(&dp[i] + &dpo_post[i]).gt(&cp_post[i])]);
        post_bad.push(od);
    }
    let refs: Vec<&Bool> = post_bad.iter().collect();
    solver.assert(&Bool::or(&ctx, &refs));

    match solver.check() {
        SatResult::Unsat => Verdict::Proved,
        SatResult::Sat => {
            let m = solver.get_model().unwrap();
            let g = |v: &Int| m.eval(v, true).and_then(|x| x.as_i64()).unwrap_or(-999);
            let gb = |v: &Bool| m.eval(v, true).and_then(|x| x.as_bool()).unwrap_or(false);
            // Report account 0 (the debit account) — the one the action can push over.
            let w = format!(
                "counterexample: amt={}, debit acct0 pre[flag={}, dp={}, dpo={}, cp={}] -> post[dpo={}] so dp+dpo'={} > cp={}",
                g(&amt), gb(&flag[0]), g(&dp[0]), g(&dpo[0]), g(&cp[0]),
                g(&dpo[0]) + g(&amt), g(&dp[0]) + g(&dpo[0]) + g(&amt), g(&cp[0])
            );
            Verdict::Refuted(w)
        }
        SatResult::Unknown => Verdict::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Step 1b — QUANTIFIED encoding. Account is an uninterpreted sort; the invariant
// and frame are universally quantified. This is the reasoning case-split cannot do.
// ---------------------------------------------------------------------------

pub fn overdraft_vc_quantified(guarded: bool) -> Verdict {
    let cfg = Config::new();
    let ctx = Context::new(&cfg);
    let solver = Solver::new(&ctx);

    let account = Sort::uninterpreted(&ctx, Symbol::String("Account".into()));
    let int = Sort::int(&ctx);
    let bools = Sort::bool(&ctx);

    let dp = FuncDecl::new(&ctx, "dp", &[&account], &int);
    let dpo = FuncDecl::new(&ctx, "dpo", &[&account], &int);
    let cp = FuncDecl::new(&ctx, "cp", &[&account], &int);
    let flag = FuncDecl::new(&ctx, "flag", &[&account], &bools);
    // primed post-state for the fields the action writes
    let dpo_p = FuncDecl::new(&ctx, "dpo_post", &[&account], &int);
    let cp_p = FuncDecl::new(&ctx, "cp_post", &[&account], &int);

    // z3 0.12 has no `Dynamic::new_const`; make a constant of an uninterpreted sort as a
    // nullary function application. (Inlined rather than a closure to avoid lifetime inference.)
    let d = FuncDecl::new(&ctx, "d", &[], &account).apply(&[]);
    let c = FuncDecl::new(&ctx, "c", &[], &account).apply(&[]);
    let amt = Int::new_const(&ctx, "amt");
    let zero = Int::from_i64(&ctx, 0);

    fn ai<'c>(f: &FuncDecl<'c>, a: &Dynamic<'c>) -> Int<'c> {
        f.apply(&[a]).as_int().unwrap()
    }
    fn ab<'c>(f: &FuncDecl<'c>, a: &Dynamic<'c>) -> Bool<'c> {
        f.apply(&[a]).as_bool().unwrap()
    }

    solver.assert(&amt.gt(&zero));
    solver.assert(&d._eq(&c).not()); // distinct debit/credit accounts

    // Universal facts over all accounts: bind a fresh const x and forall-close.
    let x = FuncDecl::new(&ctx, "x", &[], &account).apply(&[]);
    let dpx = ai(&dp, &x);
    let dpox = ai(&dpo, &x);
    let cpx = ai(&cp, &x);

    // Nat: dp,dpo,cp >= 0
    let nat = Bool::and(&ctx, &[&dpx.ge(&zero), &dpox.ge(&zero), &cpx.ge(&zero)]);
    solver.assert(&z3::ast::forall_const(&ctx, &[&x], &[], &nat));

    // Pre: no account overdrawn.
    let pre_ok = Bool::and(&ctx, &[&ab(&flag, &x), &(&dpx + &dpox).gt(&cpx)]).not();
    solver.assert(&z3::ast::forall_const(&ctx, &[&x], &[], &pre_ok));

    // Frame + effect, quantified:
    //   dpo'(x) = ite(x=d, dpo(x)+amt, dpo(x))
    //   cp'(x)  = ite(x=c, cp(x)+amt,  cp(x))
    let x_is_d = x._eq(&d);
    let x_is_c = x._eq(&c);
    let dpo_new = x_is_d.ite(&(&dpox + &amt), &dpox);
    let dpo_frame = ai(&dpo_p, &x)._eq(&dpo_new);
    solver.assert(&z3::ast::forall_const(&ctx, &[&x], &[], &dpo_frame));
    let cp_new = x_is_c.ite(&(&cpx + &amt), &cpx);
    let cp_frame = ai(&cp_p, &x)._eq(&cp_new);
    solver.assert(&z3::ast::forall_const(&ctx, &[&x], &[], &cp_frame));

    // Guard on the debit account.
    if guarded {
        let would = Bool::and(
            &ctx,
            &[&ab(&flag, &d), &(&(&ai(&dp, &d) + &ai(&dpo, &d)) + &amt).gt(&ai(&cp, &d))],
        );
        solver.assert(&would.not());
    }

    // Negated goal: exists a. flag(a) & dp(a) + dpo'(a) > cp'(a)
    let a = FuncDecl::new(&ctx, "a", &[], &account).apply(&[]);
    let bad = Bool::and(
        &ctx,
        &[&ab(&flag, &a), &(&(&ai(&dp, &a) + &ai(&dpo_p, &a)).gt(&ai(&cp_p, &a)))],
    );
    solver.assert(&bad);

    match solver.check() {
        SatResult::Unsat => Verdict::Proved,
        SatResult::Sat => {
            let m = solver.get_model().unwrap();
            let gi = |f: &FuncDecl, x: &Dynamic| {
                m.eval(&f.apply(&[x]).as_int().unwrap(), true).and_then(|v| v.as_i64()).unwrap_or(-999)
            };
            let gb = |f: &FuncDecl, x: &Dynamic| {
                m.eval(&f.apply(&[x]).as_bool().unwrap(), true).and_then(|v| v.as_bool()).unwrap_or(false)
            };
            let amtv = m.eval(&amt, true).and_then(|v| v.as_i64()).unwrap_or(-999);
            let w = format!(
                "counterexample: amt={}, witness account a pre[flag={}, dp={}, dpo={}, cp={}] post[dpo={}, cp={}]",
                amtv, gb(&flag, &a), gi(&dp, &a), gi(&dpo, &a), gi(&cp, &a),
                gi(&dpo_p, &a), gi(&cp_p, &a)
            );
            Verdict::Refuted(w)
        }
        SatResult::Unknown => Verdict::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn z3_links_and_solves() {
        let sq = sanity_square();
        assert!(sq == Some(12) || sq == Some(-12), "x*x=144 gave {sq:?}");
        assert!(sanity_unsat(), "0<x<1 over ints should be unsat");
    }

    #[test]
    fn grounded_guarded_proves() {
        assert_eq!(overdraft_vc_grounded(true), Verdict::Proved);
    }

    #[test]
    fn grounded_buggy_refutes() {
        match overdraft_vc_grounded(false) {
            Verdict::Refuted(w) => println!("GROUNDED BUGGY {w}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }

    #[test]
    fn quantified_guarded_proves() {
        assert_eq!(overdraft_vc_quantified(true), Verdict::Proved);
    }

    #[test]
    fn quantified_buggy_refutes() {
        match overdraft_vc_quantified(false) {
            Verdict::Refuted(w) => println!("QUANTIFIED BUGGY {w}"),
            other => panic!("expected a counterexample, got {other:?}"),
        }
    }
}
