//! The verification library (`library/verification.kf`): systems, reachable states and the
//! inductive-invariant rule, exercised on the toy counter and on a hand-written model of the
//! payment intake.

use allium_kernel::format::{parse_term, print_term};
use allium_kernel::{Environment, Name, Term};

const STD: &str = include_str!("std.kf");
const LIBRARY: &str = include_str!("../library/verification.kf");

fn library_env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap_or_else(|e| panic!("std: {e}"));
    env.add_source(LIBRARY)
        .unwrap_or_else(|e| panic!("verification library: {e}"));
    env
}

fn t(src: &str) -> Term {
    parse_term(src).unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn infer(env: &Environment, src: &str) -> String {
    let ty = env.infer(&t(src)).unwrap_or_else(|e| panic!("{src}: {e}"));
    print_term(&ty, &[])
}

fn axioms(env: &Environment, name: &str) -> Vec<String> {
    env.axioms_of(&Name::new(name))
        .unwrap()
        .into_iter()
        .map(|n| n.to_string())
        .collect()
}

#[test]
fn the_library_checks_and_rests_on_no_axioms() {
    let env = library_env();
    for rule in [
        "inductive_invariant_rule",
        "preserved_by_cases",
        "invariant_by_cases",
        "always_implies",
        "supporting_invariant_rule",
        "holds_at_start",
        "closed_environment_preserves",
    ] {
        assert!(axioms(&env, rule).is_empty(), "{rule}");
    }
    assert_eq!(
        infer(&env, "inductive_invariant_rule"),
        "(pi ((sys System) (g (-> (state_of sys) Prop))) (-> (holds_initially sys g) (preserved_by_every_step sys g) (always sys g)))"
    );
}

fn add(env: &mut Environment, src: &str) {
    env.add_source(&format!("(kernel-format 1)\n{src}"))
        .unwrap_or_else(|e| panic!("{e}"));
}

fn add_err(env: &mut Environment, src: &str) -> String {
    env.add_source(&format!("(kernel-format 1)\n{src}"))
        .expect_err("declaration should be rejected")
        .to_string()
}

/// Atoms in a piece of kernel-format source, comments excluded: a size measure that does not
/// depend on layout.
fn atoms(src: &str) -> usize {
    src.lines()
        .map(|l| l.split(';').next().unwrap())
        .flat_map(|l| l.split(|c: char| c.is_whitespace() || c == '(' || c == ')'))
        .filter(|a| !a.is_empty())
        .count()
}

// ---- The toy counter ------------------------------------------------------------------------

/// The model, shared by both proofs: two counters, starting at zero; the invariant says they
/// agree.
const COUNTER_MODEL: &str = "
(inductive State () (Type 0) (State.mk (pi ((a Nat) (b Nat)) State)))
(def State.a (-> State Nat)
  (fun ((s State)) ((const State.rec 1) (fun ((_ State)) Nat) (fun ((a Nat) (b Nat)) a) s)))
(def State.b (-> State Nat)
  (fun ((s State)) ((const State.rec 1) (fun ((_ State)) Nat) (fun ((a Nat) (b Nat)) b) s)))
(def init State (State.mk Nat.zero Nat.zero))
(def Inv (-> State Prop) (fun ((s State)) (Eq Nat (State.a s) (State.b s))))
";

/// Milestone 2's proof (tests/inductive.rs), without the library: the step relation and
/// reachability written by hand, then case analysis and induction.
const COUNTER_BY_HAND_STEPS: &str = "
(inductive Step () (-> State State Prop)
  (Step.tick (pi ((s State)) (Step s (State.mk (Nat.succ (State.a s)) (Nat.succ (State.b s)))))))
";
const COUNTER_BY_HAND_PROOF: &str = "
(inductive Reach () (-> State Prop)
  (Reach.init (Reach init))
  (Reach.step (pi ((s State) (t State)) (-> (Reach s) (Step s t) (Reach t)))))
(def step_preserves (pi ((s State) (t State)) (-> (Step s t) (Inv s) (Inv t)))
  (fun ((s State) (t State) (h (Step s t)))
    ((const Step.rec 0) (fun ((s State) (t State) (_ (Step s t))) (-> (Inv s) (Inv t)))
      (fun ((s State) (hs (Inv s))) (Eq.congr Nat Nat Nat.succ (State.a s) (State.b s) hs))
      s t h)))
(def invariant_holds (pi ((s State)) (-> (Reach s) (Inv s)))
  (fun ((s State) (r (Reach s)))
    (Reach.rec (fun ((s State) (_ (Reach s))) (Inv s))
      (Eq.refl Nat Nat.zero)
      (fun ((s State) (t State) (hr (Reach s)) (hst (Step s t)) (ih (Inv s))) (step_preserves s t hst ih))
      s r)))
";

/// The same model as a library system: one named action, `tick`, and no environment.
const COUNTER_SYSTEM: &str = "
(inductive Tick () (Type 0) (tick Tick))
(inductive ticks () (-> Tick State State Prop)
  (ticks_once (pi ((s State)) (ticks tick s (State.mk (Nat.succ (State.a s)) (Nat.succ (State.b s)))))))
(def counter System (closed_system State Tick (starts_at State init) ticks))
";
const COUNTER_LIBRARY_PROOF: &str = "
(def counters_agree (always counter Inv)
  (invariant_by_cases counter Inv
    (holds_at_start State init Inv (Eq.refl Nat Nat.zero))
    (fun ((a Tick) (s State) (t State) (h (Inv s)) (f (ticks a s t)))
      ((const ticks.rec 0) (fun ((a Tick) (s State) (t State) (_ (ticks a s t))) (-> (Inv s) (Inv t)))
        (fun ((s State) (h (Inv s))) (Eq.congr Nat Nat Nat.succ (State.a s) (State.b s) h))
        a s t f h))
    (closed_environment_preserves State Tick (starts_at State init) ticks Inv)))
";

#[test]
fn the_counter_invariant_by_the_library_rule() {
    let mut env = library_env();
    add(&mut env, COUNTER_MODEL);
    add(&mut env, COUNTER_SYSTEM);
    add(&mut env, COUNTER_LIBRARY_PROOF);
    assert_eq!(infer(&env, "counters_agree"), "(always counter Inv)");
    assert!(axioms(&env, "counters_agree").is_empty());

    // The hand proof still checks beside it.
    add(&mut env, COUNTER_BY_HAND_STEPS);
    add(&mut env, COUNTER_BY_HAND_PROOF);

    // A wrong start is rejected: the counters start at zero, not one.
    let e = add_err(
        &mut env,
        "(def wrong (always counter Inv)
           (invariant_by_cases counter Inv
             (holds_at_start State init Inv (Eq.refl Nat one))
             (fun ((a Tick) (s State) (t State) (h (Inv s)) (f (ticks a s t)))
               ((const ticks.rec 0) (fun ((a Tick) (s State) (t State) (_ (ticks a s t))) (-> (Inv s) (Inv t)))
                 (fun ((s State) (h (Inv s))) (Eq.congr Nat Nat Nat.succ (State.a s) (State.b s) h))
                 a s t f h))
             (closed_environment_preserves State Tick (starts_at State init) ticks Inv)))",
    );
    assert!(e.contains("argument `(Eq.refl Nat one)`"), "{e}");

    let before = atoms(COUNTER_BY_HAND_PROOF);
    let after = atoms(COUNTER_LIBRARY_PROOF);
    eprintln!(
        "counter proof: by hand {before} atoms, {} lines; with the library {after} atoms, {} lines",
        COUNTER_BY_HAND_PROOF.trim().lines().count(),
        COUNTER_LIBRARY_PROOF.trim().lines().count()
    );
}

// ---- The payment intake -------------------------------------------------------------------

const INTAKE: &str = include_str!("payment_intake.kf");

fn intake_env() -> Environment {
    let mut env = library_env();
    env.add_source(INTAKE)
        .unwrap_or_else(|e| panic!("payment intake: {e}"));
    env
}

/// The part of the intake file between two section headings.
fn section<'a>(from: &str, to: &str) -> &'a str {
    let start = INTAKE.find(from).unwrap_or_else(|| panic!("{from}"));
    let end = INTAKE[start..].find(to).map_or(INTAKE.len(), |i| start + i);
    &INTAKE[start..end]
}

#[test]
fn lockstep_and_exactly_once_hold_in_the_durable_design() {
    let env = intake_env();
    assert_eq!(
        infer(&env, "lockstep_holds"),
        "(pi ((uniq keys_unique)) (always durable_design lockstep))"
    );
    assert_eq!(
        infer(&env, "exactly_once_holds"),
        "(pi ((uniq keys_unique)) (always durable_design exactly_once))"
    );
    // The verdicts rest on the world's declarations only. Not on `same_account_decides`: the
    // balances play no part in the argument.
    let world = [
        "Account",
        "Transfer",
        "Key",
        "key",
        "source",
        "destination",
        "amount",
        "opening_balance",
        "same_account",
    ];
    for verdict in ["lockstep_holds", "exactly_once_holds"] {
        let mut ax = axioms(&env, verdict);
        ax.sort();
        let mut expected: Vec<String> = world.iter().map(|s| s.to_string()).collect();
        expected.sort();
        assert_eq!(ax, expected, "{verdict}");
    }

    let proof = section("; ---- The proof", "; ---- The verdicts");
    let verdicts = section("; ---- The verdicts", "\u{0}");
    let model = section("; ---- The world", "; ---- The proof");
    eprintln!(
        "payment intake: model {} atoms; proof {} atoms; verdicts {} atoms",
        atoms(model),
        atoms(proof),
        atoms(verdicts)
    );
    for name in [
        "apply_keeps_lockstep",
        "apply_keeps_exactly_once",
        "start_is_safe",
        "actions_preserve",
        "environment_preserves",
    ] {
        let at = proof
            .find(&format!("(def {name}\n"))
            .or_else(|| proof.find(&format!("(def {name} ")))
            .unwrap();
        let rest = &proof[at + 1..];
        let end = rest.find("\n(def ").map_or(rest.len(), |i| i);
        eprintln!("  {name}: {} atoms", atoms(&rest[..end]));
    }
}

#[test]
fn the_same_proof_fails_when_a_crash_can_lose_a_dedup_record() {
    let mut env = intake_env();
    // With a volatile store a crash changes `seen`, so the invariant no longer carries over by
    // computation. (Whether it fails outright is the explorer's question, not this test's.)
    let e = add_err(
        &mut env,
        "(def volatile_environment_preserves
           (preserved_by_the_environment (payment_intake volatile (no_rely Intake)) lockstep_and_exactly_once)
           (fun ((e IntakeEvent) (s Intake) (s2 Intake) (h (lockstep_and_exactly_once s))
                 (o (intake_happens volatile e s s2)) (r True))
             (intake_happens.rec volatile
               (fun ((e IntakeEvent) (s Intake) (s2 Intake) (_ (intake_happens volatile e s s2)))
                 (-> (lockstep_and_exactly_once s) (lockstep_and_exactly_once s2)))
               (fun ((t Transfer) (s Intake) (h (lockstep_and_exactly_once s))) h)
               (fun ((k Key) (s Intake) (h (lockstep_and_exactly_once s))) h)
               e s s2 o h)))",
    );
    eprintln!("volatile: {e}");
    assert!(e.contains("type mismatch"), "{e}");
    assert!(e.contains("crash"), "{e}");
}
