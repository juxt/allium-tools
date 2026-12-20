//! The kernel's quotient (allium-rnd night plan item 27, kernel side; on its own branch, not
//! landed): `Quot`, `Quot.mk`, `Quot.lift` with its computation rule, `Quot.ind`, and `Quot.sound`
//! as a named axiom. Lean 4.37's core is the oracle: each case is written the same way in Lean
//! and must be accepted or refused by both (skipped, saying so, where no `lean` is installed).

use allium_kernel::{Environment, Name};

const STD: &str = include_str!("std.kf");

/// The relation and types every case uses, Allium's way and Lean's way.
const SETUP: &str = "(kernel-format 1)
(def R (-> Nat Nat Prop) (fun ((a Nat) (b Nat)) True))
(inductive NList () (Type 0)
  (NList.nil NList)
  (NList.cons (-> Nat NList NList)))
(inductive Law () (-> NList NList Prop)
  (Law.swap (pi ((x Nat) (y Nat) (l NList)) (Law (NList.cons x (NList.cons y l)) (NList.cons y (NList.cons x l)))))
  (Law.dup (pi ((x Nat) (l NList)) (Law (NList.cons x (NList.cons x l)) (NList.cons x l)))))
(def head (-> NList Nat) (fun ((l NList)) ((const NList.rec 1) (fun ((_ NList)) Nat) Nat.zero (fun ((x Nat) (t NList) (ih Nat)) x) l)))
";

const LEAN_SETUP: &str = "set_option linter.unusedVariables false
def R : Nat → Nat → Prop := fun _ _ => True
inductive NList : Type where
  | nil : NList
  | cons : Nat → NList → NList
inductive Law : NList → NList → Prop where
  | swap : (x y : Nat) → (l : NList) → Law (NList.cons x (NList.cons y l)) (NList.cons y (NList.cons x l))
  | dup : (x : Nat) → (l : NList) → Law (NList.cons x (NList.cons x l)) (NList.cons x l)
noncomputable def head : NList → Nat := fun l => @NList.rec (fun _ => Nat) Nat.zero (fun x _ _ => x) l
";

fn env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap();
    env.add_quotient().unwrap();
    env.add_source(SETUP).unwrap_or_else(|e| panic!("{e}"));
    env
}

fn allium_accepts(env: &mut Environment, decl: &str) -> bool {
    match env.add_source(&format!("(kernel-format 1)\n{decl}")) {
        Ok(()) => true,
        Err(e) => {
            eprintln!("Allium's kernel refused it: {e}");
            false
        }
    }
}

/// Lean's verdict on `text` after the setup: `None` where Lean is not installed.
fn lean_accepts(text: &str, tag: &str) -> Option<bool> {
    let dir = std::env::temp_dir().join(format!("allium-quot-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).ok()?;
    let file = dir.join("Q.lean");
    std::fs::write(&file, format!("{LEAN_SETUP}\n{text}\n")).ok()?;
    let out = std::process::Command::new("lean").arg(&file).output().ok()?;
    let _ = std::fs::remove_dir_all(&dir);
    Some(out.status.success())
}

/// One case, both ways: Allium's kernel and Lean must agree, and agree with `want`.
fn case(tag: &str, allium: &str, lean: &str, want: bool) {
    let got = allium_accepts(&mut env(), allium);
    assert_eq!(got, want, "Allium's kernel on `{tag}`");
    match lean_accepts(lean, tag) {
        None => eprintln!("lean is not installed: `{tag}` not compared"),
        Some(l) => assert_eq!(l, want, "Lean on `{tag}`"),
    }
}

#[test]
fn a_lift_of_a_class_computes_to_the_function_of_its_member() {
    case(
        "lift-computes",
        "(def c (Eq Nat (Quot.lift Nat R Nat (fun ((x Nat)) Nat.zero) (fun ((a Nat) (b Nat) (h (R a b))) (Eq.refl Nat Nat.zero)) (Quot.mk Nat R three)) Nat.zero) (Eq.refl Nat Nat.zero))",
        "theorem c : @Quot.lift.{1,1} Nat R Nat (fun _ => Nat.zero) (fun _ _ _ => rfl) (Quot.mk R 3) = Nat.zero := rfl",
        true,
    );
}

/// Must not prove: the rule applies only to `Quot.mk`; on a class given as a variable the lift is
/// stuck, so even a constant function's lift is not its constant by computation (the respect
/// proof is right; only the computation is missing).
#[test]
fn a_lift_of_a_variable_does_not_compute() {
    case(
        "lift-stuck",
        "(def c (pi ((q (Quot Nat R))) (Eq Nat (Quot.lift Nat R Nat (fun ((x Nat)) Nat.zero) (fun ((a Nat) (b Nat) (h (R a b))) (Eq.refl Nat Nat.zero)) q) Nat.zero)) (fun ((q (Quot Nat R))) (Eq.refl Nat Nat.zero)))",
        "theorem c : ∀ q : Quot R, @Quot.lift.{1,1} Nat R Nat (fun _ => Nat.zero) (fun _ _ _ => rfl) q = Nat.zero := fun q => rfl",
        false,
    );
}

/// Must not prove: a lift whose respect proof is wrong. Every number is related to every other,
/// so the identity does not respect `R`; `a = a` is not `a = b`.
#[test]
fn a_lift_with_a_wrong_respect_proof_is_refused() {
    case(
        "lift-wrong-respect",
        "(def f (-> (Quot Nat R) Nat) (fun ((q (Quot Nat R))) (Quot.lift Nat R Nat (fun ((x Nat)) x) (fun ((a Nat) (b Nat) (h (R a b))) (Eq.refl Nat a)) q)))",
        "def f : Quot R → Nat := fun q => @Quot.lift.{1,1} Nat R Nat (fun x => x) (fun a b _ => (rfl : a = a)) q",
        false,
    );
}

/// Per-law obligations (the `LawQuot.lean` form): the relation is the two laws, so respect is
/// one case per law. `head` keeps duplicates but not swaps: its respect proof cannot be written,
/// and a proof that pretends is refused, at the law it breaks.
#[test]
fn a_function_breaking_a_law_is_refused_at_that_law() {
    // A constant respects both laws: one case per law, each `0 = 0`.
    case(
        "law-constant",
        "(def k (-> (Quot NList Law) Nat) (fun ((q (Quot NList Law))) (Quot.lift NList Law Nat (fun ((l NList)) Nat.zero) (fun ((a NList) (b NList) (h (Law a b))) (Eq.refl Nat Nat.zero)) q)))",
        "def k : Quot Law → Nat := fun q => @Quot.lift.{1,1} NList Law Nat (fun _ => Nat.zero) (fun _ _ _ => rfl) q",
        true,
    );
    // `head` by cases on the law: the `dup` case holds by computation, the `swap` case would need
    // `x = y` and is given `x = x`.
    case(
        "law-head",
        "(def first (-> (Quot NList Law) Nat) (fun ((q (Quot NList Law))) (Quot.lift NList Law Nat head
           (fun ((a NList) (b NList) (h (Law a b)))
             (Law.rec (fun ((a NList) (b NList) (_ (Law a b))) (Eq Nat (head a) (head b)))
               (fun ((x Nat) (y Nat) (l NList)) (Eq.refl Nat x))
               (fun ((x Nat) (l NList)) (Eq.refl Nat x))
               a b h))
           q)))",
        "def first : Quot Law → Nat := fun q => @Quot.lift.{1,1} NList Law Nat head (fun a b h => @Law.rec (fun a b _ => head a = head b) (fun x y l => (rfl : x = x)) (fun x l => rfl) a b h) q",
        false,
    );
}

/// `Quot.sound` is an axiom added by name, never ambient: before it is added a proof using it is
/// refused; after, the proof checks and lists it among what it rests on. Lean has it always, so
/// this case is Allium's alone.
#[test]
fn quot_sound_is_a_named_axiom_never_ambient() {
    let proof = "(def same (Eq (Quot Nat R) (Quot.mk Nat R one) (Quot.mk Nat R two)) (Quot.sound Nat R one two True.intro))";
    let mut e = env();
    assert!(!allium_accepts(&mut e, proof));
    e.add_quotient_sound().unwrap();
    assert!(allium_accepts(&mut e, proof));
    let axioms: Vec<String> = e.axioms_of(&Name::new("same")).unwrap().iter().map(|n| n.to_string()).collect();
    assert_eq!(axioms, ["Quot.sound"]);
    if let Some(ok) = lean_accepts("theorem same : Quot.mk R 1 = Quot.mk R 2 := Quot.sound True.intro", "sound") {
        assert!(ok);
    }
}

/// `Quot.ind` computes on `Quot.mk` too, and the primitives are the kernel's, not axioms.
#[test]
fn quot_ind_computes_and_the_primitives_are_not_axioms() {
    let mut e = env();
    e.add_source("(kernel-format 1)\n(def P (-> (Quot Nat R) Prop) (fun ((q (Quot Nat R))) True))").unwrap();
    let ind = allium_kernel::format::parse_term("(Quot.ind Nat R P (fun ((a Nat)) True.intro) (Quot.mk Nat R three))").unwrap();
    let applied = allium_kernel::format::parse_term("((fun ((a Nat)) True.intro) three)").unwrap();
    assert!(e.is_def_eq(&ind, &applied).unwrap());
    assert!(allium_accepts(&mut e, "(def k (-> (Quot Nat R) Nat) (fun ((q (Quot Nat R))) (Quot.lift Nat R Nat (fun ((x Nat)) Nat.zero) (fun ((a Nat) (b Nat) (h (R a b))) (Eq.refl Nat Nat.zero)) q)))"));
    assert!(e.axioms_of(&Name::new("k")).unwrap().is_empty());
    // Without `Eq`, no quotient.
    assert!(Environment::new().add_quotient().is_err());
}
