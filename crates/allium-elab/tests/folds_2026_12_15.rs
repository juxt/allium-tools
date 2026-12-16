//! Proofs as folds (2026-12-15; allium-rnd frontier/increments/proofs-as-folds-04.md): the fold's
//! induction principle in the prelude, proved there; the comparisons the search chains; the
//! surface an accumulator needs (a function-valued field, `updated`, a definition whose value is
//! the step); and a `match` whose arms cover a case together, field by field.

use allium_kernel::{parse_term, Decl, Name};

fn check(core: &mut allium_elab::core::Core, name: &str, ty: &str, value: &str) -> Result<(), String> {
    let ty = parse_term(ty).map_err(|e| e.to_string())?;
    let value = parse_term(value).map_err(|e| e.to_string())?;
    core.env.add(Decl::Definition { name: Name::new(name), ty, value }).map_err(|e| e.to_string())
}

fn errors(src: &str) -> String {
    match allium_elab::elaborate_source(src) {
        Ok(_) => String::new(),
        Err(es) => es.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n"),
    }
}

#[test]
fn the_fold_lemmas_are_proved_not_assumed() {
    let core = allium_elab::base_core();
    for n in ["List.reduce-concat", "List.reduce-append-one", "List.reduce-snoc", "List.reduce-nil", "Function.updated", "Nat.le-trans", "Nat.le-succ-self", "Nat.le-of-succ-le"] {
        let info = core.env.get(&Name::new(n)).unwrap_or_else(|| panic!("{n} is not in the prelude"));
        assert!(matches!(info.kind, allium_kernel::env::ConstantKind::Definition { .. }), "{n} is not a definition");
        assert_eq!(core.env.axioms_of(&Name::new(n)).unwrap(), Vec::<Name>::new(), "{n} rests on an axiom");
    }
}

#[test]
fn the_fold_lemma_states_one_step_and_is_used_at_any_fold() {
    let mut core = allium_elab::base_core();
    // `reduce(h ++ [e], z, f) = f(reduce(h, z, f), e)` for a fold of sums over a log of two numbers.
    let f = "(fun ((a Nat) (x Nat)) (Nat.add a x))";
    let h = "(List.snoc Nat (List.snoc Nat (List.nil Nat) 2) 3)";
    let ty = format!("(Eq Nat (List.reduce Nat Nat 0 {f} (List.concat Nat {h} (List.snoc Nat (List.nil Nat) 4))) ({f} (List.reduce Nat Nat 0 {f} {h}) 4))");
    check(&mut core, "one-step", &ty, &format!("(List.reduce-append-one Nat Nat 0 {f} {h} 4)")).unwrap_or_else(|e| panic!("{e}"));
    // Over any log, not only one that computes: a statement about every `h`.
    let any = format!("(pi ((h (List Nat)) (e Nat)) (Eq Nat (List.reduce Nat Nat 0 {f} (List.snoc Nat h e)) ({f} (List.reduce Nat Nat 0 {f} h) e)))");
    check(&mut core, "any-step", &any, &format!("(fun ((h (List Nat)) (e Nat)) (List.reduce-snoc Nat Nat 0 {f} h e))")).unwrap_or_else(|e| panic!("{e}"));
    // A wrong statement is rejected: the step applied to the start value, not the fold so far.
    let wrong = format!("(pi ((h (List Nat)) (e Nat)) (Eq Nat (List.reduce Nat Nat 0 {f} (List.snoc Nat h e)) ({f} 0 e)))");
    assert!(check(&mut core, "wrong-step", &wrong, &format!("(fun ((h (List Nat)) (e Nat)) (List.reduce-snoc Nat Nat 0 {f} h e))")).is_err());
}

#[test]
fn updated_changes_one_value() {
    let mut core = allium_elab::base_core();
    // `updated` on numbers, with equality decided by a stand-in axiom.
    core.env.add(Decl::Axiom { name: Name::new("nat-dec"), ty: parse_term("(Decider Nat)").unwrap() }).unwrap();
    let f = "(Function.updated Nat Nat nat-dec (fun ((x Nat)) 0) 1 7)";
    // At the point updated, by cases on the decision: its value.
    let ty = format!("(pi ((y Nat)) (-> (Eq Nat y 1) (Eq Nat ({f} y) 7)))");
    let value = String::from(
        "(fun ((y Nat) (e (Eq Nat y 1))) ((const Decision.rec 0) (Eq Nat y 1) (fun ((d (Decision (Eq Nat y 1)))) (Eq Nat ((const Decision.rec 1) (Eq Nat y 1) (fun ((_ (Decision (Eq Nat y 1)))) Nat) (fun ((_ (Eq Nat y 1))) 7) (fun ((_ (Not (Eq Nat y 1)))) ((fun ((x Nat)) 0) y)) d) 7)) (fun ((_ (Eq Nat y 1))) (Eq.refl Nat 7)) (fun ((n (Not (Eq Nat y 1)))) (impossible (Eq Nat 0 7) (n e))) (nat-dec y 1)))"
    );
    check(&mut core, "at-the-point", &ty, &value).unwrap_or_else(|e| panic!("{e}"));
}

#[test]
fn comparisons_chain() {
    let mut core = allium_elab::base_core();
    // `n + 1 <= f + 8` and `f + 8 <= n` contradict each other.
    let ty = "(pi ((n Nat) (f Nat)) (-> (Nat.le (Nat.succ n) (Nat.add f 8)) (Nat.le (Nat.add f 8) n) False))";
    let value = "(fun ((n Nat) (f Nat) (a (Nat.le (Nat.succ n) (Nat.add f 8))) (b (Nat.le (Nat.add f 8) n))) (Nat.lt-irrefl n (Nat.le-trans (Nat.succ n) (Nat.add f 8) n a b)))";
    check(&mut core, "window-passed", ty, value).unwrap_or_else(|e| panic!("{e}"));
}

const ANSWERS: &str = "component Toy
  type Answer = paid | declined
  entity Transfer
  state answer(t : Transfer) : Answer? := none

  def code(a : Answer?) : Natural =
    match a
      some(paid)     -> 1
      some(declined) -> 2
      none           -> 0
    end

  action settle
    t -> when answer(t) == none
         then answer(t) := some(paid)
         end
  end

  guarantee coded : Transfer |> all(t -> code(answer(t)) <= 2)
end
";

#[test]
fn flat_nested_patterns_that_cover_every_case_are_accepted() {
    let e = errors(ANSWERS);
    assert!(e.is_empty(), "{e}");
    // In another order, with a catch-all for the rest of `some`.
    let src = ANSWERS.replace(
        "      some(paid)     -> 1\n      some(declined) -> 2\n      none           -> 0",
        "      none       -> 0\n      some(paid) -> 1\n      some(_)    -> 2",
    );
    let e = errors(&src);
    assert!(e.is_empty(), "{e}");
    // A name binds what is left.
    let src = ANSWERS.replace("      some(declined) -> 2\n      none           -> 0", "      _              -> 2");
    let e = errors(&src);
    assert!(e.is_empty(), "{e}");
}

#[test]
fn a_case_no_arm_covers_is_still_an_error() {
    let src = ANSWERS.replace("      some(declined) -> 2\n", "");
    let e = errors(&src);
    assert!(e.contains("does not cover"), "{e}");
    let src = ANSWERS.replace("      none           -> 0\n", "");
    let e = errors(&src);
    assert!(e.contains("does not cover"), "{e}");
}

const WINDOW: &str = "component Toy
  entity Payment
  type Window = window(n : Natural, first : Payment -> Natural?, ok : Boolean)

  def start : Window = window(0, _ -> none, true)

  state seen(p : Payment) : Natural := 0

  action see
    p -> when seen(p) == 0
         then seen(p) := 1
         end
  end

  guarantee starts : Payment |> all(p -> window(0, _ -> none, true).first(p) == none and start.ok)
  guarantee updates : Payment |> all(p -> (start.first |> updated(p, some(start.n + 1)))(p) == some(1))
end
";

#[test]
fn an_accumulator_with_a_function_valued_field_elaborates() {
    let e = errors(WINDOW);
    assert!(e.is_empty(), "{e}");
    // A field the sum does not have.
    let e = errors(&WINDOW.replace("window(0, _ -> none, true).first(p)", "window(0, _ -> none, true).last(p)"));
    assert!(e.contains("`Window` has no field `last`; its fields are `n`, `first`, `ok`"), "{e}");
    // A function written in place where no function is wanted.
    let e = errors(&WINDOW.replace("window(0, _ -> none, true)", "window(_ -> 0, _ -> none, true)"));
    assert!(!e.is_empty());
}
