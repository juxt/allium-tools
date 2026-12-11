//! Milestone-2 oracle tests: inductive families, generated recursors and ι-reduction.

use allium_kernel::format::{parse_file, parse_term, print_file, print_term};
use allium_kernel::{
    Decl, Environment, ErrorKind, InductiveDecl, InductiveType, KernelError, Name, PropRule, Term,
};

const STD: &str = include_str!("std.kf");

fn std_env() -> Environment {
    let mut env = Environment::new();
    env.add_source(STD).unwrap_or_else(|e| panic!("std: {e}"));
    env
}

fn t(src: &str) -> Term {
    parse_term(src).unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn add(env: &mut Environment, src: &str) {
    env.add_source(&format!("(kernel-format 1)\n{src}"))
        .unwrap_or_else(|e| panic!("{e}"));
}

fn add_err(env: &mut Environment, src: &str) -> KernelError {
    env.add_source(&format!("(kernel-format 1)\n{src}"))
        .expect_err("declaration should be rejected")
}

fn def_eq(env: &Environment, a: &str, b: &str) -> bool {
    env.is_def_eq(&t(a), &t(b))
        .unwrap_or_else(|e| panic!("{a} / {b}: {e}"))
}

fn infer(env: &Environment, src: &str) -> String {
    let ty = env.infer(&t(src)).unwrap_or_else(|e| panic!("{src}: {e}"));
    print_term(&ty, &[])
}

fn normal(env: &Environment, src: &str) -> String {
    print_term(&env.normalise(&t(src)).unwrap(), &[])
}

// ---- Naturals --------------------------------------------------------------------------------

#[test]
fn nat_arithmetic_computes_through_the_recursor() {
    let env = std_env();
    assert!(def_eq(&env, "(Nat.add two two)", "four"));
    assert!(def_eq(&env, "(Nat.mul two two)", "four"));
    assert!(def_eq(&env, "(Nat.add one three)", "(Nat.mul two two)"));
    assert!(def_eq(&env, "(Nat.mul three Nat.zero)", "Nat.zero"));
    assert!(!def_eq(&env, "(Nat.add two two)", "three"));
    assert!(!def_eq(&env, "(Nat.mul two three)", "four"));
    // The last addition inside the multiplication is on numerals, so it reduces natively and
    // the normal form is a literal (accelerated literals, 2026-12-11; it was the unary chain).
    assert_eq!(normal(&env, "(Nat.mul two two)"), "4");
    assert_eq!(
        normal(&env, "(Nat.succ (Nat.succ Nat.zero))"),
        "(Nat.succ (Nat.succ Nat.zero))"
    );
}

#[test]
fn two_plus_two_is_four_by_refl_and_a_false_equation_is_rejected() {
    let mut env = std_env();
    // two_plus_two and two_times_two are in std.kf; Eq is an inductive family in Prop.
    assert_eq!(infer(&env, "(Eq Nat (Nat.add two two) four)"), "Prop");
    assert_eq!(
        infer(&env, "two_plus_two"),
        "(Eq Nat (Nat.add two two) four)"
    );
    let e = add_err(
        &mut env,
        "(def bad (Eq Nat (Nat.add two two) three) (Eq.refl Nat four))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `bad`: type mismatch: `(Eq.refl Nat four)` was expected to have type `(Eq Nat (Nat.add two two) three)`, found type `(Eq Nat four four)`"
    );
}

#[test]
fn recursor_types_are_generated_lean_style() {
    let env = std_env();
    assert_eq!(
        infer(&env, "(const Nat.rec 1)"),
        "(pi ((motive (pi ((t Nat)) (Type 0))) (zero (motive Nat.zero)) (succ (pi ((_ Nat) (ih (motive #0))) (motive (Nat.succ #1)))) (t Nat)) (motive t))"
    );
    // Eq: parameters A a, index b, one minor premise with no fields.
    assert_eq!(
        infer(&env, "(const Eq.rec 2)"),
        "(pi ((A (Type 0)) (a A) (motive (pi ((_ A) (t (Eq A a #0))) (Type 1))) (refl (motive a (Eq.refl A a))) (_ A) (t (Eq A a #0))) (motive #1 t))"
    );
    // The order of declarations: type former, constructors, recursor.
    let names: Vec<String> = env.names().iter().map(|n| n.to_string()).collect();
    let at = |n: &str| names.iter().position(|m| m == n).unwrap();
    assert!(at("Nat") < at("Nat.zero") && at("Nat.succ") < at("Nat.rec"));
}

#[test]
fn a_polymorphic_recursor_needs_its_level() {
    let env = std_env();
    let e = env.infer(&t("Nat.rec")).unwrap_err();
    assert_eq!(
        e.to_string(),
        "constant `Nat.rec` expects 1 universe level argument(s), found 0"
    );
}

#[test]
fn a_recursor_applied_to_a_non_constructor_stays_stuck() {
    let mut env = std_env();
    add(&mut env, "(axiom k Nat)");
    // add recurses on its second argument: it computes on `k + 0` but not on `0 + k`.
    assert!(def_eq(&env, "(Nat.add k Nat.zero)", "k"));
    assert!(def_eq(&env, "(Nat.add k one)", "(Nat.succ k)"));
    assert!(!def_eq(&env, "(Nat.add Nat.zero k)", "k"));
    assert!(!def_eq(&env, "(Nat.add one k)", "(Nat.succ k)"));
    let nf = normal(&env, "(Nat.add Nat.zero k)");
    assert!(nf.starts_with("((const Nat.rec 1) "), "{nf}");
    assert!(nf.ends_with(" k)"), "{nf}");
    // And `0 + k = k` is not provable by refl.
    assert!(add_err(
        &mut env,
        "(def z (Eq Nat (Nat.add Nat.zero k) k) (Eq.refl Nat k))"
    )
    .to_string()
    .contains("type mismatch"));
}

// ---- Equality, False, Or, And, Exists --------------------------------------------------------

#[test]
fn eq_casts_into_type_and_symm_trans_check() {
    let mut env = std_env();
    add(
        &mut env,
        "(axiom P (-> Nat (Type 0)))
         (axiom p4 (P four))
         ; A cast along 2 + 2 = 4, into Type.
         (def p22 (P (Nat.add two two)) (Eq.cast Nat P four (Nat.add two two) (Eq.symm Nat (Nat.add two two) four two_plus_two) p4))
         (def four_eq (Eq Nat four (Nat.mul two two)) (Eq.symm Nat (Nat.mul two two) four two_times_two))
         (def chain (Eq Nat (Nat.add two two) (Nat.mul two two))
           (Eq.trans Nat (Nat.add two two) four (Nat.mul two two) two_plus_two four_eq))",
    );
    // The cast computes: refl casts to the identity.
    assert!(def_eq(&env, "p22", "p4"));
    assert!(def_eq(
        &env,
        "(Eq.cast Nat P four four (Eq.refl Nat four) p4)",
        "p4"
    ));
    // ...but on an opaque proof it is stuck.
    add(&mut env, "(axiom h (Eq Nat four four))");
    assert!(!def_eq(&env, "(Eq.cast Nat P four four h p4)", "p4"));
    // Proofs rest on h only when they use it.
    assert!(env.axioms_of(&Name::new("chain")).unwrap().is_empty());
    let ax: Vec<String> = env
        .axioms_of(&Name::new("p22"))
        .unwrap()
        .into_iter()
        .map(|n| n.to_string())
        .collect();
    assert_eq!(ax, ["P", "p4"]);
}

#[test]
fn false_eliminates_into_any_sort() {
    let mut env = std_env();
    assert_eq!(
        infer(&env, "(const False.rec 3)"),
        "(pi ((motive (pi ((t False)) (Type 2))) (t False)) (motive t))"
    );
    add(
        &mut env,
        "(def absurd (pi ((C (Type 0)) (a Prop)) (-> a (Not a) C))
           (fun ((C (Type 0)) (a Prop) (h a) (n (Not a))) (False.elim C (n h))))
         (def not_false (Not False) (fun ((h False)) h))",
    );
    assert_eq!(infer(&env, "(False.elim Nat)"), "(-> False Nat)");
}

#[test]
fn or_does_not_eliminate_into_type() {
    let mut env = std_env();
    assert!(env
        .get(&Name::new("Or.rec"))
        .unwrap()
        .level_params
        .is_empty());
    let e = env.infer(&t("(const Or.rec 1)")).unwrap_err();
    assert_eq!(
        e.to_string(),
        "`Or.rec` eliminates only into Prop: `Or` is a proposition that has more than one constructor, so it cannot be eliminated into a higher sort"
    );
    // Without a level, a motive into Type does not fit the Prop motive.
    let e = add_err(
        &mut env,
        "(def toNat (pi ((a Prop) (b Prop)) (-> (Or a b) Nat))
           (fun ((a Prop) (b Prop) (h (Or a b)))
             (Or.rec a b (fun ((_ (Or a b))) Nat) (fun ((x a)) Nat.zero) (fun ((y b)) one) h)))",
    );
    assert!(
        e.to_string().contains(
            "argument `(fun ((_ (Or a b))) Nat)` was expected to have type `(pi ((t (Or a b))) Prop)`, found type `(-> (Or a b) (Type 0))`"
        ),
        "{e}"
    );
    // Into Prop it is fine: Or is commutative.
    add(
        &mut env,
        "(def Or.comm (pi ((a Prop) (b Prop)) (-> (Or a b) (Or b a)))
           (fun ((a Prop) (b Prop) (h (Or a b)))
             (Or.rec a b (fun ((_ (Or a b))) (Or b a)) (fun ((x a)) (Or.inr b a x)) (fun ((y b)) (Or.inl b a y)) h)))",
    );
}

#[test]
fn and_and_exists_prove_things_in_prop() {
    let mut env = std_env();
    add(
        &mut env,
        "(def And.left (pi ((a Prop) (b Prop)) (-> (And a b) a))
           (fun ((a Prop) (b Prop) (h (And a b))) ((const And.rec 0) a b (fun ((_ (And a b))) a) (fun ((x a) (y b)) x) h)))
         (def And.swap (pi ((a Prop) (b Prop)) (-> (And a b) (And b a)))
           (fun ((a Prop) (b Prop) (h (And a b)))
             ((const And.rec 0) a b (fun ((_ (And a b))) (And b a)) (fun ((x a) (y b)) (And.intro b a y x)) h)))
         ; There is a number whose double is four.
         (def half_of_four (Exists Nat (fun ((n Nat)) (Eq Nat (Nat.add n n) four)))
           (Exists.intro Nat (fun ((n Nat)) (Eq Nat (Nat.add n n) four)) two (Eq.refl Nat four)))
         ; Exists eliminates into Prop.
         (def Exists.elim
           (pi ((A (Type 0)) (P (-> A Prop)) (Q Prop)) (-> (Exists A P) (pi ((w A)) (-> (P w) Q)) Q))
           (fun ((A (Type 0)) (P (-> A Prop)) (Q Prop) (h (Exists A P)) (k (pi ((w A)) (-> (P w) Q))))
             (Exists.rec A P (fun ((_ (Exists A P))) Q) k h)))",
    );
    // And is a syntactic subsingleton (all fields are proofs): it has large elimination.
    assert_eq!(
        env.get(&Name::new("And.rec")).unwrap().level_params.len(),
        1
    );
    // Exists is not: its witness is data.
    let e = env.infer(&t("(const Exists.rec 1)")).unwrap_err();
    assert_eq!(
        e.to_string(),
        "`Exists.rec` eliminates only into Prop: `Exists` is a proposition that has a constructor `Exists.intro` whose field 1 (`w`) is neither a proof nor an index, so it cannot be eliminated into a higher sort"
    );
    // A wrong witness is rejected.
    let e = add_err(
        &mut env,
        "(def bad (Exists Nat (fun ((n Nat)) (Eq Nat (Nat.add n n) four)))
           (Exists.intro Nat (fun ((n Nat)) (Eq Nat (Nat.add n n) four)) three (Eq.refl Nat four)))",
    );
    assert!(e.to_string().contains("argument type mismatch"), "{e}");
}

// ---- Indexed families ------------------------------------------------------------------------

const VEC: &str = "
(inductive Unit () (Type 0) (Unit.unit Unit))
(inductive Vec ((A (Type 0))) (-> Nat (Type 0))
  (Vec.nil (Vec A Nat.zero))
  (Vec.cons (pi ((n Nat)) (-> A (Vec A n) (Vec A (Nat.succ n))))))
; The motive: Unit at length zero, A at a successor length. A type computed by Nat.rec into Type 1.
(def HeadTy (-> (Type 0) Nat (Type 0))
  (fun ((A (Type 0)) (m Nat)) ((const Nat.rec 2) (fun ((_ Nat)) (Type 0)) Unit (fun ((k Nat) (ih (Type 0))) A) m)))
(def Vec.head (pi ((A (Type 0)) (n Nat)) (-> (Vec A (Nat.succ n)) A))
  (fun ((A (Type 0)) (n Nat) (v (Vec A (Nat.succ n))))
    ((const Vec.rec 1) A (fun ((m Nat) (_ (Vec A m))) (HeadTy A m))
      Unit.unit
      (fun ((k Nat) (x A) (xs (Vec A k)) (ih (HeadTy A k))) x)
      (Nat.succ n) v)))
";

#[test]
fn vec_head_is_defined_only_on_non_empty_vectors() {
    let mut env = std_env();
    add(&mut env, VEC);
    assert_eq!(infer(&env, "(Vec Nat two)"), "(Type 0)");
    let v = "(Vec.cons Nat one three (Vec.cons Nat Nat.zero four (Vec.nil Nat)))";
    assert_eq!(infer(&env, v), "(Vec Nat (Nat.succ one))");
    assert!(def_eq(&env, &format!("(Vec.head Nat one {v})"), "three"));
    // The empty vector has the wrong length index.
    let e = add_err(
        &mut env,
        "(def h Nat (Vec.head Nat Nat.zero (Vec.nil Nat)))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `h`: argument type mismatch in `(Vec.head Nat Nat.zero (Vec.nil Nat))`: argument `(Vec.nil Nat)` was expected to have type `(Vec Nat (Nat.succ Nat.zero))`, found type `(Vec Nat Nat.zero)`"
    );
    // So does a vector of length two claimed to have length one.
    assert!(env
        .infer(&t(&format!("(Vec.head Nat Nat.zero {v})")))
        .is_err());
}

const MONEY: &str = "
(inductive Currency () (Type 0) (GBP Currency) (EUR Currency))
(inductive Money () (-> Currency (Type 0))
  (Money.mk (pi ((c Currency)) (-> Nat (Money c)))))
(def Money.amount (pi ((c Currency)) (-> (Money c) Nat))
  (fun ((c Currency) (m (Money c)))
    ((const Money.rec 1) (fun ((c Currency) (_ (Money c))) Nat) (fun ((c Currency) (n Nat)) n) c m)))
(def Money.add (pi ((c Currency)) (-> (Money c) (Money c) (Money c)))
  (fun ((c Currency) (x (Money c)) (y (Money c)))
    (Money.mk c (Nat.add (Money.amount c x) (Money.amount c y)))))
";

#[test]
fn money_adds_only_within_a_currency() {
    let mut env = std_env();
    add(&mut env, MONEY);
    add(
        &mut env,
        "(def sum_gbp (Eq (Money GBP) (Money.add GBP (Money.mk GBP two) (Money.mk GBP two)) (Money.mk GBP four))
           (Eq.refl (Money GBP) (Money.mk GBP four)))",
    );
    assert!(!def_eq(&env, "(Money.mk GBP four)", "(Money.mk EUR four)"));
    let e = add_err(
        &mut env,
        "(def mixed (Money GBP) (Money.add GBP (Money.mk GBP two) (Money.mk EUR two)))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `mixed`: argument type mismatch in `(Money.add GBP (Money.mk GBP two) (Money.mk EUR two))`: argument `(Money.mk EUR two)` was expected to have type `(Money GBP)`, found type `(Money EUR)`"
    );
}

// ---- Records ---------------------------------------------------------------------------------

#[test]
fn a_record_is_a_one_constructor_inductive_with_projections() {
    let mut env = std_env();
    add(
        &mut env,
        "(inductive Point () (Type 0) (Point.mk (pi ((x Nat) (y Nat)) Point)))
         (def Point.x (-> Point Nat)
           (fun ((p Point)) ((const Point.rec 1) (fun ((_ Point)) Nat) (fun ((x Nat) (y Nat)) x) p)))
         (def Point.y (-> Point Nat)
           (fun ((p Point)) ((const Point.rec 1) (fun ((_ Point)) Nat) (fun ((x Nat) (y Nat)) y) p)))
         (axiom q Point)",
    );
    assert!(def_eq(&env, "(Point.x (Point.mk one two))", "one"));
    assert!(def_eq(&env, "(Point.y (Point.mk one two))", "two"));
    // No η for records yet (deferred): a point is not its rebuilt projections.
    assert!(!def_eq(&env, "(Point.mk (Point.x q) (Point.y q))", "q"));
}

#[test]
fn recursive_fields_under_binders_get_functional_hypotheses() {
    let mut env = std_env();
    add(
        &mut env,
        "(inductive Tree () (Type 0) (Tree.leaf Tree) (Tree.node (-> (-> Nat Tree) Tree)))
         ; The depth of the leftmost branch (child zero).
         (def Tree.left (-> Tree Nat)
           (fun ((t Tree))
             ((const Tree.rec 1) (fun ((_ Tree)) Nat) Nat.zero
               (fun ((f (-> Nat Tree)) (ih (-> Nat Nat))) (Nat.succ (ih Nat.zero))) t)))",
    );
    assert_eq!(
        infer(&env, "(const Tree.rec 1)"),
        "(pi ((motive (pi ((t Tree)) (Type 0))) (leaf (motive Tree.leaf)) (node (pi ((_ (-> Nat Tree)) (ih (pi ((_ Nat)) (motive (#1 #0))))) (motive (Tree.node #1)))) (t Tree)) (motive t))"
    );
    assert!(def_eq(
        &env,
        "(Tree.left (Tree.node (fun ((n Nat)) (Tree.node (fun ((m Nat)) Tree.leaf)))))",
        "two"
    ));
}

// ---- Rejected declarations -------------------------------------------------------------------

#[test]
fn a_non_positive_inductive_is_rejected() {
    let mut env = std_env();
    let e = add_err(
        &mut env,
        "(inductive Bad () (Type 0) (Bad.mk (-> (-> Bad False) Bad)))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `Bad`: field 1 of constructor `Bad.mk` has a non-positive occurrence of `Bad`: `(-> Bad False)` (`Bad` may not appear to the left of an arrow)"
    );
    // Nothing was added.
    for n in ["Bad", "Bad.mk", "Bad.rec"] {
        assert!(env.get(&Name::new(n)).is_none(), "{n}");
    }
    // Hiding the negative occurrence behind a definition does not help.
    add(
        &mut env,
        "(def Neg (-> (Type 0) (Type 0)) (fun ((X (Type 0))) (-> X Nat)))",
    );
    let e = add_err(
        &mut env,
        "(inductive Bad () (Type 0) (Bad.mk (-> (Neg Bad) Bad)))",
    );
    assert!(matches!(e.kind, ErrorKind::NonPositive { .. }), "{e}");
}

#[test]
fn a_constructor_targeting_the_wrong_family_is_rejected() {
    let mut env = std_env();
    let e = add_err(&mut env, "(inductive T () (Type 0) (T.mk (-> Nat Nat)))");
    assert_eq!(
        e.to_string(),
        "in declaration `T`: constructor `T.mk` must return `T` applied to its parameters (unchanged) and indices, found `Nat`"
    );
    // Parameters must be passed through unchanged.
    let e = add_err(
        &mut env,
        "(inductive L ((A (Type 0))) (Type 0) (L.mk (L Nat)))",
    );
    assert!(
        matches!(e.kind, ErrorKind::WrongConstructorTarget { .. }),
        "{e}"
    );
    // Including in recursive fields.
    let e = add_err(
        &mut env,
        "(inductive L ((A (Type 0))) (Type 0) (L.mk (-> (L Nat) (L A))))",
    );
    assert!(matches!(e.kind, ErrorKind::InvalidOccurrence { .. }), "{e}");
}

#[test]
fn a_field_at_too_high_a_universe_is_rejected() {
    let mut env = std_env();
    let e = add_err(
        &mut env,
        "(inductive Big () (Type 0) (Big.mk (-> (Type 0) Big)))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `Big`: field 1 of constructor `Big.mk` has type `(Type 0)` in `(Type 1)`, which is larger than the family's sort `(Type 0)`"
    );
    // One universe up it is fine.
    add(
        &mut env,
        "(inductive Big () (Type 1) (Big.mk (-> (Type 0) Big)))",
    );
    // A family in Prop is exempt (Exists in std.kf has a data field).
    add(
        &mut env,
        "(inductive Inhabited () Prop (Inhabited.mk (-> (Type 0) Inhabited)))",
    );
}

#[test]
fn nested_occurrences_are_not_supported_yet() {
    let mut env = std_env();
    add(&mut env, "(inductive List ((A (Type 0))) (Type 0) (List.nil (List A)) (List.cons (-> A (List A) (List A))))");
    let e = add_err(
        &mut env,
        "(inductive Rose () (Type 0) (Rose.node (-> (List Rose) Rose)))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `Rose`: field 1 of constructor `Rose.node` uses `Rose` other than as `Rose` applied to its parameters and indices: `(List Rose)` (nested and non-uniform occurrences are not supported)"
    );
}

#[test]
fn other_malformed_declarations_are_rejected() {
    let mut env = std_env();
    let e = add_err(&mut env, "(inductive X () (-> Nat Nat))");
    assert_eq!(
        e.to_string(),
        "in declaration `X`: the type of inductive `X` must be a sort after its parameters and indices, found `Nat`"
    );
    // Names already taken, by the family, a constructor or the recursor.
    let e = add_err(&mut env, "(inductive Y () (Type 0) (one Y))");
    assert_eq!(
        e.to_string(),
        "in declaration `Y`: duplicate declaration: `one` is already declared"
    );
    let e = add_err(&mut env, "(inductive Z () (Type 0) (Z.mk Z) (Z.mk Z))");
    assert!(matches!(e.kind, ErrorKind::DuplicateDeclaration(_)), "{e}");
    // Constructor types are type-checked.
    let e = add_err(&mut env, "(inductive W () (Type 0) (W.mk (-> one W)))");
    assert!(matches!(e.kind, ErrorKind::NotAType { .. }), "{e}");
    // Mutual declarations are not supported yet.
    let ty = |n: &str| InductiveType {
        name: Name::new(n),
        ty: Term::type_(0),
        ctors: vec![],
    };
    let e = env
        .add(Decl::Inductive(InductiveDecl {
            params: vec![],
            types: vec![ty("Even"), ty("Odd")],
        }))
        .unwrap_err();
    assert_eq!(
        e.to_string(),
        "in declaration `Even`: mutual inductive declarations are not supported yet: expected one type former, found 2"
    );
}

#[test]
fn inductives_need_the_impredicative_rule() {
    let mut env = Environment::with_prop_rule(PropRule::Predicative);
    let e = add_err(&mut env, "(inductive Nat () (Type 0) (Nat.zero Nat))");
    assert_eq!(
        e.to_string(),
        "in declaration `Nat`: inductive `Nat` cannot be declared while Prop is predicative: its recursor quantifies over a motive into Prop"
    );
}

// ---- Format ----------------------------------------------------------------------------------

#[test]
fn inductive_declarations_round_trip_through_the_format() {
    let src = format!("{STD}{VEC}{MONEY}");
    let decls = parse_file(&src).unwrap();
    let printed = print_file(&decls);
    let reparsed = parse_file(&printed).unwrap();
    assert_eq!(decls, reparsed);
    assert_eq!(printed, print_file(&reparsed));
    assert!(printed.contains(
        "(inductive Vec ((A (Type 0))) (-> Nat (Type 0)) (Vec.nil (Vec A Nat.zero)) (Vec.cons (pi ((n Nat)) (-> A (Vec A n) (Vec A (Nat.succ n))))))"
    ));
    assert!(printed.contains("(inductive False () Prop)"));
    // The printed file checks, and recursors were never written in it.
    let mut env = Environment::new();
    env.add_source(&printed).unwrap();
    assert!(!printed.contains("(inductive Nat.rec"));
    // A malformed constructor is a parse error with a position.
    let e = parse_file("(kernel-format 1)\n(inductive T () (Type 0) T.mk)").unwrap_err();
    assert_eq!(
        (e.line, e.message.as_str()),
        (2, "expected a constructor (name type)")
    );
}

// ---- A guarantee in Prop: an invariant of a toy transition system ---------------------------

const TOY: &str = "
; State: a record of two counters.
(inductive State () (Type 0) (State.mk (pi ((a Nat) (b Nat)) State)))
(def State.a (-> State Nat)
  (fun ((s State)) ((const State.rec 1) (fun ((_ State)) Nat) (fun ((a Nat) (b Nat)) a) s)))
(def State.b (-> State Nat)
  (fun ((s State)) ((const State.rec 1) (fun ((_ State)) Nat) (fun ((a Nat) (b Nat)) b) s)))
(def init State (State.mk Nat.zero Nat.zero))

; The step relation: one action, tick, incrementing both counters.
(inductive Step () (-> State State Prop)
  (Step.tick (pi ((s State)) (Step s (State.mk (Nat.succ (State.a s)) (Nat.succ (State.b s)))))))

; Reachability from init.
(inductive Reach () (-> State Prop)
  (Reach.init (Reach init))
  (Reach.step (pi ((s State) (t State)) (-> (Reach s) (Step s t) (Reach t)))))

; The invariant: the counters agree.
(def Inv (-> State Prop) (fun ((s State)) (Eq Nat (State.a s) (State.b s))))

; Every step preserves it (case analysis on Step, by its recursor).
(def step_preserves (pi ((s State) (t State)) (-> (Step s t) (Inv s) (Inv t)))
  (fun ((s State) (t State) (h (Step s t)))
    ((const Step.rec 0) (fun ((s State) (t State) (_ (Step s t))) (-> (Inv s) (Inv t)))
      (fun ((s State) (hs (Inv s))) (Eq.congr Nat Nat Nat.succ (State.a s) (State.b s) hs))
      s t h)))

; So it holds on every reachable state (induction on Reach, by its recursor).
(def invariant_holds (pi ((s State)) (-> (Reach s) (Inv s)))
  (fun ((s State) (r (Reach s)))
    (Reach.rec (fun ((s State) (_ (Reach s))) (Inv s))
      (Eq.refl Nat Nat.zero)
      (fun ((s State) (t State) (hr (Reach s)) (hst (Step s t)) (ih (Inv s))) (step_preserves s t hst ih))
      s r)))
";

#[test]
fn an_invariant_holds_on_all_reachable_states() {
    let mut env = std_env();
    add(&mut env, TOY);
    assert_eq!(
        infer(&env, "invariant_holds"),
        "(pi ((s State)) (-> (Reach s) (Inv s)))"
    );
    // The proof rests on no axioms.
    assert!(env
        .axioms_of(&Name::new("invariant_holds"))
        .unwrap()
        .is_empty());
    // Reach has two constructors: Prop-only. Step's one field is an index: large elimination.
    assert!(env
        .get(&Name::new("Reach.rec"))
        .unwrap()
        .level_params
        .is_empty());
    assert_eq!(
        env.get(&Name::new("Step.rec")).unwrap().level_params.len(),
        1
    );
    // A wrong base case is rejected: init's counters are zero, not one.
    let e = add_err(
        &mut env,
        "(def wrong (pi ((s State)) (-> (Reach s) (Inv s)))
           (fun ((s State) (r (Reach s)))
             (Reach.rec (fun ((s State) (_ (Reach s))) (Inv s))
               (Eq.refl Nat one)
               (fun ((s State) (t State) (hr (Reach s)) (hst (Step s t)) (ih (Inv s))) (step_preserves s t hst ih))
               s r)))",
    );
    assert!(
        e.to_string().contains("argument `(Eq.refl Nat one)`"),
        "{e}"
    );
}
