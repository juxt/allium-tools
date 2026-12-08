//! Integration tests for the milestone-1 kernel, written in the textual kernel format.
//! Since milestone 2 `Prop` is impredicative by default; the predicative rule is tested
//! explicitly.

use allium_kernel::format::{parse_file, parse_term, print_file, print_term};
use allium_kernel::{Environment, ErrorKind, KernelError, Name, PropRule, Term};

const PRELUDE: &str = include_str!("prelude.kf");
/// The milestone-1 prelude as it was, which checks under both rules.
const PRELUDE_PREDICATIVE: &str = include_str!("prelude_predicative.kf");

fn prelude_with(src: &str, rule: PropRule) -> Environment {
    let mut env = Environment::with_prop_rule(rule);
    env.add_source(src)
        .unwrap_or_else(|e| panic!("prelude: {e}"));
    env
}

fn prelude() -> Environment {
    prelude_with(PRELUDE, PropRule::default())
}

fn t(src: &str) -> Term {
    parse_term(src).unwrap_or_else(|e| panic!("{src}: {e}"))
}

fn def_eq(env: &Environment, a: &str, b: &str) -> bool {
    env.is_def_eq(&t(a), &t(b))
        .unwrap_or_else(|e| panic!("{a} / {b}: {e}"))
}

fn infer(env: &Environment, src: &str) -> String {
    let ty = env.infer(&t(src)).unwrap_or_else(|e| panic!("{src}: {e}"));
    print_term(&ty, &[])
}

fn add_err(env: &mut Environment, src: &str) -> KernelError {
    let src = format!("(kernel-format 1)\n{src}");
    env.add_source(&src)
        .expect_err("declaration should be rejected")
}

// ---- Sorts --------------------------------------------------------------------------------

#[test]
fn sorts_have_the_next_sort_as_type() {
    let env = Environment::new();
    assert_eq!(infer(&env, "Prop"), "(Type 0)");
    assert_eq!(infer(&env, "(Type 0)"), "(Type 1)");
    assert_eq!(infer(&env, "(Type 7)"), "(Type 8)");
    // A closed level expression is accepted and compared by what it denotes.
    assert_eq!(infer(&env, "(sort (max 1 3))"), "(sort (succ (max 1 3)))");
    assert!(env.check(&t("(sort (max 1 3))"), &t("(Type 3)")).is_ok());
}

#[test]
fn no_sort_is_its_own_type() {
    let env = Environment::new();
    for s in ["Prop", "(Type 0)", "(Type 4)"] {
        let e = env.check(&t(s), &t(s)).unwrap_err();
        assert!(matches!(e.kind, ErrorKind::TypeMismatch { .. }), "{s}: {e}");
    }
    let mut env = Environment::new();
    let e = add_err(&mut env, "(def TypeInType (Type 0) (Type 0))");
    assert_eq!(
        e.to_string(),
        "in declaration `TypeInType`: type mismatch: `(Type 0)` was expected to have type `(Type 0)`, found type `(Type 1)`"
    );
    // No cumulativity either: Type 0 does not inhabit Type 2.
    assert!(env.check(&t("(Type 0)"), &t("(Type 2)")).is_err());
}

#[test]
fn pi_types_live_at_the_max_of_their_parts() {
    let env = Environment::new();
    assert_eq!(infer(&env, "(-> Prop Prop)"), "(Type 0)");
    assert_eq!(infer(&env, "(pi ((A (Type 0))) (-> A A))"), "(Type 1)");
    assert_eq!(infer(&env, "(-> (Type 2) Prop)"), "(Type 3)");
}

#[test]
fn universe_parameters_are_rejected() {
    let env = Environment::new();
    let e = env.infer(&t("(sort u)")).unwrap_err();
    assert_eq!(
        e.to_string(),
        "universe parameter `u` is not supported: only closed levels are accepted"
    );
    let e = env.infer(&t("(fun ((A (sort (max 1 v)))) A)")).unwrap_err();
    assert!(e.to_string().contains("`v`"));
}

// ---- Prop: impredicative by default, predicative as an option ------------------------------

#[test]
fn prop_is_impredicative_by_default() {
    assert_eq!(PropRule::default(), PropRule::Impredicative);
    assert_eq!(Environment::new().prop_rule(), PropRule::Impredicative);
    // The prelude's Leibniz equality is a proposition.
    assert_eq!(infer(&prelude(), "(Eq Nat two two)"), "Prop");
}

#[test]
fn predicative_prop_rejects_quantifying_over_types_into_prop() {
    let mut env = Environment::with_prop_rule(PropRule::Predicative);
    env.add_axiom("P", Term::prop()).unwrap();
    // Prop over Prop is fine under either rule.
    assert_eq!(infer(&env, "(-> P P)"), "Prop");
    let e = add_err(&mut env, "(def all (Type 0) (pi ((A (Type 0))) P))");
    assert_eq!(
        e.to_string(),
        "in declaration `all`: `(pi ((A (Type 0))) P)` quantifies over a domain in `(Type 1)` to produce a proposition; Prop is predicative in this kernel, so the domain must itself be a proposition"
    );
}

#[test]
fn impredicative_prop_accepts_it_at_prop() {
    let mut env = Environment::with_prop_rule(PropRule::Impredicative);
    env.add_axiom("P", Term::prop()).unwrap();
    assert_eq!(infer(&env, "(pi ((A (Type 0))) P)"), "Prop");
    assert_eq!(infer(&env, "(pi ((Q Prop)) (-> Q Q))"), "Prop");
}

#[test]
fn switching_to_impredicative_prop_keeps_every_checked_type() {
    // Every Π the predicative rule accepts gets the same sort under the impredicative rule,
    // so the switch only enlarges what checks. Check it on the whole prelude.
    let pred = prelude_with(PRELUDE_PREDICATIVE, PropRule::Predicative);
    let impred = prelude_with(PRELUDE_PREDICATIVE, PropRule::Impredicative);
    for name in pred.names() {
        let c = Term::constant(name.clone(), vec![]);
        assert_eq!(pred.infer(&c).unwrap(), impred.infer(&c).unwrap());
        let ty = &pred.get(name).unwrap().ty;
        assert_eq!(pred.infer(ty).unwrap(), impred.infer(ty).unwrap(), "{name}");
    }
}

// ---- Polymorphic identity and composition --------------------------------------------------

#[test]
fn identity_and_composition_apply_and_check() {
    let mut env = prelude();
    env.add_source(
        "(kernel-format 1) (axiom T (Type 0)) (axiom t T) (axiom U (Type 0)) (axiom g (-> T U))",
    )
    .unwrap();
    assert_eq!(infer(&env, "id"), "(pi ((A (Type 0))) (-> A A))");
    assert_eq!(infer(&env, "(id T)"), "(-> T T)");
    assert_eq!(infer(&env, "(id T t)"), "T");
    assert!(def_eq(&env, "(id T t)", "t"));
    assert_eq!(infer(&env, "(compose T T U g (id T))"), "(-> T U)");
    assert!(def_eq(&env, "(compose T T U g (id T) t)", "(g t)"));
    assert!(def_eq(&env, "(compose T T T (id T) (id T) t)", "t"));
    // id at its own type is a universe error: (pi ((A (Type 0))) (-> A A)) is in Type 1.
    let e = env
        .infer(&t("(id (pi ((A (Type 0))) (-> A A)))"))
        .unwrap_err();
    assert!(matches!(e.kind, ErrorKind::ArgumentMismatch { .. }), "{e}");
}

// ---- Church encodings and conversion by evaluation ----------------------------------------

#[test]
fn church_booleans_compute() {
    let env = prelude();
    assert!(def_eq(&env, "(not (not true))", "true"));
    assert!(def_eq(&env, "(not true)", "false"));
    assert!(def_eq(&env, "(and true false)", "false"));
    assert!(def_eq(&env, "(and true (not false))", "true"));
    assert!(!def_eq(&env, "true", "false"));
    assert!(!def_eq(&env, "(and true true)", "false"));
}

#[test]
fn church_numerals_compute() {
    let env = prelude();
    assert!(def_eq(&env, "(add two two)", "four"));
    assert!(def_eq(&env, "(mul two two)", "four"));
    assert!(def_eq(&env, "(add one three)", "(mul two two)"));
    assert!(!def_eq(&env, "(add two two)", "three"));
    assert!(!def_eq(&env, "(add two one)", "four"));
}

#[test]
fn normal_forms_are_fully_unfolded() {
    let env = prelude();
    let two = env.normalise(&t("(add one one)")).unwrap();
    assert_eq!(
        print_term(&two, &[]),
        "(fun ((A (Type 0)) (s (-> A A)) (z A)) (s (s z)))"
    );
    assert_eq!(two, env.normalise(&t("two")).unwrap());
}

#[test]
fn proofs_by_evaluation_check() {
    let mut env = prelude();
    // two_plus_two, two_times_two and not_not_true are in the prelude; a false one fails.
    let e = add_err(
        &mut env,
        "(def bad (Eq Nat (add two two) three) (refl Nat four))",
    );
    assert_eq!(
        e.to_string(),
        "in declaration `bad`: type mismatch: `(refl Nat four)` was expected to have type `(Eq Nat (add two two) three)`, found type `(Eq Nat four four)`"
    );
}

#[test]
fn let_binds_a_value_visible_to_conversion() {
    let mut env = prelude();
    env.add_source("(kernel-format 1) (axiom T (Type 0)) (axiom t T)")
        .unwrap();
    // `X` is T by definition, so `t : X` checks.
    assert_eq!(infer(&env, "(let (X (Type 0) T) (id X t))"), "T");
    assert!(def_eq(
        &env,
        "(let (n Nat (add one one)) (add n n))",
        "four"
    ));
    env.add_source("(kernel-format 1) (def t2 (let (X (Type 0) T) X) t)")
        .unwrap();
}

// ---- δ-unfolding ----------------------------------------------------------------------------

#[test]
fn definitions_unfold_and_axioms_do_not() {
    let mut env = Environment::new();
    env.add_source(
        "(kernel-format 1)
         (axiom T (Type 0))
         (axiom a T)
         (axiom b T)
         (def c T a)
         (def T2 (Type 0) T)
         (def d T2 c)",
    )
    .unwrap();
    assert!(def_eq(&env, "c", "a"));
    assert!(def_eq(&env, "d", "a"));
    assert!(!def_eq(&env, "a", "b"));
    assert!(!def_eq(&env, "c", "b"));
    // Checking `d : T2` needed T2 to unfold to T; `a : T2` checks for the same reason.
    assert!(env.check(&t("a"), &t("T2")).is_ok());
    // Two different axioms of the same type are never identified.
    env.add_source("(kernel-format 1) (axiom S (Type 0))")
        .unwrap();
    assert!(!def_eq(&env, "S", "T"));
    assert!(env.check(&t("a"), &t("S")).is_err());
}

#[test]
fn inferred_types_stay_folded() {
    let env = prelude();
    assert_eq!(infer(&env, "(succ two)"), "Nat");
    assert_eq!(infer(&env, "(two Prop)"), "(-> (-> Prop Prop) Prop Prop)");
}

#[test]
fn there_is_no_eta_yet() {
    let mut env = Environment::new();
    env.add_source("(kernel-format 1) (axiom T (Type 0)) (axiom f (-> T T))")
        .unwrap();
    assert!(!def_eq(&env, "(fun ((x T)) (f x))", "f"));
    assert!(def_eq(&env, "(fun ((x T)) (f x))", "(fun ((y T)) (f y))"));
}

// ---- Errors --------------------------------------------------------------------------------

#[test]
fn application_of_a_non_function_is_rejected() {
    let mut env = Environment::new();
    env.add_source("(kernel-format 1) (axiom T (Type 0)) (axiom t T)")
        .unwrap();
    let e = add_err(&mut env, "(def x T (t t))");
    assert_eq!(e.decl, Some(Name::new("x")));
    assert_eq!(
        e.to_string(),
        "in declaration `x`: application of a non-function in `(t t)`: expected `t` to have a Π type, found type `T`"
    );
}

#[test]
fn argument_type_mismatch_is_rejected() {
    let mut env = prelude();
    let e = add_err(&mut env, "(def x Bool (not zero))");
    assert_eq!(
        e.to_string(),
        "in declaration `x`: argument type mismatch in `(not zero)`: argument `zero` was expected to have type `Bool`, found type `Nat`"
    );
    // Inside binders the message uses the binder names.
    let e = add_err(&mut env, "(def y (-> Nat Bool) (fun ((n Nat)) (not n)))");
    assert!(
        e.to_string()
            .contains("argument `n` was expected to have type `Bool`, found type `Nat`"),
        "{e}"
    );
}

#[test]
fn unbound_variable_index_is_rejected() {
    let mut env = Environment::new();
    let e = add_err(&mut env, "(def x (-> Prop Prop) (fun ((p Prop)) #3))");
    assert_eq!(e.kind, ErrorKind::UnboundVariable { index: 3, depth: 1 });
    assert_eq!(
        e.to_string(),
        "in declaration `x`: unbound variable #3: only 1 binder(s) in scope"
    );
    // A bare index in a closed query too.
    assert!(env.infer(&Term::var(0)).is_err());
}

#[test]
fn unknown_constant_is_rejected() {
    let mut env = Environment::new();
    let e = add_err(&mut env, "(axiom x Nat)");
    assert_eq!(e.to_string(), "in declaration `x`: unknown constant `Nat`");
    // Declarations are checked in order: a later name is not yet in scope.
    let e = add_err(&mut env, "(def a (Type 0) B) (def B (Type 0) Prop)");
    assert_eq!(e.to_string(), "in declaration `a`: unknown constant `B`");
}

#[test]
fn a_definition_cannot_refer_to_itself() {
    let mut env = Environment::new();
    let e = add_err(&mut env, "(def loop (Type 0) loop)");
    assert_eq!(e.kind, ErrorKind::UnknownConstant(Name::new("loop")));
}

#[test]
fn duplicate_declaration_is_rejected() {
    let mut env = prelude();
    let e = add_err(&mut env, "(axiom zero Nat)");
    assert_eq!(
        e.to_string(),
        "in declaration `zero`: duplicate declaration: `zero` is already declared"
    );
    // The environment is unchanged: zero is still the definition.
    assert!(env.is_definition(&Name::new("zero")));
}

#[test]
fn non_type_in_type_position_is_rejected() {
    let mut env = prelude();
    let e = add_err(&mut env, "(axiom x zero)");
    assert_eq!(
        e.to_string(),
        "in declaration `x`: expected a type: `zero` should have type `Sort u` for some level, found type `Nat`"
    );
}

#[test]
fn parse_errors_surface_through_the_environment() {
    let mut env = Environment::new();
    let e = env
        .add_source("(kernel-format 1)\n(def x Prop (fun ((p Prop) p))")
        .unwrap_err();
    assert!(matches!(e.kind, ErrorKind::Parse(_)));
    assert!(e.to_string().starts_with("parse error at line 2"), "{e}");
}

// ---- Axiom dependencies (#print axioms) ----------------------------------------------------

#[test]
fn axioms_are_listed_transitively() {
    let mut env = prelude();
    env.add_source(
        "(kernel-format 1)
         (axiom T (Type 0))
         (axiom choose T)
         (axiom unused T)
         (def pick T (id T choose))
         (def pick2 T pick)
         (def idT (-> T T) (fun ((x T)) x))",
    )
    .unwrap();
    let names = |n: &str| -> Vec<String> {
        env.axioms_of(&Name::new(n))
            .unwrap()
            .into_iter()
            .map(|n| n.to_string())
            .collect()
    };
    assert_eq!(names("pick2"), ["T", "choose"]);
    // Axioms reached only through a type count too.
    assert_eq!(names("idT"), ["T"]);
    // An axiom depends on itself and on the axioms in its type.
    assert_eq!(names("choose"), ["T", "choose"]);
    // The prelude's proofs by evaluation rest on no axioms.
    assert!(names("two_plus_two").is_empty());
    assert!(env.axioms_of(&Name::new("nope")).is_err());
}

// ---- Textual format ------------------------------------------------------------------------

#[test]
fn prelude_round_trips_through_the_format() {
    let decls = parse_file(PRELUDE).unwrap();
    let printed = print_file(&decls);
    assert!(printed.starts_with("(kernel-format 1)\n"));
    let reparsed = parse_file(&printed).unwrap();
    assert_eq!(decls, reparsed);
    assert_eq!(printed, print_file(&reparsed));
    // The printed file checks too.
    let mut env = Environment::new();
    env.add_source(&printed).unwrap();
}

#[test]
fn awkward_terms_round_trip() {
    let terms = [
        // Shadowing, so the outer variable must be printed by index.
        Term::lam(
            "x",
            Term::prop(),
            Term::lam("x", Term::prop(), Term::var(1)),
        ),
        // A dependent Π with an anonymous binder.
        Term::pi("_", Term::type_(0), Term::var(0)),
        // A binder that hides a constant of the same name.
        Term::lam(
            "c",
            Term::prop(),
            Term::app(Term::constant("c", vec![]), Term::var(0)),
        ),
        // let, and an open term.
        Term::let_(
            "y",
            Term::prop(),
            Term::var(0),
            Term::app(Term::var(0), Term::var(1)),
        ),
        // Explicit level arguments.
        Term::constant("k", vec![allium_kernel::Level::of_nat(2)]),
    ];
    for term in terms {
        let printed = print_term(&term, &[]);
        assert_eq!(parse_term(&printed).unwrap(), term, "{printed}");
    }
}

#[test]
fn dependent_application_under_binders() {
    let env = prelude();
    let src = "(fun ((A (Type 0)) (B (-> A (Type 0))) (f (pi ((x A)) (B x))) (a A)) (f a))";
    let ty = env.infer(&t(src)).unwrap();
    assert_eq!(
        print_term(&ty, &[]),
        "(pi ((A (Type 0)) (B (-> A (Type 0))) (f (pi ((x A)) (B x))) (a A)) (B a))"
    );
    // The inferred type is itself well formed, and the term checks against it.
    assert_eq!(print_term(&env.infer(&ty).unwrap(), &[]), "(Type 1)");
    env.check(&t(src), &ty).unwrap();
    // Swapping the argument for one of the wrong type is caught, with binder names shown.
    let bad = "(fun ((A (Type 0)) (B (-> A (Type 0))) (f (pi ((x A)) (B x))) (a A)) (f (B a)))";
    let e = env.infer(&t(bad)).unwrap_err();
    assert_eq!(
        e.to_string(),
        "argument type mismatch in `(f (B a))`: argument `(B a)` was expected to have type `A`, found type `(Type 0)`"
    );
}
