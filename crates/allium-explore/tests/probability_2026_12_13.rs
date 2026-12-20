//! Finite probability (decided 2026-12-13: probabilistic fairness in scope). The kernel computes
//! exact probabilities of finite distributions and checks a proof, or a refutation, of a claim
//! about the program's own choices (the Lean ground truth for Fineract's OTP alphabet,
//! allium-rnd frontier/lean-pivot/LeanPivot/Probabilistic/OtpAlphabet.lean: `Q` has probability
//! 2/36, `W` none, so uniformity is refuted); the explorer computes, on a finite scope, the exact
//! probability of reaching an event, the least and greatest over schedulers; a fairness promise
//! names its kind.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, LibrarySource, Options, Request, Word};
use std::path::Path;

const P1: &str = include_str!("fixtures/race-gallery/p1-otp-alphabet.allium");
const LIVE: &str = include_str!("fixtures/2026-12-13/liveness.allium");
const LIBRARIES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../allium-pkg/tests/fixtures/library-2026-12-12-evening");

fn options() -> Options {
    let libraries = ["log", "store", "kafka-3-7-1", "queue"]
        .iter()
        .map(|l| {
            let path = Path::new(LIBRARIES).join(l).join(format!("{l}.allium"));
            LibrarySource { name: path.display().to_string(), text: std::fs::read_to_string(&path).unwrap() }
        })
        .collect();
    Options { scope: Scope { state_cap: 200_000, ..Scope::default() }, proofs: vec![], libraries, imports: None, record: None, no_recheck: false, failed_proofs: None }
}

fn run(src: &str, scope: &str) -> Result<Ledger, Vec<String>> {
    let req = Request { scope: Some(scope.into()), ..Request::default() };
    run_with(src, &options(), &req)
}

fn ledger(src: &str, scope: &str) -> Ledger {
    run(src, scope).unwrap_or_else(|e| panic!("{}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str, cell: &[&str]) -> CellVerdict {
    let want = Cell { bindings: cell.iter().map(|s| s.to_string()).collect(), alts: vec![] };
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {:?}", l.entries.iter().map(|e| &e.name).collect::<Vec<_>>()));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell {want:?} in {:?}", e.cells.iter().map(|c| &c.cell).collect::<Vec<_>>())).clone()
}

#[test]
fn the_otp_ground_truth_is_reproduced_in_the_kernel_with_no_axiom() {
    let l = ledger(P1, "one-token");
    let fineract = ["fineract-alphabet"];
    // Uniformity is refuted by a proof the kernel checked, at the first character that breaks it.
    let u = verdict(&l, "each-character-equally-likely", &fineract);
    assert_eq!(u.word, Word::Refuted, "{}", l.human());
    assert_eq!(u.bound, "fails at ch = q");
    assert!(u.proof.contains("the kernel checked `each-character-equally-likely.$refuted`"), "{}", u.proof);
    assert!(u.depends_on.iter().any(|d| d.starts_with("no axiom")), "{:?}", u.depends_on);
    // The search agrees: a violation in the start state.
    assert!(u.search.contains("a violation in 0 steps"), "{}", u.search);
    // Q has probability 2/36 and W none (OtpAlphabet.lean `q_twice`, `w_never`).
    for claim in ["otp.q-twice", "otp.w-never"] {
        let v = verdict(&l, claim, &fineract);
        assert_eq!(v.word, Word::ProvedComputed, "{claim}: {}", l.human());
        assert!(v.depends_on.iter().any(|d| d.starts_with("no axiom")), "{claim}: {:?}", v.depends_on);
    }
    // The alphabet as meant: uniform, proved; and Q is no longer twice as likely.
    let intended = ["intended-alphabet"];
    assert_eq!(verdict(&l, "each-character-equally-likely", &intended).word, Word::ProvedComputed);
    assert_eq!(verdict(&l, "otp.q-twice", &intended).word, Word::Refuted);
}

#[test]
fn the_likeliest_token_is_computed_exactly_by_the_explorer() {
    let l = ledger(P1, "one-token");
    // Two characters: (2/36)^2 = 1/324, four times the intended 1/1296.
    let f = verdict(&l, "no-token-likelier-than-intended", &["fineract-alphabet"]);
    assert_eq!(f.word, Word::ProbabilityExactly, "{}", l.human());
    assert_eq!(f.bound, "1/324 (claimed <= 1/1296: fails under every scheduler, 4 times the bound)");
    let i = verdict(&l, "no-token-likelier-than-intended", &["intended-alphabet"]);
    assert_eq!(i.bound, "1/1296 (claimed <= 1/1296: holds under every scheduler)");
}

const COIN: &str = r#"import core exclude [Event]
type Event = heads | tails

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

contract Flips(out : AppendLog(Event))
  guarantee seldom-heads :
    probability(emitted(out) |> contains(heads)) <= 1 / 3
end

component Flipper(out : AppendLog(Event))
  satisfies Flips(out)
  state done : Boolean := false

  action flip-third
    () -> when done == false
          then do
                 b <- bernoulli(1 / 3)
                 match b
                   true -> out.append(heads)
                   false -> out.append(tails)
                 end,
                 done := true
               end
          end
  end

  action flip-half
    () -> when done == false
          then do
                 b <- bernoulli(1 / 2)
                 match b
                   true -> out.append(heads)
                   false -> out.append(tails)
                 end,
                 done := true
               end
          end
  end
end

component Table(out : AppendLog(Event))
  satisfies Flips(out)
  flipper = Flipper(out := out)
end

deploy
  system = Table(out := Ledger(Event))
end

def once = scope(sizes := { }, depth := 1)
-- (surface: 2026-12-13)
"#;

#[test]
fn the_scheduler_s_choice_gives_a_range() {
    // The scheduler picks the coin; each draw follows its weights.
    let l = ledger(COIN, "once");
    let v = verdict(&l, "seldom-heads", &[]);
    assert_eq!(v.word, Word::ProbabilityBetween, "{}", l.human());
    assert_eq!(v.bound, "at worst 1/2 (claimed <= 1/3: holds under some schedulers and fails under others, 3/2 times the bound)");
    // One line per instance size, with the figure under a uniformly random scheduler, an
    // assumption (decided 2026-12-19, B3 and T7): each coin half the time, (1/3 + 1/2) / 2 = 5/12,
    // in floating point with its error stated.
    assert!(v.search.contains("By instance size: no open types: at worst 1/2; about 0.416667 (in floating point, error under "), "{}", v.search);
    assert!(v.search.contains(") under a uniformly random scheduler (an assumption: every action enabled in a state equally likely)"), "{}", v.search);
    // With one coin only, one number.
    let one = COIN.replace("  action flip-half\n    () -> when done == false\n          then do\n                 b <- bernoulli(1 / 2)\n                 match b\n                   true -> out.append(heads)\n                   false -> out.append(tails)\n                 end,\n                 done := true\n               end\n          end\n  end\n", "");
    assert_ne!(one, COIN);
    let l = ledger(&one, "once");
    let v = verdict(&l, "seldom-heads", &[]);
    assert_eq!((v.word, v.bound.as_str()), (Word::ProbabilityExactly, "1/3 (claimed <= 1/3: holds under every scheduler)"));
}

#[test]
fn a_distribution_that_does_not_sum_to_one_gives_no_number() {
    let src = COIN.replace("bernoulli(1 / 3)", "bernoulli(3 / 2)");
    let l = ledger(&src, "once");
    let v = verdict(&l, "seldom-heads", &[]);
    assert_eq!(v.word, Word::UnknownWithin, "{}", l.human());
    assert!(v.search.contains("weigh 3/2 in all, not one"), "{}", v.search);
}

#[test]
fn uniform_of_nothing_is_refused() {
    let src = P1.replace("def otp-character(alphabet : List(Alphanumeric)) : Distribution(Alphanumeric) = uniform(alphabet)", "def otp-character(alphabet : List(Alphanumeric)) : Distribution(Alphanumeric) = uniform([])");
    assert_ne!(src, P1);
    let errs = run(&src, "one-token").map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("`uniform([])` is no distribution"), "{errs}");
}

#[test]
fn a_fairness_promise_must_name_its_kind() {
    let src = LIVE.replace("  state begun(j : Job) : Boolean := false\n", "  state begun(j : Job) : Boolean := false\n  guarantee works : fair\n");
    assert_ne!(src, LIVE);
    let errs = run(&src, "small").map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("a fairness promise names its kind (decided 2026-12-13): `fair(weak)` or `fair(strong)`"), "{errs}");
    let src = LIVE.replace("  state begun(j : Job) : Boolean := false\n", "  state begun(j : Job) : Boolean := false\n  guarantee works : fair(sometimes)\n");
    let errs = run(&src, "small").map(|_| ()).unwrap_err().join("\n");
    assert!(errs.contains("`fair(sometimes)`: a fairness promise names its kind"), "{errs}");
}

#[test]
fn strong_fairness_stops_the_worker_dithering() {
    // Weak fairness lets the worker dither between pause and resume for ever (`finish` is
    // enabled only while ready); strong fairness, its own promise, makes it finish.
    let weak = ledger(LIVE, "small");
    let w = verdict(&weak, "finishes-every-job: frame advances", &[]);
    assert_eq!(w.word, Word::FailsLoop, "{}", weak.human());
    assert!(w.rests_on[0].contains("`worker` writes no fairness promise: weak fairness of its own actions is assumed"), "{:?}", w.rests_on);
    let src = LIVE.replace("  state begun(j : Job) : Boolean := false\n", "  state begun(j : Job) : Boolean := false\n  guarantee works : fair(strong)\n");
    let strong = ledger(&src, "small");
    let s = verdict(&strong, "finishes-every-job: frame advances", &[]);
    assert_eq!(s.word, Word::NoViolationWithin, "{}", strong.human());
    assert!(s.rests_on[0].starts_with("fairness: strong fairness on the actions of `worker` only"), "{:?}", s.rests_on);
    assert!(s.rests_on[0].contains("`worker` promises strong fairness of its own actions (`worker.works`)"), "{:?}", s.rests_on);
    // Kinds the search does not check yet say so, and fall back to weak.
    let src = LIVE.replace("  state begun(j : Job) : Boolean := false\n", "  state begun(j : Job) : Boolean := false\n  guarantee works : fair(probabilistic)\n");
    let p = ledger(&src, "small");
    let v = verdict(&p, "finishes-every-job: frame advances", &[]);
    assert_eq!(v.word, Word::FailsLoop);
    assert!(v.rests_on[0].contains("promises probabilistic fairness (`worker.works`), which is not yet checked; weak fairness of its actions is assumed in its place"), "{:?}", v.rests_on);
}
