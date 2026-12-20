//! The probability engine (day lane item 17, 2026-12-19), driven as the spike of the same day drove
//! it (`prob-spike`, not merged): fixtures written in the surface of 2026-12-13: a draw `do lost <- bernoulli(p) ... end`
//! in each link's delivery. The world forms of the sketch (`chance(p)`, `at-most-chance(p)`,
//! `independent(p)`, a bursty link) cannot be parsed yet, so each is written here as the part the
//! world would insert:
//!
//! - `independent(p)` / `chance(p)`: one delivery action with two weighted outcomes.
//! - `at-most-chance(p)`: the scheduler's choice between that action and a delivery that loses
//!   nothing (weights (0, 1) and (p, 1 - p); sketch-probability section 2).
//! - bursty (Gilbert-Elliott): each link has a good or bad state; the loss chance depends on it,
//!   and after each item the state changes with its own stated odds.
//!
//! The model is specimen 04 cut to the five abstract steps of sketch-probability section 3.

use allium_explore::instance::Scope;
use allium_explore::ledger::{run_with, Cell, CellVerdict, Ledger, Options, Request};

#[derive(Clone, Copy, PartialEq)]
pub enum Timer {
    /// Fires only when nothing for the payment is in flight.
    Patient,
    /// Fires whenever the desk waits (04 as written).
    AnyTime,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Loss {
    /// Each item lost with chance n/d, independently.
    Independent(u64, u64),
    /// Each item lost with some chance in 0..n/d, the world's choice at each draw.
    AtMost(u64, u64),
    /// Good/bad link: loss in good, loss in bad, good to bad, bad to good (each n/d).
    Bursty([(u64, u64); 4]),
}

fn frac((n, d): (u64, u64)) -> String {
    format!("{n} / {d}")
}

/// The fixture: `payments` payments, `retries` resends after the first send, the timer and the
/// loss model; depth `depth`.
pub fn fixture(payments: u32, retries: u32, timer: Timer, loss: Loss, depth: u32) -> String {
    let sends = retries + 1;
    let in_flight_guard = match timer {
        Timer::Patient => ", requests(p) == 0, inbox(p) == 0, replies(p) == 0",
        Timer::AnyTime => "",
    };
    // One delivery action per link (two for a bursty link: one per link state).
    let carry = |name: &str, have: &str, take: &str, give: &str, link: &str, bad: Option<bool>, lose: (u64, u64), flip: Option<(u64, u64)>| -> String {
        let guard = match bad {
            Some(b) => format!(", {link} == {b}"),
            None => String::new(),
        };
        let (flip_draw, flip_stmt) = match flip {
            Some(f) => (
                format!("\n                flip <- bernoulli({})", frac(f)),
                format!(",\n                match flip\n                  true -> {link} := {}\n                  false -> ()\n                end", !bad.unwrap()),
            ),
            None => (String::new(), String::new()),
        };
        format!(
            "\n  action {name}\n    p -> when {have}(p) > 0{guard}\n         then do\n                lost <- bernoulli({}){flip_draw}\n                {have}(p) := {have}(p) - 1,\n                match lost\n                  true -> ()\n                  false -> {take}\n                end{flip_stmt}\n              end\n         end\n  end\n",
            frac(lose)
        ) .replace("{give}", give)
    };
    let take_req = "inbox(p) := inbox(p) + 1";
    let take_rep = "heard(p) := true";
    let (link_state, carries) = match loss {
        Loss::Independent(n, d) | Loss::AtMost(n, d) => (
            String::new(),
            carry("carry-request", "requests", take_req, "", "", None, (n, d), None) + &carry("carry-reply", "replies", take_rep, "", "", None, (n, d), None),
        ),
        Loss::Bursty([lg, lb, gb, bg]) => (
            "  state link-1-bad : Boolean := false\n  state link-2-bad : Boolean := false\n".to_string(),
            carry("carry-request-good", "requests", take_req, "", "link-1-bad", Some(false), lg, Some(gb))
                + &carry("carry-request-bad", "requests", take_req, "", "link-1-bad", Some(true), lb, Some(bg))
                + &carry("carry-reply-good", "replies", take_rep, "", "link-2-bad", Some(false), lg, Some(gb))
                + &carry("carry-reply-bad", "replies", take_rep, "", "link-2-bad", Some(true), lb, Some(bg)),
        ),
    };
    let defs = String::new();
    let safe = match loss {
        Loss::AtMost(..) => {
            "
  action carry-request-losing-nothing
    p -> when requests(p) > 0
         then requests(p) := requests(p) - 1,
              inbox(p) := inbox(p) + 1
         end
  end

  action carry-reply-losing-nothing
    p -> when replies(p) > 0
         then replies(p) := replies(p) - 1,
              heard(p) := true
         end
  end
"
        }
        _ => "",
    };
    format!(
        r#"import core exclude [Event]
entity Payment
type Event = debited(p : Payment) | gave-up(p : Payment)

component Ledger(T : Type) satisfies AppendLog(T)
  on append
    _ -> ()
  end
end

{defs}contract Desk(out : AppendLog(Event))
  guarantee rarely-debited-then-given-up :
    probability(Payment |> any(p -> (emitted(out) |> contains(debited(x) -> x == p))
                                    and (emitted(out) |> contains(gave-up(x) -> x == p)))) <= 1 / 1000
  guarantee rarely-given-up :
    probability(Payment |> any(p -> emitted(out) |> contains(gave-up(x) -> x == p))) <= 1 / 1000
end

component Abstract04(out : AppendLog(Event))
  satisfies Desk(out)
{link_state}  state requests(p : Payment) : Natural := 1
  state inbox(p : Payment) : Natural := 0
  state paid(p : Payment) : Boolean := false
  state replies(p : Payment) : Natural := 0
  state heard(p : Payment) : Boolean := false
  state given-up(p : Payment) : Boolean := false
  state sent(p : Payment) : Natural := 1

{carries}
  action serve-first
    p -> when inbox(p) > 0, paid(p) == false
         then inbox(p) := inbox(p) - 1,
              replies(p) := replies(p) + 1,
              paid(p) := true,
              out.append(debited(p))
         end
  end

  action serve-again
    p -> when inbox(p) > 0, paid(p) == true
         then inbox(p) := inbox(p) - 1,
              replies(p) := replies(p) + 1
         end
  end
{safe}
  action resend
    p -> when heard(p) == false, given-up(p) == false, sent(p) < {sends}{in_flight_guard}
         then sent(p) := sent(p) + 1,
              requests(p) := requests(p) + 1
         end
  end

  action give-up
    p -> when heard(p) == false, given-up(p) == false, sent(p) == {sends}{in_flight_guard}
         then given-up(p) := true,
              out.append(gave-up(p))
         end
  end
end

component Desk04(out : AppendLog(Event))
  satisfies Desk(out)
  desk = Abstract04(out := out)
end

deploy
  system = Desk04(out := Ledger(Event))
end

def run = scope(sizes := {{ Payment: {payments} }}, depth := {depth})

-- (surface: 2026-12-13)
"#
    )
}

fn options() -> Options {
    Options { scope: Scope { state_cap: 5_000_000, ..Scope::default() }, ..Options::default() }
}

pub fn ledger(src: &str) -> Ledger {
    let req = Request { scope: Some("run".into()), ..Request::default() };
    run_with(src, &options(), &req).unwrap_or_else(|e| panic!("{}\n{src}", e.join("\n")))
}

fn verdict(l: &Ledger, claim: &str) -> CellVerdict {
    let want = Cell { bindings: vec![], alts: vec![] };
    let e = l.entries.iter().find(|e| e.name == claim && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {}", l.human()));
    e.cells.iter().find(|v| v.cell == want).unwrap_or_else(|| panic!("no cell in {}", l.human())).clone()
}

/// The figure: "lo" or "lo to hi".
fn figure(l: &Ledger, claim: &str) -> String {
    let v = verdict(l, claim);
    v.bound.split(" (").next().unwrap().to_string()
}

#[test]
fn gate_1_patient_timer_exact_odds() {
    let l = ledger(&fixture(1, 1, Timer::Patient, Loss::Independent(1, 100), 8));
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "29601/100000000", "{}", l.human());
    assert_eq!(figure(&l, "rarely-given-up"), "39601/100000000", "{}", l.human());
}

#[test]
fn gate_1_depth_table() {
    // sketch-probability section 3: d 0-3: 0, 0; 4,5: 1/10000, 0; 6,7: 149/500000, 99/500000.
    let want = [(3, "0", "0"), (4, "1/10000", "0"), (5, "1/10000", "0"), (6, "149/500000", "99/500000"), (7, "149/500000", "99/500000"), (8, "39601/100000000", "29601/100000000"), (10, "39601/100000000", "29601/100000000")];
    for (d, gave, harm) in want {
        let l = ledger(&fixture(1, 1, Timer::Patient, Loss::Independent(1, 100), d));
        assert_eq!((d, figure(&l, "rarely-given-up").as_str(), figure(&l, "rarely-debited-then-given-up").as_str()), (d, gave, harm), "{}", l.human());
    }
}

// "At most" odds: only the worst case is printed (decided 2026-12-19, B3); the best case is still
// computed, and shown per instance size where the figures differ.
#[test]
fn gate_1_at_most_chance() {
    let l = ledger(&fixture(1, 1, Timer::Patient, Loss::AtMost(1, 100), 8));
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "at worst 29701/100000000", "{}", l.human());
}

#[test]
fn gate_1_any_time_timer() {
    let l = ledger(&fixture(1, 1, Timer::AnyTime, Loss::Independent(1, 100), 8));
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "at worst 9999/10000", "{}", l.human());
    assert_eq!(figure(&l, "rarely-given-up"), "at worst 1", "{}", l.human());
    let l = ledger(&fixture(1, 1, Timer::AnyTime, Loss::AtMost(1, 100), 8));
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "at worst 1", "{}", l.human());
}

#[test]
fn gate_2_bursty_link() {
    // Good: loses 1/1000; bad: loses 1/2; good to bad 1/100, bad to good 1/10; both links start
    // good. Hand calculation (spike note): gave up 189161857801/10^16, debited then given up
    // 129261857801/10^16.
    let ge = Loss::Bursty([(1, 1000), (1, 2), (1, 100), (1, 10)]);
    let l = ledger(&fixture(1, 1, Timer::Patient, ge, 8));
    assert_eq!(figure(&l, "rarely-given-up"), "189161857801/10000000000000000", "{}", l.human());
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "129261857801/10000000000000000", "{}", l.human());
    // The same link, independent at its good-state rate: f^2 with f = 2p - p^2, p = 1/1000.
    let l = ledger(&fixture(1, 1, Timer::Patient, Loss::Independent(1, 1000), 8));
    assert_eq!(figure(&l, "rarely-given-up"), "3996001/1000000000000", "{}", l.human());
}

#[test]
fn gate_2_independent_payments() {
    // Payments do not interact under a patient timer, so any of n harmed is 1 - (1 - q)^n with
    // q = 29601/10^8, whatever the interleaving.
    let l = ledger(&fixture(2, 1, Timer::Patient, Loss::Independent(1, 100), 16));
    // The scope holds the instances with one and with two payments: the verdict's figure is the
    // worst (at most odds, decided 2026-12-19, B3), and each size has its own line, exact for
    // both, the same under every scheduler, so the uniform scheduler's figure is the same too.
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "at worst 5919323780799/10000000000000000", "{}", l.human());
    let v = verdict(&l, "rarely-debited-then-given-up");
    assert!(v.search.contains("1 Payment: 29601/100000000; about 2.96010e-4 (in floating point"), "{}", v.search);
    assert!(v.search.contains("2 Payment: 5919323780799/10000000000000000; about 5.91932e-4 (in floating point"), "{}", v.search);
}


// ---- Big fractions where u128 overflows (the spike's gate 3 rows; figures from its Python oracle) --

/// Loss 1/1000 independently, a patient timer, up to two payments with four sends each: u128
/// overflows; the figure is exact in big fractions and matches the oracle (`prob_spike_oracle.py`,
/// `fractions.Fraction`). One payment, then two.
#[test]
fn overflowing_independent_rows_match_the_oracle() {
    let l = ledger(&fixture(2, 3, Timer::Patient, Loss::Independent(1, 1000), 32));
    // Past u128 fractions the uniform scheduler's figure is in floating point, its error stated;
    // the worst and best stay exact (decided 2026-12-19 with the team lead: it is a typical
    // figure, labelled an assumption, and never decides the verdict).
    let v = verdict(&l, "rarely-debited-then-given-up");
    assert!(v.search.contains("(in floating point, error under "), "{}", v.search);
    assert_eq!(
        figure(&l, "rarely-debited-then-given-up"),
        "at worst 29936047983777958257774882447888015999/1000000000000000000000000000000000000000000000000",
        "{}",
        l.human()
    );
    assert_eq!(
        figure(&l, "rarely-given-up"),
        "at worst 31936047983747022209790880447888015999/1000000000000000000000000000000000000000000000000",
        "{}",
        l.human()
    );
}

/// The bursty link, up to two payments with three sends each: u128 overflows; exact as the oracle
/// (the two-payment instance has a range over schedulers, the order of the payments' turns).
#[test]
fn overflowing_bursty_rows_match_the_oracle() {
    let ge = Loss::Bursty([(1, 1000), (1, 2), (1, 100), (1, 10)]);
    let l = ledger(&fixture(2, 2, Timer::Patient, ge, 24));
    assert_eq!(
        figure(&l, "rarely-debited-then-given-up"),
        "at worst 107206664963728726522600845754165983273152047414827999/100000000000000000000000000000000000000000000000000000000",
        "{}",
        l.human()
    );
    assert_eq!(
        figure(&l, "rarely-given-up"),
        "at worst 209080334247002699143431849045231830671152047414827999/100000000000000000000000000000000000000000000000000000000",
        "{}",
        l.human()
    );
}

/// Build time against the size of the odds (run by hand: `-- --ignored build_time --nocapture`).
#[test]
#[ignore]
fn build_time() {
    for d in [10u64, 1000] {
        let t = std::time::Instant::now();
        let l = ledger(&fixture(3, 2, Timer::Patient, Loss::Independent(1, d), 36));
        println!("1/{d}: {:.1} s; {}", t.elapsed().as_secs_f64(), figure(&l, "rarely-given-up").len());
    }
}

/// `match lost == true` in a drawing action (the spike's earlier fixture): computed as `match lost`
/// is, not refused with "the instance gives no value for `Bool.decide`".
#[test]
fn a_match_on_a_comparison_with_true_is_computed() {
    let plain = fixture(1, 1, Timer::Patient, Loss::Independent(1, 100), 8);
    let compared = plain.replace("match lost\n", "match lost == true\n");
    assert_ne!(plain, compared);
    let l = ledger(&compared);
    assert_eq!(figure(&l, "rarely-debited-then-given-up"), "29601/100000000", "{}", l.human());
    assert_eq!(figure(&l, "rarely-given-up"), "39601/100000000", "{}", l.human());
}

/// Other ways of writing the same test on a drawn truth value, and a comparison of a state with
/// `true` inside a drawing action: each is computed, with the same figures as `match lost`.
#[test]
fn other_spellings_of_a_test_on_a_draw_are_computed() {
    let src = fixture(1, 1, Timer::Patient, Loss::Independent(1, 100), 8);
    let forms = [
        ("lost == true in a guard-less match, take compares paid", src.replace("match lost\n                  true -> ()\n                  false -> inbox(p) := inbox(p) + 1", "match lost == true\n                  true -> ()\n                  false -> match paid(p) == true\n                             true -> inbox(p) := inbox(p) + 1\n                             false -> inbox(p) := inbox(p) + 1\n                           end")),
        ("lost == false", src.replace("match lost\n                  true -> ()\n                  false ->", "match lost == false\n                  false -> ()\n                  true ->")),
        ("not lost", src.replace("match lost\n                  true -> ()\n                  false ->", "match not lost\n                  false -> ()\n                  true ->")),
    ];
    for (name, c) in forms {
        assert_ne!(c, src, "{name}");
        let l = run_with(&c, &options(), &Request { scope: Some("run".into()), ..Request::default() }).unwrap_or_else(|e| panic!("{name}: {}", e.join("; ")));
        assert_eq!((figure(&l, "rarely-given-up"), figure(&l, "rarely-debited-then-given-up")), ("39601/100000000".to_string(), "29601/100000000".to_string()), "{name}");
    }
}
