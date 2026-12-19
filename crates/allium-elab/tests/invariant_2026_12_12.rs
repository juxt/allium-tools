//! Proofs as blocks that satisfy the library contract `Invariant` (allium-rnd DECISIONS.md
//! 2026-12-12, "proofs satisfy the `Invariant` contract; open pieces supplied as blocks"), on the
//! payment intake fixture, whose `replies-match-store` is the worked example's `holds`.
//!
//! Every verdict here is the kernel's: a promise linked to a proof is proved only where the
//! kernel checked `init`, `step` and `complete` and the proof's value.

use allium_elab::compose::{compose, LibraryFile};
use allium_elab::invariant::invariant_shape;
use allium_elab::proofs::{read_proof_file, Discharge, Verdict};
use allium_elab::record::{Book, Kind};
use allium_elab::{ElabError, Elaborated};

const SPEC: &str = include_str!("../../allium-surface/tests/fixtures/2026-12-11/PaymentIntakeOnLibrary.allium");
const LIBRARIES: [(&str, &str); 3] = [
    ("log.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/log/log.allium")),
    ("kafka-3-7-1.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/kafka-3-7-1/kafka-3-7-1.allium")),
    ("store.allium", include_str!("../../allium-pkg/tests/fixtures/library-2026-12-11/store/store.allium")),
];

const DUAL: &str = "ledger-db = TransactionalStore, out = payments-out";
const CACHE: &str = "ledger-db = VolatileStore, out = payments-out";

fn spec() -> String {
    SPEC.lines().filter(|l| !l.starts_with("import ")).collect::<Vec<_>>().join("\n")
}

fn design(src: &str, choice: &str) -> Result<Elaborated, Vec<ElabError>> {
    let spec = allium_surface::parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let libs: Vec<LibraryFile> = LIBRARIES.iter().map(|(p, t)| LibraryFile { path: p.to_string(), spec: allium_surface::parse(t).unwrap() }).collect();
    let ds = compose(&spec, &libs)?;
    let d = ds.iter().find(|d| d.choice_text() == choice).unwrap_or_else(|| panic!("no design {choice}"));
    allium_elab::elaborate_composition(d)
}

fn messages(r: Result<Elaborated, Vec<ElabError>>) -> Vec<String> {
    match r {
        Ok(_) => panic!("expected an error"),
        Err(es) => es.into_iter().map(|e| e.message).collect(),
    }
}

fn prove(e: &mut Elaborated, gs: &[&str]) -> Vec<Verdict> {
    let file = read_proof_file("(proofs (settings (source.acks all-in-sync)))").unwrap();
    e.check_proofs(&file, gs).unwrap_or_else(|m| panic!("{m}"))
}

#[test]
fn the_library_contract_leaves_holds_open_and_guarantees_three() {
    let s = invariant_shape();
    assert_eq!(s.contract, "Invariant");
    assert_eq!(s.opens, vec![("holds".to_string(), 1)]);
    let gs: Vec<&str> = s.guarantees.iter().map(|(g, _)| g.as_str()).collect();
    assert_eq!(gs, ["init", "step", "complete"]);
}

#[test]
fn supplying_a_name_the_contract_does_not_have_lists_what_it_asks_for() {
    let src = spec().replace("  holds(s)\n", "  strengthen(s)\n    auto\n  end\n  holds(s)\n");
    let ms = messages(design(&src, DUAL));
    assert_eq!(
        ms,
        ["`strengthen` is not something `Invariant` leaves open or guarantees; it asks for `holds(_)` (left open: a definition to supply); proofs of `init`, `step` and `complete` (each `auto` unless supplied)"]
    );
    // In the component, against the contracts it satisfies.
    let src = spec().replace("  -- ── PRIVATE: HOW THE PROMISES ARE KEPT", "  same-answer\n    auto\n  end\n\n  -- ── PRIVATE: HOW THE PROMISES ARE KEPT");
    let ms = messages(design(&src, DUAL));
    assert_eq!(
        ms,
        ["`same-answer` is not something a contract `PaymentIntake` satisfies leaves open or guarantees: `PaymentService` asks for proofs of `same-key-same-answer`, `same-entry-for-each-transfer`, `paid-means-debited` and `decisions-match-ledger` (each `auto` unless supplied)"]
    );
    // A proof must supply `holds`.
    let src = spec().replace(
        "  holds(s)\n    Transfer |> all(t -> Answer |> all(a -> (s.replies ++ s.replies.unsent) |> contains(answered(x, y) -> x == t and y == a) implies s.answer(key(t)) == some(a)))\n  end\n",
        "  complete\n    auto\n  end\n",
    );
    let ms = messages(design(&src, DUAL));
    assert_eq!(ms, ["proof `replies-match-store` must supply `holds`: what the invariant is, the creative part, is not left to automation (`holds(s) ... end`)"]);
}

#[test]
fn by_naming_a_proof_of_another_promise_is_a_type_error() {
    let src = spec().replace("\nsame-key-same-answer by replies-match-store\n", "\npaid-means-debited by replies-match-store\n");
    let ms = messages(design(&src, DUAL));
    assert_eq!(
        ms,
        ["type error: `replies-match-store` satisfies `Invariant(PaymentIntake, same-key-same-answer)`, so it is a proof of `same-key-same-answer`; `paid-means-debited` needs a proof that satisfies `Invariant(PaymentIntake, paid-means-debited)`"]
    );
    // A proof that does not exist.
    let src = spec().replace("\nsame-key-same-answer by replies-match-store\n", "\nsame-key-same-answer by no-such-proof\n");
    assert_eq!(messages(design(&src, DUAL)), ["there is no proof `no-such-proof`"]);
}

#[test]
fn with_a_transactional_store_and_the_dual_write_the_promise_is_proved_through_the_proof() {
    let mut e = design(&spec(), DUAL).unwrap();
    let v = &prove(&mut e, &["same-key-same-answer"])[0];
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    let i = v.invariant.as_ref().unwrap();
    assert_eq!(i.proof, "replies-match-store");
    assert!(i.value.is_some());
    assert!(i.open_steps.is_empty());
    assert!(v.obligations.iter().all(|(_, d)| *d == Discharge::Search), "{:?}", v.obligations);
    // `complete` used the prelude's fact turning "every contained answer matches the store" into
    // `all-equal`, and the log's own step the rule for taking a pending message.
    let used = |h: &str| i.used.iter().find(|(x, _)| x.contains(h)).and_then(|(_, u)| u.clone()).unwrap_or_default();
    assert!(used("(`complete`)").iter().any(|u| u.contains("List.agree-all-equal")), "{:?}", i.used);
    assert!(used("payments-out.append(m)").iter().any(|u| u.contains("List.concat-take")), "{:?}", i.used);
    // It rests on the world's conditions, never on a prelude axiom.
    assert!(v.rests_on.iter().any(|a| a == "key.where"), "{:?}", v.rests_on);
    assert!(v.rests_on.iter().all(|a| !a.starts_with("List.") && !a.starts_with("Invariant")), "{:?}", v.rests_on);
    assert!(e.internal.is_empty(), "{:?}", e.internal);
}

#[test]
fn where_a_step_breaks_holds_the_proof_does_not_satisfy_invariant_and_names_the_step() {
    // A cache that forgets on its own restart, and a store that keeps only landed writes.
    for (choice, step) in [(CACHE, "ledger-db.restarts"), ("ledger-db = DurableStore, out = payments-out", "intake.restarts")] {
        let mut e = design(&spec(), choice).unwrap();
        let v = &prove(&mut e, &["same-key-same-answer"])[0];
        assert!(v.checked.is_none(), "{choice}");
        let i = v.invariant.as_ref().unwrap();
        assert_eq!(i.open_steps, [step], "{choice}");
        assert!(i.value.is_none());
        // `init` and `complete` still closed: only the step fails.
        assert!(v.obligations.iter().any(|(h, d)| h.contains("(`complete`)") && *d == Discharge::Search));
        assert!(e.internal.is_empty(), "{:?}", e.internal);
    }
}

/// The prelude with `List.any-weaken-concat`'s premises the other way round: a library fact that
/// changed after a proof was recorded.
fn changed_prelude() -> String {
    let p = allium_elab::PRELUDE;
    let stmt = "    (-> (List.any B R1 (List.filter-map A B f c))\n        (pi ((x B)) (-> (R1 x) (R2 x)))\n";
    let swapped = "    (-> (pi ((x B)) (-> (R1 x) (R2 x)))\n        (List.any B R1 (List.filter-map A B f c))\n";
    let binders = "        (h (List.any B R1 (List.filter-map A B f c))) (pr (pi ((x B)) (-> (R1 x) (R2 x)))))";
    let swapped_binders = "        (pr (pi ((x B)) (-> (R1 x) (R2 x)))) (h (List.any B R1 (List.filter-map A B f c))))";
    assert!(p.contains(stmt) && p.contains(binders), "the prelude's `List.any-weaken-concat` changed: update this test");
    p.replace(stmt, swapped).replace(binders, swapped_binders)
}

fn recorded(entries: Vec<allium_elab::record::Entry>) -> Book {
    Book { enabled: true, accept: false, recheck: false, entries, cell: DUAL.into(), notes: Vec::new(), changed: false }
}

/// The record of every obligation of the proof, from a first run.
fn first_record() -> Vec<allium_elab::record::Entry> {
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(Vec::new());
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    e.record.entries.clone()
}

/// Each obligation's declaration and its value in the kernel's text format, by headline.
fn declared(e: &Elaborated, v: &Verdict) -> Vec<(String, String)> {
    v.declarations
        .iter()
        .map(|(h, d)| {
            let info = e.core.env.get(&allium_kernel::Name::new(d)).unwrap_or_else(|| panic!("{d} is not in the kernel"));
            let allium_kernel::env::ConstantKind::Definition { value, .. } = &info.kind else { panic!("{d} is not a definition") };
            (h.clone(), allium_kernel::format::print_term(value, &[]))
        })
        .collect()
}

#[test]
fn the_proof_record_is_written_replayed_regenerated_and_reports_a_changed_fact() {
    // First run: every obligation recorded, as new, each with its script and kernel term.
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(Vec::new());
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    assert!(e.record.changed);
    assert!(!e.record.notes.is_empty() && e.record.notes.iter().all(|n| n.kind == Kind::New));
    let entries = e.record.entries.clone();
    assert!(entries.iter().all(|x| x.term.is_some()), "an entry without its term");
    let complete = entries.iter().find(|x| x.obligation.contains("(`complete`)")).unwrap().clone();
    assert!(complete.facts.iter().any(|(f, _)| f == "List.agree-all-equal"), "{complete:?}");
    // The file: text and back.
    let text = Book { entries: entries.clone(), ..Default::default() }.text("PaymentIntakeOnLibrary.allium");
    let mut back = Book::parse(&text).unwrap();
    let mut want = entries.clone();
    back.sort_by(|a, b| a.obligation.cmp(&b.obligation));
    want.sort_by(|a, b| a.obligation.cmp(&b.obligation));
    assert_eq!(back, want);

    // Second run: every recorded proof replays, nothing to write.
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries.clone());
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    assert!(!e.record.changed);
    assert!(e.record.notes.iter().all(|n| n.kind == Kind::Same), "{:?}", e.record.notes);

    // A missing entry is regenerated and reported as new; the rest replay.
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries.iter().filter(|x| x.obligation != complete.obligation).cloned().collect());
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    assert!(e.record.changed);
    let new: Vec<&str> = e.record.notes.iter().filter(|n| n.kind == Kind::New).map(|n| n.obligation.as_str()).collect();
    assert_eq!(new, [complete.obligation.as_str()]);

    // A library fact changed since the proof was recorded: the replay fails, the difference is
    // reported, and nothing is silently accepted in its place.
    let prelude = changed_prelude();
    allium_elab::with_prelude(&prelude, || {
        let mut e = design(&spec(), DUAL).unwrap();
        e.record = recorded(entries.clone());
        let v = &prove(&mut e, &["same-key-same-answer"])[0];
        assert!(v.checked.is_none(), "a proof resting on a changed fact was accepted");
        let lines: Vec<String> = e.record.notes.iter().filter(|n| n.obligation == complete.obligation).map(|n| n.line()).collect();
        assert!(lines.iter().any(|l| l.contains("the fact `List.any-weaken-concat` the recorded proof applied has changed since it was recorded")), "{lines:?}");
        assert!(lines.iter().any(|l| l.contains("no longer checks")), "{lines:?}");
        let open = v.obligations.iter().find(|(h, _)| h == &complete.obligation).unwrap();
        assert!(matches!(&open.1, Discharge::Open(w) if w.contains("no longer checks")), "{open:?}");
        assert!(!e.record.changed, "the record was rewritten without --accept-proofs");
    });
}

/// The record keeps the kernel's term as a cache (working answer 1): a proof that replays from it
/// costs the kernel's check and no search, and is the term proved before, not another one.
#[test]
fn a_recorded_proof_replays_without_search_and_gives_the_same_term() {
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(Vec::new());
    let v = prove(&mut e, &["same-key-same-answer"]).remove(0);
    let before = declared(&e, &v);
    let entries = e.record.entries.clone();

    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries.clone());
    e.engine.dump = Some(allium_elab::engine::Dump::default());
    let v = prove(&mut e, &["same-key-same-answer"]).remove(0);
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    let searches = e.engine.dump.as_ref().unwrap().records.iter().filter(|r| r.starts_with("search:")).count();
    assert_eq!(searches, 0, "a recorded proof was searched for");
    assert!(e.record.notes.iter().all(|n| n.kind == Kind::Same), "{:?}", e.record.notes);
    let after = declared(&e, &v);
    assert_eq!(after.len(), before.len());
    for ((h, b), (_, a)) in before.iter().zip(&after) {
        assert_eq!(a, b, "{h}: replay gave another term");
        let entry = entries.iter().find(|x| &x.obligation == h).unwrap_or_else(|| panic!("{h} is not recorded"));
        let cached = allium_elab::record::codec::decode(entry.term.as_deref().unwrap()).unwrap();
        assert_eq!(&allium_kernel::format::print_term(&cached, &[]), a, "{h}: the record holds another term");
    }
}

/// A recorded fact whose statement no longer matches its fingerprint (as if the library changed)
/// must not be trusted through the cached term: the script is replayed by search with only the
/// recorded facts, and the record says both that the fact changed and that it searched.
#[test]
fn replay_of_a_record_whose_fact_changed_falls_back_to_search_and_says_so() {
    let mut entries = first_record();
    let complete = entries.iter_mut().find(|x| x.obligation.contains("(`complete`)")).unwrap();
    let fact = complete.facts.iter_mut().find(|(f, _)| f == "List.agree-all-equal").unwrap();
    fact.1 = "0000000000000000".into();
    let headline = complete.obligation.clone();

    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries);
    e.engine.dump = Some(allium_elab::engine::Dump::default());
    let v = prove(&mut e, &["same-key-same-answer"]).remove(0);
    // The fact did not really change, so the restricted search finds the recorded proof again.
    assert!(v.checked.is_some(), "{:?}", v.obligations);
    let lines: Vec<String> = e.record.notes.iter().filter(|n| n.obligation == headline).map(|n| n.line()).collect();
    assert!(lines.iter().any(|l| l.contains("the fact `List.agree-all-equal` the recorded proof applied has changed")), "{lines:?}");
    assert!(lines.iter().any(|l| l.starts_with("replayed by search") && l.contains("a fact it applied changed (List.agree-all-equal)")), "{lines:?}");
    // Every other obligation replayed from its term; only `complete` was searched, and with only
    // the facts its record names.
    assert!(e.record.notes.iter().filter(|n| n.obligation != headline).all(|n| n.kind == Kind::Same), "{:?}", e.record.notes);
    let searches: Vec<&String> = e.engine.dump.as_ref().unwrap().records.iter().filter(|r| r.starts_with("search:")).collect();
    assert!(!searches.is_empty() && searches.iter().all(|r| r.lines().next().unwrap().contains(", only [")), "{searches:?}");
    // The changed fingerprint stands until the proof is accepted.
    assert!(!e.record.changed);
}

/// The replay of a record by its term does not look at the script; where asked, automation with
/// every fact runs too, and a script that is not what it finds is reported.
#[test]
fn where_asked_automation_reruns_and_a_script_that_differs_is_reported() {
    let mut edited = first_record();
    let settle = edited.iter_mut().find(|x| x.obligation.starts_with("action `settle [some(a)](t)`")).unwrap();
    settle.script.push(allium_elab::script::Used::Cases { on: "a `Reply`".into() });
    // Not asked: the term replays.
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(edited.clone());
    prove(&mut e, &["same-key-same-answer"]);
    assert!(e.record.notes.iter().all(|n| n.kind == Kind::Same), "{:?}", e.record.notes);
    // Asked: the difference is reported, and only there.
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = Book { recheck: true, ..recorded(edited) };
    prove(&mut e, &["same-key-same-answer"]);
    let differs: Vec<String> = e.record.notes.iter().filter(|n| matches!(n.kind, Kind::Differs { .. })).map(|n| n.line()).collect();
    assert_eq!(differs.len(), 1, "{:?}", e.record.notes);
    assert!(differs[0].starts_with("DIFFERENCE: `replies-match-store`, action `settle [some(a)](t)` preserves `replies-match-store`"), "{}", differs[0]);
}

/// A record written before 2026-12-16 (counted `used` lines, no term) still reads: each count
/// becomes that many applications, and the run replays it by search and fills in the term.
#[test]
fn a_record_in_the_earlier_format_is_converted_and_replayed() {
    let old = "proof replies-match-store\n  cell ledger-db = TransactionalStore, out = payments-out\n    obligation `replies-match-store` holds initially\n      used the search's bookkeeping alone (no fact, no case split)\n    obligation x\n      used cases on whether two `Transfer` are equal (x2)\n      used fact `List.any-concat-left`\n      fact List.any-concat-left 9f0c2b1d4e5a6f70\n";
    let es = Book::parse(old).unwrap();
    assert!(es[0].script.is_empty() && es[0].term.is_none());
    assert_eq!(es[1].script.len(), 3);
    assert_eq!(es[1].used(), ["cases on whether two `Transfer` are equal (x2)", "fact `List.any-concat-left`"]);

    let entries: Vec<_> = first_record().into_iter().map(|x| allium_elab::record::Entry { term: None, ..x }).collect();
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries);
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    assert!(e.record.notes.iter().all(|n| matches!(&n.kind, Kind::Searched { why } if why == "no kernel term was recorded")), "{:?}", e.record.notes);
    assert!(e.record.changed && e.record.entries.iter().all(|x| x.term.is_some()));
}

#[test]
fn a_step_block_by_cases_on_the_event_covers_every_event_of_the_cell() {
    let anchor = "implies s.answer(key(t)) == some(a)))\n  end\n";
    assert_eq!(spec().matches(anchor).count(), 1);
    let with = |block: &str| spec().replace(anchor, &format!("{anchor}{block}"));
    // `auto` in each arm, `_` for the rest: the same as leaving `step` to automation.
    let src = with("  step(s, e)\n    match e\n      settle(_) -> auto\n      intake.restarts -> auto\n      _ -> auto\n    end\n  end\n");
    let mut e = design(&src, DUAL).unwrap();
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    // An event no arm covers stays open, with why.
    let src = with("  step(s, e)\n    match e\n      settle(_) -> auto\n    end\n  end\n");
    let mut e = design(&src, DUAL).unwrap();
    let v = &prove(&mut e, &["same-key-same-answer"])[0];
    assert!(v.checked.is_none(), "{:?}", v.obligations);
    let why = v.obligations.iter().find_map(|(h, d)| match d {
        Discharge::Open(w) if h.starts_with("action `commit(p)`") => Some(w.clone()),
        _ => None,
    });
    assert_eq!(why.as_deref(), Some("no arm of the `step` block's `match e` covers `commit(p)` (add one, or `_ -> auto`)"));
    // A proof by cases inside an arm is read, and said to be not yet checked.
    let src = with("  step(s, e)\n    match e\n      settle(t) -> match answer(key(t))\n        some(_) -> auto\n        none -> auto\n      end\n      _ -> auto\n    end\n  end\n");
    let mut e = design(&src, DUAL).unwrap();
    let v = &prove(&mut e, &["same-key-same-answer"])[0];
    assert!(v.checked.is_none());
    assert!(v.obligations.iter().any(|(h, d)| h.starts_with("action `settle [some(a)](t)`") && matches!(d, Discharge::Open(w) if w.contains("not yet supported"))), "{:?}", v.obligations);
    // A block whose body is not a proof.
    let src = with("  init\n    true\n  end\n");
    assert_eq!(messages(design(&src, DUAL)), ["`true` is not a proof: a proof is `auto`, or `match` by cases with a proof in each arm (the block `init` in proof `replies-match-store`)"]);
}

/// Proving the intake's proof with automation, and again from its record (a measurement, not a
/// gate; run with `--ignored --nocapture`). Before 2026-12-16 a recorded obligation cost a search
/// restricted to its facts and another with every fact, so at least the search time below.
#[test]
#[ignore]
fn proving_time_from_the_record_is_measured() {
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(Vec::new());
    let started = std::time::Instant::now();
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    let searched = started.elapsed();
    let entries = e.record.entries.clone();
    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries);
    let started = std::time::Instant::now();
    assert!(prove(&mut e, &["same-key-same-answer"])[0].checked.is_some());
    let replayed = started.elapsed();
    assert!(e.record.notes.iter().all(|n| n.kind == Kind::Same));
    eprintln!("proving by search {searched:?}; from the record {replayed:?}");
}

/// The proof record is keyed by a 64-bit checksum, not a cryptographic hash, because nothing in
/// it is trusted (soundness hardening, 2026-12-19): a cached term goes through the kernel before it
/// is used. Here every fact's fingerprint still matches, but one obligation's cached term is
/// another obligation's proof. The kernel must refuse it, and the obligation must not be
/// discharged by that term.
#[test]
fn a_recorded_term_is_never_accepted_without_the_kernel() {
    let mut entries = first_record();
    assert!(entries.len() >= 2, "the test needs two recorded obligations");
    let wrong = entries.iter().find(|x| x.term.is_some()).unwrap().clone();
    let target = entries.iter_mut().find(|x| x.obligation != wrong.obligation && x.term.is_some() && x.term != wrong.term).expect("another obligation with another term");
    target.term = wrong.term.clone();
    let headline = target.obligation.clone();
    let bogus = allium_kernel::format::print_term(&allium_elab::record::codec::decode(wrong.term.as_deref().unwrap()).unwrap(), &[]);

    let mut e = design(&spec(), DUAL).unwrap();
    e.record = recorded(entries);
    let v = prove(&mut e, &["same-key-same-answer"]).remove(0);
    // Whatever discharged the obligation, it was not the swapped term.
    for (h, value) in declared(&e, &v) {
        if h == headline {
            assert_ne!(value, bogus, "{h}: the swapped term was accepted");
        }
    }
    let notes: Vec<String> = e.record.notes.iter().filter(|n| n.obligation == headline).map(|n| n.line()).collect();
    assert!(!notes.is_empty() && notes.iter().all(|l| !l.contains("replays as recorded")), "{notes:?}");
}
