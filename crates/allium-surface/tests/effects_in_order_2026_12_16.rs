//! Effects in one step happen in order (allium-rnd DECISIONS 2026-12-16, core forms Q1). The
//! migration lists every effect whose meaning changes (it reads a place an earlier effect of the
//! same step writes) and rewrites it to keep the meaning it had, never silently.

/// Read in the surface of 2026-12-18, the one these specs are written in: commas between effects
/// and guard conditions, `asserts` (withdrawn since, night plan item 6).
fn dated<R>(f: impl FnOnce() -> R) -> R {
    allium_surface::parser::reading_surface_of(allium_surface::parser::COMMA_SURFACE, f)
}

mod migrate {
    use allium_surface::migrate as m;
    pub fn effects_in_order(src: &str) -> Result<m::Migration, String> {
        super::dated(|| m::effects_in_order(src))
    }
    pub fn migrate(src: &str, types: m::BinderTypes) -> Result<m::Migration, String> {
        super::dated(|| m::migrate(src, types))
    }
    pub fn changed_effects(src: &str) -> Vec<m::ChangedEffect> {
        super::dated(|| m::changed_effects(src))
    }
}


/// Specimen 04's server, written as if its effects still read the state before the step.
const SERVER: &str = "component PaymentServer(requests : QueueOut(Request))
  state ledger.answer(k : IdempotencyKey) : Answer? := none
  state ledger.recorded-at(k : IdempotencyKey) : Natural? := none
  state ledger.taken : Natural := 0

  on requests.deliver
    pay(p) ->
      taken := taken + 1,
      match answer(key(p))
        some(a) -> ()
        none ->
          answer(key(p)) := some(paid),
          recorded-at(key(p)) := some(taken + 1)
      end
  end
end
";

#[test]
fn the_migration_lists_an_effect_whose_meaning_changes_and_rewrites_it() {
    let m = migrate::effects_in_order(SERVER).unwrap();
    let listed: Vec<&String> = m.notes.iter().filter(|n| n.contains("sets earlier in the same step")).collect();
    assert_eq!(listed.len(), 1, "{:?}", m.notes);
    assert_eq!(
        listed[0],
        "line 13: `recorded-at(key(p)) := some(taken + 1)` reads `taken`, which `taken := taken + 1` (line 8) sets earlier in the same step; rewritten to `recorded-at(key(p)) := some(taken)`, keeping its meaning"
    );
    assert!(m.text.contains("          recorded-at(key(p)) := some(taken)\n"), "{}", m.text);
    // `answer(key(p)) := some(paid)` reads nothing an earlier effect wrote: not listed.
    assert!(!m.notes.iter().any(|n| n.contains("`answer(key(p)) := some(paid)` reads")), "{:?}", m.notes);
}

#[test]
fn a_read_of_the_old_value_the_new_one_does_not_give_is_left_to_rewrite_by_hand() {
    // `n - 1` would be exact, but a count's subtraction is checked against the guard alone; the
    // hand rewrite moves the change after the effect that reads the old value.
    let src = "component C\n  state n : Natural := 0\n  state c : Natural := 0\n  action step\n    () -> when n < 2\n          then n := n + 1, c := f(n == 0)\n          end\n  end\nend\n";
    let m = migrate::effects_in_order(src).unwrap();
    assert_eq!(m.text, src);
    assert!(m.notes[0].contains("NOT rewritten: rewrite it by hand (move the change after the effects that read the old value"), "{:?}", m.notes);
    assert!(migrate::changed_effects("component C\n  state n : Natural := 0\n  state c : Natural := 0\n  action step\n    () -> when n < 2\n          then c := f(n == 0), n := n + 1\n          end\n  end\nend\n").is_empty());
}

#[test]
fn an_effect_it_cannot_rewrite_is_listed_as_not_rewritten() {
    // A swap: the second write reads what the first set, and no rewrite of the text recovers it.
    let src = "component B\n  state held(n : Natural) : Natural := 0\n  action overtakes\n    n -> when n > 0\n         then held(0) := held(n),\n              held(n) := held(0)\n         end\n  end\nend\n";
    let m = migrate::effects_in_order(src).unwrap();
    assert_eq!(m.text, src);
    assert!(m.notes.iter().any(|n| n.starts_with("line 6: `held(n) := held(0)` reads `held`, which `held(0) := held(n)` (line 5) sets earlier in the same step; NOT rewritten: rewrite it by hand")), "{:?}", m.notes);
    // Written with a name for the old value, nothing is listed.
    let fixed = "component B\n  state held(n : Natural) : Natural := 0\n  action overtakes\n    n -> when n > 0\n         then match held(0)\n                x -> held(0) := held(n),\n                     held(n) := x\n              end\n         end\n  end\nend\n";
    assert!(migrate::changed_effects(fixed).is_empty());
}

#[test]
fn a_file_already_in_the_new_surface_is_not_rewritten_again() {
    let none = |_: &str, _: u32, _: u32| None;
    let once = migrate::migrate(SERVER, &none).unwrap();
    assert_eq!(once.text, SERVER);
    assert!(once.notes.is_empty(), "{:?}", once.notes);
}
