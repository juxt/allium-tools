//! Sums with fields, maybes, truth values and start values (2026-12-11), elaborated standalone.

/// The spec, read in the surface it was written in (2026-12-18: commas between effects and guard
/// conditions, `asserts`), withdrawn since (night plan item 6). Appended, so lines keep their numbers.
fn dated(src: &str) -> String {
    format!("{src}\n-- (surface: 2026-12-18)\n")
}

const TOY: &str = "component Toy
  entity Transfer
  type Answer = paid | declined
  type Reply = accepted(t : Transfer) | answered(t : Transfer, a : Answer)
  state answer(t : Transfer) : Answer? := none
  state waiting(t : Transfer) : Boolean := false
  state sent(t : Transfer) : Reply? := none

  action take
    t -> when answer(t) == none
         then waiting(t) := true
         end
  end

  action settle
    t -> when waiting(t), answer(t) == none
         then answer(t) := some(paid), waiting(t) := false, sent(t) := some(answered(t, paid))
         end
  end

  action replay
    (t, a) -> when answer(t) == some(a)
              then sent(t) := some(answered(t, a))
              end
  end

  guarantee g : Transfer |> all(t -> answer(t) == some(paid) implies sent(t) == some(answered(t, paid)))
  guarantee h : Transfer |> all(t -> waiting(t) implies answer(t) == none)
end
";

#[test]
fn sums_maybes_and_truth_values_elaborate() {
    match allium_elab::elaborate_source(&dated(TOY)) {
        Ok(e) => {
            assert!(e.world.iter().any(|w| w == "type Reply = accepted(t : Transfer) | answered(t : Transfer, a : Answer)"), "{:?}", e.world);
            // `replay`'s guard compares with its parameter `a` (2026-12-16: only `<-` binds in a
            // guard), so it binds nothing of its own.
            let replay = e.actions.iter().find(|t| t.name == "replay").unwrap();
            assert_eq!(replay.hidden.len(), 0);
        }
        Err(errs) => panic!("{}", errs.iter().map(|e| format!("{e} [{:?}]", e.internal)).collect::<Vec<_>>().join("\n")),
    }
}
