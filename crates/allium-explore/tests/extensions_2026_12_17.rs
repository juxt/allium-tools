//! Extensions of extensions (found moving race specimens 05, 07 and 11 to channel 6, allium-rnd
//! `frontier/race-gallery/friction/channel-6-move.md`): an extension of an extension is followed to
//! the provider whose model runs, every level's `asserts` narrowing it and every level's
//! `satisfies` counting where a contract is required. Before, the chain was followed one level
//! (05: "`FaithfulTimer` takes no arguments" for `PromptTimer extends FaithfulTimer`), and only
//! the provider's own `satisfies` counted (05: `ClockTimer` does not satisfy `Timer`).

use allium_explore::instance::Scope;
use allium_explore::ledger::{run, Ledger, Options, Word};

fn ledger(src: &str) -> Result<Ledger, Vec<String>> {
    let opts = Options { scope: Scope { steps: 4, numbers: 3, ..Scope::default() }, ..Options::default() };
    run(src, &opts)
}

fn word(l: &Ledger, claim: &str) -> Word {
    let e = l.entries.iter().find(|e| (e.name == claim || e.name.ends_with(&format!(".{claim}"))) && !e.cells.is_empty()).unwrap_or_else(|| panic!("no claim {claim}: {}", l.human()));
    e.cells[0].word
}

/// `Clockwork` ticks and may jam (a jam adds ticks); `Damped` extends it, asserting it never
/// jams and declaring that it satisfies `Quiet`; `Silent` extends `Damped`, asserting it never
/// ticks. The counter is given a `Quiet`, bound to `Silent`.
const SPEC: &str = "contract Ticker
  action tick
  action jams
end

contract Quiet
  action tick
end

component Clockwork(start : Natural) satisfies Ticker
  state left : Natural := start
  action tick
    () -> when left >= 1
          then left := left - 1
          end
  end
  action jams
    () -> then left := left + 3
          end
  end
end

component Damped extends Clockwork as c
  satisfies Quiet
  asserts no-jams : never(c.jams)
end

component Silent extends Damped as d
  asserts no-ticks : never(d.tick)
end

component Counter(t : Quiet)
  state ticks : Natural := 0
  on t.tick
    () -> ticks := ticks + 1
  end
  guarantee at-most-two : ticks <= 2
  guarantee never-ticks : ticks == 0
end

component Sys(t : Quiet)
  counter = Counter(t := t)
end

def production = Sys(t := Silent(start := 2))
";

/// Both levels' asserts narrow the model: no jam (so at most two ticks) and no tick at all. With
/// one level of the chain followed, the call was refused; with `Damped`'s `satisfies` ignored,
/// binding `Silent` where a `Quiet` is required was refused.
#[test]
fn an_extension_of_an_extension_runs_its_provider_with_every_level() {
    let l = ledger(SPEC).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_ne!(word(&l, "at-most-two"), Word::Fails, "{}", l.human());
    assert_ne!(word(&l, "never-ticks"), Word::Fails, "{}", l.human());
    let h = l.human();
    assert!(h.contains("asserted about `Clockwork` by `Damped` extending it"), "{h}");
    assert!(h.contains("asserted about `Clockwork` by `Silent` extending it"), "{h}");
}

/// Without `Silent`'s assertion the counter ticks; without `Damped`'s, a jam lets it tick three
/// times: each level is read, not only the outermost.
#[test]
fn each_level_of_the_chain_narrows_the_model() {
    let no_silent = SPEC.replace("  asserts no-ticks : never(d.tick)\n", "");
    let l = ledger(&no_silent).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "never-ticks"), Word::Fails, "{}", l.human());
    assert_ne!(word(&l, "at-most-two"), Word::Fails, "{}", l.human());
    let no_damped = no_silent.replace("  asserts no-jams : never(c.jams)\n", "");
    let l = ledger(&no_damped).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_eq!(word(&l, "at-most-two"), Word::Fails, "{}", l.human());
}

/// A contract no level of the chain satisfies is still refused, naming what was bound.
#[test]
fn a_chain_that_satisfies_nothing_required_is_refused() {
    let src = SPEC.replace("  satisfies Quiet\n", "");
    let errs = ledger(&src).err().unwrap_or_default().join("\n");
    assert!(errs.contains("`Silent` does not satisfy `Quiet`"), "{errs}");
}

/// One level: `Damped` declares it satisfies `Quiet`; bound where a `Quiet` is required, that
/// counts. Before, only `Clockwork`'s own `satisfies` was read ("`Clockwork` does not satisfy
/// `Quiet`").
#[test]
fn an_extensions_own_satisfies_counts() {
    let src = SPEC.replace("def production = Sys(t := Silent(start := 2))", "def production = Sys(t := Damped(start := 2))");
    let l = ledger(&src).unwrap_or_else(|e| panic!("{}", e.join("\n")));
    assert_ne!(word(&l, "at-most-two"), Word::Fails, "{}", l.human());
    assert_eq!(word(&l, "never-ticks"), Word::Fails, "{}", l.human());
}
