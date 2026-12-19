//! The core forms decided on 2026-12-16 (allium-rnd DECISIONS.md, core forms Q2 to Q10): each
//! test states something the parser must do, and fails if it does otherwise.

use allium_surface::forms;

/// Read in the surface of 2026-12-18, the one these specs are written in: commas between effects
/// and guard conditions, `asserts` (withdrawn since, night plan item 6).
fn dated<R>(f: impl FnOnce() -> R) -> R {
    allium_surface::parser::reading_surface_of(allium_surface::parser::COMMA_SURFACE, f)
}

fn parse(src: &str) -> Result<allium_surface::ast::Spec, Vec<allium_surface::ParseError>> {
    dated(|| allium_surface::parse(src))
}

fn parse_with_recovery(src: &str) -> allium_surface::Parsed {
    dated(|| allium_surface::parse_with_recovery(src))
}

mod migrate {
    pub fn migrate(src: &str, types: allium_surface::migrate::BinderTypes) -> Result<allium_surface::migrate::Migration, String> {
        super::dated(|| allium_surface::migrate::migrate(src, types))
    }
}

fn errors(src: &str) -> Vec<String> {
    parse_with_recovery(src).errors.iter().map(|e| e.to_string()).collect()
}

/// Specimen 04's desk and server, in the decided forms.
const DESK: &str = "type Step = idle | waiting | done

component PaymentServer(requests : QueueOut(Request), ledger : RecordStore, window : Natural)
  state ledger.answer(k : IdempotencyKey) : Answer? := none
  state ledger.recorded-at(k : IdempotencyKey) : Natural? := none
  state ledger.taken : Natural := 0
  state ledger.step(p : Payment) : Step := idle

  on requests.deliver
    pay(p) ->
      taken := taken + 1,
      match answer(p.key)
        some(a) -> ()
        none ->
          match step(p) == idle
            true -> answer(p.key) := some(paid), recorded-at(p.key) := some(taken)
            false -> ()
          end
      end
  end

  action forget
    k -> when recorded-at(k) |> any(t -> taken >= t + window)
         then answer(k) := none,
              recorded-at(k) := none
         end
  end

  guarantee once : Payment |> all(p -> answer(p.key) != none implies step(p) != waiting)
end
";

/// Every line's indentation replaced: none, then a scramble of widths.
fn reindent(src: &str, widths: &[usize]) -> String {
    src.lines()
        .enumerate()
        .map(|(i, l)| format!("{}{}", " ".repeat(widths[i % widths.len()]), l.trim_start()))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn misindenting_a_block_never_changes_its_meaning() {
    let tree = parse(DESK).unwrap_or_else(|e| panic!("{e:?}"));
    for widths in [vec![0], vec![7, 0, 3, 12, 1], vec![2, 9, 0, 0, 5, 30, 4]] {
        let scrambled = reindent(DESK, &widths);
        let other = parse(&scrambled).unwrap_or_else(|e| panic!("{scrambled}\n{e:?}"));
        assert_eq!(tree, other, "indentation changed the tree:\n{scrambled}");
    }
    // The one-line forms are legal: a handler, an arm and a match on one line each.
    let one_line = "component C(outcomes : AppendLog(Outcome))\n  state n : Natural := 0\n  on outcomes.acknowledged _ -> () end\n  action tick () -> when n < 2 then n := match n == 0 true -> 1 false -> n end end end\nend\n";
    assert!(errors(one_line).is_empty(), "{:?}", errors(one_line));
}

#[test]
fn equals_in_an_expression_is_rejected_pointing_to_double_equals() {
    let e = errors("component C\n  state n : Natural := 0\n  guarantee g : n = 0\nend\n");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("`=` only defines (decided 2026-12-16, core forms Q7); to compare, write `==`: `n == ...`"), "{e:?}");
    let ne = errors("component C\n  state n : Natural := 0\n  guarantee g : n <> 0\nend\n");
    assert!(ne[0].contains("not equal is written `!=`: `n != ...`"), "{ne:?}");
    assert!(errors("component C\n  state n : Natural := 0\n  guarantee g : n == 0 and n != 1\nend\n").is_empty());
}

#[test]
fn a_label_with_a_colon_in_a_call_is_rejected_showing_colon_equals() {
    let e = errors("def production = Sys(requests: Queue(Request, capacity := 8))\n");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("a named argument is written `requests := Queue(Request, capacity := 8)` (decided 2026-12-16, core forms Q4"), "{e:?}");
    let eq = errors("component D satisfies Desk(sent = requests.sent)\nend\n");
    assert!(eq.iter().any(|m| m.contains("a named argument is written `sent := ...`")), "{eq:?}");
    assert!(errors("def production = Sys(requests := Queue(Request, capacity := 8))\n").is_empty());
}

#[test]
fn where_is_rejected_showing_a_named_assumption() {
    let e = errors("entity Account\ngiven partner(a : Account) : Account\n  where Account |> all(b -> partner(b) == a implies partner(a) == b)\n");
    assert!(e.iter().any(|m| m.contains("`where` is withdrawn (decided 2026-12-16, core forms Q10)") && m.contains("`asserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)`")), "{e:?}");
    // The decided form reads: a named assumption in the world.
    assert!(errors("entity Account\ngiven partner(a : Account) : Account\nasserts partners-are-mutual : Account |> all(a -> partner(partner(a)) == a)\n").is_empty());
}

#[test]
fn every_dot_is_rejected_and_all_over_a_type_is_a_quantifier() {
    let e = errors("entity P\ngiven f(p : P) : Natural\ncomponent C\n  guarantee g : every p. f(p) >= 0\nend\n");
    assert!(e.iter().any(|m| m.contains("`every x. ...` is withdrawn (decided 2026-12-16, core forms Q2)")), "{e:?}");
    let s = parse("entity P\ngiven f(p : P) : Natural\ncomponent C\n  guarantee g : P |> all(p -> f(p) >= 0)\n  guarantee h : not (P |> any(p -> f(p) > 9))\nend\n").unwrap();
    let printed = allium_surface::print(&s);
    assert!(printed.contains("guarantee g : P |> all(p -> f(p) >= 0)"), "{printed}");
    assert!(printed.contains("guarantee h : not (P |> any(p -> f(p) > 9))"), "{printed}");
}

#[test]
fn an_action_is_its_arms_and_the_old_head_is_rejected() {
    let e = errors("component C\n  state n : Natural := 0\n  action step(k)\n    when n < 2\n    then n := n + 1\nend\n");
    assert!(e.iter().any(|m| m.contains("an action's parameters are named on the left of `->` (decided 2026-12-16, core forms Q5")), "{e:?}");
    let e = errors("component C\n  state m : Natural? := none\n  action forget\n    k -> when some(t) <- m then m := none end\n  end\nend\n");
    assert!(e.iter().any(|m| m.contains("`some(t) <- ...` in a guard is withdrawn (decided 2026-12-16, core forms Q9)") && m.contains("`when m |> any(t -> ...)`")), "{e:?}");
}

#[test]
fn all_over_a_maybe_in_a_guard_warns() {
    let src = "component C(window : Natural)\n  state recorded-at(k : Key) : Natural? := none\n  state taken : Natural := 0\n  action forget\n    k -> when recorded-at(k) |> all(t -> taken >= t + window)\n         then recorded-at(k) := none\n         end\n  end\nend\n";
    let w = forms::warnings(&parse(src).unwrap());
    assert_eq!(w.len(), 1, "{w:?}");
    assert!(w[0].message.contains("`recorded-at(k)` is a maybe, and `all` over it holds when it is empty"), "{w:?}");
    // `any` asks for the value to be there: no warning.
    let any = src.replace("|> all(", "|> any(");
    assert!(forms::warnings(&parse(&any).unwrap()).is_empty());
}

#[test]
fn a_guard_any_over_a_maybe_reads_as_the_pattern_guard_it_replaces() {
    let s = parse(DESK).unwrap();
    let printed = allium_surface::print(&s);
    assert!(printed.contains("k -> when recorded-at(k) |> any(t -> taken >= t + window)"), "{printed}");
    // An identity read as a field is the identity applied.
    assert!(printed.contains("answer(key(p))") || printed.contains("answer(p.key)"), "{printed}");
}

#[test]
fn import_lists_are_lists() {
    assert!(errors("import queue refer [Queue, QueueIn]\nimport core exclude [count]\n").is_empty());
    let e = errors("import queue refer Queue, QueueIn\n");
    assert!(e[0].contains("the names after `refer` are a list (decided 2026-12-16): `refer [A, B]`"), "{e:?}");
}

#[test]
fn the_migration_rewrites_each_old_form_reads_the_same_and_runs_once() {
    let old = "import queue refer Queue, QueueIn\n\nentity Payment(key : K)\n\ncomponent S(window : Natural, retry : R)\n  state answer(k : K) : A? = none\n  state recorded-at(k : K) : Natural? = none\n  state taken : Natural = 0\n\n  action forget(k)\n    when some(t) <- recorded-at(k), taken >= t + window\n    then answer(k) := none,\n         recorded-at(k) := none\n\n  guarantee g : every p. answer(key(p)) <> none implies taken = 1\nend\n\ndef f(r : R) : Natural =\n  match r\n    none     -> 1\n    fixed(n) -> n + 1\n\ndef production = S(window: 8, retry: fixed(1))\n";
    let types = |n: &str, _: u32, _: u32| (n == "p").then(|| "Payment".to_string());
    let m = migrate::migrate(old, &types).unwrap();
    assert_eq!(
        m.text,
        "import queue refer [Queue, QueueIn]\n\nentity Payment(key : K)\n\ncomponent S(window : Natural, retry : R)\n  state answer(k : K) : A? := none\n  state recorded-at(k : K) : Natural? := none\n  state taken : Natural := 0\n\n  action forget\n    k -> when recorded-at(k) |> any(t -> taken >= t + window)\n         then answer(k) := none,\n              recorded-at(k) := none\n         end\n  end\n\n  guarantee g : Payment |> all(p -> answer(p.key) != none implies taken == 1)\nend\n\ndef f(r : R) : Natural =\n  match r\n    none     -> 1\n    fixed(n) -> n + 1\n  end\n\ndef production = S(window := 8, retry := fixed(1))\n"
    );
    assert!(errors(&m.text).is_empty(), "{:?}", errors(&m.text));
    let again = migrate::migrate(&m.text, &types).unwrap();
    assert_eq!(again.text, m.text);
    assert!(again.notes.is_empty());
    // A quantified name whose type the aid does not know is left to the author, listed.
    let none = |_: &str, _: u32, _: u32| None;
    let e = migrate::migrate("component C\n  guarantee g : every q. q = q\nend\n", &none).unwrap_err();
    assert!(e.contains("the type `q` ranges over is not known"), "{e}");
}

/// Q6: a pattern is not a test. `filter(granted(_))` silently read as "matches `granted`"; it is
/// refused with the test written out, which reads.
#[test]
fn a_pattern_as_a_test_is_rejected_showing_the_match_form() {
    let src = "type Answer = granted(n : Natural) | refused\ncomponent C(answers : AppendLog(Answer))\n  guarantee g : answers |> filter(granted(_)) |> count <= 1\nend\n";
    let e = errors(src);
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("`filter(granted(_))`: a pattern is not a test (decided 2026-12-16, core forms Q6"), "{e:?}");
    assert!(e[0].contains("`filter(x -> match x granted(_) -> true _ -> false end)`"), "{e:?}");
    // The form shown reads.
    let written = src.replace("filter(granted(_))", "filter(x -> match x granted(_) -> true _ -> false end)");
    assert!(errors(&written).is_empty(), "{:?}", errors(&written));
    // Under `not`, the same.
    let e = errors(&src.replace("filter(granted(_))", "take-while(not(granted(_)))"));
    assert!(e[0].contains("`take-while(not(granted(_)))`: a pattern is not a test") && e[0].contains("`take-while(x -> match x granted(_) -> false _ -> true end)`"), "{e:?}");
    // A value is not a pattern: `contains(id(m))` compares.
    assert!(errors("component C(log : AppendLog(T))\n  guarantee g : T |> all(m -> log |> contains(id(m)))\nend\n").is_empty());
    // A file of an earlier surface still reads it.
    assert!(errors(&format!("{src}-- (surface: 2026-12-13)\n")).is_empty());
}

/// Q7: `def` heads a definition at the top level; inside a container a definition is named
/// bare, and reads as the same definition.
#[test]
fn def_inside_a_container_is_rejected_and_the_bare_form_reads_the_same() {
    let bare = "component C(limit : Natural)\n  state n : Natural := 0\n  has-room : Boolean = n < limit\n  twice(k : Natural) : Natural = k + k\n  plain = limit + 1\n  guarantee g : n <= limit\nend\n";
    let spec = parse(bare).unwrap_or_else(|e| panic!("{e:?}"));
    let allium_surface::ast::Item::Component(c) = &spec.items[0] else { panic!() };
    let defs: Vec<&str> = c.members.iter().filter_map(|m| match m { allium_surface::ast::Member::Definition(d) => Some(d.name.text.as_str()), _ => None }).collect();
    assert_eq!(defs, ["has-room", "twice", "plain"]);
    // Printed bare inside the container, and read back the same.
    let printed = allium_surface::print(&spec);
    assert!(printed.contains("\n  has-room : Boolean = n < limit\n") && !printed.contains("  def "), "{printed}");
    assert_eq!(parse(&printed).unwrap(), spec);
    // `def` inside a container is refused, showing the bare form.
    let e = errors(&bare.replace("  has-room :", "  def has-room :"));
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].contains("`def` heads a definition at the top level only (decided 2026-12-16, core forms Q7); inside component `C` a definition is named bare: `has-room : Boolean = n < limit`"), "{e:?}");
    // At the top level `def` stays; `desk = Desk(...)` reads as a value named bare, whose type
    // decides later whether it is an instance (decided 2026-12-17), never its spelling.
    assert!(errors("def production = Sys(limit := 1)\ncomponent S\n  desk = Desk(limit := 2)\nend\n").is_empty());
    let s = parse("component S\n  desk = Desk(limit := 2)\nend\n").unwrap();
    let allium_surface::ast::Item::Component(c) = &s.items[0] else { panic!() };
    assert!(matches!(c.members[0], allium_surface::ast::Member::Definition(_)));
}

/// Q8: one-line forms read without any line rule: a number followed by an arm's pattern is not a
/// quantity (`0 true` is not `0` in units of `true`).
#[test]
fn a_number_before_an_arm_is_not_a_quantity() {
    let src = "component C\n  state n : Natural := 0\n  action tick () -> when n < 2 then n := match n == 0 true -> 1 false -> n end end end\nend\n";
    let s = parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let printed = allium_surface::print(&s);
    assert!(printed.contains("match n == 0") && printed.contains("true -> 1") && printed.contains("false -> n"), "{printed}");
    // A unit still reads: `2 steps`.
    assert!(errors("component C\n  guarantee g : x within 2 steps\nend\n").is_empty());
}

/// Why: `extends K as k` (decided 2026-12-13, S-11; scoping stock-take SC-1) and `never(a) when c`
/// are read, for components and contracts alike, and print back as written.
#[test]
fn extends_as_and_never_when_are_read_and_print_back() {
    let src = "contract FifoQueue extends QueueIn as qi\n  guarantee in-order : true\nend\n\ncomponent Connection extends Queue as q\n  asserts loses-only-a-tail : never(q.lose(m)) when q.acknowledged(m)\nend\n";
    let s = parse(src).unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<(String, Option<String>)> = s
        .items
        .iter()
        .filter_map(|i| match i {
            allium_surface::ast::Item::Component(c) => Some((c.extends[0].text.clone(), c.extends_as[0].as_ref().map(|a| a.text.clone()))),
            _ => None,
        })
        .collect();
    assert_eq!(names, vec![("QueueIn".to_string(), Some("qi".to_string())), ("Queue".to_string(), Some("q".to_string()))]);
    let printed = allium_surface::printer::print(&s);
    assert!(printed.contains("contract FifoQueue extends QueueIn as qi"), "{printed}");
    assert!(printed.contains("never(q.lose(m)) when q.acknowledged(m)"), "{printed}");
    assert_eq!(allium_surface::printer::print(&parse(&printed).unwrap_or_else(|e| panic!("{e:?}"))), printed);
}

/// The migration on a file partly in the decided forms: a match already closed with `end` keeps
/// its one `end` (specimen 07's `def max` gained a second one while another old form in the file
/// was rewritten), and an unclosed match beside it is still closed.
#[test]
fn the_migration_adds_no_end_to_a_match_already_closed() {
    let old = "def max(x : N, y : N) =\n  match x >= y\n    true  -> x\n    false -> y\n  end\n\ndef f(r : R) : Natural =\n  match r\n    none     -> 1\n    fixed(n) -> n + 1\n\ndef g(x : N) = x <> 0\n";
    let none = |_: &str, _: u32, _: u32| None;
    let m = migrate::migrate(old, &none).unwrap();
    assert_eq!(
        m.text,
        "def max(x : N, y : N) =\n  match x >= y\n    true  -> x\n    false -> y\n  end\n\ndef f(r : R) : Natural =\n  match r\n    none     -> 1\n    fixed(n) -> n + 1\n  end\n\ndef g(x : N) = x != 0\n"
    );
    assert!(errors(&m.text).is_empty(), "{:?}", errors(&m.text));
}

/// The migration rewrites the handler and contract-event forms withdrawn on 2026-12-16 (handlers
/// are functions of their event), which it used to leave by hand (12 places in allium-rnd's
/// `store` 5, `log` 4 and `kafka-3-7-1` 5): `on e(p) then ...` becomes the arm `p -> ...` of
/// `on e ... end`, the lines after it moved with it; a contract's `on e(x : T)` and `action
/// f(x : T)` become `: T`, or `: (x : T, y : U)` for several names. The result reads with no
/// error and a second run changes nothing.
#[test]
fn the_migration_rewrites_old_handlers_and_typed_events() {
    let old = "contract RecordStore\n  type Slot\n  type Value(s : Slot)\n  on write(s : Slot, v : Value(s))\n  on append(r : Slot)\n  action hand(c : Slot, r : Slot)\n  action refused(r : Slot)\nend\n\ncomponent Memory satisfies RecordStore\n  state held(s : Slot) : Value(s)? = none\n  state n : Natural = 0\n\n  on write(s, v)\n    then held(s) := some(v),\n         n := n + 1\n\n  on crash\n    then every s. held(s) := none\n\n  on append(r) then ()\n\n  on hand(c, _)\n    then match held(c) = none\n           true  -> n := 0\n           false -> ()\nend\n";
    let types = |n: &str, _: u32, _: u32| (n == "s").then(|| "Slot".to_string());
    let m = migrate::migrate(old, &types).unwrap();
    assert_eq!(
        m.text,
        "contract RecordStore\n  type Slot\n  type Value(s : Slot)\n  on write : (s : Slot, v : Value(s))\n  on append : Slot\n  action hand : (c : Slot, r : Slot)\n  action refused : Slot\nend\n\ncomponent Memory satisfies RecordStore\n  state held(s : Slot) : Value(s)? := none\n  state n : Natural := 0\n\n  on write\n    (s, v) -> held(s) := some(v),\n              n := n + 1\n  end\n\n  on crash\n    () -> Slot |> all(s -> held(s) := none)\n  end\n\n  on append r -> () end\n\n  on hand\n    (c, _) -> match held(c) == none\n                true  -> n := 0\n                false -> ()\n              end\n  end\nend\n"
    );
    assert!(errors(&m.text).is_empty(), "{:?}", errors(&m.text));
    let again = migrate::migrate(&m.text, &types).unwrap();
    assert_eq!(again.text, m.text);
}
