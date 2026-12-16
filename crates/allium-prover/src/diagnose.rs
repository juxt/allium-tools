//! Why an obligation stayed open, in the spec's words (allium-rnd
//! frontier/increments/proof-engine-architecture.md, section 3, `diagnose`; working answer 6).
//!
//! A search that finds no proof says which of its budgets it reached ([`Budget`]), or that it
//! reached none: it tried every move it has within them, so a larger budget would find nothing
//! more and the claim needs strengthening or automation a further fact. It also keeps the goal
//! it got furthest with, where no move applied ([`Residual`]); [`spec_words`] prints it with the
//! state's fields as `s.taken`, decisions and comparisons as `=` and `<=`, alternatives as
//! `some(x)`, and no kernel vocabulary (METHOD-1a): no recursors, no type arguments, no sorts.

use crate::core::{self, Core, Ex, E};
use crate::search::strip_component;
use allium_kernel::env::ConstantKind;

/// A budget of one search, with the amount it was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Budget {
    /// Goals tried.
    Goals(u64),
    /// How deep an argument may nest.
    Depth(u32),
    /// Cases on a stuck choice along one path.
    Splits(u32),
    /// Costly moves (case splits, applying a fact, chaining forward).
    Costly(u64),
}

impl Budget {
    pub fn words(&self) -> String {
        match self {
            Budget::Goals(n) => format!("goals tried ({n})"),
            Budget::Depth(n) => format!("depth of argument ({n})"),
            Budget::Splits(n) => format!("cases along one path ({n})"),
            Budget::Costly(n) => format!("costly moves ({n})"),
        }
    }
}

/// The goal a search got furthest with, where no move applied: its hypotheses and its target,
/// as the search held them.
#[derive(Clone, Debug)]
pub struct Residual {
    pub hyps: Vec<Ex>,
    pub goal: Ex,
}

/// Why a search found no proof.
#[derive(Clone, Debug, Default)]
pub struct Open {
    /// The budgets it reached; none: no rule applied within them.
    pub reached: Vec<Budget>,
    pub residual: Option<Residual>,
}

impl Open {
    /// Why it stayed open, in a clause: "the budget ran out (goals tried (5000))" or "no rule
    /// applied".
    pub fn why(&self) -> String {
        if self.reached.is_empty() {
            "no rule applied".into()
        } else {
            format!("the budget ran out ({})", self.reached.iter().map(Budget::words).collect::<Vec<_>>().join(", "))
        }
    }

    /// What was left to prove, in the spec's words: the target where the search got furthest,
    /// and the hypotheses there that mention what it mentions, or, where it mentions nothing (it
    /// is false, and the hypotheses must contradict), every hypothesis about the values in scope;
    /// at most `most` of them, and none that says only `x = x`.
    pub fn left(&self, core: &mut Core, most: usize) -> Option<String> {
        let r = self.residual.as_ref()?;
        let goal = core.normalise_readable(&r.goal);
        let mut mentioned = Vec::new();
        core::free_locals_of(&goal, &mut mentioned);
        let mut given = Vec::new();
        for h in &r.hyps {
            let mut ls = Vec::new();
            core::free_locals_of(h, &mut ls);
            if ls.is_empty() || !(mentioned.is_empty() || ls.iter().any(|l| mentioned.contains(l))) {
                continue;
            }
            let h = core.normalise_readable(h);
            let w = spec_words(core, &h);
            let trivial = w == "true" || w.split_once(" = ").is_some_and(|(a, b)| a == b);
            if !trivial && !given.contains(&w) {
                given.push(w);
            }
        }
        let goal = spec_words(core, &goal);
        if goal == "true" {
            // Cut short before even closing `true`: nothing to show.
            return None;
        }
        let shown: Vec<String> = given.iter().take(most).map(|g| format!("`{g}`")).collect();
        let more = if given.len() > most { format!(" and {} more", given.len() - most) } else { String::new() };
        Some(if shown.is_empty() { format!("`{goal}`") } else { format!("`{goal}`, given {}{more}", shown.join(", ")) })
    }
}

impl Open {
    /// The fields of the state that what was left to prove reads (`server.taken`), in order of
    /// first appearance: where a counterexample to induction may be found by changing them.
    pub fn reads(&self, core: &mut Core) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(r) = &self.residual {
            for t in std::iter::once(&r.goal).chain(&r.hyps) {
                let t = core.normalise_readable(t);
                fields_read(core, &t, &mut out);
            }
        }
        out
    }
}

/// The fields of a structure `e` reads by projection, added to `out`.
fn fields_read(core: &Core, e: &Ex, out: &mut Vec<String>) {
    match &**e {
        E::App(..) => {
            let (head, args) = core::spine(e);
            if let Some(n) = core::const_name(&head) {
                if let Some(ConstantKind::Recursor(r)) = core.env.get(&allium_kernel::Name::new(n)).map(|i| &i.kind) {
                    let k = r.major_index();
                    if r.rules.len() == 1 && r.nindices == 0 && args.len() > k {
                        if let Some(f) = projection(core, &args[k - 1]) {
                            if !out.contains(&f) {
                                out.push(f);
                            }
                        }
                    }
                }
            }
            fields_read(core, &head, out);
            for a in &args {
                fields_read(core, a, out);
            }
        }
        E::Lam(_, t, b) | E::Pi(_, t, b) => {
            fields_read(core, t, out);
            fields_read(core, b, out);
        }
        _ => {}
    }
}

/// A term in the spec's words. Never the kernel's print form: type arguments are left out,
/// a projection of the state reads `s.field`, a `match` the term is stuck on reads
/// `match x ...`, and names lose the component's prefix.
pub fn spec_words(core: &mut Core, e: &Ex) -> String {
    words(core, e, &mut Vec::new(), false)
}

fn infix(op: &str, a: String, b: String, inner: bool) -> String {
    let s = format!("{a} {op} {b}");
    if inner {
        format!("({s})")
    } else {
        s
    }
}

fn words(core: &mut Core, e: &Ex, bound: &mut Vec<(u32, String)>, inner: bool) -> String {
    match &**e {
        E::Local(x) => bound.iter().rev().find(|(b, _)| b == x).map(|(_, n)| n.clone()).unwrap_or_else(|| core.local_info(*x).name.clone()),
        // Never reached: every binder is opened before its body is read.
        E::BVar(_) => "_".into(),
        E::Nat(n) => n.to_string(),
        E::Sort(_) => "a type".into(),
        E::Meta(_) => "_".into(),
        E::Const(n, _) => constant(n.as_str()),
        E::Lam(x, t, b) => {
            let (z, b) = core.open(x, t, b);
            let name = core.local_info(z).name.clone();
            let body = words(core, &b, bound, false);
            format!("({name} -> {body})")
        }
        E::Pi(x, t, b) => {
            let dependent = core::uses_binder(x, b);
            if !dependent {
                let a = words(core, t, bound, true);
                let c = words(core, b, bound, true);
                // What the search's reading of truth values leaves: `x implies true` and the like.
                return match (a.as_str(), c.as_str()) {
                    ("false", _) | (_, "true") => "true".into(),
                    ("true", _) => words(core, b, bound, inner),
                    (_, "false") => format!("not {a}"),
                    _ => infix("implies", a, c, inner),
                };
            }
            let ty = type_words(core, t, bound);
            let (z, b) = core.open(x, t, b);
            let name = core.local_info(z).name.clone();
            let body = words(core, &b, bound, false);
            let s = format!("every {name} : {ty}. {body}");
            if inner {
                format!("({s})")
            } else {
                s
            }
        }
        E::App(..) => application(core, e, bound, inner),
    }
}

/// A constant's name as the spec writes it.
fn constant(n: &str) -> String {
    match n {
        "Bool.true" | "True" => "true".into(),
        "Bool.false" | "False" => "false".into(),
        "Nat.zero" => "0".into(),
        _ => {
            let short = strip_component(n);
            short.rsplit('.').next().unwrap_or(&short).to_string()
        }
    }
}

/// A type as the spec writes it: `T?` for a maybe, the component's prefix off.
fn type_words(core: &mut Core, t: &Ex, bound: &mut Vec<(u32, String)>) -> String {
    let (head, args) = core::spine(t);
    match (core::const_name(&head), args.as_slice()) {
        (Some("Maybe"), [a]) => format!("{}?", type_words(core, a, bound)),
        (Some(n), []) => strip_component(n),
        (Some(n), _) => {
            let parts: Vec<String> = args.iter().map(|a| type_words(core, a, bound)).collect();
            format!("{}({})", strip_component(n), parts.join(", "))
        }
        _ => words(core, t, bound, true),
    }
}

/// Whether an argument is a type (left out of the spec's words).
fn is_type(core: &mut Core, a: &Ex) -> bool {
    match &**a {
        E::Sort(_) | E::Pi(..) => true,
        _ => match core.infer(a) {
            Ok(t) => matches!(&*core.whnf(&t), E::Sort(_)),
            Err(_) => false,
        },
    }
}

fn application(core: &mut Core, e: &Ex, bound: &mut Vec<(u32, String)>, inner: bool) -> String {
    let (head, args) = core::spine(e);
    let name = core::const_name(&head).map(str::to_string);
    let binary = |op: &str, core: &mut Core, a: &Ex, b: &Ex, bound: &mut Vec<(u32, String)>| {
        let a = words(core, a, bound, true);
        let b = words(core, b, bound, true);
        infix(op, a, b, inner)
    };
    if let Some(n) = name.as_deref() {
        match (n, args.as_slice()) {
            ("Eq", [_, a, b]) => return binary("=", core, a, b, bound),
            ("Not", [p]) | ("Bool.not", [p]) => return format!("not {}", words(core, p, bound, true)),
            ("And", [a, b]) | ("Bool.and", [a, b]) => {
                let (x, y) = (words(core, a, bound, true), words(core, b, bound, true));
                return match (x.as_str(), y.as_str()) {
                    ("true", _) => words(core, b, bound, inner),
                    (_, "true") => words(core, a, bound, inner),
                    _ => infix("and", x, y, inner),
                };
            }
            ("Or", [a, b]) | ("Bool.or", [a, b]) => return binary("or", core, a, b, bound),
            ("Nat.le", [a, b]) | ("Nat.ble", [a, b]) | ("Int.le", [a, b]) => return binary("<=", core, a, b, bound),
            ("Nat.lt", [a, b]) | ("Nat.blt", [a, b]) | ("Int.lt", [a, b]) => return binary("<", core, a, b, bound),
            ("Nat.beq", [a, b]) => return binary("=", core, a, b, bound),
            ("Nat.add", [a, b]) | ("Int.add", [a, b]) => return binary("+", core, a, b, bound),
            ("Nat.sub", [a, b]) | ("Int.sub", [a, b]) => return binary("-", core, a, b, bound),
            ("Nat.mul", [a, b]) | ("Int.mul", [a, b]) => return binary("*", core, a, b, bound),
            ("Nat.succ", [_]) => {
                // `t + 8`, not eight successors.
                let (n, base) = successors(e);
                return infix("+", words(core, &base, bound, true), n.to_string(), inner);
            }
            _ => {}
        }
        // A decision of equality.
        if n.ends_with(".decide") && args.len() == 2 {
            return binary("=", core, &args[0], &args[1], bound);
        }
        // A recursor: a projection of the state, or a `match` stuck on a value.
        if let Some(r) = core.env.get(&allium_kernel::Name::new(n)).and_then(|i| match &i.kind {
            ConstantKind::Recursor(r) => Some(r.clone()),
            _ => None,
        }) {
            let k = r.major_index();
            if let Some(field) = (r.rules.len() == 1 && r.nindices == 0 && args.len() > k).then(|| projection(core, &args[k - 1])).flatten() {
                let s = words(core, &args[k], bound, true);
                let rest: Vec<String> = args[k + 1..].iter().map(|a| words(core, a, bound, false)).collect();
                return if rest.is_empty() { format!("{s}.{field}") } else { format!("{s}.{field}({})", rest.join(", ")) };
            }
            if args.len() > k {
                let on = words(core, &args[k], bound, false);
                return if r.inductive.as_str() == "List" { format!("(a fold over {on})") } else { format!("(match {on} ...)") };
            }
        }
    }
    // A function applied: `f(a, b)`, type arguments left out.
    let f = words(core, &head, bound, true);
    let mut shown = Vec::new();
    for a in &args {
        if !is_type(core, a) {
            shown.push(words(core, a, bound, false));
        }
    }
    if shown.is_empty() {
        f
    } else {
        format!("{f}({})", shown.join(", "))
    }
}

/// `Nat.succ` applied `n` times to `base`: `(n, base)`.
fn successors(e: &Ex) -> (u64, Ex) {
    let mut n = 0;
    let mut cur = e.clone();
    loop {
        let (h, args) = core::spine(&cur);
        match (core::const_name(&h), args.as_slice()) {
            (Some("Nat.succ"), [a]) => {
                n += 1;
                cur = a.clone();
            }
            _ => return (n, cur),
        }
    }
}

/// Where `case` is the one case of a structure's recursor, a function of the fields that returns
/// one of them: that field's name.
fn projection(core: &Core, case: &Ex) -> Option<String> {
    let mut body = case.clone();
    let mut names = Vec::new();
    let _ = core;
    while let E::Lam(x, _, b) = &*body.clone() {
        names.push(x.name().to_string());
        body = b.clone();
    }
    match &*body {
        E::BVar(i) if (*i as usize) < names.len() => Some(names[names.len() - 1 - *i as usize].clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_open_search_says_which_budgets_ran_out_or_that_no_rule_applied() {
        let none = Open::default();
        assert_eq!(none.why(), "no rule applied");
        let some = Open { reached: vec![Budget::Goals(1000), Budget::Costly(40)], residual: None };
        assert_eq!(some.why(), "the budget ran out (goals tried (1000), costly moves (40))");
    }
}
