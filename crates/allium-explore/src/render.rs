//! Instances, values and steps in the spec's terms: elements named by role and position
//! (`a1`, `t2`, `k1`), steps by the spec's own names, and only what changed.

use crate::exec::{Data, Entry};
use crate::instance::Instance;
use crate::model::Model;

pub fn elem(m: &Model, c: u16, i: u32) -> String {
    match m.carriers.get(c as usize) {
        Some(k) => format!("{}{}", k.prefix, i + 1),
        None => format!("?{}", i + 1),
    }
}

/// A value as the spec would write it.
pub fn data(m: &Model, d: &Data) -> String {
    match d {
        Data::Truth(b) => if *b { "true" } else { "false" }.into(),
        Data::Nat(n) => n.to_string(),
        Data::Elem(c, i) => elem(m, *c, *i),
        Data::Proof => "(proof)".into(),
        Data::Sort(true) => "Boolean".into(),
        Data::Sort(false) => "Type".into(),
        Data::Carrier(c) => m.carriers.get(*c as usize).map(|k| k.name.clone()).unwrap_or_else(|| "?".into()),
        Data::Fun(pairs) => {
            let parts: Vec<String> = pairs.iter().map(|(k, v)| format!("{} ↦ {}", data(m, k), data(m, v))).collect();
            format!("{{{}}}", parts.join(", "))
        }
        Data::Ctor(c, args) => {
            let Entry::Ctor { ind, nparams, .. } = &m.prog.entries[*c as usize] else {
                // A type, as the parameter of a value.
                return short_name(m.prog.name(*c)).to_string();
            };
            let fields = &args[(*nparams).min(args.len())..];
            // A sequence (a log's contents): its messages in order. It is built from the end
            // (`List.snoc l x`), so the messages are read last first.
            if m.prog.name(*ind) == "List" {
                let mut items = Vec::new();
                let mut at = d;
                while let Data::Ctor(k, xs) = at {
                    if m.prog.name(*k) != "List.snoc" || xs.len() != 3 {
                        break;
                    }
                    items.push(data(m, &xs[2]));
                    at = &xs[1];
                }
                items.reverse();
                return format!("[{}]", items.join(", "));
            }
            // The kind of message one log carries among several (generated): the message itself.
            if m.prog.name(*c).rsplit('.').next().is_some_and(|n| n.starts_with('$')) && fields.len() == 1 {
                return data(m, &fields[0]);
            }
            // A dimension's value (`of`) or a generated record (`mk`) shows its fields; a sum with
            // one alternative (`entry(...)`) keeps the alternative's name.
            let record = matches!(short_name(m.prog.name(*c)), "of" | "mk");
            let one_ctor = record && matches!(&m.prog.entries[*ind as usize], Entry::Ind { ctors, .. } if ctors.len() == 1);
            let shown: Vec<String> = fields.iter().map(|f| data(m, f)).collect();
            if one_ctor {
                // A dimension's value, or a record: its fields.
                shown.join(", ")
            } else {
                let name = m.prog.name(*c);
                let short = name.rsplit('.').next().unwrap_or(name);
                if shown.is_empty() {
                    short.to_string()
                } else {
                    format!("{short}({})", shown.join(", "))
                }
            }
        }
    }
}

/// `Component.Answer.paid` → `paid`; `source.Record` keeps its binding.
fn short_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The settings value, as `ack-point = on-delivery, dedup-memory = ttl(0)`.
pub fn settings(m: &Model, cfg: &Data) -> String {
    let Data::Ctor(_, args) = cfg else { return "?".into() };
    m.settings
        .iter()
        .zip(args)
        .map(|((n, _), v)| format!("{n} = {}", data(m, v)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The instance, element by element: `a1 (ccy c1, balance at start 2); t1 (key k1, ...)`.
pub fn instance(m: &Model, inst: &Instance) -> String {
    let mut parts = Vec::new();
    for (c, carrier) in m.carriers.iter().enumerate() {
        let n = inst.sizes[c];
        let mut elems = Vec::new();
        let mut any = false;
        for i in 0..n {
            let me = Data::Elem(c as u16, i);
            let mut attrs = Vec::new();
            for (a, v) in m.interpreted.iter().zip(&inst.values) {
                if let Data::Fun(pairs) = v {
                    if let Some((_, x)) = pairs.iter().find(|(k, _)| *k == me) {
                        attrs.push(format!("{} {}", a.shown, data(m, x)));
                    }
                }
            }
            any |= !attrs.is_empty();
            let name = elem(m, c as u16, i);
            elems.push(if attrs.is_empty() { name } else { format!("{name} ({})", attrs.join(", ")) });
        }
        if any {
            parts.push(elems.join(", "));
        } else {
            parts.push(format!("{} {}", carrier.name, elems.join(", ")));
        }
    }
    for (a, v) in m.interpreted.iter().zip(&inst.values) {
        if !matches!(v, Data::Fun(_)) {
            parts.push(format!("{} = {}", a.shown, data(m, v)));
        }
    }
    parts.join("; ")
}

/// What one step changed, field by field.
pub fn diff(m: &Model, before: &[Data], after: &[Data], hazard: bool) -> Vec<String> {
    let mut out = Vec::new();
    for (i, (b, a)) in before.iter().zip(after).enumerate() {
        if b == a || m.hidden_fields.get(i).copied().unwrap_or(false) {
            continue;
        }
        let name = &m.fields[i];
        diff_value(m, name, &mut Vec::new(), b, a, hazard, &mut out);
    }
    out
}

/// What changed in one value, descending into functions of several arguments:
/// `source.position(co1, p1) 0→1`.
fn diff_value(m: &Model, name: &str, args: &mut Vec<String>, b: &Data, a: &Data, hazard: bool, out: &mut Vec<String>) {
    match (b, a) {
        (Data::Fun(bp), Data::Fun(ap)) if bp.len() == ap.len() => {
            for ((k, x), (_, y)) in bp.iter().zip(ap) {
                if x != y {
                    args.push(data(m, k));
                    diff_value(m, name, args, x, y, hazard, out);
                    args.pop();
                }
            }
        }
        _ => {
            let what = if args.is_empty() { name.to_string() } else { format!("{name}({})", args.join(", ")) };
            out.push(change(m, &what, b, a, hazard));
        }
    }
}

fn change(m: &Model, what: &str, x: &Data, y: &Data, hazard: bool) -> String {
    match (x, y) {
        (Data::Truth(false), Data::Truth(true)) => format!("{what} set"),
        (Data::Truth(true), Data::Truth(false)) => {
            if hazard {
                format!("{what} lost")
            } else {
                format!("{what} unset")
            }
        }
        _ => format!("{what} {}→{}", data(m, x), data(m, y)),
    }
}

/// A step as the spec names it, with its arguments: `apply(t1)`, `intake.restarts`, and a
/// generated landing as the store's own action: `db.write-lands(balance(a1))`.
pub fn label(m: &Model, step: usize, args: &[Data]) -> String {
    let s = &m.steps[step];
    let a: Vec<String> = args.iter().map(|d| data(m, d)).collect();
    let call = |f: &str| if a.is_empty() { f.to_string() } else { format!("{f}({})", a.join(", ")) };
    match &s.label {
        Some((name, wrap)) => format!("{name}({})", call(wrap)),
        None => call(&s.name),
    }
}

/// The fields a step changed, and for each whether every change set it to false or zero.
pub fn changed_fields(m: &Model, before: &[Data], after: &[Data]) -> Vec<(String, bool)> {
    fn empty(d: &Data) -> bool {
        match d {
            Data::Truth(false) | Data::Nat(0) => true,
            Data::Ctor(_, args) => args.last().is_some_and(empty),
            _ => false,
        }
    }
    let mut out = Vec::new();
    for (i, (b, a)) in before.iter().zip(after).enumerate() {
        if b == a || m.hidden_fields.get(i).copied().unwrap_or(false) {
            continue;
        }
        let emptied = match (b, a) {
            (Data::Fun(bp), Data::Fun(ap)) => bp.iter().zip(ap).filter(|((_, x), (_, y))| x != y).all(|(_, (_, y))| empty(y)),
            (_, y) => empty(y),
        };
        out.push((m.fields[i].clone(), emptied));
    }
    out
}

/// Each element of an entity that declares its business identity (`entity Payment(key :
/// IdempotencyKey)`), with that identity in this instance: `p1` → `key k1`.
pub fn business_keys(m: &Model, inst: &Instance) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for r in &m.refinements {
        let Some(g) = r.name.strip_suffix(".identity") else { continue };
        let Some((a, v)) = m.interpreted.iter().zip(&inst.values).find(|(a, _)| a.name == g) else { continue };
        if let Data::Fun(pairs) = v {
            for (k, x) in pairs {
                out.push((data(m, k), format!("{} {}", a.shown, data(m, x))));
            }
        }
    }
    out
}

/// `text` with each element named by its business identity as well: `desk.send(p1 (key k1))`.
pub fn with_keys(text: &str, keys: &[(String, String)]) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        match keys.iter().find(|(e, _)| e == word) {
            Some((e, k)) => out.push_str(&format!("{e} ({k})")),
            None => out.push_str(word),
        }
        word.clear();
    };
    for ch in text.chars() {
        if ch.is_alphanumeric() || ch == '-' || ch == '_' || ch == '\'' {
            word.push(ch);
        } else {
            flush(&mut word, &mut out);
            out.push(ch);
        }
    }
    flush(&mut word, &mut out);
    out
}
