//! What a contract promises, on request (allium-rnd `DECISIONS.md` 2026-12-17, "`satisfies` means
//! only what is published must match", and its clarity requirement): the events it publishes,
//! with their shapes, those of every contract it extends, and its guarantees. Its state, where it
//! declares any, is shown apart and labelled a description, never a promise: `D satisfies C` asks
//! only that every run of `D`, seen through `C`'s published events, is a run `C`'s machine could
//! produce.

use allium_surface::ast::*;
use allium_surface::printer;

/// The label every message showing a contract's state carries (decided 2026-12-17).
pub const STATE_IS_A_DESCRIPTION: &str = "a description, not a promise: `satisfies` checks only the published events (decided 2026-12-17)";

/// A contract's public surface in words, read from the files given (a spec and the libraries it
/// imports). An error names what is missing.
pub fn contract_surface(files: &[(String, Spec)], name: &str) -> Result<String, String> {
    let find = |n: &str| -> Option<(&str, &Component)> {
        files.iter().find_map(|(p, s)| {
            s.items.iter().find_map(|i| match i {
                Item::Component(c) if c.name.text == n => Some((p.as_str(), c)),
                _ => None,
            })
        })
    };
    let Some((path, k)) = find(name) else {
        return Err(format!("no contract `{name}` in the files read"));
    };
    if k.kind != ComponentKind::Contract {
        return Err(format!("`{name}` ({path}) is a component, not a contract: what it promises is what the contracts it satisfies publish ({})", if k.satisfies.is_empty() { "none".to_string() } else { k.satisfies.iter().map(|s| format!("`{}`", printer::type_expr(s))).collect::<Vec<_>>().join(", ") }));
    }
    let mut out = String::new();
    let header = match &k.params {
        Some(ps) if !ps.is_empty() => format!("({})", ps.iter().map(param).collect::<Vec<_>>().join(", ")),
        _ => String::new(),
    };
    out.push_str(&format!("contract `{name}{header}` ({path}): what it promises\n\n"));
    out.push_str("published (the public surface: a component that satisfies it must match these, and only these):\n");
    let mut chain = vec![(k, None::<String>)];
    let mut seen = vec![name.to_string()];
    let mut i = 0;
    while i < chain.len() {
        let (c, _) = chain[i];
        for (j, x) in c.extends.iter().enumerate() {
            if seen.contains(&x.text) {
                continue;
            }
            seen.push(x.text.clone());
            match find(&x.text) {
                Some((_, e)) => chain.push((e, Some(match c.extends_as.get(j).cloned().flatten() { Some(a) => format!("`{}`, extended as `{}`", x.text, a.text), None => format!("`{}`, extended", x.text) }))),
                None => out.push_str(&format!("  (extends `{}`, which no file read declares)\n", x.text)),
            }
        }
        i += 1;
    }
    let mut states = Vec::new();
    for (c, via) in &chain {
        let from = via.as_ref().map(|v| format!("  from {v}:\n")).unwrap_or_default();
        let mut lines = Vec::new();
        for m in &c.members {
            match m {
                Member::Action(a) if a.is_input() => {
                    // `on crash stops`: what the input does to its taker's readiness (2026-12-18).
                    let ready = match &a.readiness {
                        Some(allium_surface::ast::Readiness::Stops) => " stops".to_string(),
                        Some(allium_surface::ast::Readiness::Starts { within: None }) => " starts".to_string(),
                        Some(allium_surface::ast::Readiness::Starts { within: Some(w) }) => format!(" starts {}", allium_surface::printer::expr(w)),
                        None => String::new(),
                    };
                    lines.push(format!("    on {}{}{ready}   (an input: another component's event it takes part in)", a.name.text, shape(&a.params)))
                }
                Member::Action(a) => lines.push(format!("    action {}{}   (its own event)", a.name.text, shape(&a.params))),
                Member::Definition(d) if d.params.is_empty() => lines.push(format!("    view {} = {}", d.name.text, printer::expr(&d.body).split_whitespace().collect::<Vec<_>>().join(" "))),
                Member::Dimension(d) => lines.push(format!("    dimension {}", d.name.text)),
                Member::State(s) => states.push(format!("    {}{}{}", s.name.text, s.params.as_ref().map(|ps| format!("({})", ps.iter().map(param).collect::<Vec<_>>().join(", "))).unwrap_or_default(), s.result.as_ref().map(|t| format!(" : {}", printer::type_expr(t))).unwrap_or_default())),
                _ => {}
            }
        }
        if !lines.is_empty() {
            out.push_str(&from);
            for l in lines {
                out.push_str(&l);
                out.push('\n');
            }
        }
    }
    out.push_str("\nguarantees (checked against every run of a component that satisfies it, through the published events):\n");
    let mut any = false;
    for (c, via) in &chain {
        for m in &c.members {
            if let Member::Claim(g) = m {
                any = true;
                let body = g.body.as_ref().map(printer::expr).unwrap_or_default().split_whitespace().collect::<Vec<_>>().join(" ");
                let from = via.as_ref().map(|v| format!(" (from {v})")).unwrap_or_default();
                out.push_str(&format!("    {} {}{from} : {body}\n", g.kind.keyword(), g.name.text));
            }
        }
    }
    if !any {
        out.push_str("    none\n");
    }
    out.push_str(&format!("\nstate ({STATE_IS_A_DESCRIPTION}):\n"));
    if states.is_empty() {
        out.push_str("    none declared\n");
    } else {
        for s in states {
            out.push_str(&s);
            out.push('\n');
        }
    }
    Ok(out)
}

fn param(p: &Param) -> String {
    match &p.ty {
        Some(t) => format!("{} : {}", p.name.text, printer::type_expr(t)),
        None => p.name.text.clone(),
    }
}

/// An event's shape: `: Key`, `: (k : Key, d : clock.Ticks)`, or nothing.
fn shape(ps: &[Param]) -> String {
    match ps {
        [] => String::new(),
        [p] if p.ty.is_some() => format!(" : {}", printer::type_expr(p.ty.as_ref().unwrap())),
        _ => format!(" : ({})", ps.iter().map(param).collect::<Vec<_>>().join(", ")),
    }
}
