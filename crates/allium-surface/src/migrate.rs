//! The migration aid for the surface decisions of 2026-12-16 (a tool, not language).
//!
//! **Handlers are functions of their event** (DECISIONS 2026-12-16): `on timer.fires(p) then
//! ...` becomes `on timer.fires` with the arm `p -> ...` on the line below; a handler that
//! matches its payload at once (`on replies.deliver(m) then match m ...`) loses the name and
//! the `match`, its arms becoming the handler's; a contract's `on send(m : T)` and `action
//! deliver(m : T)` become `on send : T` and `action deliver : T`.
//!
//! The rewrite is textual, so comments and layout outside the rewritten lines stay as written.
//! Every rewrite is checked: the new text is read in the current surface and must give the same
//! tree as the old text read in the old one, up to the name of a matched payload (which the new
//! form no longer writes) and with a handler whose head was a pattern (`on requests.deliver(
//! pay(p)) then ...`) read as the `match` its arm now is.

use crate::ast::*;
use crate::lexer::{lex, Tok, Token};
use crate::parser::{self, reading_old_handlers};

/// A rewritten file and what the rewrite did, line by line.
#[derive(Debug, Default)]
pub struct Migration {
    pub text: String,
    /// One line per change, `line N: ...` (line numbers of the old text).
    pub notes: Vec<String>,
}

/// Rewrite every handler and every contract event declared with names into the forms of
/// 2026-12-16. An error if the old text does not parse, or if the new text does not read back
/// to the same handlers.
pub fn handlers(src: &str) -> Result<Migration, String> {
    // A file with errors elsewhere is still rewritten: what parses is checked, and the new text
    // must have the same errors as the old.
    let old_parsed = reading_old_handlers(|| parser::parse_with_recovery(src));
    let old = old_parsed.spec;
    let (toks, _) = lex(src);
    let lines: Vec<&str> = src.split('\n').collect();
    // Replacements of whole line ranges (0-based, inclusive), applied from the bottom up.
    let mut edits: Vec<(usize, usize, Vec<String>)> = Vec::new();
    let mut notes = Vec::new();
    for members in containers(&old) {
        for m in members {
            let Member::Action(a) = m else { continue };
            if let Some(e) = rewrite_action(a, &toks, &lines, src, &mut notes)? {
                edits.push(e);
            }
        }
    }
    edits.sort_by_key(|e| std::cmp::Reverse(e.0));
    let mut out: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
    for (lo, hi, new) in edits {
        out.splice(lo..=hi, new);
    }
    let text = out.join("\n");
    if notes.is_empty() {
        return Ok(Migration { text, notes });
    }
    let new_parsed = parser::parse_with_recovery(&text);
    let messages = |es: &[crate::ParseError]| es.iter().map(|e| e.message.clone()).collect::<Vec<_>>();
    if messages(&new_parsed.errors) != messages(&old_parsed.errors) {
        if std::env::var_os("ALLIUM_MIGRATE_DEBUG").is_some() {
            eprintln!("{text}");
        }
        return Err(format!(
            "the rewritten file has other errors than the old one:\n  old: {}\n  new: {}",
            old_parsed.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       "),
            new_parsed.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       ")
        ));
    }
    let new = new_parsed.spec;
    if canonical(&old) != canonical(&new) {
        let a = crate::printer::print(&canonical(&old));
        let b = crate::printer::print(&canonical(&new));
        let at = a.lines().zip(b.lines()).position(|(x, y)| x != y).unwrap_or(0);
        return Err(format!(
            "the rewritten file reads differently from the old one (first difference at printed line {}):\n  old: {}\n  new: {}",
            at + 1,
            a.lines().nth(at).unwrap_or(""),
            b.lines().nth(at).unwrap_or("")
        ));
    }
    Ok(Migration { text, notes })
}

/// Every rewrite of 2026-12-16 in turn.
pub fn migrate(src: &str) -> Result<Migration, String> {
    handlers(src)
}

/// The member lists of every container in the file.
fn containers(spec: &Spec) -> Vec<&[Member]> {
    spec.items
        .iter()
        .filter_map(|i| match i {
            Item::Component(c) => Some(c.members.as_slice()),
            Item::Reopen(r) => Some(r.members.as_slice()),
            _ => None,
        })
        .collect()
}

/// The index of the token starting at byte `at`.
fn token_at(toks: &[Token], at: usize) -> Option<usize> {
    toks.iter().position(|t| t.span.start == at)
}

/// The index of the `)` closing the `(` at `open`.
fn closing(toks: &[Token], open: usize) -> usize {
    let mut depth = 0i32;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t.tok {
            Tok::Sym("(") => depth += 1,
            Tok::Sym(")") => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            _ => {}
        }
    }
    toks.len() - 1
}

/// The 0-based line holding byte `at`.
fn line_of(src: &str, at: usize) -> usize {
    src[..at].matches('\n').count()
}

/// The comment ending a line, if any (`-- ...`), with the spaces before it.
fn trailing_comment(line: &str) -> Option<&str> {
    let at = line.find("--")?;
    let before = line[..at].trim_end().len();
    Some(&line[before..])
}

/// `line` moved right (`by > 0`) or left by `by` columns; a line with fewer leading spaces than
/// it is moved left by loses only those.
fn shift(line: &str, by: i64) -> String {
    if line.trim().is_empty() {
        return line.to_string();
    }
    if by >= 0 {
        format!("{}{line}", " ".repeat(by as usize))
    } else {
        let lead = line.len() - line.trim_start_matches(' ').len();
        line[lead.min((-by) as usize)..].to_string()
    }
}

fn effect_mentions(e: &Effect, x: &str) -> bool {
    fn ex(e: &Expr, x: &str) -> bool {
        matches!(&e.kind, ExprKind::Name(n) if n == x) || e.children().into_iter().any(|c| ex(c, x))
    }
    match e {
        Effect::Becomes { target, value } | Effect::Assign { target, value } => ex(target, x) || ex(value, x),
        Effect::Bare(v) => ex(v, x),
        Effect::Every { effect, .. } => effect_mentions(effect, x),
        Effect::Match(m) => ex(&m.scrutinee, x) || m.arms.iter().any(|r| ex(&r.pattern, x) || r.effects.iter().any(|e| effect_mentions(e, x))),
        Effect::Nothing(_) => false,
    }
}

/// The rewrite of one action or handler, if it is in a withdrawn form: the 0-based line range it
/// replaces and the new lines.
fn rewrite_action(a: &Action, toks: &[Token], lines: &[&str], src: &str, notes: &mut Vec<String>) -> Result<Option<(usize, usize, Vec<String>)>, String> {
    let Some(i0) = token_at(toks, a.span.start) else { return Ok(None) };
    let lo = line_of(src, a.span.start);
    let hi = line_of(src, a.span.end.max(a.span.start + 1) - 1);
    let indent = lines[lo][..lines[lo].len() - lines[lo].trim_start().len()].to_string();
    // The token after the event's (or the action's) name.
    let mut k = i0 + 1;
    if matches!(toks[k].tok, Tok::Placeholder(_)) {
        k += 1;
    } else {
        k += 1;
        while matches!(toks[k].tok, Tok::Sym(".")) && toks[k].span.start == toks[k - 1].span.end {
            k += 2;
        }
    }
    let head_end = toks[k - 1].span.end;
    let head = &src[toks[i0].span.start..head_end];
    let typed_decl = a.effects.is_none() && a.guard.is_empty() && a.with.is_none() && !a.params.is_empty() && a.params.iter().all(|p| p.ty.is_some());
    // `action deliver(m : T)`, `on send(m : T)`: declared by type.
    if typed_decl {
        if !matches!(toks[k].tok, Tok::Sym("(")) {
            return Ok(None);
        }
        let close = closing(toks, k);
        let inside = &src[toks[k].span.end..toks[close].span.start];
        let ty = match a.params.as_slice() {
            [p] => {
                let t = p.ty.as_ref().unwrap();
                src[t.span.start..t.span.end.max(toks[close - 1].span.end)].to_string()
            }
            _ => format!("({inside})"),
        };
        let l = lines[lo];
        let (a0, a1) = (toks[k].span.start - line_start(src, lo), toks[close].span.end - line_start(src, lo));
        if line_of(src, toks[close].span.end) != lo {
            return Err(format!("line {}: `{head}(...)` spans lines; rewrite it by hand", lo + 1));
        }
        let new = format!("{}{}{}", &l[..a0].trim_end(), format_args!(" : {ty}"), &l[a1..]);
        notes.push(format!("line {}: `{}` -> `{}`", lo + 1, l.trim(), new.trim()));
        return Ok(Some((lo, lo, vec![new])));
    }
    let Some(on) = &a.on else { return Ok(None) };
    let Some(effects) = &a.effects else {
        if matches!(toks[k].tok, Tok::Sym("(")) && a.params.iter().any(|p| p.ty.is_none()) {
            notes.push(format!("line {}: `{}` declares an input with untyped names; left as written", lo + 1, lines[lo].trim()));
        }
        return Ok(None);
    };
    let args: Vec<&Expr> = match &on.kind {
        ExprKind::Apply { args, .. } => args.iter().map(|x| &x.value).collect(),
        _ => Vec::new(),
    };
    // The `then` token.
    let mut t = k;
    if matches!(toks[t].tok, Tok::Sym("(")) {
        t = closing(toks, t) + 1;
    }
    if !matches!(&toks[t].tok, Tok::Ident(s) if s == "then") {
        return Ok(None);
    }
    let head_comment = if line_of(src, toks[t].span.start) == lo { trailing_comment(lines[lo]).map(str::to_string) } else { None };
    let first = &toks[t + 1];
    let arm_col = indent.len() + 2; // 0-based
    let mut new = vec![format!("{indent}{head}{}", head_comment.clone().unwrap_or_default())];
    // A handler matching its payload at once: its arms become the handler's.
    let lift = match (args.as_slice(), effects.as_slice()) {
        ([Expr { kind: ExprKind::Name(x), .. }], [Effect::Match(m)]) if x != "_" => {
            matches!(&m.scrutinee.kind, ExprKind::Name(y) if y == x) && !m.arms.iter().any(|r| effect_mentions_arm(r, x))
        }
        _ => false,
    };
    if lift {
        let Effect::Match(m) = &effects[0] else { unreachable!() };
        let first_arm = m.arms[0].pattern.span;
        let from = line_of(src, first_arm.start);
        let by = arm_col as i64 - (first_arm.column as i64 - 1);
        // Comments between `then` and the first arm, kept above it.
        for l in &lines[line_of(src, first.span.start) + 1..from] {
            new.push(shift(l, by));
        }
        if line_of(src, first.span.start) != lo {
            if let Some(c) = trailing_comment(lines[line_of(src, first.span.start)]) {
                new[0].push_str(c);
            }
        }
        for l in &lines[from..=hi] {
            new.push(shift(l, by));
        }
        notes.push(format!("line {}: `{}` -> `{}` with the arms of `match {}`", lo + 1, lines[lo].trim(), new[0].trim(), printer_expr(&m.scrutinee)));
        return Ok(Some((lo, hi, new)));
    }
    let raw = |e: &Expr| src[e.span.start..e.span.end].to_string();
    let pattern = match args.as_slice() {
        [] => "()".to_string(),
        [p] => raw(p),
        many => format!("({})", many.iter().map(|p| raw(p)).collect::<Vec<_>>().join(", ")),
    };
    let body_line = line_of(src, first.span.start);
    let body_col = first.span.column as i64 - 1;
    if body_line == lo || body_line == line_of(src, toks[t].span.start) {
        // The body starts on the line of `then`: it follows the arrow on the arm's line.
        let arrow = format!("{}{pattern} -> ", " ".repeat(arm_col));
        let by = arrow.len() as i64 - body_col;
        let rest = &lines[body_line][body_col as usize..];
        if body_line == lo {
            new[0] = format!("{indent}{head}");
            new.push(format!("{arrow}{rest}"));
        } else {
            new.push(format!("{arrow}{rest}"));
        }
        for l in &lines[body_line + 1..=hi] {
            new.push(shift(l, by));
        }
    } else {
        // The body on the lines below: the arm on its own line, the body two columns in.
        new.push(format!("{}{pattern} ->", " ".repeat(arm_col)));
        let by = (arm_col + 2) as i64 - body_col;
        for l in &lines[line_of(src, toks[t].span.start) + 1..=hi] {
            new.push(shift(l, by));
        }
    }
    notes.push(format!("line {}: `{}` -> `{}` with the arm `{pattern} -> ...`", lo + 1, lines[lo].trim(), new[0].trim()));
    Ok(Some((lo, hi, new)))
}

fn effect_mentions_arm(r: &Arm, x: &str) -> bool {
    r.effects.iter().any(|e| effect_mentions(e, x)) || effect_mentions(&Effect::Bare(r.pattern.clone()), x)
}

fn printer_expr(e: &Expr) -> String {
    crate::printer::expr(e)
}

/// The byte where 0-based line `l` starts.
fn line_start(src: &str, l: usize) -> usize {
    if l == 0 {
        return 0;
    }
    src.match_indices('\n').nth(l - 1).map(|(i, _)| i + 1).unwrap_or(src.len())
}

/// A tree with every handler in the form the new surface reads it, its matched payload named
/// `m`, and every event declared by one type with its part unnamed: the old and new readings of
/// one spec are equal exactly when the migration kept its meaning.
pub fn canonical(spec: &Spec) -> Spec {
    let mut s = spec.clone();
    for item in s.items.iter_mut() {
        let members = match item {
            Item::Component(c) => &mut c.members,
            Item::Reopen(r) => &mut r.members,
            _ => continue,
        };
        for m in members.iter_mut() {
            let Member::Action(a) = m else { continue };
            *a = canonical_action(a);
        }
    }
    s
}

fn canonical_action(a: &Action) -> Action {
    let mut a = a.clone();
    let typed_decl = a.effects.is_none() && a.guard.is_empty() && a.with.is_none() && a.params.len() == 1 && a.params[0].ty.is_some();
    if typed_decl {
        a.params[0].name.text = "_".into();
        if let Some(Expr { kind: ExprKind::Apply { args, .. }, .. }) = &mut a.on {
            if let [x] = args.as_mut_slice() {
                x.value.kind = ExprKind::Name("_".into());
            }
        }
        return a;
    }
    let (Some(on), Some(effects)) = (&a.on, &a.effects) else { return a };
    let (head_expr, args): (Expr, Vec<Expr>) = match &on.kind {
        ExprKind::Apply { function, args } => ((**function).clone(), args.iter().map(|x| x.value.clone()).collect()),
        _ => (on.clone(), Vec::new()),
    };
    // The handler's arms, as the new form writes them.
    let lift = match (args.as_slice(), effects.as_slice()) {
        ([Expr { kind: ExprKind::Name(x), .. }], [Effect::Match(m)]) if x != "_" => {
            matches!(&m.scrutinee.kind, ExprKind::Name(y) if y == x) && !m.arms.iter().any(|r| effect_mentions_arm(r, x))
        }
        _ => false,
    };
    let arms = if lift {
        let Effect::Match(m) = &effects[0] else { unreachable!() };
        m.arms.clone()
    } else {
        let pattern = match args.as_slice() {
            [p] => p.clone(),
            many => Expr {
                kind: ExprKind::Apply {
                    function: Box::new(Expr { kind: ExprKind::Name(parser::HANDLER_PARTS.into()), span: on.span }),
                    args: many.iter().map(|v| Arg { label: None, value: v.clone() }).collect(),
                },
                span: on.span,
            },
        };
        vec![Arm { pattern, effects: effects.clone() }]
    };
    parser::handler_from_arms(a.name.clone(), head_expr, arms, "m".into(), a.span)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_handler_matching_its_payload_at_once_loses_the_name_and_the_match() {
        let src = "component C(timer : T)\n  state step(p : P) : S = idle\n\n  on timer.fires(p) then\n    match step(p)\n      waiting -> step(p) := done\n      _ -> ()\n\n  on replies.deliver(m) then\n    match m\n      answered(p, _) -> ()\n\n  on outcomes.acknowledged(_) then ()\nend\n";
        let m = handlers(src).unwrap();
        assert_eq!(
            m.text,
            "component C(timer : T)\n  state step(p : P) : S = idle\n\n  on timer.fires\n    p ->\n      match step(p)\n        waiting -> step(p) := done\n        _ -> ()\n\n  on replies.deliver\n    answered(p, _) -> ()\n\n  on outcomes.acknowledged\n    _ -> ()\nend\n"
        );
    }
}
