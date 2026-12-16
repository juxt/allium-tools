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
    /// Was any handler in the form withdrawn on 2026-12-16 (`on e(m) then ...`)?
    pub old_surface: bool,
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
        return Ok(Migration { text, old_surface: notes.iter().any(|n| n.contains("` -> `")), notes });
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
    Ok(Migration { text, old_surface: notes.iter().any(|n| n.contains("` -> `")), notes })
}

/// Every rewrite of 2026-12-16 in turn.
///
/// The effects are rewritten only in a file still in the old surface (one the handler rewrite
/// changed): in a file already migrated, an effect reading an earlier write means what it says,
/// and rewriting it again would change it. [`effects_in_order`] alone rewrites any file.
pub fn migrate(src: &str) -> Result<Migration, String> {
    let h = handlers(src)?;
    if !h.old_surface {
        return Ok(h);
    }
    let e = effects_in_order(&h.text)?;
    Ok(Migration { text: e.text, old_surface: true, notes: h.notes.into_iter().chain(e.notes).collect() })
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
        // A handler of the new form ended by layout (the morning of 2026-12-16): closed with
        // `end` (core forms Q8).
        let last = toks.iter().rposition(|x| x.span.end <= a.span.end).unwrap_or(i0);
        // Closed already: an `end` at the handler's column (a `do ... end` inside ends elsewhere).
        if matches!(&toks[last].tok, Tok::Ident(s) if s == "end") && toks[last].span.column == toks[i0].span.column {
            return Ok(None);
        }
        let mut new: Vec<String> = lines[lo..=hi].iter().map(|l| l.to_string()).collect();
        new.push(format!("{indent}end"));
        notes.push(format!("line {}: `{}` closed with `end` (line {})", lo + 1, lines[lo].trim(), hi + 2));
        return Ok(Some((lo, hi, new)));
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
        new.push(format!("{indent}end"));
        notes.push(format!("line {}: `{}` -> `{}` with the arms of `match {}`, and `end`", lo + 1, lines[lo].trim(), new[0].trim(), printer_expr(&m.scrutinee)));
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
    new.push(format!("{indent}end"));
    notes.push(format!("line {}: `{}` -> `{}` with the arm `{pattern} -> ...`, and `end`", lo + 1, lines[lo].trim(), new[0].trim()));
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
            "component C(timer : T)\n  state step(p : P) : S = idle\n\n  on timer.fires\n    p ->\n      match step(p)\n        waiting -> step(p) := done\n        _ -> ()\n  end\n\n  on replies.deliver\n    answered(p, _) -> ()\n  end\n\n  on outcomes.acknowledged\n    _ -> ()\n  end\nend\n"
        );
    }
}

// ── Effects in one step happen in order (DECISIONS 2026-12-16, core forms Q1) ──────────────────

/// An effect whose meaning changes when the effects of one step are read in order: it reads a
/// place an earlier effect of the same step writes. Before 2026-12-16 every effect read the state
/// before the step (Event-B); now each sees what the effects before it set.
#[derive(Clone, Debug)]
pub struct ChangedEffect {
    /// The 1-based line of the effect, and its text.
    pub line: u32,
    pub text: String,
    /// The place it reads, and the effect before it that writes it (its line and text).
    pub place: String,
    pub writer_line: u32,
    pub writer: String,
    /// Is the earlier write made on every path to this effect (not only in some arm of an
    /// earlier `match`)?
    pub definite: bool,
    /// The byte range of what reads (a change's target and value, an output, a `match`'s
    /// scrutinee): where a rewrite edits.
    range: (usize, usize),
    /// The earlier writes it reads, each made on every path and a change of state (`T := V`):
    /// their target and value as written, for the rewrite.
    rewrites: Vec<(String, String)>,
}

/// A place an effect writes: a state's name, or `x.` for an output to `x` (which changes `x`).
#[derive(Clone, Debug)]
struct Write {
    place: String,
    line: u32,
    text: String,
    definite: bool,
    /// `T := V` as written, for a change of state.
    assign: Option<(String, String)>,
}

fn expr_reads(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Name(n) => out.push(n.clone()),
        ExprKind::Field { target, field } => {
            if let ExprKind::Name(x) = &target.kind {
                out.push(format!("{x}."));
                out.push(format!("{x}.{field}"));
            }
        }
        _ => {}
    }
    for c in e.children() {
        expr_reads(c, out);
    }
}

fn head(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Apply { function, .. } => head(function),
        ExprKind::Field { target, field } => match &target.kind {
            ExprKind::Name(x) => Some(format!("{x}.{field}")),
            _ => None,
        },
        _ => None,
    }
}

/// The output `x.f(args)` an effect is, if it is one: `x`.
fn output_target(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Field { target, .. } => match &target.kind {
                ExprKind::Name(x) => Some(x.clone()),
                _ => None,
            },
            _ => None,
        },
        ExprKind::Field { target, .. } => match &target.kind {
            ExprKind::Name(x) => Some(x.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn target_args(t: &Expr, out: &mut Vec<String>) {
    if let ExprKind::Apply { args, .. } = &t.kind {
        for a in args {
            expr_reads(&a.value, out);
        }
    }
}

/// Walk one step's effects in order, recording each that reads what an earlier one wrote.
fn walk_effects(effects: &[Effect], written: &mut Vec<Write>, src: &str, out: &mut Vec<ChangedEffect>) {
    for e in effects {
        let line = |at: usize| line_of(src, at) as u32 + 1;
        // What this effect reads, where, and what it writes.
        let (reads, range, writes): (Vec<String>, Option<(usize, usize)>, Vec<Write>) = match e {
            Effect::Assign { target, value } | Effect::Becomes { target, value } => {
                let mut r = Vec::new();
                target_args(target, &mut r);
                expr_reads(value, &mut r);
                let text = src[target.span.start..value.span.end].to_string();
                let place = head(target).unwrap_or_default();
                let tgt = src[target.span.start..target.span.end].to_string();
                let val = src[value.span.start..value.span.end].to_string();
                (r, Some((target.span.start, value.span.end)), vec![Write { place, line: line(target.span.start), text, definite: true, assign: Some((tgt, val)) }])
            }
            Effect::Bare(x) => {
                let inner = match &x.kind {
                    ExprKind::Not(i) => i,
                    _ => x,
                };
                let mut r = Vec::new();
                let text = src[x.span.start..x.span.end].to_string();
                let w = match output_target(inner) {
                    Some(t) => {
                        if let ExprKind::Apply { args, .. } = &inner.kind {
                            for a in args {
                                expr_reads(&a.value, &mut r);
                            }
                        }
                        format!("{t}.")
                    }
                    None => {
                        target_args(inner, &mut r);
                        head(inner).unwrap_or_default()
                    }
                };
                (r, Some((x.span.start, x.span.end)), vec![Write { place: w, line: line(x.span.start), text, definite: true, assign: None }])
            }
            Effect::Every { effect, .. } => {
                // The binders are new names; what the inner effect reads and writes is the step's.
                let mut inner = Vec::new();
                let before = written.len();
                walk_effects(std::slice::from_ref(effect), written, src, &mut inner);
                out.extend(inner);
                let _ = before;
                continue;
            }
            Effect::Match(m) => {
                let mut r = Vec::new();
                expr_reads(&m.scrutinee, &mut r);
                (r, Some((m.scrutinee.span.start, m.scrutinee.span.end)), Vec::new())
            }
            Effect::Nothing(_) => (Vec::new(), None, Vec::new()),
        };
        if let Some((a, b)) = range {
            let hits: Vec<&Write> = written.iter().filter(|w| reads.iter().any(|r| r == &w.place || (w.place.ends_with('.') && r.starts_with(&w.place)))).collect();
            if let Some(w) = hits.last() {
                let text = match e {
                    Effect::Match(_) => format!("match {}", &src[a..b]),
                    _ => src[a..b].to_string(),
                };
                out.push(ChangedEffect {
                    line: line(a),
                    text,
                    place: w.place.trim_end_matches('.').to_string(),
                    writer_line: w.line,
                    writer: w.text.clone(),
                    definite: hits.iter().all(|w| w.definite),
                    range: (a, b),
                    rewrites: if hits.iter().all(|w| w.definite && w.assign.is_some()) {
                        // The latest write of each place.
                        let mut seen = Vec::new();
                        let mut out = Vec::new();
                        for w in hits.iter().rev() {
                            if !seen.contains(&w.place) {
                                seen.push(w.place.clone());
                                out.push(w.assign.clone().unwrap());
                            }
                        }
                        out
                    } else {
                        Vec::new()
                    },
                });
            }
        }
        if let Effect::Match(m) = e {
            // Each arm starts from what was written before the match; after it, what any arm
            // wrote may have been written.
            let mut after = Vec::new();
            for arm in &m.arms {
                let mut w = written.clone();
                walk_effects(&arm.effects, &mut w, src, out);
                after.extend(w.into_iter().skip(written.len()).map(|mut x| {
                    x.definite = false;
                    x
                }));
            }
            written.extend(after);
        }
        written.extend(writes);
    }
}

/// Every effect of every action and handler whose meaning changes when the effects of one step
/// are read in order, in the order of the file.
pub fn changed_effects(src: &str) -> Vec<ChangedEffect> {
    let parsed = parser::parse_with_recovery(src);
    let mut out = Vec::new();
    for members in containers(&parsed.spec) {
        for m in members {
            let Member::Action(a) = m else { continue };
            walk_effects(a.effect_list(), &mut Vec::new(), src, &mut out);
        }
    }
    out.sort_by_key(|c| c.range.0);
    out
}

/// List every effect whose meaning changes under in-order effects, and rewrite each to keep the
/// meaning it had: where the earlier write is `x := x + c` on every path, a read of `x + c`
/// becomes `x`. Any other is listed as needing a rewrite by hand (`NOT rewritten`); the rest of
/// the file is still rewritten.
pub fn effects_in_order(src: &str) -> Result<Migration, String> {
    let changed = changed_effects(src);
    let mut text = src.to_string();
    let mut notes = Vec::new();
    let mut by_hand = Vec::new();
    for c in changed.iter().rev() {
        let what = format!(
            "line {}: `{}` reads `{}`, which `{}` (line {}) sets earlier in the same step{}",
            c.line,
            c.text,
            c.place,
            c.writer,
            c.writer_line,
            if c.definite { "" } else { " on some paths" }
        );
        let rewritten = if c.rewrites.is_empty() { None } else { rewrite_reads(&text[c.range.0..c.range.1], &c.rewrites, &c.place) };
        match rewritten {
            Some(new) => {
                notes.push(format!("{what}; rewritten to `{new}`, keeping its meaning"));
                text.replace_range(c.range.0..c.range.1, &new);
            }
            None => by_hand.push(format!("{what}; NOT rewritten: rewrite it by hand (move the change after the effects that read the old value, or name the old value with a `match`)")),
        }
    }
    notes.reverse();
    by_hand.reverse();
    notes.extend(by_hand);
    Ok(Migration { text, old_surface: false, notes })
}


/// The text of an effect read after the earlier writes `T := V`, rewritten to read what it read
/// before (the state before the step): `V` as written becomes `T` (the new value is what `V` was).
/// None where a read of the place is left that this does not cover. (`T - k` for the old value
/// of `T := T + k` is exact but refused by the check that a count is never negative, which reads
/// only the guard; such a read is left to be rewritten by hand, usually by moving the change
/// after the effects that read the old value.)
fn rewrite_reads(text: &str, writes: &[(String, String)], place: &str) -> Option<String> {
    let mut out = text.to_string();
    let mut marks: Vec<String> = Vec::new();
    for (i, (t, v)) in writes.iter().enumerate() {
        let new_mark = format!("\u{1}{i}n\u{1}");
        // Only a value that reads the old one (`T + 1`, `later(now, T + 1)`) is taken for it.
        if replace_text(v, t, "").len() != v.len() {
            out = replace_text(&out, v, &new_mark);
        }
        marks.push(format!("{new_mark}\u{2}{t}"));
    }
    // A read of a written place left over: not covered.
    let heads: Vec<String> = writes.iter().map(|(t, _)| t.split('(').next().unwrap_or(t).to_string()).chain([place.to_string()]).collect();
    let (toks, _) = lex(&out.replace('\u{1}', " "));
    if toks.iter().any(|t| matches!(&t.tok, Tok::Ident(n) if heads.contains(n))) {
        return None;
    }
    for m in &marks {
        let (from, to) = m.split_once('\u{2}').unwrap();
        out = out.replace(from, to);
    }
    (out != text).then_some(out)
}

/// `text` with each occurrence of `x` that is not part of a longer name replaced by `by`.
fn replace_text(text: &str, x: &str, by: &str) -> String {
    let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
    let mut out = String::new();
    let mut i = 0;
    while i < text.len() {
        if text[i..].starts_with(x) {
            let before = text[..i].chars().next_back();
            let after = text[i + x.len()..].chars().next();
            let ends_in_name = x.chars().next_back().is_some_and(is_name);
            if !before.is_some_and(is_name) && (!ends_in_name || !after.is_some_and(is_name)) {
                out.push_str(by);
                i += x.len();
                continue;
            }
        }
        let c = text[i..].chars().next().unwrap();
        out.push(c);
        i += c.len_utf8();
    }
    out
}
