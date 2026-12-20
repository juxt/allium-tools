//! The migration aid for the core forms decided on 2026-12-16 (a tool, not language).
//!
//! Rewrites a spec written in the forms withdrawn that day into the decided ones: `=` as a test
//! becomes `==` and `<>` `!=` (Q7, Q10); a named argument, a contract's mapping and a state's start
//! value take `:=` (Q4); every `match` is closed with `end` (Q8); `every x. P` becomes
//! `T |> all(x -> P)`, `some x. P` `T |> any(x -> P)` and `no x. P` `not (T |> any(x -> P))`, the
//! type shown (Q2 and its follow-up); `action f(x) when ... then ...` becomes the arm `x -> when
//! ... then ... end` of `action f ... end` (Q5); a pattern guard `some(t) <- e, c` becomes
//! `e |> any(t -> c)` (Q9); an import list is written `[A, B]`; an entity's identity is read as a
//! field, `p.key` for `key(p)`; `on e(p) then ...` becomes the arm `p -> ...` of `on e ... end`,
//! and a contract's `on e(x : T)` or `action f(x : T)` becomes `on e : T` (handlers are functions
//! of their event, 2026-12-16).
//!
//! The rewrite is textual, so comments and layout elsewhere stay as written; a short arm stays on
//! its line. Every rewrite is checked: the old text read in the old forms and the new text read in
//! the decided ones must give the same tree, up to the readings listed at [`canonical`], or the
//! file is left alone. Running it again changes nothing (a file in the decided forms has no old
//! form left to rewrite).

use crate::ast::*;
use crate::lexer::{lex, Tok};
use crate::parser::{self, Mark};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A rewritten file and what the rewrite did, line by line.
#[derive(Debug, Default)]
pub struct Migration {
    pub text: String,
    /// Was any old form found?
    pub old_surface: bool,
    /// One line per change, `line N: ...` (line numbers of the old text).
    pub notes: Vec<String>,
}

/// One edit of the old text: `start..end` replaced by `text`. Insertions at one place are made in
/// `order` (an inner block's `end` before an outer one's).
#[derive(Clone, Debug)]
struct Edit {
    start: usize,
    end: usize,
    text: String,
    order: i64,
}

/// The type of a quantified name whose type was not written, as the elaborator inferred it:
/// asked by the name and its 1-based line and column.
pub type BinderTypes<'a> = &'a dyn Fn(&str, u32, u32) -> Option<String>;

/// Rewrite the old core forms of `src` into the decided ones (see the module's comment). Where a
/// quantified name's type was not written, `types` gives the one the elaborator inferred; failing
/// that, the type the file declares for that name everywhere it declares it (the note says so).
pub fn migrate(src: &str, types: BinderTypes) -> Result<Migration, String> {
    // A file already in the decided forms is left alone (so a second run changes nothing): it
    // reads with no error saying an old form is withdrawn, and no more errors than in the old forms.
    let (old_parsed, marks) = parser::marks_of_old_forms(|| parser::parse_with_recovery(src));
    let now = parser::parse_with_recovery(src);
    if !now.errors.iter().any(|e| e.message.contains("decided 2026-12-16") || e.message.contains("decided 2026-12-17, question 9")) && now.errors.len() <= old_parsed.errors.len() {
        return Ok(Migration { text: src.to_string(), old_surface: false, notes: Vec::new() });
    }
    let old = old_parsed.spec.clone();
    if marks.is_empty() && !has_identity_calls(&old) {
        return Ok(Migration { text: src.to_string(), old_surface: false, notes: Vec::new() });
    }
    let lines = LineIndex::new(src);
    let declared = declared_types(&old);
    let mut edits: Vec<Edit> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let mut by_hand: Vec<String> = Vec::new();
    // Actions first: a region shifted right, which the `end`s inserted inside it must follow.
    let mut shifts: Vec<(usize, usize, usize)> = Vec::new();
    // Lines each kind of rewrite adds, for the report.
    let mut added: BTreeMap<&str, usize> = BTreeMap::new();
    for m in &marks {
        if let Mark::Action { action_start, params, pattern, first_clause, last_end } = m {
            let (al, ac) = lines.pos(*action_start);
            let (cl, cc) = lines.pos(*first_clause);
            let (ll, _) = lines.pos(*last_end);
            if let Some((a, b)) = params {
                edits.push(Edit { start: *a, end: *b, text: String::new(), order: 0 });
            }
            let arm = format!("{pattern} -> ");
            if cl == al {
                // `action f(x) when ... then ...` on one line: the arm goes after the name.
                edits.push(Edit { start: *first_clause, end: *first_clause, text: arm.clone(), order: 0 });
            } else {
                edits.push(Edit { start: *first_clause, end: *first_clause, text: arm.clone(), order: 0 });
                let by = arm.chars().count();
                for l in cl + 1..=ll {
                    let at = lines.start(l);
                    if !lines.text(src, l).trim().is_empty() {
                        edits.push(Edit { start: at, end: at, text: " ".repeat(by), order: i64::MIN });
                    }
                }
                shifts.push((lines.start(cl + 1), lines.end(src, ll), by));
            }
            let end_text = if ll == al {
                " end end".to_string()
            } else {
                let by = if cl == al { 0 } else { arm.chars().count() };
                format!("\n{}end\n{}end", " ".repeat(cc as usize - 1 + by), " ".repeat(ac as usize - 1))
            };
            let at = if ll == al { *last_end } else { lines.end(src, ll) };
            *added.entry("`end` closing an action and its arm").or_default() += end_text.matches('\n').count();
            edits.push(Edit { start: at, end: at, text: end_text, order: -(*action_start as i64) });
            notes.push(format!("line {al}: action as arms, `{pattern} -> ... end` inside `action ... end`"));
        }
    }
    // Handlers likewise: `on e(p) then ...` becomes `on e`, its arm `p -> ...`, `end`.
    for m in &marks {
        if let Mark::Handler { on_start, args, pattern, then_start, then_end, last_end } = m {
            let (ol, oc) = lines.pos(*on_start);
            let (tl, _) = lines.pos(*then_start);
            let (ll, _) = lines.pos(*last_end);
            if let Some((a, b)) = args {
                edits.push(Edit { start: *a, end: *b, text: String::new(), order: 0 });
            }
            let arm = format!("{pattern} ->");
            edits.push(Edit { start: *then_start, end: *then_end, text: arm.clone(), order: 0 });
            // The arm is wider than `then` by this much: the lines after it move right with it.
            let by = arm.chars().count().saturating_sub("then".len());
            if by > 0 {
                for l in tl + 1..=ll {
                    let at = lines.start(l);
                    if !lines.text(src, l).trim().is_empty() {
                        edits.push(Edit { start: at, end: at, text: " ".repeat(by), order: i64::MIN });
                    }
                }
                // What follows `then` on its own line moves too (a `match` there, closed below).
                shifts.push((*then_end, lines.end(src, ll), by));
            }
            let (at, end_text) = if ll == ol { (*last_end, " end".to_string()) } else { (lines.end(src, ll), format!("\n{}end", " ".repeat(oc as usize - 1))) };
            *added.entry("`end` closing a handler").or_default() += end_text.matches('\n').count();
            edits.push(Edit { start: at, end: at, text: end_text, order: -(*on_start as i64) });
            notes.push(format!("line {ol}: handler as arms, `{pattern} -> ...` inside `on ... end`"));
        }
    }
    let shift_at = |pos: usize| shifts.iter().filter(|(a, b, _)| pos >= *a && pos <= *b).map(|(_, _, n)| *n).sum::<usize>();
    let mut guard_binds = Vec::new();
    // Where a match ending at a byte has its `end` put at the end of the line: a quantifier's `)`
    // ending there goes after it.
    let mut moved: HashMap<usize, usize> = HashMap::new();
    for m in &marks {
        if let Mark::MatchEnd { match_start, last_end } = m {
            let (ml, _) = lines.pos(*match_start);
            let (ll, _) = lines.pos(*last_end);
            let r = src[*last_end..lines.end(src, ll)].trim_start();
            if ml != ll && (r.is_empty() || r.starts_with("--")) {
                moved.insert(*last_end, lines.end(src, ll));
            }
        }
    }
    for m in &marks {
        match m {
            Mark::Replace { start, end, with, what } => {
                edits.push(Edit { start: *start, end: *end, text: with.clone(), order: 0 });
                let _ = what;
            }
            Mark::ImportList { first, last_end } => {
                edits.push(Edit { start: *first, end: *first, text: "[".into(), order: 0 });
                edits.push(Edit { start: *last_end, end: *last_end, text: "]".into(), order: 0 });
            }
            Mark::MatchEnd { match_start, last_end } => {
                let (ml, mc) = lines.pos(*match_start);
                let (ll, _) = lines.pos(*last_end);
                let rest = &src[*last_end..lines.end(src, ll)];
                let order = -(*match_start as i64);
                if ml == ll {
                    edits.push(Edit { start: *last_end, end: *last_end, text: " end".into(), order });
                } else {
                    let indent = " ".repeat(mc as usize - 1 + shift_at(*match_start));
                    let r = rest.trim_start();
                    *added.entry("`end` closing a match").or_default() += 1;
                    if r.starts_with(',') {
                        edits.push(Edit { start: *last_end, end: *last_end, text: format!("\n{indent}end"), order });
                    } else if r.is_empty() || r.starts_with("--") {
                        let at = lines.end(src, ll);
                        edits.push(Edit { start: at, end: at, text: format!("\n{indent}end"), order });
                    } else {
                        *added.entry("`end` closing a match").or_default() -= 1;
                        edits.push(Edit { start: *last_end, end: *last_end, text: " end".into(), order });
                    }
                }
            }
            Mark::Quantifier { quantifier, start, dot_end, body_end, binders, effect } => {
                let (l, c) = lines.pos(*start);
                let mut tys = Vec::new();
                for (name, written) in binders {
                    let ty = match written {
                        Some(t) => Some(t.clone()),
                        None => match types(&name.text, name.span.line, name.span.column).or_else(|| types(&name.text, l as u32, c)) {
                            Some(t) => Some(t),
                            None => match declared.get(&name.text).or_else(|| declared.get(name.text.trim_end_matches(|c: char| c.is_ascii_digit()))) {
                                Some(set) if set.len() == 1 => {
                                    let t = set.iter().next().unwrap().clone();
                                    notes.push(format!("line {l}: the type of `{}` is `{t}`, as the file declares `{}` everywhere it names it (not inferred: the elaborator did not reach it)", name.text, name.text));
                                    Some(t)
                                }
                                _ => None,
                            },
                        },
                    };
                    match ty {
                        Some(t) => tys.push((name.text.clone(), t)),
                        None => by_hand.push(format!("line {l}:{c}: the type `{}` ranges over is not known (not inferred, not declared once); write it by hand", name.text)),
                    }
                }
                if tys.len() != binders.len() {
                    continue;
                }
                let (word, open, close) = match (quantifier, effect) {
                    (Quantifier::Every, _) => ("all", "", ")"),
                    (Quantifier::Some, _) => ("any", "", ")"),
                    (Quantifier::No, _) => ("any", "not (", "))"),
                };
                let head: Vec<String> = tys.iter().map(|(x, t)| format!("{t} |> {word}({x} ->")).collect();
                edits.push(Edit { start: *start, end: *dot_end, text: format!("{open}{}", head.join(" ")), order: 0 });
                let closes = close.to_string() + &")".repeat(tys.len() - 1);
                let closes = if *quantifier == Quantifier::No { format!("{}))", ")".repeat(tys.len() - 1)) } else { closes };
                let at = moved.get(body_end).copied().unwrap_or(*body_end);
                edits.push(Edit { start: at, end: at, text: closes, order: -(*start as i64) });
            }
            Mark::GuardBind { .. } => guard_binds.push(m.clone()),
            Mark::TypedEvent { open, close_end, single } => {
                let (l, _) = lines.pos(*open);
                match single {
                    Some((a, b)) => edits.push(Edit { start: *open, end: *close_end, text: format!(" : {}", &src[*a..*b]), order: 0 }),
                    None => edits.push(Edit { start: *open, end: *open, text: " : ".into(), order: 0 }),
                }
                notes.push(format!("line {l}: an event stated by its type, `: ...`, not by typed names"));
            }
            Mark::Action { .. } | Mark::Handler { .. } => {}
        }
    }
    // An entity's identity read as a field: `key(p)` is `p.key`.
    identity_fields(&old, src, &mut edits);
    // Pattern guards: built from the text of their parts, each with its own edits made.
    for g in guard_binds {
        let Mark::GuardBind { start, end, binder, value, rest } = g else { continue };
        let (l, _) = lines.pos(start);
        let Some(x) = binder else {
            if parser::dated_before_core_forms(src) {
                notes.push(format!("line {l}: a pattern guard on a value that is not a maybe, left as written (its file's surface, of 2026-12-13 or earlier, reads it; the decided forms have none)"));
            } else {
                by_hand.push(format!("line {l}: a pattern guard other than `some(x) <- e`; rewrite it by hand"));
            }
            continue;
        };
        if rest.is_empty() || action_effects_mention(&old, start, &x) {
            by_hand.push(format!("line {l}: the pattern guard binding `{x}` {}; rewrite it by hand (`|> any`, and a `match` in the effects)", if rest.is_empty() { "has no condition after it" } else { "names a value its effects use" }));
            continue;
        }
        let inner: Vec<Edit> = edits.iter().filter(|e| e.start >= start && e.end <= end).cloned().collect();
        edits.retain(|e| !(e.start >= start && e.end <= end));
        let piece = |a: usize, b: usize| apply(&src[a..b], &inner.iter().filter(|e| e.start >= a && e.end <= b).map(|e| Edit { start: e.start - a, end: e.end - a, ..e.clone() }).collect::<Vec<_>>());
        let conds: Vec<String> = rest.iter().map(|(a, b, paren)| if *paren { format!("({})", piece(*a, *b)) } else { piece(*a, *b) }).collect();
        let text = format!("{} |> any({x} -> {})", piece(value.0, value.1), conds.join(" and "));
        edits.push(Edit { start, end, text, order: 0 });
        notes.push(format!("line {l}: pattern guard `some({x}) <- ...` as `|> any({x} -> ...)`"));
    }
    if !by_hand.is_empty() {
        return Err(format!("not rewritten, by hand:\n  {}", by_hand.join("\n  ")));
    }
    let text = apply(src, &edits);
    let new_parsed = parser::parse_with_recovery(&text);
    // A file the old reading could not read whole: what it read is rewritten; what it skipped is
    // listed for rewriting by hand (each place the decided reading still finds an old form), and
    // the rest of the errors must be no more than before. The trees are not compared.
    if !old_parsed.errors.is_empty() {
        let (left, other): (Vec<_>, Vec<_>) = new_parsed.errors.iter().partition(|e| e.message.contains("decided 2026-12-16"));
        if other.len() > old_parsed.errors.len() {
            return Err(format!(
                "the rewritten file has more errors than the old one:\n  old: {}\n  new: {}",
                old_parsed.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       "),
                other.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       ")
            ));
        }
        let mut counts = summarise(&marks);
        counts.extend(added.iter().filter(|(_, n)| **n > 0).map(|(k, n)| format!("lines added by {k}: {n}")));
        notes.splice(0..0, counts);
        notes.push(format!("the old reading has {} error(s), so the rewrite is checked by its errors only, not by comparing trees", old_parsed.errors.len()));
        for e in left {
            notes.push(format!("NOT rewritten (a part the old reading skipped), by hand: {e}"));
        }
        return Ok(Migration { text, old_surface: true, notes });
    }
    if old_parsed.errors.is_empty() != new_parsed.errors.is_empty() || old_parsed.errors.len() != new_parsed.errors.len() {
        if std::env::var_os("ALLIUM_MIGRATE_DEBUG").is_some() {
            eprintln!("{text}");
        }
        return Err(format!(
            "the rewritten file has other errors than the old one:\n  old: {}\n  new: {}",
            old_parsed.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       "),
            new_parsed.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("\n       ")
        ));
    }
    let idents = identity_names(&old);
    let (a, b) = (canonical(&old, &idents), canonical(&new_parsed.spec, &idents));
    if a != b {
        let pa = crate::printer::print(&a);
        let pb = crate::printer::print(&b);
        let at = pa.lines().zip(pb.lines()).position(|(x, y)| x != y).unwrap_or(0);
        if std::env::var_os("ALLIUM_MIGRATE_DEBUG").is_some() {
            eprintln!("{text}");
        }
        return Err(format!(
            "the rewritten file reads differently from the old one (first difference at printed line {}):\n  old: {}\n  new: {}",
            at + 1,
            pa.lines().nth(at).unwrap_or(""),
            pb.lines().nth(at).unwrap_or("")
        ));
    }
    let mut counts = summarise(&marks);
    counts.extend(added.iter().filter(|(_, n)| **n > 0).map(|(k, n)| format!("lines added by {k}: {n}")));
    notes.splice(0..0, counts);
    Ok(Migration { text, old_surface: true, notes })
}

/// One line per kind of rewrite, with how many.
fn summarise(marks: &[Mark]) -> Vec<String> {
    let mut by: BTreeMap<&str, usize> = BTreeMap::new();
    for m in marks {
        let k = match m {
            Mark::Replace { what, .. } => *what,
            Mark::MatchEnd { .. } => "`end` closing a match",
            Mark::Quantifier { effect: true, .. } => "effect on every value",
            Mark::Quantifier { .. } => "quantifier",
            Mark::ImportList { .. } => "import list",
            Mark::Action { .. } => "action as arms",
            Mark::GuardBind { .. } => "pattern guard",
            Mark::TypedEvent { .. } => "event stated by its type",
            Mark::Handler { .. } => "handler as arms",
        };
        *by.entry(k).or_default() += 1;
    }
    by.into_iter().map(|(k, n)| format!("{n} x {k}")).collect()
}

/// The text with the edits made.
fn apply(src: &str, edits: &[Edit]) -> String {
    let mut es: Vec<&Edit> = edits.iter().collect();
    es.sort_by_key(|e| (e.start, e.end != e.start, e.order));
    let mut out = String::new();
    let mut at = 0;
    for e in es {
        if e.start < at {
            continue; // overlapping: the outer edit already covers it
        }
        out.push_str(&src[at..e.start]);
        out.push_str(&e.text);
        at = e.end;
    }
    out.push_str(&src[at..]);
    out
}

/// Lines of a source: where each starts, and the 1-based line and column of a byte.
struct LineIndex {
    starts: Vec<usize>,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut starts = vec![0];
        starts.extend(src.match_indices('\n').map(|(i, _)| i + 1));
        LineIndex { starts }
    }
    /// 1-based line and column (in characters) of byte `at`.
    fn pos(&self, at: usize) -> (usize, u32) {
        let l = self.starts.partition_point(|s| *s <= at);
        (l, (at - self.starts[l - 1]) as u32 + 1)
    }
    fn start(&self, l: usize) -> usize {
        self.starts[l - 1]
    }
    /// The byte where 1-based line `l` ends (its `\n`, or the end of the source).
    fn end(&self, src: &str, l: usize) -> usize {
        self.starts.get(l).map(|s| s - 1).unwrap_or(src.len())
    }
    fn text<'s>(&self, src: &'s str, l: usize) -> &'s str {
        &src[self.start(l)..self.end(src, l)]
    }
}

/// The types the file gives each parameter name, wherever it names one with its type.
fn declared_types(spec: &Spec) -> HashMap<String, BTreeSet<String>> {
    let mut out: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut add = |ps: &[Param]| {
        for p in ps {
            if let Some(t) = &p.ty {
                if !t.maybe && t.to.is_none() {
                    out.entry(p.name.text.clone()).or_default().insert(crate::printer::type_expr(t));
                }
            }
        }
    };
    let mut members: Vec<&Member> = Vec::new();
    for i in &spec.items {
        match i {
            Item::Member(m) => members.push(m),
            Item::Component(c) => {
                members.extend(c.members.iter());
            }
            _ => {}
        }
    }
    for m in members {
        match m {
            Member::Given(g) => add(g.params.as_deref().unwrap_or(&[])),
            Member::State(s) => add(s.params.as_deref().unwrap_or(&[])),
            Member::Definition(d) => add(&d.params),
            Member::Entity(e) => add(&e.identity),
            Member::Type(t) => {
                if let Some(TypeDef::Sum(alts)) = &t.definition {
                    for a in alts {
                        add(&a.payload);
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Does the action holding the byte `at` use `x` in its effects?
fn action_effects_mention(spec: &Spec, at: usize, x: &str) -> bool {
    for members in containers(spec) {
        for m in members {
            if let Member::Action(a) = m {
                if a.span.start <= at && at <= a.span.end {
                    return a.effect_list().iter().any(|e| effect_mentions(e, x));
                }
            }
        }
    }
    false
}

/// The names of entities' identities declared in the file (`key` in `entity Payment(key : K)`).
fn identity_names(spec: &Spec) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for i in &spec.items {
        let ms: Vec<&Member> = match i {
            Item::Member(m) => vec![m],
            Item::Component(c) => c.members.iter().collect(),
            _ => continue,
        };
        for m in ms {
            if let Member::Entity(e) = m {
                out.extend(e.identity.iter().map(|p| p.name.text.clone()));
            }
        }
    }
    out
}

fn has_identity_calls(spec: &Spec) -> bool {
    let names = identity_names(spec);
    let mut found = false;
    walk_spec_exprs(spec, &mut |e| {
        if let ExprKind::Apply { function, args } = &e.kind {
            if matches!(&function.kind, ExprKind::Name(n) if names.contains(n)) && args.len() == 1 && args[0].label.is_none() {
                found = true;
            }
        }
    });
    found
}

/// `key(p)` becomes `p.key` (decided 2026-12-16: an entity's identity is read as a field).
fn identity_fields(spec: &Spec, src: &str, edits: &mut Vec<Edit>) {
    let names = identity_names(spec);
    walk_spec_exprs(spec, &mut |e| {
        let ExprKind::Apply { function, args } = &e.kind else { return };
        let ExprKind::Name(n) = &function.kind else { return };
        if !names.contains(n) || args.len() != 1 || args[0].label.is_some() {
            return;
        }
        let a = &args[0].value;
        let simple = matches!(a.kind, ExprKind::Name(_) | ExprKind::Apply { .. } | ExprKind::Field { .. });
        // The head `key(` is replaced by `` (or `(`), and `)` by `).key` (or `.key`).
        let open = function.span.start;
        let close = e.span.end; // just after `)`
        if close == 0 || src.as_bytes().get(close - 1) != Some(&b')') {
            return;
        }
        edits.push(Edit { start: open, end: a.span.start, text: if simple { String::new() } else { "(".into() }, order: 0 });
        edits.push(Edit { start: close - 1, end: close, text: if simple { format!(".{n}") } else { format!(").{n}") }, order: 0 });
    });
}

/// Every expression of the file, outermost first.
fn walk_spec_exprs(spec: &Spec, f: &mut dyn FnMut(&Expr)) {
    fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
        f(e);
        for c in e.children() {
            walk(c, f);
        }
    }
    fn effects(es: &[Effect], f: &mut dyn FnMut(&Expr)) {
        for e in es {
            match e {
                Effect::Becomes { target, value } | Effect::Assign { target, value } => {
                    walk(target, f);
                    walk(value, f);
                }
                Effect::Bare(x) => walk(x, f),
                Effect::Match(m) => {
                    walk(&m.scrutinee, f);
                    for a in &m.arms {
                        walk(&a.pattern, f);
                        effects(&a.effects, f);
                    }
                }
                Effect::Every { effect, .. } => effects(std::slice::from_ref(effect), f),
                Effect::Nothing(_) => {}
            }
        }
    }
    fn member(m: &Member, f: &mut dyn FnMut(&Expr)) {
        match m {
            Member::Action(a) => {
                for g in &a.guard {
                    walk(g, f);
                }
                if let Some(on) = &a.on {
                    walk(on, f);
                }
                effects(a.effect_list(), f);
            }
            Member::Claim(c) => {
                if let Some(b) = &c.body {
                    walk(b, f);
                }
            }
            Member::Definition(d) => walk(&d.body, f),
            Member::State(s) => {
                if let Some(x) = &s.start {
                    walk(x, f);
                }
            }
            Member::Given(g) => {
                for x in g.narrowed.iter().chain(g.where_clause.iter()).chain(g.fact.iter()) {
                    walk(x, f);
                }
            }
            Member::Instance(i) => walk(&i.call, f),
            _ => {}
        }
    }
    for i in &spec.items {
        match i {
            Item::Member(m) => member(m, f),
            Item::Component(c) => {
                for m in &c.members {
                    member(m, f);
                }
            }
            Item::Reopen(r) => {
                for m in &r.members {
                    member(m, f);
                }
            }
            _ => {}
        }
    }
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

fn effect_mentions(e: &Effect, x: &str) -> bool {
    let ex = |y: &Expr| expr_mentions(y, x);
    match e {
        Effect::Becomes { target, value } | Effect::Assign { target, value } => ex(target) || ex(value),
        Effect::Bare(y) => ex(y),
        Effect::Match(m) => ex(&m.scrutinee) || m.arms.iter().any(|a| a.effects.iter().any(|e| effect_mentions(e, x))),
        Effect::Every { effect, .. } => effect_mentions(effect, x),
        Effect::Nothing(_) => false,
    }
}

fn expr_mentions(e: &Expr, x: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == x) || e.children().iter().any(|c| expr_mentions(c, x))
}

/// The tree as both readings give it, so the old and new readings of one spec are equal exactly
/// when the migration kept its meaning: a quantifier's names without their types (the decided
/// form shows each; the elaborator checks it), directly nested quantifiers of one kind as one,
/// `no x. P` as `not (some x. P)`; a pattern guard `some(t) <- e, c1, c2` as `e |> any(t -> c1
/// and c2)`; `key(p)` as `p.key` for an entity's identity `key`.
pub fn canonical(spec: &Spec, identities: &BTreeSet<String>) -> Spec {
    let mut s = spec.clone();
    let fe = |e: &Expr| canonical_expr(e, identities);
    for item in s.items.iter_mut() {
        match item {
            Item::Proof(p) => {
                for b in p.blocks.iter_mut() {
                    b.body = fe(&b.body);
                }
            }
            Item::Member(m) => canonical_member(m, &fe),
            Item::Component(c) => {
                for m in c.members.iter_mut() {
                    canonical_member(m, &fe);
                }
            }
            Item::Reopen(r) => {
                for m in r.members.iter_mut() {
                    canonical_member(m, &fe);
                }
            }
            _ => {}
        }
    }
    s
}

fn canonical_member(m: &mut Member, fe: &dyn Fn(&Expr) -> Expr) {
    match m {
        Member::Action(a) => {
            let mut guard: Vec<Expr> = Vec::new();
            let mut i = 0;
            while i < a.guard.len() {
                let g = &a.guard[i];
                if let ExprKind::Apply { function, args } = &g.kind {
                    if matches!(&function.kind, ExprKind::Name(n) if n == parser::BIND_GUARD) && args.len() == 2 {
                        if let ExprKind::Apply { function: sf, args: sargs } = &args[0].value.kind {
                            if matches!(&sf.kind, ExprKind::Name(n) if n == "some") && sargs.len() == 1 && i + 1 < a.guard.len() {
                                let mut body = a.guard[i + 1].clone();
                                for c in &a.guard[i + 2..] {
                                    body = Expr { span: body.span, kind: ExprKind::Binary { op: BinaryOp::And, left: Box::new(body), right: Box::new(c.clone()) } };
                                }
                                let lam = Expr { span: g.span, kind: ExprKind::ArmFn { pattern: Box::new(sargs[0].value.clone()), body: Box::new(body) } };
                                let any = Expr { span: g.span, kind: ExprKind::Apply { function: Box::new(Expr { span: g.span, kind: ExprKind::Name("any".into()) }), args: vec![Arg { label: None, value: lam }] } };
                                guard.push(fe(&Expr { span: g.span, kind: ExprKind::Binary { op: BinaryOp::Pipe, left: Box::new(args[1].value.clone()), right: Box::new(any) } }));
                                break;
                            }
                        }
                    }
                }
                guard.push(fe(g));
                i += 1;
            }
            a.guard = guard;
            if let Some(on) = &a.on {
                a.on = Some(fe(on));
            }
            if let Some(es) = &mut a.effects {
                for e in es.iter_mut() {
                    *e = canonical_effect(e, fe);
                }
            }
        }
        Member::Claim(c) => c.body = c.body.as_ref().map(fe),
        Member::Definition(d) => d.body = fe(&d.body),
        Member::State(s) => s.start = s.start.as_ref().map(fe),
        Member::Given(g) => {
            g.narrowed = g.narrowed.iter().map(fe).collect();
            g.where_clause = g.where_clause.as_ref().map(fe);
            g.fact = g.fact.as_ref().map(fe);
        }
        Member::Instance(i) => i.call = fe(&i.call),
        Member::Supply(b) => b.body = fe(&b.body),
        _ => {}
    }
}

fn canonical_effect(e: &Effect, fe: &dyn Fn(&Expr) -> Expr) -> Effect {
    match e {
        Effect::Becomes { target, value } => Effect::Becomes { target: fe(target), value: fe(value) },
        Effect::Assign { target, value } => Effect::Assign { target: fe(target), value: fe(value) },
        Effect::Bare(x) => Effect::Bare(fe(x)),
        Effect::Match(m) => Effect::Match(Match {
            scrutinee: fe(&m.scrutinee),
            arms: m.arms.iter().map(|a| Arm { pattern: fe(&a.pattern), effects: a.effects.iter().map(|e| canonical_effect(e, fe)).collect() }).collect(),
            span: m.span,
        }),
        Effect::Every { binders, effect } => Effect::Every {
            binders: binders.iter().map(|b| Param { name: b.name.clone(), ty: None }).collect(),
            effect: Box::new(canonical_effect(effect, fe)),
        },
        Effect::Nothing(s) => Effect::Nothing(*s),
    }
}

fn canonical_expr(e: &Expr, ids: &BTreeSet<String>) -> Expr {
    let e = e.map_children(&mut |c| canonical_expr(c, ids));
    match e.kind {
        ExprKind::Quantified { quantifier, binders, body } => {
            let mut binders: Vec<Param> = binders.into_iter().map(|b| Param { name: b.name, ty: None }).collect();
            let q = if quantifier == Quantifier::No { Quantifier::Some } else { quantifier };
            let mut body = *body;
            if let ExprKind::Quantified { quantifier: inner, binders: more, body: b } = &body.kind {
                if *inner == q && quantifier != Quantifier::No {
                    binders.extend(more.iter().cloned());
                    body = (**b).clone();
                }
            }
            let quant = Expr { span: e.span, kind: ExprKind::Quantified { quantifier: q, binders, body: Box::new(body) } };
            if quantifier == Quantifier::No {
                Expr { span: e.span, kind: ExprKind::Not(Box::new(quant)) }
            } else {
                quant
            }
        }
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if ids.contains(n)) && args.len() == 1 && args[0].label.is_none() => {
            let ExprKind::Name(n) = &function.kind else { unreachable!() };
            Expr { span: e.span, kind: ExprKind::Field { target: Box::new(args[0].value.clone()), field: n.clone() } }
        }
        kind => Expr { span: e.span, kind },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn none(_: &str, _: u32, _: u32) -> Option<String> {
        None
    }

    #[test]
    fn a_match_ended_by_layout_is_closed_with_end_and_a_short_arm_stays_on_its_line() {
        let src = "def f(r : R) : Natural =\n  match r\n    none -> 1\n    fixed(n) -> n + 1\n";
        let m = migrate(src, &none).unwrap();
        assert_eq!(m.text, "def f(r : R) : Natural =\n  match r\n    none -> 1\n    fixed(n) -> n + 1\n  end\n");
        assert_eq!(migrate(&m.text, &none).unwrap().text, m.text);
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

/// The 0-based line holding byte `at`.
fn line_of(src: &str, at: usize) -> usize {
    src[..at].matches('\n').count()
}

// ---- The forms withdrawn on 2026-12-17 and 2026-12-18 (night plan item 29) ----------------------

/// Rewrite the forms withdrawn on 2026-12-17 and 2026-12-18 into today's: a comma between effects
/// becomes a line break where the next effect is on its own line, or `;` where it is on the same
/// line; a comma between guard conditions becomes `and`; `asserts` becomes `assume`. Textual, so
/// comments and layout stay as written. Checked: the old text read in the surface of 2026-12-18
/// and the new text read in today's give the same tree, or the file is left alone and the
/// reason is the error. A guard whose conditions include an `or` or an `implies` is left to rewrite
/// by hand, as `and` binds tighter than they do. Running it again changes nothing.
pub fn withdrawn_forms(src: &str) -> Result<Migration, String> {
    let old = parser::reading_surface_of(parser::COMMA_SURFACE, || parser::parse_with_recovery(src));
    if !old.errors.is_empty() {
        return Err(format!("the file does not read in the surface of 2026-12-18: {}", old.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; ")));
    }
    let strict = |text: &str| parser::reading_surface_of(parser::CURRENT_SURFACE, || parser::parse_with_recovery(text));
    let withdrawn = |m: &str| m.starts_with("a comma between effects is withdrawn") || m.starts_with("a guard says \"and\" one way") || m.starts_with("`asserts` is withdrawn");
    let mut text = src.to_string();
    let mut notes = Vec::new();
    // A file dated 2026-12-18 is read in that surface whatever is asked; its date moves on with
    // the forms. A file dated earlier holds other old forms: the migration of its own day first.
    if src.contains("(surface: 2026-12-18)") {
        text = text.replace("(surface: 2026-12-18)", "(surface: 2026-12-19)");
        notes.push("line 0: the file's surface date becomes 2026-12-19".to_string());
    }
    let mut rounds = 0;
    loop {
        let found: Vec<crate::ParseError> = strict(&text).errors.into_iter().filter(|e| withdrawn(&e.message)).collect();
        if found.is_empty() {
            break;
        }
        rounds += 1;
        if rounds > 10_000 {
            return Err("the rewrite did not settle".into());
        }
        // From the end, so earlier positions stay where they were.
        let mut at: Vec<(usize, usize, String)> = found.iter().map(|e| (e.line as usize, e.column as usize, e.message.clone())).collect();
        at.sort();
        at.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        let mut lines: Vec<String> = text.split('\n').map(String::from).collect();
        let mut touched: Vec<usize> = Vec::new();
        for (line, col, message) in at.into_iter().rev() {
            let Some(l) = lines.get_mut(line - 1) else { continue };
            touched.push(line - 1);
            let i = l.char_indices().nth(col - 1).map(|(i, _)| i).unwrap_or(l.len());
            let rest = &l[i..];
            if message.starts_with("`asserts` is withdrawn") {
                if rest.starts_with("asserts") {
                    l.replace_range(i..i + "asserts".len(), "assume");
                    notes.push(format!("line {line}: `asserts` becomes `assume`"));
                }
            } else if rest.starts_with(',') || rest.starts_with(';') {
                let after = rest[1..].trim_start();
                let ends_line = after.is_empty() || after.starts_with("--");
                if message.starts_with("a comma between effects") {
                    if ends_line {
                        l.replace_range(i..i + 1, "");
                        notes.push(format!("line {line}: the comma between effects becomes a line break"));
                    } else {
                        l.replace_range(i..i + 1, ";");
                        notes.push(format!("line {line}: the comma between effects becomes `;`"));
                    }
                } else {
                    l.replace_range(i..i + 1, " and");
                    notes.push(format!("line {line}: the comma between guard conditions becomes `and`"));
                }
            } else {
                return Err(format!("line {line}, column {col}: {message} (no comma or `asserts` there to rewrite)"));
            }
        }
        // Trailing white space left where a comma ended a line, on the lines changed only.
        for i in touched {
            let t = lines[i].trim_end().to_string();
            lines[i] = t;
        }
        text = lines.join("\n");
    }
    if notes.is_empty() || (rounds == 0 && text == src) {
        return Ok(Migration { text: src.to_string(), old_surface: false, notes: Vec::new() });
    }
    let new = strict(&text);
    if !new.errors.is_empty() {
        return Err(format!("the rewritten file does not read: {}", new.errors.iter().map(|e| e.to_string()).collect::<Vec<_>>().join("; ")));
    }
    if new.spec != old.spec {
        return Err("the rewritten file reads differently (a guard condition with `or` or `implies` joined by `and`?): rewrite it by hand".into());
    }
    notes.sort_by_key(|n| n.split(':').next().and_then(|x| x.trim_start_matches("line ").parse::<usize>().ok()).unwrap_or(0));
    Ok(Migration { text, old_surface: true, notes })
}
