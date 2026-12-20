//! The canonical printer: one layout for any tree, whose output parses back to the same tree.
//! This is the seed of a formatter. Comments are not yet carried in the tree, so they are not
//! printed.

use crate::ast::*;

pub fn print(spec: &Spec) -> String {
    let mut out = String::new();
    // A spec using the withdrawn `with` prints with the marker that lets it be read back.
    let with = spec.items.iter().any(|i| matches!(i, Item::Component(c) if c.members.iter().any(|m| matches!(m, Member::Action(a) if a.with.is_some()))));
    if with {
        out.push_str("-- (surface: 2026-12-11)\n");
    } else if spec.items.iter().any(|i| matches!(i, Item::Deploy(_))) {
        // `deploy` was withdrawn on 2026-12-14; a spec holding one reads back in the surface before.
        out.push_str("-- (surface: 2026-12-13)\n");
    }
    for (i, item) in spec.items.iter().enumerate() {
        // A file's `library` line and its imports sit together, without blank lines between.
        let header = |it: &Item| matches!(it, Item::Library(_) | Item::Import(_));
        if i > 0 && !(header(item) && header(&spec.items[i - 1])) && !matches!(spec.items[i - 1], Item::Attribute(_)) {
            out.push('\n');
        }
        match item {
            Item::Component(c) => component(c, &mut out),
            Item::Deploy(d) => deploy(d, &mut out),
            Item::Placeholder(p) => {
                out.push_str(&placeholder(p));
                out.push('\n');
            }
            Item::Library(l) => match l.version {
                Some(v) => out.push_str(&format!("library {} version {v}\n", l.name.text)),
                None => out.push_str(&format!("library {}\n", l.name.text)),
            },
            Item::Import(i) => out.push_str(&import(i)),
            Item::Reopen(r) => {
                out.push_str(&format!("reopen {} version {}\n", r.provider.text, r.version));
                members(&r.members, &mut out);
                out.push_str("end\n");
            }
            Item::Member(m) => {
                out.push_str(&member_at(m, 0));
                out.push('\n');
            }
            Item::Attribute(a) => {
                let args: Vec<String> = a.args.iter().map(|x| match &x.label {
                    Some(l) => format!("{l} := {}", expr(&x.value)),
                    None => expr(&x.value),
                }).collect();
                out.push_str(&format!("@[{}{}{}]\n", a.name.text, if args.is_empty() { "" } else { " " }, args.join(", ")));
                continue;
            }
            Item::Proof(p) => {
                out.push_str(&format!("proof {} satisfies {}\n", p.name.text, type_expr(&p.satisfies)));
                for b in &p.blocks {
                    out.push_str("  ");
                    out.push_str(&supply(b, 2));
                    out.push('\n');
                }
                out.push_str("end\n");
            }
        }
    }
    out
}

fn import(i: &Import) -> String {
    if !i.exclude.is_empty() {
        let names: Vec<&str> = i.exclude.iter().map(|n| n.text.as_str()).collect();
        return format!("import {} exclude [{}]\n", i.library.text, names.join(", "));
    }
    let names: Vec<String> = i
        .names
        .iter()
        .map(|r| match &r.local {
            Some(l) => format!("{} as {}", r.name.text, l.text),
            None => r.name.text.clone(),
        })
        .collect();
    format!("import {} refer [{}]\n", i.library.text, names.join(", "))
}

fn placeholder(p: &Placeholder) -> String {
    placeholder_text(&p.text)
}

/// A placeholder as written: `todo`, `todo("note")` (decided 2026-12-18), or the older
/// `<placeholder: ...>`.
pub fn placeholder_text(text: &str) -> String {
    if is_todo(text) {
        text.to_string()
    } else {
        format!("<placeholder: {text}>")
    }
}

/// Is a placeholder's text a `todo` (the lexer keeps the form as written)?
pub fn is_todo(text: &str) -> bool {
    text == "todo" || (text.starts_with("todo(\"") && text.ends_with("\")"))
}

/// Members are grouped as SURFACE.md orders a spec; a blank line separates the groups.
fn group(m: &Member) -> u8 {
    match m {
        Member::Requires(_) => 0,
        Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_) => 1,
        Member::State(_) => 2,
        Member::Setting(_) => 3,
        Member::Action(_) => 4,
        Member::Claim(_) | Member::Definition(_) | Member::Open(_) => 5,
        Member::Placeholder(_) => 6,
        Member::Supply(_) | Member::Link(_) => 7,
        Member::Instance(_) => 8,
    }
}

fn component(c: &Component, out: &mut String) {
    out.push_str(&format!("{} {}", c.kind.keyword(), c.name.text));
    if let Some(ps) = &c.params {
        out.push_str(&params(ps));
    }
    if !c.satisfies.is_empty() {
        out.push_str(&format!(" satisfies {}", c.satisfies.iter().map(mapping).collect::<Vec<_>>().join(", ")));
    }
    if !c.extends.is_empty() {
        let shown: Vec<String> = c
            .extends
            .iter()
            .enumerate()
            .map(|(i, n)| {
                let head = match c.extends_args.get(i) {
                    Some(args) if !args.is_empty() => format!("{}({})", n.text, args.iter().map(expr).collect::<Vec<_>>().join(", ")),
                    _ => n.text.clone(),
                };
                match c.extends_as.get(i).and_then(|a| a.as_ref()) {
                    Some(a) => format!("{head} as {}", a.text),
                    None => head,
                }
            })
            .collect();
        out.push_str(&format!(" extends {}", shown.join(", ")));
    }
    out.push('\n');
    members(&c.members, out);
    out.push_str("end\n");
}

/// A contract a component satisfies, its mapping written `label := value` (core forms Q4).
fn mapping(t: &TypeExpr) -> String {
    let mut t = t.clone();
    let mut labelled = Vec::new();
    t.args.retain(|a| match &a.kind {
        ExprKind::Binary { op: BinaryOp::Eq, left, right } => match &left.kind {
            ExprKind::Name(n) => {
                labelled.push((Name { text: n.clone(), span: left.span }, (**right).clone()));
                false
            }
            _ => true,
        },
        _ => true,
    });
    t.labelled.extend(labelled);
    type_expr(&t)
}

fn members(ms: &[Member], out: &mut String) {
    let mut prev: Option<(u8, bool)> = None;
    for m in ms {
        let g = group(m);
        // Actions span several lines, so each stands in its own paragraph.
        let is_action = matches!(m, Member::Action(_));
        if let Some((p, prev_action)) = prev {
            if p != g || is_action || prev_action {
                out.push('\n');
            }
        }
        prev = Some((g, is_action));
        out.push_str("  ");
        out.push_str(&member_at(m, 2));
        out.push('\n');
    }
}

fn deploy(d: &Deploy, out: &mut String) {
    match &d.name {
        Some(n) => out.push_str(&format!("deploy {}\n", n.text)),
        None => out.push_str("deploy\n"),
    }
    for m in &d.members {
        out.push_str("  ");
        match m {
            DeployMember::Binding(b) => {
                let names: Vec<&str> = b.names.iter().map(|n| n.text.as_str()).collect();
                let alts: Vec<String> = b.alternatives.iter().map(expr).collect();
                out.push_str(&format!("{} = {}", names.join(", "), alts.join(" | ")));
            }
            DeployMember::Placeholder(p) => out.push_str(&placeholder(p)),
            DeployMember::Claim(c) => out.push_str(&claim(c)),
        }
        out.push('\n');
    }
    out.push_str("end\n");
}

/// One member, printed starting at column `col` (0-based), for the layout of `match`.
fn member_at(m: &Member, col: usize) -> String {
    match m {
        Member::Requires(r) => format!("requires {} : {}", r.name.text, type_expr(&r.contract)),
        Member::Type(t) => {
            let mut s = format!("type {}", t.name.text);
            if !t.params.is_empty() {
                s.push_str(&params(&t.params));
            }
            match &t.definition {
                Some(TypeDef::Alias(def)) => s.push_str(&format!(" = {}", type_expr(def))),
                Some(TypeDef::Sum(alts)) => s.push_str(&format!(" = {}", alternatives(alts))),
                Some(TypeDef::Placeholder(p)) => s.push_str(&format!(" = {}", placeholder_text(&p.text))),
                None => {}
            }
            s
        }
        Member::Dimension(d) => {
            let mut s = format!("dimension {}", d.name.text);
            if !d.params.is_empty() {
                s.push_str(&params(&d.params));
            }
            s.push_str(&format!(" {} {}", if d.of { "of" } else { "=" }, type_expr(&d.carrier)));
            s.push_str(&where_clause(&d.where_clause));
            s
        }
        Member::Entity(e) if e.identity.is_empty() => format!("entity {}", e.name.text),
        Member::Entity(e) => format!("entity {}{}", e.name.text, params(&e.identity)),
        Member::Given(g) => {
            let mut s = format!("given {}", g.name.text);
            if let Some(ps) = &g.params {
                s.push_str(&params(ps));
            }
            match &g.fact {
                Some(f) => s.push_str(&format!(" : {}", expr(f))),
                None => s.push_str(&format!(" : {}", type_expr(&g.result))),
            }
            for step in &g.narrowed {
                s.push_str(&format!(" |> {}", expr_at(step, BinaryOp::Pipe.level() + 1, false)));
            }
            s.push_str(&where_clause(&g.where_clause));
            s
        }
        Member::State(st) => {
            let store = st.store.as_ref().map(|n| format!("{}.", n.text)).unwrap_or_default();
            let mut s = format!("{}state {store}{}", if st.ghost { "ghost " } else { "" }, st.name.text);
            if let Some(ps) = &st.params {
                s.push_str(&params(ps));
            }
            if let Some(r) = &st.result {
                s.push_str(&format!(" : {}", type_expr(r)));
            }
            if let Some(v) = &st.start {
                s.push_str(&format!(" := {}", expr(v)));
            }
            s
        }
        Member::Setting(st) => {
            let mut s = format!("setting {} : {}", st.name.text, type_expr(&st.ty));
            if !st.alternatives.is_empty() {
                s.push_str(&format!(" = {}", alternatives(&st.alternatives)));
            }
            s
        }
        Member::Action(a) => action(a, col),
        Member::Claim(c) => claim(c),
        // Inside a container a definition is named bare (core forms Q7).
        Member::Definition(d) if col > 0 => definition(d).trim_start_matches("def ").to_string(),
        Member::Definition(d) => definition(d),
        Member::Placeholder(p) => placeholder(p),
        Member::Supply(b) => supply(b, col),
        Member::Link(l) => format!("{} by {}", l.promise.text, l.proof.text),
        Member::Instance(i) => format!("{} = {}", i.name.text, expr(&i.call)),
        Member::Open(o) => {
            let result = match &o.result {
                ResultType::Type(t) => format!(" : {}", type_expr(t)),
                ResultType::Placeholder(text) => format!(" : {}", placeholder_text(text)),
                ResultType::Omitted => String::new(),
            };
            let ps = if o.params.is_empty() { String::new() } else { params(&o.params) };
            if col > 0 {
                format!("{}{ps}{result}", o.name.text)
            } else {
                format!("def {}{ps}{result}", o.name.text)
            }
        }
    }
}

/// A member in full, as written inside a container.
pub fn member(m: &Member) -> String {
    member_at(m, 2)
}

/// A member as named inside a container: a definition without `def` (core forms Q7).
pub fn member_bare(m: &Member) -> String {
    let s = member_at(m, 2);
    s.lines().next().unwrap_or_default().to_string() + if s.contains('\n') { " ..." } else { "" }
}

/// `name(params)`, the body on its own lines two columns in, `end` (2026-12-12; `do` withdrawn
/// from it 2026-12-17, question 9).
fn supply(b: &Supply, col: usize) -> String {
    let ps = if b.params.is_empty() { String::new() } else { params(&b.params) };
    let inner = " ".repeat(col + 2);
    let body = expr(&b.body).replace('\n', &format!("\n{inner}"));
    format!("{}{ps}\n{inner}{body}\n{}end", b.name.text, " ".repeat(col))
}

fn alternatives(alts: &[Alternative]) -> String {
    alts.iter()
        .map(|a| if a.payload.is_empty() { a.name.text.clone() } else { format!("{}{}", a.name.text, params(&a.payload)) })
        .collect::<Vec<_>>()
        .join(" | ")
}

fn action(a: &Action, col: usize) -> String {
    if let Some(on) = &a.on {
        return handler(a, on, col);
    }
    let mut s = format!("action {}", a.name.text);
    // No clauses: an action a contract publishes, by its event's type (`action deliver : T`).
    if a.effects.is_none() && a.guard.is_empty() && a.with.is_none() && !a.params.is_empty() && a.params.iter().all(|p| p.ty.is_some()) {
        s.push_str(&format!(" : {}", event_type(&a.params)));
        return s;
    }
    // `action restarts` alone: an action a contract publishes, with no payload.
    if a.effects.is_none() && a.guard.is_empty() && a.with.is_none() && a.params.is_empty() {
        return s;
    }
    // An arm (decided 2026-12-16, core forms Q5): `k -> when ... then ... end`, inside `action
    // name ... end`. The arm sits at `col + 2`, its clauses after the arrow.
    let pattern = match a.params.as_slice() {
        [] => "()".to_string(),
        [p] => param(p),
        ps => format!("({})", ps.iter().map(param).collect::<Vec<_>>().join(", ")),
    };
    let arm_col = col + 2;
    let clause = arm_col + pattern.len() + 4;
    // Effects one per line at the column of the first, conditions joined by `and` (decided
    // 2026-12-17 and 2026-12-18; the withdrawn commas are never printed).
    let list = |keyword: &str, items: Vec<String>, sep: &str| -> String {
        let sep = if sep == "and" { " and ".to_string() } else { format!("\n{}", " ".repeat(clause + keyword.len() + 1)) };
        format!("{keyword} {}", items.join(&sep))
    };
    s.push_str(&format!("\n{}{pattern} -> ", " ".repeat(arm_col)));
    let mut first = true;
    let mut next = |s: &mut String, text: String| {
        if !first {
            s.push_str(&format!("\n{}", " ".repeat(clause)));
        }
        first = false;
        s.push_str(&text);
    };
    if let Some(w) = &a.with {
        next(&mut s, format!("with {}", expr(w)));
    }
    if !a.guard.is_empty() {
        next(&mut s, list("when", guard_items(&a.guard), "and"));
    }
    match &a.effects {
        None => {}
        Some(es) if es.is_empty() => next(&mut s, "then nothing changes".to_string()),
        Some(es) => {
            let at = clause + "then ".len();
            next(&mut s, list("then", es.iter().map(|e| effect_at(e, at)).collect(), "line"))
        }
    }
    s.push_str(&format!("\n{}end\n{}end", " ".repeat(clause), " ".repeat(col)));
    s
}

/// A guard's conditions as written: a pattern guard `some(t) <- m` and the conditions after it
/// read back as `m |> any(t -> c1 and c2)` (core forms Q9).
fn guard_items(guard: &[Expr]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, g) in guard.iter().enumerate() {
        if let ExprKind::Apply { function, args } = &g.kind {
            if matches!(&function.kind, ExprKind::Name(n) if n == crate::parser::BIND_GUARD) && args.len() == 2 {
                if let ExprKind::Apply { args: inner, .. } = &args[0].value.kind {
                    if let [x] = inner.as_slice() {
                        let rest: Vec<String> = guard[i + 1..].iter().map(|c| expr_at(c, BinaryOp::And.level() + 1, false)).collect();
                        let body = if rest.is_empty() { "true".to_string() } else { rest.join(" and ") };
                        out.push(format!("{} |> any({} -> {body})", expr_at(&args[1].value, BinaryOp::Pipe.level(), false), expr(&x.value)));
                        return out;
                    }
                }
            }
        }
        // Joined by `and`: a condition that is an `or` or an `implies` keeps its parentheses.
        out.push(expr_at(g, BinaryOp::And.level() + 1, false));
    }
    out
}

/// The type of an event: one part's type (`T`), or its parts named (`(s : Slot, v : Value(s))`).
fn event_type(ps: &[Param]) -> String {
    match ps {
        [p] if p.name.text == "_" => type_expr(p.ty.as_ref().unwrap()),
        _ => params(ps),
    }
}

/// `on event` and its arms (2026-12-16), or, with no body, the input a contract declares by type.
fn handler(a: &Action, on: &Expr, col: usize) -> String {
    let (function, args): (&Expr, Vec<&Expr>) = match &on.kind {
        ExprKind::Apply { function, args } => (function, args.iter().map(|x| &x.value).collect()),
        _ => (on, Vec::new()),
    };
    let mut s = format!("on {}", expr(function));
    let Some(effects) = &a.effects else {
        if !a.params.is_empty() && a.params.iter().all(|p| p.ty.is_some()) {
            s.push_str(&format!(" : {}", event_type(&a.params)));
        }
        match &a.readiness {
            Some(Readiness::Stops) => s.push_str(" stops"),
            Some(Readiness::Starts { within: None }) => s.push_str(" starts"),
            Some(Readiness::Starts { within: Some(w) }) => s.push_str(&format!(" starts {}", expr(w))),
            None => {}
        }
        return s;
    };
    let arm_col = col + 2;
    let body_col = arm_col + 2;
    let arm = |pattern: String, effects: &[Effect]| -> String {
        let sep = format!("\n{}", " ".repeat(body_col));
        let es: Vec<String> = effects.iter().map(|e| effect_at(e, body_col)).collect();
        format!("\n{}{pattern} ->\n{}{}", " ".repeat(arm_col), " ".repeat(body_col), es.join(&sep))
    };
    // A `match` on the whole payload, under a name used nowhere else: its arms are the handler's.
    if let ([Expr { kind: ExprKind::Name(x), .. }], [Effect::Match(m)]) = (args.as_slice(), effects.as_slice()) {
        if matches!(&m.scrutinee.kind, ExprKind::Name(y) if y == x) && !m.arms.iter().any(|r| r.effects.iter().any(|e| effect_mentions(e, x))) {
            for r in &m.arms {
                s.push_str(&arm(expr(&r.pattern), &r.effects));
            }
            s.push_str(&format!("\n{}end", " ".repeat(col)));
            return s;
        }
    }
    let pattern = match args.as_slice() {
        [] => "()".to_string(),
        [p] => expr(p),
        many => format!("({})", many.iter().map(|p| expr(p)).collect::<Vec<_>>().join(", ")),
    };
    s.push_str(&arm(pattern, effects));
    s.push_str(&format!("\n{}end", " ".repeat(col)));
    s
}

fn expr_mentions(e: &Expr, x: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(n) if n == x) || e.children().into_iter().any(|c| expr_mentions(c, x))
}

fn effect_mentions(e: &Effect, x: &str) -> bool {
    match e {
        Effect::Becomes { target, value } | Effect::Assign { target, value } => expr_mentions(target, x) || expr_mentions(value, x),
        Effect::Bare(v) => expr_mentions(v, x),
        Effect::Every { effect, .. } => effect_mentions(effect, x),
        Effect::Match(m) => expr_mentions(&m.scrutinee, x) || m.arms.iter().any(|r| expr_mentions(&r.pattern, x) || r.effects.iter().any(|e| effect_mentions(e, x))),
        Effect::Nothing(_) => false,
    }
}

pub fn effect(e: &Effect) -> String {
    effect_at(e, 0)
}

/// An effect starting at column `col`: a `match` puts its arms on lines of their own, two
/// columns in, and each arm's effects two further in.
fn effect_at(e: &Effect, col: usize) -> String {
    match e {
        Effect::Becomes { target, value } => format!("{} becomes {}", expr(target), expr(value)),
        Effect::Assign { target, value } => format!("{} := {}", expr(target), expr(value)),
        Effect::Bare(e) => expr(e),
        Effect::Nothing(_) => "()".to_string(),
        // `K |> all(k -> effect)` (core forms Q2; spelling provisional).
        Effect::Every { binders, effect: inner } => {
            // A binder the composition left untyped prints as the quantifier alone, as in a claim.
            let head: String = binders
                .iter()
                .map(|b| match &b.ty {
                    Some(t) => format!("{} |> iter({} -> ", type_expr(t), b.name.text),
                    None => format!("all({} -> ", b.name.text),
                })
                .collect();
            let at = col + head.len();
            format!("{head}{}{}", effect_at(inner, at), ")".repeat(binders.len()))
        }
        Effect::Match(m) => {
            let arm_col = col + 2;
            let body_col = arm_col + 2;
            let mut s = format!("match {}", expr(&m.scrutinee));
            for arm in &m.arms {
                let sep = format!("\n{}", " ".repeat(body_col));
                let effects: Vec<String> = arm.effects.iter().map(|e| effect_at(e, body_col)).collect();
                s.push_str(&format!("\n{}{} ->\n{}{}", " ".repeat(arm_col), expr(&arm.pattern), " ".repeat(body_col), effects.join(&sep)));
            }
            s.push_str(&format!("\n{}end", " ".repeat(col)));
            s
        }
    }
}

fn claim(c: &Claim) -> String {
    let mut s = match &c.body {
        Some(b) => format!("{} {} : {}", claim_keyword(c.kind), c.name.text, expr(b)),
        None => format!("{} {}", claim_keyword(c.kind), c.name.text),
    };
    let names = |ns: &[Name]| ns.iter().map(|n| n.text.as_str()).collect::<Vec<_>>().join(", ");
    if !c.by.is_empty() {
        s.push_str(&format!("\n    by {}", names(&c.by)));
    }
    s
}

pub fn definition(d: &Definition) -> String {
    let result = match &d.result {
        ResultType::Type(t) => format!(" : {}", type_expr(t)),
        ResultType::Placeholder(text) => format!(" : {}", placeholder_text(text)),
        ResultType::Omitted => String::new(),
    };
    let ps = if d.params.is_empty() { String::new() } else { params(&d.params) };
    format!("def {}{ps}{result} = {}", d.name.text, expr(&d.body))
}

fn where_clause(w: &Option<Expr>) -> String {
    match w {
        Some(e) => format!(" where {}", expr(e)),
        None => String::new(),
    }
}

pub fn param(p: &Param) -> String {
    match &p.ty {
        Some(t) => format!("{} : {}", p.name.text, type_expr(t)),
        None => p.name.text.clone(),
    }
}

fn params(ps: &[Param]) -> String {
    format!("({})", ps.iter().map(param).collect::<Vec<_>>().join(", "))
}

pub fn type_expr(t: &TypeExpr) -> String {
    let q = if t.maybe { "?" } else { "" };
    let args: Vec<String> = t
        .args
        .iter()
        .map(type_arg)
        .chain(t.labelled.iter().map(|(l, v)| format!("{} := {}", l.text, expr(v))))
        .collect();
    let head = if args.is_empty() {
        format!("{}{q}", t.name.text)
    } else {
        format!("{}({}){q}", t.name.text, args.join(", "))
    };
    match &t.to {
        Some(r) => format!("{head} -> {}", type_expr(r)),
        None => head,
    }
}

/// A positional type argument; `$Maybe(T)` is shown as written, `T?`.
fn type_arg(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == crate::parser::MAYBE_TYPE) && args.len() == 1 => {
            format!("{}?", expr(&args[0].value))
        }
        _ => expr(e),
    }
}

/// How far a `match` expression's arms sit in from the start of their line.
const MATCH_INDENT: usize = 6;

/// Print an expression with the fewest parentheses that keep its structure.
pub fn expr(e: &Expr) -> String {
    expr_at(e, 0, true)
}

fn precedence(e: &Expr) -> u8 {
    match &e.kind {
        ExprKind::Binary { op, .. } => op.level(),
        ExprKind::Not(_) => NOT_LEVEL,
        ExprKind::Before { .. } => BEFORE_LEVEL,
        // These run as far right as they can.
        ExprKind::Quantified { quantifier: Quantifier::No, .. } => NOT_LEVEL,
        ExprKind::Quantified { .. } => BinaryOp::Pipe.level(),
        ExprKind::ArmFn { .. } | ExprKind::Match { .. } => 0,
        // Alternatives are parenthesised wherever an operator or `not` holds them.
        ExprKind::Choice(_) => 1,
        _ => POSTFIX_LEVEL,
    }
}

/// `min` is the binding strength the context demands. `tail` is true when nothing follows `e`
/// in its enclosing parentheses: a quantifier's body runs as far right as it can, so a
/// quantifier in tail position needs no parentheses of its own.
fn expr_at(e: &Expr, min: u8, tail: bool) -> String {
    let quantified = matches!(e.kind, ExprKind::ArmFn { .. } | ExprKind::Match { .. });
    let parens = precedence(e) < min && !(quantified && tail);
    let tail = parens || tail;
    let s = match &e.kind {
        ExprKind::Name(n) => n.clone(),
        ExprKind::Number(n) => n.clone(),
        // Short units sit against the number (`80ms`, `7d`); words stand apart (`2 steps`).
        ExprKind::Quantity { value, unit } if unit.len() <= 2 => format!("{value}{unit}"),
        ExprKind::Quantity { value, unit } => format!("{value} {unit}"),
        // `never(a) when c`, kept as `never(a, $when := c)` (2026-12-13).
        ExprKind::Apply { function, args } if args.last().is_some_and(|a| a.label.as_deref() == Some(crate::parser::NEVER_WHEN)) => {
            let (c, rest) = args.split_last().unwrap();
            format!("{}({}) when {}", expr(function), rest.iter().map(|a| expr(&a.value)).collect::<Vec<_>>().join(", "), expr(&c.value))
        }
        ExprKind::Apply { function, args } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| match &a.label {
                    Some(l) => format!("{l} := {}", expr(&a.value)),
                    None => expr(&a.value),
                })
                .collect();
            match &function.kind {
                // `[a, b]` and `do x <- d ... end`, kept under internal names (2026-12-13).
                ExprKind::Name(n) if n == "$list" => format!("[{}]", args.join(", ")),
                // `merge([a, b])`, kept as `merge(a, b)` (2026-12-18).
                ExprKind::Name(n) if n == crate::parser::MERGE && args.len() >= 2 => format!("merge([{}])", args.join(", ")),
                ExprKind::Name(n) if n == crate::parser::BIND_GUARD && args.len() == 2 => format!("{} <- {}", args[0], args[1]),
                ExprKind::Name(n) if n == "$pure" && args.len() == 1 => format!("do {} end", args[0]),
                ExprKind::Name(n) if n == "$bind" && args.len() == 2 => {
                    let body = args[1].trim_start();
                    match body.split_once(" -> ") {
                        Some((x, rest)) => {
                            let rest = rest.strip_prefix("do ").unwrap_or(rest);
                            format!("do {x} <- {}; {rest}", args[0])
                        }
                        None => format!("do {} {body}", args[0]),
                    }
                }
                _ => format!("{}({})", expr_at(function, POSTFIX_LEVEL, false), args.join(", ")),
            }
        }
        ExprKind::Field { target, field } => {
            format!("{}.{field}", expr_at(target, POSTFIX_LEVEL, false))
        }
        ExprKind::At { expr: inner, context } => {
            let ctx = match &context.kind {
                ExprKind::Apply { function, args }
                    if matches!(&function.kind, ExprKind::Name(n) if n == "after") && args.len() == 1 =>
                {
                    format!("after {}", expr_at(&args[0].value, POSTFIX_LEVEL, false))
                }
                _ => expr_at(context, POSTFIX_LEVEL, false),
            };
            format!("{} @ {ctx}", expr_at(inner, POSTFIX_LEVEL, false))
        }
        ExprKind::Before { answer, frame, bound } => format!(
            "{} before {} passes {}",
            expr_at(answer, BEFORE_LEVEL + 1, false),
            expr_at(frame, BEFORE_LEVEL + 1, false),
            expr_at(bound, BEFORE_LEVEL + 1, tail)
        ),
        // `not(pay(x) -> x = p)`: a predicate is read only in parentheses after `not`.
        ExprKind::Not(inner) if matches!(inner.kind, ExprKind::ArmFn { .. }) => format!("not({})", expr_at(inner, 0, true)),
        // `not (V |> any(v -> ...))`: a quantifier under `not` in parentheses, as `no` was
        // rewritten (core forms Q2), so `not` is never read as applying to the type alone.
        ExprKind::Not(inner) if matches!(inner.kind, ExprKind::Quantified { .. }) => format!("not ({})", expr_at(inner, 0, true)),
        ExprKind::Not(inner) => format!("not {}", expr_at(inner, NOT_LEVEL + 1, tail)),
        ExprKind::Binary { op, left, right } => {
            let level = op.level();
            let (lmin, rmin) = match op.assoc() {
                Assoc::Left => (level, level + 1),
                Assoc::Right => (level + 1, level),
                Assoc::None => (level + 1, level + 1),
            };
            format!(
                "{} {} {}",
                expr_at(left, lmin, false),
                op.symbol(),
                expr_at(right, rmin, tail)
            )
        }
        // `Payment |> all(p -> ...)`, `any`, and `not (... any ...)` for none (core forms Q2).
        ExprKind::Quantified { quantifier, binders, body } => {
            let word = if *quantifier == Quantifier::Every { "all" } else { "any" };
            let mut s = expr(body);
            for b in binders.iter().rev() {
                s = match &b.ty {
                    Some(t) => format!("{} |> {word}({} -> {s})", type_expr(t), b.name.text),
                    None => format!("{word}({} -> {s})", b.name.text),
                };
            }
            if *quantifier == Quantifier::No {
                format!("not ({s})")
            } else {
                s
            }
        }
        ExprKind::Placeholder(text) => placeholder_text(text),
        ExprKind::Choice(alts) => alts.iter().map(expr).collect::<Vec<_>>().join(" | "),
        ExprKind::Tuple(xs) => format!("({})", xs.iter().map(expr).collect::<Vec<_>>().join(", ")),
        ExprKind::Typed { expr: x, ty } => format!("{} : {}", expr(x), type_expr(ty)),
        ExprKind::Map(entries) => {
            let es: Vec<String> = entries.iter().map(|(k, v)| format!("{}: {}", expr_at(k, BinaryOp::Pipe.level() + 1, false), expr(v))).collect();
            if es.is_empty() {
                "{}".to_string()
            } else {
                format!("{{ {} }}", es.join(", "))
            }
        }
        ExprKind::ArmFn { pattern, body } => format!("{} -> {}", expr_at(pattern, POSTFIX_LEVEL, false), expr_at(body, 0, tail)),
        // Arms on lines of their own, one column for the arms of one match; an arm's own lines
        // (a match inside it) sit further in.
        ExprKind::Match { scrutinee, arms } => {
            let mut s = format!("match {}", expr(scrutinee));
            for a in arms {
                let body = expr(&a.body).replace('\n', &format!("\n{}", " ".repeat(MATCH_INDENT)));
                s.push_str(&format!("\n{}{} -> {body}", " ".repeat(MATCH_INDENT), expr_at(&a.pattern, POSTFIX_LEVEL, false)));
            }
            s.push_str(&format!("\n{}end", " ".repeat(MATCH_INDENT - 2)));
            s
        }
    };
    if parens {
        format!("({s})")
    } else {
        s
    }
}

/// A claim's keyword as written today: `assume` for what `asserts` was (decided 2026-12-18, cold
/// review Q10).
fn claim_keyword(k: ClaimKind) -> &'static str {
    match k {
        ClaimKind::Asserts => "assume",
        k => k.keyword(),
    }
}
