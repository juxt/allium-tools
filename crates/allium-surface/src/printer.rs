//! The canonical printer: one layout for any tree, whose output parses back to the same tree.
//! This is the seed of a formatter. Comments are not yet carried in the tree, so they are not
//! printed.

use crate::ast::*;

pub fn print(spec: &Spec) -> String {
    let mut out = String::new();
    for (i, item) in spec.items.iter().enumerate() {
        // A file's `library` line and its imports sit together, without blank lines between.
        let header = |it: &Item| matches!(it, Item::Library(_) | Item::Import(_));
        if i > 0 && !(header(item) && header(&spec.items[i - 1])) {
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
        }
    }
    out
}

fn import(i: &Import) -> String {
    let names: Vec<String> = i
        .names
        .iter()
        .map(|r| match &r.local {
            Some(l) => format!("{} as {}", r.name.text, l.text),
            None => r.name.text.clone(),
        })
        .collect();
    format!("import {} refer {}\n", i.library.text, names.join(", "))
}

fn placeholder(p: &Placeholder) -> String {
    format!("<placeholder: {}>", p.text)
}

/// Members are grouped as SURFACE.md orders a spec; a blank line separates the groups.
fn group(m: &Member) -> u8 {
    match m {
        Member::Requires(_) => 0,
        Member::Type(_) | Member::Dimension(_) | Member::Entity(_) | Member::Given(_) => 1,
        Member::State(_) => 2,
        Member::Setting(_) => 3,
        Member::Action(_) => 4,
        Member::Claim(_) => 5,
        Member::Placeholder(_) => 6,
    }
}

fn component(c: &Component, out: &mut String) {
    out.push_str(&format!("{} {}", c.kind.keyword(), c.name.text));
    if let Some(x) = &c.satisfies {
        out.push_str(&format!(" satisfies {}", x.text));
    }
    out.push('\n');
    members(&c.members, out);
    out.push_str("end\n");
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
        out.push_str(&member(m));
        out.push('\n');
    }
}

fn deploy(d: &Deploy, out: &mut String) {
    out.push_str(&format!("deploy {}\n", d.name.text));
    for m in &d.members {
        out.push_str("  ");
        match m {
            DeployMember::Binding(b) => {
                let names: Vec<&str> = b.names.iter().map(|n| n.text.as_str()).collect();
                let alts: Vec<String> = b.alternatives.iter().map(expr).collect();
                out.push_str(&format!("{} = {}", names.join(", "), alts.join(" | ")));
            }
            DeployMember::Placeholder(p) => out.push_str(&placeholder(p)),
        }
        out.push('\n');
    }
    out.push_str("end\n");
}

fn member(m: &Member) -> String {
    match m {
        Member::Requires(r) => format!("requires {} : {}", r.name.text, type_expr(&r.contract)),
        Member::Type(t) => match &t.definition {
            Some(def) => format!("type {} = {}", t.name.text, type_expr(def)),
            None => format!("type {}", t.name.text),
        },
        Member::Dimension(d) => {
            let mut s = format!("dimension {}", d.name.text);
            if !d.params.is_empty() {
                s.push_str(&params(&d.params));
            }
            s.push_str(&format!(" = {}", type_expr(&d.carrier)));
            s.push_str(&where_clause(&d.where_clause));
            s
        }
        Member::Entity(e) => format!("entity {}", e.name.text),
        Member::Given(g) => {
            let mut s = format!("given {}", g.name.text);
            if let Some(ps) = &g.params {
                s.push_str(&params(ps));
            }
            s.push_str(&format!(" : {}", type_expr(&g.result)));
            s.push_str(&where_clause(&g.where_clause));
            s
        }
        Member::State(st) => {
            let mut s = format!("{}state {}", if st.ghost { "ghost " } else { "" }, st.name.text);
            if let Some(ps) = &st.params {
                s.push_str(&params(ps));
            }
            if let Some(r) = &st.result {
                s.push_str(&format!(" : {}", type_expr(r)));
            }
            s
        }
        Member::Setting(st) => {
            let mut s = format!("setting {} : {}", st.name.text, type_expr(&st.ty));
            if !st.alternatives.is_empty() {
                let alts: Vec<String> = st
                    .alternatives
                    .iter()
                    .map(|a| {
                        if a.payload.is_empty() {
                            a.name.text.clone()
                        } else {
                            format!("{}{}", a.name.text, params(&a.payload))
                        }
                    })
                    .collect();
                s.push_str(&format!(" = {}", alts.join(" | ")));
            }
            s
        }
        Member::Action(a) => action(a),
        Member::Claim(c) => claim(c),
        Member::Placeholder(p) => placeholder(p),
    }
}

fn action(a: &Action) -> String {
    let mut s = format!("action {}", a.name.text);
    if !a.params.is_empty() {
        s.push_str(&params(&a.params));
    }
    let list = |keyword: &str, items: Vec<String>| -> String {
        let sep = ",\n         ";
        format!("\n    {keyword} {}", items.join(sep))
    };
    if let Some(w) = &a.with {
        s.push_str(&format!("\n    with {}", expr(w)));
    }
    if !a.guard.is_empty() {
        s.push_str(&list("when", a.guard.iter().map(expr).collect()));
    }
    match &a.effects {
        None => {}
        Some(es) if es.is_empty() => s.push_str("\n    then nothing changes"),
        Some(es) => s.push_str(&list("then", es.iter().map(effect).collect())),
    }
    s
}

pub fn effect(e: &Effect) -> String {
    match e {
        Effect::Becomes { target, value } => format!("{} becomes {}", expr(target), expr(value)),
        Effect::Bare(e) => expr(e),
        Effect::Every { binders, effect: inner } => {
            let bs: Vec<&str> = binders.iter().map(|b| b.name.text.as_str()).collect();
            format!("every {}. {}", bs.join(" "), effect(inner))
        }
    }
}

fn claim(c: &Claim) -> String {
    let mut s = match &c.body {
        Some(b) => format!("{} {} : {}", c.kind.keyword(), c.name.text, expr(b)),
        None => format!("{} {}", c.kind.keyword(), c.name.text),
    };
    let names = |ns: &[Name]| ns.iter().map(|n| n.text.as_str()).collect::<Vec<_>>().join(", ");
    if !c.by.is_empty() {
        s.push_str(&format!("\n    by {}", names(&c.by)));
    }
    s
}

fn where_clause(w: &Option<Expr>) -> String {
    match w {
        Some(e) => format!(" where {}", expr(e)),
        None => String::new(),
    }
}

fn param(p: &Param) -> String {
    match &p.ty {
        Some(t) => format!("{} : {}", p.name.text, type_expr(t)),
        None => p.name.text.clone(),
    }
}

fn params(ps: &[Param]) -> String {
    format!("({})", ps.iter().map(param).collect::<Vec<_>>().join(", "))
}

pub fn type_expr(t: &TypeExpr) -> String {
    if t.args.is_empty() {
        t.name.text.clone()
    } else {
        format!("{}({})", t.name.text, t.args.iter().map(expr).collect::<Vec<_>>().join(", "))
    }
}

/// Print an expression with the fewest parentheses that keep its structure.
pub fn expr(e: &Expr) -> String {
    expr_at(e, 0, true)
}

fn precedence(e: &Expr) -> u8 {
    match &e.kind {
        ExprKind::Binary { op, .. } => op.level(),
        ExprKind::Not(_) => NOT_LEVEL,
        ExprKind::Before { .. } => BEFORE_LEVEL,
        ExprKind::Quantified { .. } => 0,
        _ => POSTFIX_LEVEL,
    }
}

/// `min` is the binding strength the context demands. `tail` is true when nothing follows `e`
/// in its enclosing parentheses: a quantifier's body runs as far right as it can, so a
/// quantifier in tail position needs no parentheses of its own.
fn expr_at(e: &Expr, min: u8, tail: bool) -> String {
    let quantified = matches!(e.kind, ExprKind::Quantified { .. });
    let parens = precedence(e) < min && !(quantified && tail);
    let tail = parens || tail;
    let s = match &e.kind {
        ExprKind::Name(n) => n.clone(),
        ExprKind::Number(n) => n.clone(),
        // Short units sit against the number (`80ms`, `7d`); words stand apart (`2 steps`).
        ExprKind::Quantity { value, unit } if unit.len() <= 2 => format!("{value}{unit}"),
        ExprKind::Quantity { value, unit } => format!("{value} {unit}"),
        ExprKind::Apply { function, args } => {
            let args: Vec<String> = args
                .iter()
                .map(|a| match &a.label {
                    Some(l) => format!("{l}: {}", expr(&a.value)),
                    None => expr(&a.value),
                })
                .collect();
            format!("{}({})", expr_at(function, POSTFIX_LEVEL, false), args.join(", "))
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
        ExprKind::Quantified { quantifier, binders, body } => {
            let bs: Vec<String> = binders
                .iter()
                .map(|b| match &b.ty {
                    Some(t) => format!("({} : {})", b.name.text, type_expr(t)),
                    None => b.name.text.clone(),
                })
                .collect();
            format!("{} {}. {}", quantifier.keyword(), bs.join(" "), expr_at(body, 0, tail))
        }
        ExprKind::Placeholder(text) => format!("<placeholder: {text}>"),
    };
    if parens {
        format!("({s})")
    } else {
        s
    }
}
