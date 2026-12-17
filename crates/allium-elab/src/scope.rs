//! The scoping rules (DECISIONS 2026-12-16, S-1 to S-12 taken provisionally, strict for now),
//! checked on the spec as written, before composition or elaboration, so every name is resolved
//! from the text around it (S-1).
//!
//! What this pass decides:
//!
//! * **A pattern only takes values apart.** A name in a pattern is a constructor or a new name.
//!   A name already visible there is an error, never a silent comparison; to compare, the author
//!   writes `=` in a predicate (`filter(d -> d.p = p)`). Every new name a pattern introduces must
//!   be used, or written `_`, so a misspelt name cannot match everything. A pattern that is not a
//!   constructor applied to patterns (a call, a field) is an error.
//! * **No shadowing** (S-3): a quantifier's name, a function's parameter, a pattern's name, a
//!   guard's `<-`, an action's parameter, a `do` line, a definition's parameter and an instance
//!   may not reuse a name visible where it is introduced. Core names are the exception.
//! * **One name, one thing per scope** (S-2): two declarations of one name in the file or in one
//!   component are an error, definitions and instances included.
//! * **Core names** (S-9): visible by default, excludable (`import core exclude count`), always
//!   reachable as `core.count`. Declaring a core name without excluding it is an error.
//!
//! Declaration order does not matter at the top level or in a component body (S-4): every name
//! of a scope is visible throughout it. Constructors are not names of a scope: they resolve by
//! the type expected where they are used (S-7), so a pattern reads any constructor some sum
//! declares as that constructor.

use crate::compose::LibraryFile;
use crate::core_names;
use crate::error::ElabError;
use allium_surface::ast::*;
use allium_surface::parser::BIND_GUARD;
use allium_surface::printer;
use std::collections::{HashMap, HashSet};

/// What a name in scope is, in words for messages.
#[derive(Clone, Debug)]
struct Binding {
    name: String,
    what: String,
    span: Span,
    /// A name a pattern introduced: it must be used.
    must_use: bool,
    used: bool,
    /// Its declared type, where written (for proposing a rewrite by field names).
    ty: Option<TypeExpr>,
}

/// The checker's state: the scopes, innermost last, and what it found.
struct Checker<'a> {
    frames: Vec<Vec<Binding>>,
    /// Every constructor some sum or setting declares, in the spec or a library, with its
    /// fields' names where known.
    ctors: HashMap<String, Vec<String>>,
    excluded: HashSet<String>,
    errors: Vec<ElabError>,
    decl: String,
    #[allow(dead_code)]
    spec: &'a Spec,
    /// Where asked (`fix_source`): the source, and the edits that would rewrite each pattern
    /// comparing with a name in scope into a predicate, and each unused pattern name into `_`.
    src: Option<&'a str>,
    fixes: Vec<(usize, usize, String)>,
    /// The sequence a combinator's arguments read along (`s` in `s |> filter(...)`).
    pipe: Option<Expr>,
    sums: Sums,
}

/// Check `spec` (and nothing of `libs` but their constructors) against the scoping rules.
pub(crate) fn check(spec: &Spec, libs: &[LibraryFile]) -> Vec<ElabError> {
    let mut errors = checker(spec, libs, None).errors;
    errors.extend(cycles(spec));
    let sums = all_sums(spec, libs);
    for (span, arm) in partial_filter_arms(spec, &sums) {
        let x = fresh_binder(&arm, None);
        errors.push(ElabError::at(span, None, partial_arm_message(&arm, &x)));
    }
    errors
}

/// The sums of the spec and its libraries, the spec's first.
fn all_sums(spec: &Spec, libs: &[LibraryFile]) -> Sums {
    let mut sums: Sums = HashMap::new();
    for s in std::iter::once(spec).chain(libs.iter().map(|l| &l.spec)) {
        for (k, v) in sums_of(s) {
            sums.entry(k).or_insert(v);
        }
    }
    sums
}

// ---- Instances decided by type (decided 2026-12-17) ---------------------------------------------

/// Inside a component, `name = value` is an instance when the value's type is a component
/// (decided 2026-12-17: by type, never by how it is spelt; PRIN-15): a component or contract
/// applied or named, a top-level definition whose value is one, another instance of the same
/// container, or a `match` every arm of which is one. Anything else stays a definition.
pub fn instances_by_type(spec: &mut Spec, libs: &[LibraryFile]) {
    let components: HashSet<String> = std::iter::once(&*spec)
        .chain(libs.iter().map(|l| &l.spec))
        .flat_map(|s| s.items.iter())
        .filter_map(|i| if let Item::Component(c) = i { Some(c.name.text.clone()) } else { None })
        .collect();
    let top: HashMap<String, Expr> = spec
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Member(Member::Definition(d)) if d.params.is_empty() => Some((d.name.text.clone(), d.body.clone())),
            _ => None,
        })
        .collect();
    fn component_valued(e: &Expr, components: &HashSet<String>, top: &HashMap<String, Expr>, local: &HashSet<String>, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        let named = |n: &str| components.contains(n) || local.contains(n) || top.get(n).is_some_and(|b| component_valued(b, components, top, local, depth + 1));
        match &e.kind {
            ExprKind::Name(n) => named(n),
            ExprKind::Apply { function, .. } => matches!(&function.kind, ExprKind::Name(n) if components.contains(n) || top.get(n).is_some_and(|b| component_valued(b, components, top, local, depth + 1))),
            ExprKind::Match { arms, .. } => !arms.is_empty() && arms.iter().all(|a| component_valued(&a.body, components, top, local, depth + 1)),
            _ => false,
        }
    }
    for item in &mut spec.items {
        let Item::Component(c) = item else { continue };
        let mut local: HashSet<String> = c.members.iter().filter_map(|m| if let Member::Instance(i) = m { Some(i.name.text.clone()) } else { None }).collect();
        loop {
            let mut changed = false;
            for m in c.members.iter_mut() {
                let Member::Definition(d) = m else { continue };
                if !d.params.is_empty() || !matches!(d.result, ResultType::Omitted) || !component_valued(&d.body, &components, &top, &local, 0) {
                    continue;
                }
                local.insert(d.name.text.clone());
                *m = Member::Instance(Instance { name: d.name.clone(), call: d.body.clone(), span: d.span });
                changed = true;
            }
            if !changed {
                break;
            }
        }
    }
}

// ---- No partial arm in `filter` (decided 2026-12-17) ---------------------------------------------

/// Is `p` a pattern that does not match every value of its type: a constructor of a sum with
/// other alternatives (or a core constructor: `some`, `none`, `true`, `false`)? A sum of one
/// alternative, a name or `_` match everything.
fn partial_pattern(p: &Expr, sums: &Sums) -> bool {
    let head = match &p.kind {
        ExprKind::Name(n) => n.as_str(),
        ExprKind::Apply { function, .. } => match &function.kind {
            ExprKind::Name(n) => n.as_str(),
            _ => return false,
        },
        ExprKind::Choice(xs) => return xs.iter().any(|x| partial_pattern(x, sums)),
        _ => return false,
    };
    if core_names::CORE_CONSTRUCTORS.contains(&head) {
        return true;
    }
    sums.values().any(|alts| alts.len() > 1 && alts.iter().any(|(c, _)| c == head))
}

/// Every `filter(P -> body)` whose arm is partial, as written: where it is and its text.
fn partial_filter_arms(spec: &Spec, sums: &Sums) -> Vec<(Span, Expr)> {
    let mut out = Vec::new();
    let mut spec = spec.clone();
    map_spec_exprs(&mut spec, &mut |e| {
        fn go(e: &Expr, sums: &Sums, out: &mut Vec<(Span, Expr)>) -> Expr {
            if let ExprKind::Apply { function, args } = &e.kind {
                if matches!(&function.kind, ExprKind::Name(n) if n == "filter") {
                    if let Some(Arg { value: arm @ Expr { kind: ExprKind::ArmFn { pattern, .. }, .. }, .. }) = args.first() {
                        if partial_pattern(pattern, sums) {
                            out.push((arm.span, arm.clone()));
                        }
                    }
                }
            }
            e.map_children(&mut |c| go(c, sums, out))
        }
        go(e, sums, &mut out)
    });
    out.sort_by_key(|(s, _)| s.start);
    out.dedup_by_key(|(s, _)| s.start);
    out
}

/// A name for the message a total test takes apart: the first of a few short names that is
/// not a word anywhere in `text` (the arm, or the whole file when rewriting it).
fn fresh_binder(arm: &Expr, src: Option<&str>) -> String {
    let text = src.map(str::to_string).unwrap_or_else(|| printer::expr(arm));
    let words: HashSet<&str> = text.split(|c: char| !(c.is_alphanumeric() || c == '-' || c == '_' || c == '\'')).collect();
    for x in ["m", "x", "e", "v", "msg"] {
        if !words.contains(x) {
            return x.to_string();
        }
    }
    (2..).map(|i| format!("m{i}")).find(|x| !words.contains(x.as_str())).unwrap()
}

fn partial_arm_message(arm: &Expr, x: &str) -> String {
    let a = printer::expr(arm);
    format!(
        "`filter({a})`: the arm does not match every message it may be given, and `filter` would treat the rest as false unseen (decided 2026-12-17: no partial arm in `filter`; core forms Q6, functions are total). Write the test out, covering every case: `filter({x} -> match {x} {a} _ -> false end)`"
    )
}

/// `src` with every partial arm in `filter` written out as a total test (decided 2026-12-17), and
/// the lines rewritten. A migration aid; the text of each arm is kept as written.
pub fn total_filters(src: &str, libs: &[LibraryFile]) -> Result<(String, Vec<usize>), String> {
    // Read with recovery: a file the parser stops in (an older surface) is rewritten where read.
    let spec = allium_surface::parse_with_recovery(src).spec;
    let sums = all_sums(&spec, libs);
    let arms = partial_filter_arms(&spec, &sums);
    let mut out = src.to_string();
    let mut lines = Vec::new();
    for (span, arm) in arms.iter().rev() {
        let x = fresh_binder(arm, Some(src));
        // A parenthesised pattern's arm starts inside its `(`: take the `(` in.
        let mut start = span.start;
        let balance = |t: &str| t.matches('(').count() as i64 - t.matches(')').count() as i64;
        while balance(&src[start..span.end]) < 0 {
            match src[..start].rfind('(') {
                Some(i) if src[i + 1..start].trim().is_empty() => start = i,
                _ => break,
            }
        }
        // A parenthesised or-pattern is written bare in the arm (a match arm reads `a | b ->`).
        let text = match &arm.kind {
            ExprKind::ArmFn { pattern, body } if matches!(pattern.kind, ExprKind::Choice(_)) && src[start..].starts_with('(') => {
                format!("{} -> {}", printer::expr(pattern), &src[body.span.start..span.end])
            }
            _ => src[start..span.end].to_string(),
        };
        out.replace_range(start..span.end, &format!("{x} -> match {x} {text} _ -> false end"));
        lines.push(span.line as usize);
    }
    lines.reverse();
    Ok((out, lines))
}

/// `x -> match x P -> b _ -> false end` read as the arm `P -> b` every later stage reads, so the
/// test written out elaborates as the arm it replaces (decided 2026-12-17; the internal form,
/// never written). A test whose body is `true` (the written-out `filter(granted(_))`, core forms
/// Q6) keeps its own reading.
fn total_test_as_arm(e: &Expr) -> Option<Expr> {
    let ExprKind::ArmFn { pattern, body } = &e.kind else { return None };
    let ExprKind::Name(x) = &pattern.kind else { return None };
    let ExprKind::Match { scrutinee, arms } = &body.kind else { return None };
    if !matches!(&scrutinee.kind, ExprKind::Name(y) if y == x) {
        return None;
    }
    let [a, rest] = arms.as_slice() else { return None };
    if !matches!(&rest.pattern.kind, ExprKind::Name(n) if n == "_") || !matches!(&rest.body.kind, ExprKind::Name(n) if n == "false") {
        return None;
    }
    if matches!(&a.body.kind, ExprKind::Name(n) if n == "true" || n == "false") || mentions(&a.pattern, x) || mentions(&a.body, x) {
        return None;
    }
    Some(Expr { kind: ExprKind::ArmFn { pattern: Box::new(a.pattern.clone()), body: Box::new(a.body.clone()) }, span: e.span })
}

/// The names an expression refers to (a superset: binders are left in, which is harmless here,
/// since no binder may reuse a declared name, S-3).
fn names_used(e: &Expr, out: &mut HashSet<String>) {
    fn go(e: &Expr, out: &mut HashSet<String>) -> Expr {
        if let ExprKind::Name(n) = &e.kind {
            out.insert(n.clone());
        }
        if let ExprKind::Typed { ty, .. } = &e.kind {
            type_names(ty, out);
        }
        e.map_children(&mut |c| go(c, out))
    }
    go(e, out);
}

fn type_names(t: &TypeExpr, out: &mut HashSet<String>) {
    out.insert(t.name.text.clone());
    for a in t.args.iter().chain(t.labelled.iter().map(|(_, a)| a)) {
        names_used(a, out);
    }
    if let Some(r) = &t.to {
        type_names(r, out);
    }
}

/// What a declaration refers to, for the cycle check: a definition's body and types, a given's
/// signature, a type's definition. `None` for what takes no part.
fn declaration_uses(m: &Member) -> Option<(&Name, &'static str, HashSet<String>)> {
    let mut out = HashSet::new();
    let params = |ps: &[Param], out: &mut HashSet<String>| {
        for p in ps {
            if let Some(t) = &p.ty {
                type_names(t, out);
            }
        }
    };
    match m {
        Member::Definition(d) => {
            params(&d.params, &mut out);
            if let ResultType::Type(t) = &d.result {
                type_names(t, &mut out);
            }
            names_used(&d.body, &mut out);
            Some((&d.name, "definition", out))
        }
        // A given's signature only: its conditions are facts about values already declared
        // (`where key(u) == key(t) ...` names the given itself), read after every signature.
        Member::Given(g) => {
            params(g.params.as_deref().unwrap_or_default(), &mut out);
            type_names(&g.result, &mut out);
            out.remove(&g.name.text);
            Some((&g.name, "given", out))
        }
        Member::Type(t) => {
            params(&t.params, &mut out);
            match &t.definition {
                Some(TypeDef::Alias(x)) => type_names(x, &mut out),
                Some(TypeDef::Sum(alts)) => {
                    for a in alts {
                        params(&a.payload, &mut out);
                    }
                }
                _ => {}
            }
            Some((&t.name, "type", out))
        }
        _ => None,
    }
}

/// S-4: declaration order does not matter at the top level or in a component, so a declaration
/// may refer to one declared later; it may not depend on itself, directly or through others. A
/// definition is not yet recursive (declared recursion waits for a specimen that needs it, D-8);
/// a sum may name itself in its own alternatives (a recursive type), but two types may not
/// depend on each other. Each cycle is reported once, naming every declaration on it.
fn cycles(spec: &Spec) -> Vec<ElabError> {
    let mut errors = Vec::new();
    let top: Vec<&Member> = spec.items.iter().filter_map(|i| if let Item::Member(m) = i { Some(m) } else { None }).collect();
    scope_cycles(&top, None, &mut errors);
    for i in &spec.items {
        if let Item::Component(c) = i {
            let ms: Vec<&Member> = c.members.iter().collect();
            scope_cycles(&ms, Some(&format!("{} `{}`", c.kind.keyword(), c.name.text)), &mut errors);
        }
    }
    errors
}

fn scope_cycles(members: &[&Member], decl: Option<&str>, errors: &mut Vec<ElabError>) {
    let decls: Vec<(&Name, &'static str, HashSet<String>)> = members.iter().filter_map(|m| declaration_uses(m)).collect();
    let index: HashMap<&str, usize> = decls.iter().enumerate().map(|(i, (n, _, _))| (n.text.as_str(), i)).collect();
    // Edges, in the order each declaration is written; a type naming itself is a recursive type.
    let edges: Vec<Vec<usize>> = decls
        .iter()
        .enumerate()
        .map(|(i, (_, kind, uses))| {
            let mut es: Vec<usize> = uses.iter().filter_map(|u| index.get(u.as_str()).copied()).filter(|j| !(*j == i && *kind == "type")).collect();
            es.sort();
            es.dedup();
            es
        })
        .collect();
    // Tarjan's strongly connected components.
    struct T<'a> {
        edges: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(t: &mut T, v: usize) {
        t.index[v] = Some(t.next);
        t.low[v] = t.next;
        t.next += 1;
        t.stack.push(v);
        t.on[v] = true;
        for w in t.edges[v].clone() {
            match t.index[w] {
                None => {
                    visit(t, w);
                    t.low[v] = t.low[v].min(t.low[w]);
                }
                Some(iw) if t.on[w] => t.low[v] = t.low[v].min(iw),
                _ => {}
            }
        }
        if Some(t.low[v]) == t.index[v] {
            let mut c = Vec::new();
            while let Some(w) = t.stack.pop() {
                t.on[w] = false;
                c.push(w);
                if w == v {
                    break;
                }
            }
            t.out.push(c);
        }
    }
    let n = decls.len();
    let mut t = T { edges: &edges, index: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, out: Vec::new() };
    for v in 0..n {
        if t.index[v].is_none() {
            visit(&mut t, v);
        }
    }
    for mut c in t.out {
        let self_loop = c.len() == 1 && edges[c[0]].contains(&c[0]);
        if c.len() < 2 && !self_loop {
            continue;
        }
        c.sort();
        // The cycle as a path, from the first declaration written, following edges within it.
        let mut path = vec![c[0]];
        while path.len() < c.len() {
            let last = *path.last().unwrap();
            match edges[last].iter().find(|w| c.contains(w) && !path.contains(w)) {
                Some(w) => path.push(*w),
                None => break,
            }
        }
        let first = decls[c[0]].0;
        let shown = |i: usize| format!("{} `{}`", decls[i].1, decls[i].0.text);
        let message = if self_loop {
            format!("{} refers to itself; a declaration may not depend on itself (S-4), and a definition is not yet recursive", shown(c[0]))
        } else {
            let mut steps: Vec<String> = path.windows(2).map(|w| format!("`{}` uses `{}`", decls[w[0]].0.text, decls[w[1]].0.text)).collect();
            let last = *path.last().unwrap();
            if edges[last].contains(&path[0]) {
                steps.push(format!("`{}` uses `{}`", decls[last].0.text, decls[path[0]].0.text));
            }
            format!(
                "{} depend on each other in a cycle: {} (S-4: declaration order does not matter, but a declaration may not depend on itself, directly or through others; a definition is not yet recursive)",
                path.iter().map(|i| shown(*i)).collect::<Vec<_>>().join(", "),
                steps.join(", ")
            )
        };
        let what = decl.map(str::to_string).unwrap_or_else(|| shown(c[0]));
        errors.push(ElabError::at(first.span, Some(&what), message));
    }
}

/// The source with every pattern that compares with a name in scope rewritten as a predicate
/// (`filter(debited(p, _, _))` to `filter(d -> d.p = p)`, or `debited(x, _, _) -> x = p` where
/// the fields cannot be read by name), and every pattern name never used written `_`. A tool for
/// moving specs to the rule of 2026-12-16; what it cannot rewrite is left for the author.
pub fn fix_source(src: &str, libs: &[LibraryFile]) -> Result<String, String> {
    let mut text = src.to_string();
    for _ in 0..8 {
        let spec = allium_surface::parse(&text).map_err(|e| format!("{e:?}"))?;
        let mut fixes = checker(&spec, libs, Some(&text)).fixes;
        if fixes.is_empty() {
            return Ok(text);
        }
        fixes.sort_by(|a, b| b.0.cmp(&a.0));
        let mut last = usize::MAX;
        let mut out = text.clone();
        for (s, e, r) in fixes {
            if e > last {
                continue;
            }
            out.replace_range(s..e, &r);
            last = s;
        }
        if out == text {
            return Ok(text);
        }
        text = out;
    }
    Ok(text)
}

fn checker<'a>(spec: &'a Spec, libs: &[LibraryFile], src: Option<&'a str>) -> Checker<'a> {
    let mut c = Checker { frames: Vec::new(), ctors: HashMap::new(), excluded: HashSet::new(), errors: Vec::new(), decl: String::new(), spec, src, fixes: Vec::new(), pipe: None, sums: HashMap::new() };
    for s in std::iter::once(spec).chain(libs.iter().map(|l| &l.spec)) {
        for (k, v) in sums_of(s) {
            c.sums.entry(k).or_insert(v);
        }
    }
    for s in std::iter::once(spec).chain(libs.iter().map(|l| &l.spec)) {
        collect_ctors(s, &mut c.ctors);
    }
    for item in &spec.items {
        if let Item::Import(i) = item {
            for n in &i.exclude {
                if !core_names::is_core(&n.text) {
                    c.errors.push(ElabError::at(n.span, Some("the import of core"), format!("`{}` is not a core name; the core names are listed in one place (core_names.rs)", n.text)));
                }
                c.excluded.insert(n.text.clone());
            }
        }
    }
    c.file(spec);
    c
}

/// `core.x` read as the core name `x`, where the file does not declare `x` itself (S-9).
pub(crate) fn qualified_core(spec: &mut Spec) {
    fn go(e: &Expr) -> Expr {
        if let ExprKind::Field { target, field } = &e.kind {
            if matches!(&target.kind, ExprKind::Name(n) if n == core_names::CORE_QUALIFIER) && core_names::is_core(field) {
                return Expr { kind: ExprKind::Name(field.clone()), span: e.span };
            }
        }
        e.map_children(&mut go)
    }
    map_spec_exprs(spec, &mut go);
}

fn collect_ctors(spec: &Spec, out: &mut HashMap<String, Vec<String>>) {
    fn member(m: &Member, out: &mut HashMap<String, Vec<String>>) {
        match m {
            Member::Type(TypeDecl { definition: Some(TypeDef::Sum(alts)), .. }) => {
                for a in alts {
                    out.entry(a.name.text.clone()).or_insert_with(|| a.payload.iter().map(|p| p.name.text.clone()).collect());
                }
            }
            Member::Setting(s) => {
                for a in &s.alternatives {
                    out.entry(a.name.text.clone()).or_insert_with(|| a.payload.iter().map(|p| p.name.text.clone()).collect());
                }
            }
            _ => {}
        }
    }
    for item in &spec.items {
        match item {
            Item::Member(m) => member(m, out),
            Item::Component(c) => {
                c.members.iter().for_each(|m| member(m, out));
                // A component's actions are the events a proof's step matches on (`settle(t)`).
                for m in &c.members {
                    if let Member::Action(a) = m {
                        if !a.is_input() {
                            out.entry(a.name.text.clone()).or_insert_with(|| a.params.iter().map(|p| p.name.text.clone()).collect());
                        }
                    }
                }
            }
            Item::Reopen(r) => r.members.iter().for_each(|m| member(m, out)),
            _ => {}
        }
    }
    for c in core_names::CORE_CONSTRUCTORS {
        out.entry(c.to_string()).or_default();
    }
}

impl Checker<'_> {
    fn error(&mut self, span: Span, msg: impl Into<String>) {
        let decl = if self.decl.is_empty() { None } else { Some(self.decl.as_str()) };
        self.errors.push(ElabError::at(span, decl, msg));
    }

    fn lookup(&mut self, n: &str) -> Option<&mut Binding> {
        self.frames.iter_mut().rev().flat_map(|f| f.iter_mut().rev()).find(|b| b.name == n)
    }

    fn is_ctor(&self, n: &str) -> bool {
        self.ctors.contains_key(n)
    }

    /// Declare `n` in the innermost scope, a declaration of a scope that is a set (the file, a
    /// component): a second declaration of one name is an error (S-2).
    fn declare(&mut self, n: &Name, what: &str) {
        if n.text == "_" {
            return;
        }
        if core_names::is_core(&n.text) && !core_names::CORE_CONSTRUCTORS.contains(&n.text.as_str()) && !self.excluded.contains(&n.text) {
            self.error(n.span, format!(
                "`{}` is a core name; to declare it here, exclude it first (`import core exclude [{}]`), and reach the core one as `core.{}`",
                n.text, n.text, n.text
            ));
        }
        let frame = self.frames.last_mut().expect("a scope");
        if let Some(prev) = frame.iter().find(|b| b.name == n.text) {
            let (pl, pc, pw) = (prev.span.line, prev.span.column, prev.what.clone());
            self.error(n.span, format!("`{}` is declared twice in one scope: as {pw} at {pl}:{pc}, and as {what} here; a name means one thing in a scope", n.text));
            return;
        }
        frame.push(Binding { name: n.text.clone(), what: what.to_string(), span: n.span, must_use: false, used: false, ty: None });
    }

    /// Introduce `n` as a binder in the innermost scope: it may not reuse a visible name (S-3),
    /// core names aside.
    fn bind(&mut self, n: &str, span: Span, what: &str, must_use: bool) {
        if n == "_" {
            return;
        }
        if let Some(prev) = self.lookup(n) {
            let (pl, pc, pw) = (prev.span.line, prev.span.column, prev.what.clone());
            self.error(span, format!("`{n}` is already in scope here ({pw}, at {pl}:{pc}); {what} needs a name of its own"));
        }
        self.frames.last_mut().expect("a scope").push(Binding { name: n.to_string(), what: what.to_string(), span, must_use, used: false, ty: None });
    }

    fn push(&mut self) {
        self.frames.push(Vec::new());
    }

    /// Close the innermost scope, reporting every pattern name never used.
    fn pop(&mut self) {
        let frame = self.frames.pop().expect("a scope");
        for b in frame {
            if b.must_use && !b.used {
                if self.src.is_some() {
                    self.fixes.push((b.span.start, b.span.end, "_".into()));
                }
                self.error(b.span, format!(
                    "`{}` is introduced by the pattern here but never used; write `_` where the value is not needed (a name in a pattern always introduces a new name)",
                    b.name
                ));
            }
        }
    }

    fn reference(&mut self, n: &str, span: Span) {
        if let Some(b) = self.lookup(n) {
            b.used = true;
            return;
        }
        if self.excluded.contains(n) && !self.is_ctor(n) {
            self.error(span, format!("`{n}` is excluded from the core names in this file and not declared here; write `core.{n}` for the core one"));
        }
    }

    // ---- Declarations ---------------------------------------------------------------------

    fn file(&mut self, spec: &Spec) {
        self.push();
        for item in &spec.items {
            match item {
                Item::Member(m) => self.declare_member(m),
                Item::Component(c) => self.declare(&c.name, &format!("{} `{}`", c.kind.keyword(), c.name.text)),
                Item::Proof(p) => self.declare(&p.name, &format!("proof `{}`", p.name.text)),
                Item::Import(i) => {
                    for r in &i.names {
                        self.declare(r.local_name(), &format!("a name imported from `{}`", i.library.text));
                    }
                }
                _ => {}
            }
        }
        for item in &spec.items {
            match item {
                Item::Member(m) => {
                    self.decl = member_decl(m);
                    self.member(m);
                }
                Item::Component(c) => self.component(c),
                Item::Proof(p) => {
                    self.decl = format!("proof `{}`", p.name.text);
                    self.type_expr(&p.satisfies);
                    for b in &p.blocks {
                        self.supply(b);
                    }
                }
                Item::Reopen(r) => {
                    self.decl = format!("the reopening of `{}`", r.provider.text);
                    self.push();
                    for m in &r.members {
                        self.declare_member(m);
                    }
                    for m in &r.members {
                        self.member(m);
                    }
                    self.pop();
                }
                Item::Deploy(d) => {
                    self.decl = "the deployment".into();
                    // The deployment's bindings are a scope of their own (the form withdrawn
                    // 2026-12-14).
                    self.push();
                    for m in &d.members {
                        if let DeployMember::Binding(b) = m {
                            for n in &b.names {
                                self.declare(n, "a binding of the deployment");
                            }
                        }
                    }
                    for m in &d.members {
                        match m {
                            DeployMember::Binding(b) => b.alternatives.iter().for_each(|e| self.expr(e)),
                            DeployMember::Claim(c) => self.claim(c),
                            DeployMember::Placeholder(_) => {}
                        }
                    }
                    self.pop();
                }
                Item::Attribute(a) => a.args.iter().for_each(|x| self.expr(&x.value)),
                _ => {}
            }
        }
        self.decl.clear();
        self.frames.pop();
    }

    /// The names a member declares in its scope.
    fn declare_member(&mut self, m: &Member) {
        match m {
            Member::Requires(r) => self.declare(&r.name, "a provider the component requires"),
            Member::Type(t) => self.declare(&t.name, &format!("type `{}`", t.name.text)),
            Member::Dimension(d) => self.declare(&d.name, &format!("dimension `{}`", d.name.text)),
            Member::Entity(e) => {
                self.declare(&e.name, &format!("entity `{}`", e.name.text));
                // The identity's fields are read as functions of the entity (`key(p)`).
                for p in &e.identity {
                    if self.frames.last().is_some_and(|f| !f.iter().any(|b| b.name == p.name.text)) {
                        self.declare(&p.name, &format!("the identity field of `{}`", e.name.text));
                    }
                }
            }
            Member::Given(g) => self.declare(&g.name, &format!("given `{}`", g.name.text)),
            Member::State(s) => self.declare(&s.name, &format!("state `{}`", s.name.text)),
            Member::Setting(s) => self.declare(&s.name, &format!("setting `{}`", s.name.text)),
            // An input (`on x.y(...)`) is named by its event; several may share one.
            Member::Action(a) if !a.is_input() => self.declare(&a.name, &format!("action `{}`", a.name.text)),
            Member::Claim(c) => self.declare(&c.name, &format!("{} `{}`", c.kind.keyword(), c.name.text)),
            Member::Definition(d) => self.declare(&d.name, &format!("definition `{}`", d.name.text)),
            Member::Open(o) => self.declare(&o.name, &format!("definition `{}`", o.name.text)),
            Member::Instance(i) => self.declare(&i.name, &format!("instance `{}`", i.name.text)),
            _ => {}
        }
    }

    fn component(&mut self, c: &Component) {
        self.decl = format!("{} `{}`", c.kind.keyword(), c.name.text);
        self.push();
        // The header: a telescope.
        for p in c.header() {
            if let Some(t) = &p.ty {
                self.type_expr(t);
            }
            self.declare(&p.name, &format!("a parameter of `{}`", c.name.text));
            if let Some(b) = self.frames.last_mut().and_then(|f| f.last_mut()) {
                if b.name == p.name.text {
                    b.ty = p.ty.clone();
                }
            }
        }
        // `satisfies C(x = e)`: the left side names the contract's parameter, the right reads the
        // component's names.
        for s in &c.satisfies {
            self.type_expr(s);
        }
        for args in &c.extends_args {
            args.iter().for_each(|e| self.expr(e));
        }
        // `extends Queue as q`: `q` is a name of the extension's scope (S-11).
        for (k, a) in c.extends.iter().zip(&c.extends_as) {
            if let Some(a) = a {
                self.declare(a, &format!("the name `{}` gives `{}`, which it extends", c.name.text, k.text));
            }
        }
        for m in &c.members {
            self.declare_member(m);
        }
        let cdecl = self.decl.clone();
        for m in &c.members {
            self.decl = format!("{}, {cdecl}", member_decl(m));
            self.member(m);
        }
        self.decl = cdecl;
        self.pop();
    }

    fn params(&mut self, ps: &[Param], what: &str) {
        for p in ps {
            if let Some(t) = &p.ty {
                self.type_expr(t);
            }
            self.bind(&p.name.text, p.name.span, what, false);
            if let Some(b) = self.frames.last_mut().and_then(|f| f.last_mut()) {
                b.ty = p.ty.clone();
            }
        }
    }

    /// The parameters of a type or a dimension: fields of its values (`m.ccy`), not names of
    /// any scope outside it, so they may share a name with a given (`ccy`).
    fn fields(&mut self, ps: &[Param]) {
        for p in ps {
            if let Some(t) = &p.ty {
                self.type_expr(t);
            }
            self.frames.last_mut().unwrap().push(Binding { name: p.name.text.clone(), what: "a field".into(), span: p.name.span, must_use: false, used: false, ty: None });
        }
    }

    fn member(&mut self, m: &Member) {
        match m {
            Member::Requires(r) => self.type_expr(&r.contract),
            Member::Type(t) => {
                self.push();
                self.fields(&t.params);
                match &t.definition {
                    Some(TypeDef::Alias(a)) => self.type_expr(a),
                    Some(TypeDef::Sum(alts)) => {
                        for a in alts {
                            self.push();
                            for p in &a.payload {
                                if let Some(ty) = &p.ty {
                                    self.type_expr(ty);
                                }
                                // A field is not a name of any scope outside its alternative; a
                                // later field's type may read it.
                                self.frames.last_mut().unwrap().push(Binding { name: p.name.text.clone(), what: "a field".into(), span: p.name.span, must_use: false, used: false, ty: None });
                            }
                            self.frames.pop();
                        }
                    }
                    _ => {}
                }
                self.pop();
            }
            Member::Dimension(d) => {
                self.push();
                self.fields(&d.params);
                self.type_expr(&d.carrier);
                if let Some(w) = &d.where_clause {
                    self.expr(w);
                }
                self.pop();
            }
            Member::Entity(e) => {
                for p in &e.identity {
                    if let Some(t) = &p.ty {
                        self.type_expr(t);
                    }
                }
            }
            Member::Given(g) => {
                self.push();
                if let Some(ps) = &g.params {
                    self.params(ps, "a parameter of the given");
                }
                self.type_expr(&g.result);
                for n in &g.narrowed {
                    self.expr(n);
                }
                if let Some(w) = &g.where_clause {
                    self.expr(w);
                }
                if let Some(f) = &g.fact {
                    self.expr(f);
                }
                self.pop();
            }
            Member::State(s) => {
                self.push();
                if let Some(ps) = &s.params {
                    self.params(ps, "a parameter of the state");
                }
                if let Some(t) = &s.result {
                    self.type_expr(t);
                }
                if let Some(v) = &s.start {
                    self.expr(v);
                }
                self.pop();
            }
            Member::Setting(s) => {
                self.type_expr(&s.ty);
                for a in &s.alternatives {
                    for p in &a.payload {
                        if let Some(t) = &p.ty {
                            self.type_expr(t);
                        }
                    }
                }
            }
            Member::Action(a) => self.action(a),
            Member::Claim(c) => self.claim(c),
            Member::Definition(d) => {
                self.push();
                self.params(&d.params, "a parameter of the definition");
                if let ResultType::Type(t) = &d.result {
                    self.type_expr(t);
                }
                self.expr(&d.body);
                self.pop();
            }
            Member::Supply(s) => self.supply(s),
            Member::Open(o) => {
                self.push();
                self.params(&o.params, "a parameter of the definition");
                if let ResultType::Type(t) = &o.result {
                    self.type_expr(t);
                }
                self.pop();
            }
            Member::Instance(i) => self.expr(&i.call),
            Member::Link(l) => {
                self.reference(&l.promise.text, l.promise.span);
                self.reference(&l.proof.text, l.proof.span);
            }
            Member::Placeholder(_) => {}
        }
    }

    fn supply(&mut self, s: &Supply) {
        self.push();
        self.params(&s.params, "a parameter of the block");
        self.expr(&s.body);
        self.pop();
    }

    fn claim(&mut self, c: &Claim) {
        if let Some(b) = &c.body {
            self.expr(b);
        }
    }

    fn action(&mut self, a: &Action) {
        self.push();
        if let Some(on) = &a.on {
            // `on source.hand(r)`, `on requests.deliver(pay(p))`: the event's arguments are
            // patterns, their names bound for the handler.
            match &on.kind {
                ExprKind::Apply { function, args } => {
                    self.expr_head(function);
                    for x in args {
                        self.pattern(&x.value, "the handler's pattern", &mut Vec::new());
                    }
                    // An input a contract declares, with no `then`: its names document the
                    // event's parts, nothing uses them.
                    if a.effects.is_none() {
                        for b in self.frames.last_mut().expect("a scope") {
                            b.must_use = false;
                        }
                    }
                }
                _ => self.expr_head(on),
            }
        } else {
            self.params(&a.params, "a parameter of the action");
        }
        if let Some(w) = &a.with {
            self.expr(w);
        }
        // The guard: a sequence; `p <- v` binds the pattern's names for the rest of it and the
        // effects (only `<-` binds in a guard, S-6).
        for g in &a.guard {
            match bind_guard(g) {
                Some((p, v)) => {
                    self.expr(v);
                    self.pattern(p, "the guard's pattern", &mut Vec::new());
                }
                None => {
                    self.guard_names(g);
                    self.expr(g);
                }
            }
        }
        for e in a.effect_list() {
            self.effect(e);
        }
        self.pop();
    }

    /// In a guard written with `=` (not `<-`), a name inside a constructor that nothing declares
    /// would once have been bound silently: only `<-` introduces a name in a guard (S-6).
    fn guard_names(&mut self, g: &Expr) {
        match &g.kind {
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(c) if self.is_ctor(c)) => {
                for a in args {
                    if let ExprKind::Name(n) = &a.value.kind {
                        if n != "_" && !self.is_ctor(n) && !core_names::is_core(n) && self.lookup(n).is_none() {
                            self.error(a.value.span, format!(
                                "`{n}` is not in scope here; a guard introduces a name only on the left of `->` (core forms Q9: `when value |> any({n} -> ...)`), and `==` always compares in `{}`",
                                printer::expr(g)
                            ));
                        }
                    } else {
                        self.guard_names(&a.value);
                    }
                }
            }
            _ => g.children().into_iter().for_each(|c| self.guard_names(c)),
        }
    }

    fn effect(&mut self, e: &Effect) {
        match e {
            Effect::Becomes { target, value } | Effect::Assign { target, value } => {
                self.expr(target);
                self.expr(value);
            }
            Effect::Match(m) => {
                self.expr(&m.scrutinee);
                for arm in &m.arms {
                    self.push();
                    self.pattern(&arm.pattern, "the arm's pattern", &mut Vec::new());
                    for x in &arm.effects {
                        self.effect(x);
                    }
                    self.pop();
                }
            }
            Effect::Bare(x) => self.expr(x),
            Effect::Every { binders, effect } => {
                self.push();
                self.params(binders, "the name `all` binds");
                self.effect(effect);
                self.pop();
            }
            Effect::Nothing(_) => {}
        }
    }

    // ---- Types and expressions ------------------------------------------------------------

    fn type_expr(&mut self, t: &TypeExpr) {
        // A qualified type (`source.Record`) reads its qualifier.
        let head = t.name.text.split('.').next().unwrap_or("");
        self.reference(head, t.name.span);
        for a in &t.args {
            self.expr(a);
        }
        for (_, a) in &t.labelled {
            self.expr(a);
        }
        if let Some(to) = &t.to {
            self.type_expr(to);
        }
    }

    /// The head of a call or an input: `replies.deliver` reads `replies`.
    fn expr_head(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Name(n) => self.reference(n, e.span),
            _ => self.expr(e),
        }
    }

    /// Is `n`, written as a call's head, the core combinator (not a name the file declares)?
    fn combinator(&mut self, n: &str) -> bool {
        core_names::CORE_OPERATIONS.contains(&n) && self.lookup(n).is_none() && !self.excluded.contains(n)
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Name(n) => self.reference(n, e.span),
            ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_) => {}
            ExprKind::Apply { function, args } => {
                let head = match &function.kind {
                    ExprKind::Name(n) => Some(n.clone()),
                    _ => None,
                };
                if head.as_deref() == Some(BIND_GUARD) {
                    // Only in a guard; read there.
                    args.iter().for_each(|a| self.expr(&a.value));
                    return;
                }
                self.expr_head(function);
                // A combinator's argument written as a pattern (`filter(debited(_, _, _))`, `not(
                // pay(_))`) is a pattern with no body: every name in it must be `_`.
                let patterns = match head.as_deref() {
                    Some(h @ ("filter" | "contains" | "all" | "take-while" | "not" | "count")) if self.combinator(h) || h == "not" => args.len(),
                    Some("responds") if self.combinator("responds") => 2,
                    _ => 0,
                };
                let pipe = self.pipe.take();
                for (i, a) in args.iter().enumerate() {
                    if i < patterns && self.written_as_pattern(&a.value) {
                        if self.src.is_some() {
                            self.propose(&a.value, false, pipe.as_ref());
                        }
                        self.push();
                        self.pattern(&a.value, "the pattern", &mut Vec::new());
                        self.pop();
                    } else if i < patterns && matches!(&a.value.kind, ExprKind::Not(x) if self.written_as_pattern(x)) {
                        let ExprKind::Not(x) = &a.value.kind else { unreachable!() };
                        if self.src.is_some() {
                            self.propose_not(&a.value, x, pipe.as_ref());
                        }
                        self.expr(&a.value);
                    } else {
                        self.expr(&a.value);
                    }
                }
            }
            ExprKind::Binary { op: BinaryOp::Pipe, left, right } => {
                self.expr(left);
                if matches!(right.kind, ExprKind::Apply { .. }) {
                    self.pipe = Some((**left).clone());
                }
                self.expr(right);
                self.pipe = None;
            }
            ExprKind::Field { target, .. } => self.expr(target),
            ExprKind::At { expr, context } => {
                self.expr(expr);
                self.expr(context);
            }
            ExprKind::Not(x) => {
                if self.written_as_pattern(x) {
                    self.push();
                    self.pattern(x, "the pattern", &mut Vec::new());
                    self.pop();
                } else {
                    self.expr(x);
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Quantified { quantifier, binders, body } => {
                self.push();
                self.params(binders, &format!("the name `{}` binds", if *quantifier == Quantifier::Every { "all" } else { "any" }));
                self.expr(body);
                self.pop();
            }
            ExprKind::Before { answer, frame, bound } => {
                self.expr(answer);
                self.expr(frame);
                self.expr(bound);
            }
            ExprKind::Choice(xs) | ExprKind::Tuple(xs) => xs.iter().for_each(|x| self.expr(x)),
            ExprKind::ArmFn { pattern, body } => {
                self.push();
                self.pattern(pattern, "the function's parameter", &mut Vec::new());
                self.expr(body);
                self.pop();
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.push();
                    self.pattern(&a.pattern, "the arm's pattern", &mut Vec::new());
                    self.expr(&a.body);
                    self.pop();
                }
            }
            ExprKind::Typed { expr, ty } => {
                self.expr(expr);
                self.type_expr(ty);
            }
            ExprKind::Map(entries) => {
                for (k, v) in entries {
                    self.expr(k);
                    self.expr(v);
                }
            }
        }
    }

    /// A name not in scope, no constructor and no core name, for a rewrite.
    fn fresh(&mut self, prefer: &[&str], taken: &[String]) -> String {
        let pool = ["x", "y", "z", "u", "v", "w", "q"];
        for c in prefer.iter().chain(pool.iter()) {
            if !c.is_empty() && !taken.iter().any(|t| t == c) && self.lookup(c).is_none() && !self.is_ctor(c) && !core_names::is_core(c) {
                return c.to_string();
            }
        }
        format!("x{}", taken.len())
    }

    /// The element constructor (one alternative) of the sequence `seq`, from its declared type.
    fn element_of(&mut self, seq: Option<&Expr>) -> Option<(String, Vec<String>)> {
        let ExprKind::Name(x) = &seq?.kind else { return None };
        let ty = self.lookup(x)?.ty.clone()?;
        let env = vec![(x.clone(), ty)];
        let sums = std::mem::take(&mut self.sums);
        let r = element_ctor(seq?, &sums, &env);
        self.sums = sums;
        r
    }

    /// Propose the predicate for a pattern with no body (`filter(debited(p, _, _))`).
    fn propose(&mut self, p: &Expr, _negated: bool, seq: Option<&Expr>) {
        let src = self.src.unwrap();
        // Names in scope in the pattern, with the constructor field each fills.
        let mut visible: Vec<(String, Span, String)> = Vec::new();
        let mut fresh_names: Vec<Span> = Vec::new();
        self.leaves(p, &mut visible, &mut fresh_names);
        if visible.is_empty() {
            return;
        }
        let mut edits: Vec<(usize, usize, String)> = fresh_names.iter().map(|s| (s.start, s.end, "_".to_string())).collect();
        // By field names, where the sequence's element is this constructor's one alternative.
        if let (ExprKind::Apply { function, args }, Some((ctor, fields))) = (&p.kind, self.element_of(seq)) {
            if matches!(&function.kind, ExprKind::Name(c) if *c == ctor) && args.iter().all(|a| matches!(&a.value.kind, ExprKind::Name(_))) {
                let v = self.fresh(&[&ctor[..1]], &[]);
                let conds: Vec<String> = visible.iter().map(|(n, _, f)| format!("{v}.{f} = {n}")).collect();
                if visible.iter().all(|(_, _, f)| fields.contains(f)) {
                    self.fixes.push((p.span.start, p.span.end, format!("{v} -> {}", conds.join(" and "))));
                    return;
                }
            }
        }
        // By position.
        let mut taken: Vec<String> = Vec::new();
        let mut chosen: Vec<(String, String)> = Vec::new();
        for (n, span, field) in &visible {
            let q = match chosen.iter().find(|(m, _)| m == n) {
                Some((_, q)) => q.clone(),
                None => {
                    let q = self.fresh(&[field.as_str()], &taken);
                    taken.push(q.clone());
                    chosen.push((n.clone(), q.clone()));
                    q
                }
            };
            edits.push((span.start, span.end, q));
        }
        edits.sort_by(|a, b| b.0.cmp(&a.0));
        let mut text = src[p.span.start..p.span.end].to_string();
        for (s, e, r) in edits {
            text.replace_range(s - p.span.start..e - p.span.start, &r);
        }
        if matches!(p.kind, ExprKind::Choice(_) | ExprKind::Binary { .. }) {
            text = format!("({text})");
        }
        let conds: Vec<String> = chosen.iter().map(|(n, q)| format!("{q} = {n}")).collect();
        self.fixes.push((p.span.start, p.span.end, format!("{text} -> {}", conds.join(" and "))));
    }

    /// `not(pay(p))` along a sequence of one alternative: `r -> r.p <> p`.
    fn propose_not(&mut self, whole: &Expr, p: &Expr, seq: Option<&Expr>) {
        let mut visible = Vec::new();
        let mut unused = Vec::new();
        self.leaves(p, &mut visible, &mut unused);
        let by_field = visible.len() == 1
            && match (self.element_of(seq), &p.kind) {
                (Some((ctor, fields)), ExprKind::Apply { function, .. }) => matches!(&function.kind, ExprKind::Name(c) if *c == ctor) && fields.contains(&visible[0].2),
                _ => false,
            };
        if !by_field {
            // `not(pay(x) -> x = p)`: the opposite of the predicate.
            self.propose(p, false, None);
            return;
        }
        let ctor = match &p.kind {
            ExprKind::Apply { function, .. } => match &function.kind {
                ExprKind::Name(c) => c.clone(),
                _ => return,
            },
            _ => return,
        };
        let v = self.fresh(&[&ctor[..1]], &[]);
        let (n, _, f) = &visible[0];
        self.fixes.push((whole.span.start, whole.span.end, format!("{v} -> {v}.{f} != {n}")));
    }

    /// The names of a pattern: those in scope (with the field each fills) and the new ones.
    fn leaves(&mut self, p: &Expr, visible: &mut Vec<(String, Span, String)>, fresh: &mut Vec<Span>) {
        match &p.kind {
            ExprKind::Apply { function, args } => {
                let fields = match &function.kind {
                    ExprKind::Name(c) => self.ctors.get(c).cloned().unwrap_or_default(),
                    _ => Vec::new(),
                };
                for (i, a) in args.iter().enumerate() {
                    match &a.value.kind {
                        ExprKind::Name(n) if n != "_" && !self.is_ctor(n) => {
                            if self.lookup(n).is_some() {
                                visible.push((n.clone(), a.value.span, fields.get(i).cloned().unwrap_or_else(|| "x".into())));
                            } else {
                                fresh.push(a.value.span);
                            }
                        }
                        _ => self.leaves(&a.value, visible, fresh),
                    }
                }
            }
            ExprKind::Choice(xs) => xs.iter().for_each(|x| self.leaves(x, visible, fresh)),
            ExprKind::Binary { op: BinaryOp::Or, left, right } => {
                self.leaves(left, visible, fresh);
                self.leaves(right, visible, fresh);
            }
            _ => {}
        }
    }

    /// Written as a pattern of values: a constructor (alone or applied), or alternatives of them.
    fn written_as_pattern(&self, p: &Expr) -> bool {
        match &p.kind {
            ExprKind::Name(n) => self.is_ctor(n) && !matches!(n.as_str(), "true" | "false"),
            ExprKind::Apply { function, .. } => matches!(&function.kind, ExprKind::Name(n) if self.is_ctor(n)),
            ExprKind::Choice(xs) => xs.iter().all(|x| self.written_as_pattern(x)),
            ExprKind::Binary { op: BinaryOp::Or, left, right } => self.written_as_pattern(left) && self.written_as_pattern(right),
            _ => false,
        }
    }

    /// A pattern: its new names are bound in the innermost scope. `seen` holds the names this
    /// pattern has bound so far (a name twice in one pattern is an error).
    fn pattern(&mut self, p: &Expr, what: &str, seen: &mut Vec<String>) {
        match &p.kind {
            ExprKind::Name(n) if n == "_" => {}
            ExprKind::Name(n) if self.is_ctor(n) => {}
            ExprKind::Name(n) => {
                if seen.contains(n) {
                    self.error(p.span, format!("`{n}` appears twice in one pattern; a pattern only takes a value apart, so each name in it is new. To say two parts are equal, write `=` in a predicate"));
                    return;
                }
                if let Some(prev) = self.lookup(n) {
                    let (pl, pc, pw) = (prev.span.line, prev.span.column, prev.what.clone());
                    prev.used = true;
                    self.error(p.span, format!(
                        "`{n}` is already in scope here ({pw}, at {pl}:{pc}); a name in a pattern always introduces a new name, and never compares. To compare, write `==` in a predicate, e.g. `filter(x -> x.field == {n})`"
                    ));
                    return;
                }
                seen.push(n.clone());
                self.frames.last_mut().expect("a scope").push(Binding { name: n.clone(), what: format!("the name {what} introduces"), span: p.span, must_use: true, used: false, ty: None });
            }
            ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_) => {}
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(c) if self.is_ctor(c)) => {
                let ExprKind::Name(c) = &function.kind else { unreachable!() };
                let fields = self.ctors.get(c).cloned().unwrap_or_default();
                for (i, a) in args.iter().enumerate() {
                    if let ExprKind::Name(n) = &a.value.kind {
                        if n != "_" && !self.is_ctor(n) && !seen.contains(n) {
                            if let Some(prev) = self.lookup(n) {
                                let (pl, pc, pw) = (prev.span.line, prev.span.column, prev.what.clone());
                                prev.used = true;
                                let field = fields.get(i).cloned().unwrap_or_else(|| "field".into());
                                self.error(a.value.span, format!(
                                    "`{n}` is already in scope here ({pw}, at {pl}:{pc}); a name in a pattern always introduces a new name, and never compares. To compare, write `==` in a predicate, e.g. `x -> x.{field} == {n}`"
                                ));
                                continue;
                            }
                        }
                    }
                    self.pattern(&a.value, what, seen);
                }
            }
            ExprKind::Choice(xs) => {
                // Each alternative is read in a scope of its own; the names any of them binds are
                // bound once, for what follows.
                let mut all: Vec<Binding> = Vec::new();
                let mut first: Option<Vec<String>> = None;
                for x in xs {
                    self.push();
                    let mut s = seen.clone();
                    self.pattern(x, what, &mut s);
                    let frame = self.frames.pop().expect("a scope");
                    let mut names: Vec<String> = frame.iter().map(|b| b.name.clone()).collect();
                    names.sort();
                    match &first {
                        None => first = Some(names),
                        Some(f) if *f != names => {
                            self.error(x.span, format!(
                                "each alternative of `{}` must introduce the same names (here {}, the first {})",
                                printer::expr(p),
                                shown_names(&names),
                                shown_names(f)
                            ));
                        }
                        _ => {}
                    }
                    for b in frame {
                        if !all.iter().any(|a| a.name == b.name) {
                            all.push(b);
                        }
                    }
                }
                for b in all {
                    seen.push(b.name.clone());
                    self.frames.last_mut().expect("a scope").push(b);
                }
            }
            ExprKind::Binary { op: BinaryOp::Or, left, right } => {
                let alts = Expr { kind: ExprKind::Choice(vec![(**left).clone(), (**right).clone()]), span: p.span };
                self.pattern(&alts, what, seen);
            }
            ExprKind::Not(inner) => {
                // Names inside `not(...)` are never in scope.
                self.push();
                self.pattern(inner, what, &mut Vec::new());
                self.pop();
            }
            ExprKind::Tuple(xs) => xs.iter().for_each(|x| self.pattern(x, what, seen)),
            // An event of a member (`intake.restarts`), alone or applied: a constructor of the
            // cell's events.
            ExprKind::Field { target, .. } => self.expr(target),
            ExprKind::Apply { function, args } if matches!(function.kind, ExprKind::Field { .. }) => {
                self.expr_head(function);
                args.iter().for_each(|a| self.pattern(&a.value, what, seen));
            }
            ExprKind::Typed { expr, ty } => {
                self.type_expr(ty);
                self.pattern(expr, what, seen);
            }
            _ => self.error(p.span, format!(
                "`{}` in a pattern: a pattern only takes values apart (a constructor applied to patterns, a new name, `_` or a literal). To compare with a value, write `=` in a predicate",
                printer::expr(p)
            )),
        }
    }
}

fn shown_names(ns: &[String]) -> String {
    if ns.is_empty() {
        "none".into()
    } else {
        ns.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
    }
}

fn bind_guard(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == BIND_GUARD) && args.len() == 2 => Some((&args[0].value, &args[1].value)),
        _ => None,
    }
}

fn member_decl(m: &Member) -> String {
    match m {
        Member::Action(a) if a.is_input() => format!("`on {}`", a.name.text),
        Member::Action(a) => format!("action `{}`", a.name.text),
        Member::Claim(c) => format!("{} `{}`", c.kind.keyword(), c.name.text),
        Member::Definition(d) => format!("definition `{}`", d.name.text),
        Member::Given(g) => format!("given `{}`", g.name.text),
        Member::State(s) => format!("state `{}`", s.name.text),
        Member::Type(t) => format!("type `{}`", t.name.text),
        Member::Instance(i) => format!("instance `{}`", i.name.text),
        Member::Supply(s) => format!("`{}`", s.name.text),
        _ => "the declaration".into(),
    }
}

/// Apply `f` to every top expression of the spec (claims, bodies, guards, effects, calls).
fn map_spec_exprs(spec: &mut Spec, f: &mut dyn FnMut(&Expr) -> Expr) {
    for item in &mut spec.items {
        match item {
            Item::Member(m) => map_member_exprs(m, f),
            Item::Component(c) => c.members.iter_mut().for_each(|m| map_member_exprs(m, f)),
            Item::Reopen(r) => r.members.iter_mut().for_each(|m| map_member_exprs(m, f)),
            Item::Proof(p) => p.blocks.iter_mut().for_each(|b| b.body = f(&b.body)),
            Item::Deploy(d) => {
                for m in &mut d.members {
                    if let DeployMember::Binding(b) = m {
                        b.alternatives.iter_mut().for_each(|x| *x = f(x));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Every expression of one member, mapped by `f`.
fn map_member_exprs(m: &mut Member, f: &mut dyn FnMut(&Expr) -> Expr) {
    fn effect(e: &mut Effect, f: &mut dyn FnMut(&Expr) -> Expr) {
        match e {
            Effect::Becomes { target, value } | Effect::Assign { target, value } => {
                *target = f(target);
                *value = f(value);
            }
            Effect::Match(m) => {
                m.scrutinee = f(&m.scrutinee);
                for a in &mut m.arms {
                    a.effects.iter_mut().for_each(|x| effect(x, f));
                }
            }
            Effect::Bare(x) => *x = f(x),
            Effect::Every { effect: inner, .. } => effect(inner, f),
            Effect::Nothing(_) => {}
        }
    }
    fn member(m: &mut Member, f: &mut dyn FnMut(&Expr) -> Expr) {
        match m {
            Member::Given(g) => {
                g.narrowed.iter_mut().for_each(|x| *x = f(x));
                if let Some(w) = &mut g.where_clause {
                    *w = f(w);
                }
                if let Some(x) = &mut g.fact {
                    *x = f(x);
                }
            }
            Member::State(s) => {
                if let Some(v) = &mut s.start {
                    *v = f(v);
                }
            }
            Member::Action(a) => {
                a.guard.iter_mut().for_each(|g| *g = f(g));
                if let Some(es) = &mut a.effects {
                    es.iter_mut().for_each(|e| effect(e, f));
                }
            }
            Member::Claim(c) => {
                if let Some(b) = &mut c.body {
                    *b = f(b);
                }
            }
            Member::Definition(d) => d.body = f(&d.body),
            Member::Supply(s) => s.body = f(&s.body),
            Member::Instance(i) => i.call = f(&i.call),
            _ => {}
        }
    }
    member(m, f)
}

// ---- `extends K as k` (decided 2026-12-13, S-11) ------------------------------------------------

/// The names a component publishes to an extension: its own declarations, those of the
/// contracts it satisfies, and those of what it extends in turn.
fn published_to_extension(name: &str, comps: &HashMap<String, &Component>, seen: &mut HashSet<String>, out: &mut HashSet<String>) {
    if !seen.insert(name.to_string()) {
        return;
    }
    let Some(c) = comps.get(name) else { return };
    for m in &c.members {
        let n = match m {
            Member::Action(a) => &a.name,
            Member::State(x) => &x.name,
            Member::Claim(k) => &k.name,
            Member::Given(g) => &g.name,
            Member::Type(t) => &t.name,
            Member::Entity(e) => &e.name,
            Member::Definition(d) => &d.name,
            _ => continue,
        };
        out.insert(n.text.clone());
    }
    for k in c.satisfies.iter().map(|t| &t.name).chain(&c.extends) {
        published_to_extension(&k.text, comps, seen, out);
    }
}

/// `extends Queue as q` (decided 2026-12-13, S-11: an extension names what it extends): inside
/// the extension, `Queue`'s names are used only through `q` (`never(q.deliver)`), and a bare
/// use is an error saying to write `q.deliver`; the extension's own names stay bare. Once
/// checked, `q.deliver` is read as the bare `deliver` every later stage reads. An extension
/// written `extends Queue` with no name (the form before 2026-12-13) keeps the bare names.
/// The errors are the spec's; library files are read the same way, their errors left to the
/// library check.
pub(crate) fn extension_aliases(spec: &mut Spec, libs: &mut [LibraryFile]) -> Vec<ElabError> {
    let comps: HashMap<String, Component> = std::iter::once(&*spec)
        .chain(libs.iter().map(|l| &l.spec))
        .flat_map(|s| s.items.iter())
        .filter_map(|i| if let Item::Component(c) = i { Some((c.name.text.clone(), c.clone())) } else { None })
        .collect();
    let comps: HashMap<String, &Component> = comps.iter().map(|(k, v)| (k.clone(), v)).collect();
    let errors = read_aliases(spec, &comps);
    for l in libs.iter_mut() {
        let _ = read_aliases(&mut l.spec, &comps);
    }
    errors
}

fn read_aliases(spec: &mut Spec, comps: &HashMap<String, &Component>) -> Vec<ElabError> {
    let mut errors = Vec::new();
    for item in &mut spec.items {
        let Item::Component(c) = item else { continue };
        let aliases: Vec<(String, String, HashSet<String>)> = c
            .extends
            .iter()
            .zip(&c.extends_as)
            .filter_map(|(k, a)| {
                let a = a.as_ref()?;
                let mut names = HashSet::new();
                published_to_extension(&k.text, comps, &mut HashSet::new(), &mut names);
                Some((a.text.clone(), k.text.clone(), names))
            })
            .collect();
        if aliases.is_empty() {
            continue;
        }
        let own: HashSet<String> = c
            .members
            .iter()
            .filter_map(|m| match m {
                Member::Action(a) => Some(a.name.text.clone()),
                Member::State(x) => Some(x.name.text.clone()),
                Member::Claim(k) => Some(k.name.text.clone()),
                Member::Given(g) => Some(g.name.text.clone()),
                Member::Type(t) => Some(t.name.text.clone()),
                Member::Entity(e) => Some(e.name.text.clone()),
                Member::Definition(d) => Some(d.name.text.clone()),
                _ => None,
            })
            .chain(c.header().iter().map(|p| p.name.text.clone()))
            .collect();
        let me = c.name.text.clone();
        let decl = format!("{} `{me}`", c.kind.keyword());
        fn go(e: &Expr, aliases: &[(String, String, HashSet<String>)], own: &HashSet<String>, me: &str, decl: &str, errors: &mut Vec<ElabError>) -> Expr {
            if let ExprKind::Field { target, field } = &e.kind {
                if let ExprKind::Name(a) = &target.kind {
                    if let Some((_, k, names)) = aliases.iter().find(|(x, _, _)| x == a) {
                        if !names.contains(field) {
                            errors.push(ElabError::at(e.span, Some(decl), format!("`{a}.{field}`: `{k}`, which `{me}` extends as `{a}`, has no `{field}`")));
                        }
                        return Expr { kind: ExprKind::Name(field.clone()), span: e.span };
                    }
                }
            }
            if let ExprKind::Name(n) = &e.kind {
                if !own.contains(n) {
                    if let Some((a, k, _)) = aliases.iter().find(|(_, _, names)| names.contains(n)) {
                        errors.push(ElabError::at(
                            e.span,
                            Some(decl),
                            format!("`{n}` is `{k}`'s, which `{me}` extends as `{a}`: write `{a}.{n}` (decided 2026-12-13, S-11: an extension names what it extends; its own names stay bare)"),
                        ));
                    }
                }
            }
            e.map_children(&mut |x| go(x, aliases, own, me, decl, errors))
        }
        for m in &mut c.members {
            map_member_exprs(m, &mut |e| go(e, &aliases, &own, &me, &decl, &mut errors));
        }
    }
    errors
}

// ---- Comparisons written as comparisons, read into the internal form --------------------------

/// After the check: a predicate that compares the parts a pattern takes apart with values in
/// scope, `debited(q, _, _) -> q = p` or `d -> d.p = p`, read into the composition's and the
/// elaborator's internal form, where a pattern's part may be a value it must equal
/// (`debited(p, _, _)`). The author's text never contains that form (the check refuses it); the
/// tool builds it here so that what is elaborated is the same term as before the rule
/// (2026-12-16).
pub(crate) fn comparisons_as_patterns(spec: &mut Spec) {
    let sums = sums_of(spec);
    for item in &mut spec.items {
        match item {
            Item::Member(m) => member_desugar(m, &sums, &mut Vec::new()),
            Item::Component(c) => {
                let mut env: Vec<(String, TypeExpr)> = c.header().iter().filter_map(|p| p.ty.clone().map(|t| (p.name.text.clone(), t))).collect();
                for m in &mut c.members {
                    member_desugar(m, &sums, &mut env);
                }
            }
            Item::Proof(p) => {
                for b in &mut p.blocks {
                    let mut env = typed(&b.params);
                    b.body = desugar_expr(&b.body, &sums, &mut env);
                }
            }
            _ => {}
        }
    }
}

/// Every sum's alternatives with their fields, by the sum's name.
fn sums_of(spec: &Spec) -> HashMap<String, Vec<(String, Vec<String>)>> {
    let mut out = HashMap::new();
    let mut add = |m: &Member| {
        if let Member::Type(TypeDecl { name, definition: Some(TypeDef::Sum(alts)), .. }) = m {
            out.insert(name.text.clone(), alts.iter().map(|a| (a.name.text.clone(), a.payload.iter().map(|p| p.name.text.clone()).collect())).collect());
        }
    };
    for item in &spec.items {
        match item {
            Item::Member(m) => add(m),
            Item::Component(c) => c.members.iter().for_each(&mut add),
            _ => {}
        }
    }
    out
}

fn typed(ps: &[Param]) -> Vec<(String, TypeExpr)> {
    ps.iter().filter_map(|p| p.ty.clone().map(|t| (p.name.text.clone(), t))).collect()
}

type Sums = HashMap<String, Vec<(String, Vec<String>)>>;

fn member_desugar(m: &mut Member, sums: &Sums, env: &mut Vec<(String, TypeExpr)>) {
    let mark = env.len();
    match m {
        Member::Claim(c) => {
            if let Some(b) = &mut c.body {
                *b = desugar_expr(b, sums, env);
            }
        }
        Member::Definition(d) => {
            env.extend(typed(&d.params));
            d.body = desugar_expr(&d.body, sums, env);
        }
        Member::Supply(s) => {
            env.extend(typed(&s.params));
            s.body = desugar_expr(&s.body, sums, env);
        }
        Member::Given(g) => {
            if let Some(ps) = &g.params {
                env.extend(typed(ps));
            }
            g.narrowed = g.narrowed.iter().map(|x| desugar_expr(x, sums, env)).collect();
            if let Some(w) = &mut g.where_clause {
                *w = desugar_expr(w, sums, env);
            }
        }
        _ => {}
    }
    env.truncate(mark);
}

fn name_expr(n: &str, span: Span) -> Expr {
    Expr { kind: ExprKind::Name(n.to_string()), span }
}

/// The element type of a sequence written `x` (a name with a declared type `Sequence(T)` or
/// `Sequence(Event(T))`), if it is a sum with one alternative: that alternative and its fields.
fn element_ctor(seq: &Expr, sums: &Sums, env: &[(String, TypeExpr)]) -> Option<(String, Vec<String>)> {
    let ExprKind::Name(x) = &seq.kind else { return None };
    let (_, t) = env.iter().rev().find(|(n, _)| n == x)?;
    if t.name.text != "Sequence" {
        return None;
    }
    let mut el = t.args.first()?;
    loop {
        match &el.kind {
            ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == "Event") && args.len() == 1 => el = &args[0].value,
            ExprKind::Name(n) => {
                let alts = sums.get(n)?;
                return if alts.len() == 1 { Some(alts[0].clone()) } else { None };
            }
            _ => return None,
        }
    }
}

/// `a or b or c` as its disjuncts.
fn disjuncts(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::Or, left, right } => {
            let mut v = disjuncts(left);
            v.extend(disjuncts(right));
            v
        }
        _ => vec![e],
    }
}

/// `a and b and c` as its conjuncts.
fn conjuncts(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Binary { op: BinaryOp::And, left, right } => {
            let mut v = conjuncts(left);
            v.extend(conjuncts(right));
            v
        }
        _ => vec![e],
    }
}

fn mentions(e: &Expr, n: &str) -> bool {
    matches!(&e.kind, ExprKind::Name(x) if x == n) || e.children().iter().any(|c| mentions(c, n))
}

/// The names a pattern binds (not constructors: the names `ctors` does not hold).
fn pattern_names(p: &Expr, ctors: &HashSet<String>, out: &mut Vec<String>) {
    match &p.kind {
        ExprKind::Name(n) if n != "_" && !ctors.contains(n) => out.push(n.clone()),
        ExprKind::Apply { args, .. } => args.iter().for_each(|a| pattern_names(&a.value, ctors, out)),
        ExprKind::Choice(xs) => xs.iter().for_each(|x| pattern_names(x, ctors, out)),
        ExprKind::Binary { op: BinaryOp::Or, left, right } => {
            pattern_names(left, ctors, out);
            pattern_names(right, ctors, out);
        }
        _ => {}
    }
}

fn replace_name(p: &Expr, n: &str, by: &Expr) -> Expr {
    match &p.kind {
        ExprKind::Name(x) if x == n => by.clone(),
        _ => p.map_children(&mut |c| replace_name(c, n, by)),
    }
}

/// A predicate in the comparison form, read into the internal pattern form, or as it was.
fn predicate_desugar(p: &Expr, seq: Option<&Expr>, sums: &Sums, env: &[(String, TypeExpr)]) -> Expr {
    // `not(predicate)`: the opposite of the predicate read in place.
    if let ExprKind::Not(inner) = &p.kind {
        let d = predicate_desugar(inner, seq, sums, env);
        return Expr { kind: ExprKind::Not(Box::new(d)), span: p.span };
    }
    let ExprKind::ArmFn { pattern, body } = &p.kind else { return p.clone() };
    let ctors: HashSet<String> = sums.values().flat_map(|a| a.iter().map(|(c, _)| c.clone())).chain(core_names::CORE_CONSTRUCTORS.iter().map(|s| s.to_string())).collect();
    // `d -> d.f = e and ...` (or one `d.f <> e`), on a sequence of a sum with one alternative.
    if let ExprKind::Name(d) = &pattern.kind {
        let Some((ctor, fields)) = seq.and_then(|s| element_ctor(s, sums, env)) else { return p.clone() };
        let cs = conjuncts(body);
        let negated = cs.len() == 1 && matches!(&cs[0].kind, ExprKind::Binary { op: BinaryOp::NotEq, .. });
        let mut args: Vec<Expr> = fields.iter().map(|_| name_expr("_", p.span)).collect();
        for c in &cs {
            let ExprKind::Binary { op: BinaryOp::Eq | BinaryOp::NotEq, left, right } = &c.kind else { return p.clone() };
            if matches!(&c.kind, ExprKind::Binary { op: BinaryOp::NotEq, .. }) != negated {
                return p.clone();
            }
            let ExprKind::Field { target, field } = &left.kind else { return p.clone() };
            if !matches!(&target.kind, ExprKind::Name(t) if t == d) || mentions(right, d) {
                return p.clone();
            }
            let Some(i) = fields.iter().position(|f| f == field) else { return p.clone() };
            if !matches!(&args[i].kind, ExprKind::Name(n) if n == "_") {
                return p.clone();
            }
            args[i] = (**right).clone();
        }
        let f = name_expr(&ctor, p.span);
        let pat = if args.is_empty() { f } else { Expr { kind: ExprKind::Apply { function: Box::new(f), args: args.into_iter().map(|value| Arg { label: None, value }).collect() }, span: p.span } };
        return if negated { Expr { kind: ExprKind::Not(Box::new(pat)), span: p.span } } else { pat };
    }
    // `C(q, _) -> q = e and ...`: each name the pattern binds, compared with a value that does
    // not mention the pattern's names, put in place.
    let mut bound = Vec::new();
    pattern_names(pattern, &ctors, &mut bound);
    if bound.is_empty() {
        return p.clone();
    }
    // `C(x, _) -> x = t or x = u`: one pattern per disjunct, each comparison put in place.
    let disjuncts = disjuncts(body);
    if disjuncts.len() > 1 {
        let mut alts = Vec::new();
        for d in &disjuncts {
            let mut pat = (**pattern).clone();
            let mut left = bound.clone();
            for c in conjuncts(d) {
                let ExprKind::Binary { op: BinaryOp::Eq, left: l, right } = &c.kind else { return p.clone() };
                let ExprKind::Name(q) = &l.kind else { return p.clone() };
                if !left.contains(q) || bound.iter().any(|b| mentions(right, b)) {
                    return p.clone();
                }
                pat = replace_name(&pat, q, right);
                left.retain(|b| b != q);
            }
            if !left.is_empty() {
                return p.clone();
            }
            alts.push(pat);
        }
        return Expr { kind: ExprKind::Choice(alts), span: p.span };
    }
    let mut pat = (**pattern).clone();
    let mut rest = Vec::new();
    for c in conjuncts(body) {
        let taken = match &c.kind {
            ExprKind::Binary { op: BinaryOp::Eq, left, right } => match &left.kind {
                ExprKind::Name(q) if bound.contains(q) && !bound.iter().any(|b| mentions(right, b)) => {
                    pat = replace_name(&pat, q, right);
                    bound.retain(|b| b != q);
                    true
                }
                _ => false,
            },
            _ => false,
        };
        if !taken {
            rest.push(c.clone());
        }
    }
    if rest.is_empty() {
        pat
    } else {
        let body = rest.into_iter().reduce(|a, b| Expr { span: a.span, kind: ExprKind::Binary { op: BinaryOp::And, left: Box::new(a), right: Box::new(b) } }).unwrap();
        Expr { kind: ExprKind::ArmFn { pattern: Box::new(pat), body: Box::new(body) }, span: p.span }
    }
}

fn desugar_expr(e: &Expr, sums: &Sums, env: &mut Vec<(String, TypeExpr)>) -> Expr {
    match &e.kind {
        ExprKind::Quantified { quantifier, binders, body } => {
            let mark = env.len();
            env.extend(typed(binders));
            let body = desugar_expr(body, sums, env);
            env.truncate(mark);
            Expr { kind: ExprKind::Quantified { quantifier: *quantifier, binders: binders.clone(), body: Box::new(body) }, span: e.span }
        }
        // `s |> f(args)`: the predicates of `f` read along `s`.
        ExprKind::Binary { op: BinaryOp::Pipe, left, right } => {
            let left_d = desugar_expr(left, sums, env);
            let right_d = match &right.kind {
                ExprKind::Apply { function, args } if is_predicate_combinator(function) => {
                    let n = predicate_args(function, args.len());
                    let args = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let v = desugar_expr(&a.value, sums, env);
                            let v = if is_filter(function) { total_test_as_arm(&v).unwrap_or(v) } else { v };
                            Arg { label: a.label.clone(), value: if i < n { predicate_desugar(&v, Some(left), sums, env) } else { v } }
                        })
                        .collect();
                    Expr { kind: ExprKind::Apply { function: function.clone(), args }, span: right.span }
                }
                _ => desugar_expr(right, sums, env),
            };
            Expr { kind: ExprKind::Binary { op: BinaryOp::Pipe, left: Box::new(left_d), right: Box::new(right_d) }, span: e.span }
        }
        ExprKind::Apply { function, args } if is_predicate_combinator(function) => {
            let n = predicate_args(function, args.len());
            let args = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let v = desugar_expr(&a.value, sums, env);
                    let v = if is_filter(function) { total_test_as_arm(&v).unwrap_or(v) } else { v };
                    Arg { label: a.label.clone(), value: if i < n { predicate_desugar(&v, None, sums, env) } else { v } }
                })
                .collect();
            Expr { kind: ExprKind::Apply { function: function.clone(), args }, span: e.span }
        }
        _ => e.map_children(&mut |c| desugar_expr(c, sums, env)),
    }
}

fn is_filter(f: &Expr) -> bool {
    matches!(&f.kind, ExprKind::Name(n) if n == "filter")
}

fn is_predicate_combinator(f: &Expr) -> bool {
    matches!(&f.kind, ExprKind::Name(n) if matches!(n.as_str(), "filter" | "contains" | "all" | "take-while" | "responds"))
}

/// How many leading arguments of the combinator are predicates.
fn predicate_args(f: &Expr, n: usize) -> usize {
    match &f.kind {
        ExprKind::Name(h) if h == "responds" => 2.min(n),
        _ => n,
    }
}
