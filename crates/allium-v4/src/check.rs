//! v4 well-formedness (J1). Phase 4b: structural checks plus name resolution over
//! predicate bodies (using the `expr` grammar). `allium check` on a v4 set calls
//! [`check`]. Name-resolution findings are WARNINGS for now (not errors), so the
//! conformance score is not lowered by scope gaps while the pass is tuned; they
//! become errors once the corpus produces no false positives.

use std::collections::HashSet;
use std::collections::HashMap;

use crate::ast::{DeclKind, ItemKind, Module};
use crate::diagnostic::Diagnostic;
use crate::expr::{free_names, parse_predicate};
use crate::lexer::{lex, Tok};
use crate::parser::{parse, ParseResult};

/// Value/relation names the checker treats as always in scope.
const BUILTINS: &[&str] = &["none", "true", "false", "some", "no", "old"];

/// A type must be a well-formed SHAPE and nothing more: an optional `set`, then either a brace
/// literal (`{ a | b }` / `set { … }`) or a dotted name (`Account`, `Cur.Amount`), with no trailing
/// tokens. Structural only — it does not check the name resolves. Returns Some(reason) if malformed.
/// This is what stops arbitrary text after a `: type` being absorbed silently into the type span.
fn malformed_type(text: &str) -> Option<String> {
    let toks = lex(text);
    let at = |i: usize| toks.get(i).map(|x| &x.tok);
    let mut i = 0;
    if matches!(at(i), Some(Tok::Ident(k)) if k == "set") {
        i += 1;
    }
    match at(i) {
        Some(Tok::LBrace) => {
            let mut depth = 0i32;
            loop {
                match at(i) {
                    None | Some(Tok::Eof) => return Some("a `{` in the type is never closed".into()),
                    Some(Tok::LBrace) => depth += 1,
                    Some(Tok::RBrace) => {
                        depth -= 1;
                        if depth == 0 {
                            i += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
        }
        Some(Tok::Ident(_)) => {
            i += 1;
            // A dotted type (`Cur.Amount`) or a namespaced imported sort (`Order/Item`): consume the
            // `.`/`/`-separated segments so an entity-valued observable over an imported sort is accepted.
            while (matches!(at(i), Some(Tok::Dot)) || matches!(at(i), Some(Tok::Slash)))
                && matches!(at(i + 1), Some(Tok::Ident(_)))
            {
                i += 2;
            }
            // Optional parametric argument: `Money(gbp)`, a dimensioned/parameterised type.
            if matches!(at(i), Some(Tok::LParen)) {
                let mut depth = 0i32;
                loop {
                    match at(i) {
                        None | Some(Tok::Eof) => return Some("a `(` in the type is never closed".into()),
                        Some(Tok::LParen) => depth += 1,
                        Some(Tok::RParen) => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
            }
        }
        _ => return Some("expected a type name or `{ … }`".into()),
    }
    match at(i) {
        Some(Tok::Eof) | None => None,
        _ => Some("unexpected trailing text after the type".into()),
    }
}

/// Parse, then run well-formedness and name resolution. What `allium check` runs for v4.
pub fn check(source: &str) -> ParseResult {
    let mut r = parse(source);
    r.diagnostics.append(&mut wellformedness(&r.module));
    r.diagnostics.append(&mut resolve_names(&r.module, source));
    r.diagnostics.append(&mut crate::types::typecheck(&r.module, source));
    // A spec that declares `satisfies` carries cross-module contract obligations that `check` does NOT
    // verify — satisfaction is a semantic check, run by `analyse`. Say so, so a clean `check` is not
    // mistaken for a consumer that honours its contract.
    if let Some(d) = r.module.decls.iter().find(|d| !d.satisfies.is_empty()) {
        r.diagnostics.push(
            Diagnostic::info(
                d.span,
                "this spec declares `satisfies`, but `check` does not verify cross-module contract obligations. A clean `check` does not certify that the consumer honours the contract; run `allium analyse` to check satisfaction.".to_string(),
            )
            .with_code("check-skips-cross-module"),
        );
    }
    r
}

/// Enum/state values appearing in any `{ … | … }` group (type annotations and
/// record-embedded enums). Collected source-wide so predicate references to a
/// state value (`status = processing`) resolve.
fn collect_enum_values(src: &str) -> HashSet<String> {
    let toks = lex(src);
    let mut out = HashSet::new();
    // (has_pipe, set_prefixed, idents). A `{…}` yields enum tags when it either contains `|` (a
    // multi-variant enum) OR is a `set { … }` type (a set of tags), which covers a single-tag set
    // like `set { Pending }` that has no pipe.
    let mut stack: Vec<(bool, bool, Vec<String>)> = Vec::new();
    let mut prev: Option<Tok> = None;
    for t in &toks {
        match &t.tok {
            Tok::LBrace => {
                let set_prefixed = matches!(&prev, Some(Tok::Ident(s)) if s == "set");
                stack.push((false, set_prefixed, Vec::new()));
            }
            Tok::Pipe => {
                if let Some(f) = stack.last_mut() {
                    f.0 = true;
                }
            }
            Tok::Ident(s) => {
                if let Some(f) = stack.last_mut() {
                    f.2.push(s.clone());
                }
            }
            Tok::RBrace => {
                if let Some((has_pipe, set_prefixed, idents)) = stack.pop() {
                    if has_pipe || set_prefixed {
                        out.extend(idents);
                    }
                }
            }
            _ => {}
        }
        prev = Some(t.tok.clone());
    }
    out
}

/// Name resolution over predicate bodies. Every free name in a predicate must
/// Strip a leading `means` keyword from a raw body span (an `init means <pred>` body carries it, unlike
/// invariant bodies), so the resolver sees the predicate, not the keyword as a phantom free name.
fn strip_means(raw: &str) -> &str {
    let t = raw.trim_start();
    t.strip_prefix("means").filter(|r| r.starts_with(char::is_whitespace)).map(str::trim_start).unwrap_or(t)
}

/// resolve to something in scope: a declaration parameter, an item name, an
/// import alias, a state/enum value, or a builtin. Unresolved → warning.
fn resolve_names(module: &Module, src: &str) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let enums = collect_enum_values(src);
    let aliases: HashSet<&str> = module
        .decls
        .iter()
        .filter(|d| d.kind == DeclKind::Import)
        .filter_map(|d| d.alias.as_deref())
        .collect();
    // Names brought in by `use "<path>"` — a stdlib of `given`/`state` definitions. Loading them here
    // makes the extensibility model usable at CHECK time (not only in the monitor): imported functions
    // resolve instead of false-flagging. Resolves paths as given (absolute or relative to CWD).
    let imported = imported_names(module);

    for d in &module.decls {
        if d.kind == DeclKind::Import {
            continue;
        }
        // Build the declaration's scope, generously.
        let mut scope: HashSet<String> = HashSet::new();
        scope.extend(BUILTINS.iter().map(|s| s.to_string()));
        scope.extend(enums.iter().cloned());
        scope.extend(aliases.iter().map(|s| s.to_string()));
        scope.extend(imported.iter().cloned());
        for p in d.params.iter().chain(d.satisfies.iter()) {
            scope.insert(p.name.clone());
            // Names a contract this component is parameterised by / satisfies brings into scope, qualified
            // as `alias/Name` (e.g. `R/le`, `R/next`, `Q/member`, `Q/intersect`). Mirrors `use`-imports.
            let base = p.ty.split('(').next().unwrap_or(&p.ty).trim();
            let cname = base.rsplit('/').next().unwrap_or(base).trim();
            if let Some(c) = module.decls.iter().find(|c| c.kind == DeclKind::Contract && c.name == cname) {
                for cit in &c.items {
                    if let Some(n) = &cit.name {
                        scope.insert(format!("{}/{}", p.name, n));
                    }
                }
            }
        }
        for it in &d.items {
            if let Some(n) = &it.name {
                scope.insert(n.clone());
            }
        }
        // Payload fields of a sum/variant state observable are names too (`outputs` of `{ success
        // { outputs } | … }`); their guarded-access is checked separately by `variant_access`.
        scope.extend(crate::analyse::variant_fields_of(d, src).into_keys());
        // Entity variables — the bare-name arguments of observable applications (`instance` in
        // `status(instance)`) and quantifier-bound vars — are implicitly in scope: the analysis reasons
        // over a single representative entity per sort, so these are bound, not free. Collect them from
        // every predicate body in the declaration so a full-word entity var reads as declared.
        for it in &d.items {
            for span in it
                .body
                .iter()
                .chain(it.requires.iter())
                .chain(it.ensures.iter())
                .chain(it.where_pred.iter())
                .copied()
            {
                let (e, _) = parse_predicate(strip_means(span.slice(src)));
                crate::analyse::collect_entity_vars(&e, &mut scope);
            }
        }

        // An observable state's parameter is the entity SORT it ranges over (`E` in
        // `observable state x(E)`), which must be a declared entity. A state over an unknown sort is
        // meaningless yet would otherwise check clean, another "green means nothing" gap.
        let local_entities: HashSet<String> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::Entity)
            .filter_map(|it| it.name.clone())
            .collect();
        // Entities reachable through a contract this component is parameterised by / satisfies, so a
        // functor-namespaced sort like `Q/Node` (from `component C (Q : Quorum)`) resolves to `Quorum`'s
        // `Node`. Mirrors the `use`-alias case, for contract parameters.
        let mut param_entities: HashSet<String> = HashSet::new();
        for p in d.params.iter().chain(d.satisfies.iter()) {
            let base = p.ty.split('(').next().unwrap_or(&p.ty).trim();
            let cname = base.rsplit('/').next().unwrap_or(base).trim();
            if let Some(c) = module.decls.iter().find(|c| c.kind == DeclKind::Contract && c.name == cname) {
                for e in c.items.iter().filter(|it| it.kind == ItemKind::Entity) {
                    if let Some(n) = &e.name {
                        param_entities.insert(n.clone());
                    }
                }
            }
        }
        for it in &d.items {
            if it.kind == ItemKind::State {
                for sort in &it.params {
                    // A namespaced sort `alias/Sort` names an imported module's entity; accept it when its
                    // final segment is a declared or imported entity (the alias binding is resolved fully by
                    // `analyse`'s cross-module layer, not this structural check).
                    let base = sort.rsplit('/').next().unwrap_or(sort);
                    let namespaced = sort.contains('/');
                    let known = local_entities.contains(sort)
                        || imported.contains(sort)
                        || (namespaced
                            && (local_entities.contains(base)
                                || imported.contains(base)
                                || param_entities.contains(base)));
                    if !known {
                        out.push(
                            Diagnostic::warning(
                                it.span,
                                format!(
                                    "state `{}` in `{}` ranges over `{sort}`, which is not a declared entity.",
                                    it.name.clone().unwrap_or_default(),
                                    d.name
                                ),
                            )
                            .with_code("undeclared-entity")
                            .with_fix(format!(
                                "Declare `entity {sort}`, or correct the sort to a declared entity."
                            )),
                        );
                    }
                }
            }
        }

        // Resolve each predicate body in the declaration.
        for it in &d.items {
            let spans: Vec<_> = match it.kind {
                ItemKind::Action => it.requires.iter().chain(it.ensures.iter()).copied().collect(),
                ItemKind::Invariant
                | ItemKind::Guarantee
                | ItemKind::Fault
                | ItemKind::Requirement
                | ItemKind::Axiom
                | ItemKind::Rely
                | ItemKind::Establish
                | ItemKind::Init => it.body.iter().copied().collect(),
                // State/Given type-or-definition bodies are validated below, not as predicates.
                _ => Vec::new(),
            };

            // Types and `where` refinements must be well-formed too: no arbitrary text may hide in a
            // type span (the classic way stray input got absorbed silently) or a refinement clause.
            let item_name = it.name.as_deref().unwrap_or("?");
            match it.kind {
                ItemKind::State => {
                    if let Some(sp) = it.body {
                        let text = sp.slice(src).trim();
                        if let Some(reason) = malformed_type(text) {
                            out.push(
                                Diagnostic::error(it.span, format!("type of `{item_name}` in `{}` does not parse: {reason}.", d.name))
                                    .with_code("malformed-type")
                                    .with_fix("Give a type name, a dotted name, or a `{ a | b }` set/enum literal."),
                            );
                        }
                    }
                }
                ItemKind::Given => {
                    // A `given` body is either a type annotation or a `means` definition. Accept it if it
                    // is a well-formed type OR a well-formed predicate/computation; otherwise it is junk.
                    if let Some(sp) = it.body {
                        let text = strip_means(sp.slice(src)).trim().to_string();
                        if !text.is_empty() && malformed_type(&text).is_some() {
                            let (_e, pd) = parse_predicate(&text);
                            if !pd.is_empty() {
                                out.push(
                                    Diagnostic::error(it.span, format!("definition of `{item_name}` in `{}` does not parse: {}.", d.name, pd[0].message))
                                        .with_code("malformed-given"),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
            if let Some(wp) = it.where_pred {
                let text = wp.slice(src).trim();
                let (_e, pd) = parse_predicate(text);
                if text.is_empty() || !pd.is_empty() {
                    let reason = if text.is_empty() { "the refinement is empty".to_string() } else { pd[0].message.clone() };
                    out.push(
                        Diagnostic::error(it.span, format!("`where` refinement on `{item_name}` in `{}` does not parse: {reason}.", d.name))
                            .with_code("malformed-where"),
                    );
                }
            }
            for span in spans {
                let text = strip_means(span.slice(src));
                let (e, pd) = parse_predicate(text);
                // Surface predicate syntax errors instead of discarding them. A body that does not
                // parse as a complete expression (a dangling operator, a stray token, an empty body)
                // otherwise slips through as a clean check while constraining nothing, so a green
                // result would mean nothing. Anchor to the item; report once per malformed body.
                let empty_body = text.trim().is_empty();
                if empty_body || !pd.is_empty() {
                    let reason = if empty_body {
                        "the body is empty".to_string()
                    } else {
                        pd[0].message.clone()
                    };
                    // A predicate that does not parse is malformed INPUT, not a soft advisory: the
                    // analysis that follows would run against a body that constrains nothing, so a
                    // green result would be meaningless. Raise it loudly as an error so it gates.
                    out.push(
                        Diagnostic::error(
                            it.span,
                            format!("predicate in `{}` does not parse: {reason}.", d.name),
                        )
                        .with_code("malformed-predicate")
                        .with_fix("Correct the predicate so it reads as one complete expression."),
                    );
                }
                let mut bound = Vec::new();
                let mut names = Vec::new();
                free_names(&e, &mut bound, &mut names);
                for (n, _sp) in names {
                    if !scope.contains(&n) && !it.params.contains(&n) && !is_builtin_pred(&n) {
                        out.push(
                            Diagnostic::warning(
                                it.span,
                                format!("`{n}` is not a declared name in component `{}`.", d.name),
                            )
                            .with_code("undeclared-name")
                            .with_fix(format!(
                                "Reference a declared observable state, entity or given, or declare `{n}`."
                            )),
                        );
                    }
                }
            }
        }
    }
    out
}

/// Structural well-formedness diagnostics over a parsed module.
pub fn wellformedness(module: &Module) -> Vec<Diagnostic> {
    let mut out = Vec::new();

    // No two top-level declarations share a name.
    let mut decl_names: HashMap<&str, ()> = HashMap::new();
    for d in &module.decls {
        if d.kind == DeclKind::Import || d.name.is_empty() {
            continue;
        }
        if decl_names.insert(d.name.as_str(), ()).is_some() {
            out.push(Diagnostic::error(
                d.span,
                format!("`{}` is declared more than once", d.name),
            ));
        }

        // Within a declaration, no two named items share a name — EXCEPT observables, which are
        // keyed by (name, domain): `id(Account)` and `id(Transfer)` are distinct and both legal.
        // A genuine clash (same name and same domain, or two same-named non-observables) still errors.
        let mut item_names: HashSet<(String, String)> = HashSet::new();
        for it in &d.items {
            if let Some(name) = &it.name {
                let domain = if it.kind == ItemKind::State {
                    it.params.first().cloned().unwrap_or_default()
                } else {
                    String::new()
                };
                if !item_names.insert((name.clone(), domain)) {
                    out.push(Diagnostic::error(
                        it.span,
                        format!("`{name}` is declared more than once in `{}`", d.name),
                    ));
                }
            }
        }
    }

    // No two imports bind the same alias.
    let mut aliases: HashMap<&str, ()> = HashMap::new();
    for d in &module.decls {
        if d.kind == DeclKind::Import {
            if let Some(a) = &d.alias {
                if aliases.insert(a.as_str(), ()).is_some() {
                    out.push(Diagnostic::error(
                        d.span,
                        format!("alias `{a}` is bound more than once"),
                    ));
                }
            }
        }
    }

    out
}

/// Built-in ordering/sequential predicates the checkers understand over the event/period timeline;
/// excluded from name-resolution so specs may use them without an explicit declaration.
fn is_builtin_pred(n: &str) -> bool {
    matches!(
        n,
        "before" | "precedes" | "after" | "follows" | "succ" | "successor" | "next" | "is_last" | "last"
            | "final" | "is_first" | "first" | "min" | "max" | "round"
    )
}

/// Names (given/state item names) brought in by `use "<path>"` imports, for name resolution.
/// Reads each imported file (path as given, or with a `.allium` suffix) and collects its item names.
fn imported_names(module: &Module) -> HashSet<String> {
    let mut out = HashSet::new();
    for d in module.decls.iter().filter(|d| d.kind == DeclKind::Import) {
        if d.name.is_empty() {
            continue;
        }
        for cand in [d.name.clone(), format!("{}.allium", d.name)] {
            if let Ok(src) = std::fs::read_to_string(&cand) {
                let m = parse(&src).module;
                for it in m.decls.iter().flat_map(|dd| dd.items.iter()) {
                    if let Some(n) = &it.name {
                        out.insert(n.clone());
                    }
                }
                break;
            }
        }
    }
    out
}
