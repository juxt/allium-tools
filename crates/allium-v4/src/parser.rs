//! v4 parser. Recursive descent, wholly separate from the v3 parser. Phase 4a
//! parses the declaration and body-item structure; predicate bodies are captured
//! as raw spans (see `ast`). Keywords are matched by text so they stay easy to
//! change while the surface is provisional.

use crate::ast::*;
use crate::diagnostic::Diagnostic;
use crate::lexer::{lex, Tok, Token};
use crate::span::Span;

pub struct ParseResult {
    pub module: Module,
    pub diagnostics: Vec<Diagnostic>,
}

/// Item keywords that terminate a raw predicate / type at bracket depth 0.
const ITEM_STARTERS: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "transitions", "prevent", "monitored", "pub", "abstract", "readable", "contract", "component", "use", "end", "satisfies",
];

/// Stops for capturing a `transitions` block: every item starter and `end`, but NOT `terminal` — the
/// block carries its own inner `terminal: <tag>` line, which must be captured, not treated as a new item.
const TRANSITION_STOPS: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "transitions",
    "pub", "abstract", "readable", "contract", "component", "use", "end", "satisfies",
];

fn is_starter(s: &str) -> bool {
    ITEM_STARTERS.contains(&s)
}

/// Stops for reading a type: the item starters plus `where`, which begins a refinement clause.
const TYPE_STOPS: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "transitions", "pub", "abstract", "readable", "contract", "component", "use", "end", "satisfies", "where",
];

pub fn parse(source: &str) -> ParseResult {
    let tokens = lex(source);
    let mut p = Parser { source, tokens, pos: 0, diagnostics: Vec::new() };
    let mut module = p.parse_module();
    // Surface entity-body attributes (`entity E { a : T }`) as observable functions `a(E) : T`, so
    // every downstream pass sees them the same as a standalone `observable state a(E) : T`.
    expand_entity_attributes(&mut module, source);
    ParseResult { module, diagnostics: p.diagnostics }
}

struct Parser<'s> {
    source: &'s str,
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
}

impl<'s> Parser<'s> {
    fn cur(&self) -> &Token {
        &self.tokens[self.pos]
    }
    fn span(&self) -> Span {
        self.cur().span
    }
    fn at_eof(&self) -> bool {
        matches!(self.cur().tok, Tok::Eof)
    }
    fn advance(&mut self) -> Token {
        let t = self.tokens[self.pos].clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        t
    }
    /// Text if the current token is an identifier.
    fn cur_ident(&self) -> Option<String> {
        match &self.cur().tok {
            Tok::Ident(s) => Some(s.clone()),
            _ => None,
        }
    }
    fn is_ident(&self, kw: &str) -> bool {
        matches!(&self.cur().tok, Tok::Ident(s) if s == kw)
    }
    fn eat_ident(&mut self, kw: &str) -> bool {
        if self.is_ident(kw) {
            self.advance();
            true
        } else {
            false
        }
    }
    fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.diagnostics.push(Diagnostic::error(span, msg));
    }

    fn parse_module(&mut self) -> Module {
        let start = self.span();
        let version = detect_version(self.source);
        let mut decls = Vec::new();
        while !self.at_eof() {
            if self.is_ident("contract") || self.is_ident("component") {
                decls.push(self.parse_decl());
            } else if self.is_ident("use") {
                decls.push(self.parse_use());
            } else {
                let found = self.token_desc();
                self.error(self.span(), format!("expected a `contract`, `component` or `use` declaration, found {found}"));
                self.advance();
            }
        }
        let end = self.span();
        Module { version, span: start.merge(end), decls }
    }

    fn token_desc(&self) -> String {
        match &self.cur().tok {
            Tok::Ident(s) => format!("`{s}`"),
            Tok::Eof => "end of file".into(),
            other => format!("{other:?}"),
        }
    }

    fn parse_decl(&mut self) -> Decl {
        let start = self.span();
        let kind = if self.eat_ident("contract") {
            DeclKind::Contract
        } else {
            self.eat_ident("component");
            DeclKind::Component
        };
        let name = self.cur_ident().unwrap_or_default();
        if name.is_empty() {
            self.error(self.span(), "expected a name after the declaration keyword");
        } else {
            self.advance();
        }
        let params = if matches!(self.cur().tok, Tok::LParen) {
            self.parse_params()
        } else {
            Vec::new()
        };
        let satisfies = if self.eat_ident("satisfies") {
            self.parse_params()
        } else {
            Vec::new()
        };

        let mut items = Vec::new();
        while !self.at_eof() && !self.is_ident("end") {
            let before = self.pos;
            if let Some(item) = self.parse_item() {
                items.push(item);
            }
            if self.pos == before {
                // Unrecognised content: `parse_item` did not accept the current token as an item.
                // Rather than silently skip it (which let stray or malformed tokens vanish without a
                // trace, so a green result meant nothing), skip to the next item head, `end`, or EOF
                // and report ONE error over the whole junk region. Anything in the file that is not a
                // valid item is now loud.
                let desc = self.token_desc();
                let junk_start = self.span().start;
                let mut junk_end = self.span().end;
                self.advance(); // guarantee progress past the offending token
                while !self.at_eof()
                    && !self.is_ident("end")
                    && !matches!(&self.cur().tok, Tok::Ident(s) if is_starter(s))
                {
                    junk_end = self.span().end;
                    self.advance();
                }
                self.error(
                    Span::new(junk_start, junk_end),
                    format!("unexpected input in `{name}`: expected an item (entity, state, invariant, action, guarantee, …) or `end`, found {desc}"),
                );
            }
        }
        let end = self.span();
        if !self.eat_ident("end") {
            self.error(end, format!("expected `end` to close `{name}`, found {}", self.token_desc()));
        }
        Decl { span: start.merge(end), kind, name, alias: None, params, satisfies, items }
    }

    /// `use <target> as <alias>`. Target is a bare name or a string path. The alias is MANDATORY:
    /// every imported name is referenced qualified as `alias/Name`, so a reader can always see which
    /// import a name came from (the namespaced-imports decision, 2026-09-04). Clarity over brevity.
    fn parse_use(&mut self) -> Decl {
        let start = self.span();
        self.eat_ident("use");
        let name = match &self.cur().tok {
            Tok::Ident(s) => {
                let s = s.clone();
                self.advance();
                s
            }
            Tok::Str(s) => {
                let s = s.clone();
                self.advance();
                s
            }
            _ => {
                self.error(self.span(), format!("expected an import target after `use`, found {}", self.token_desc()));
                String::new()
            }
        };
        let mut alias = None;
        if self.eat_ident("as") {
            if let Some(a) = self.cur_ident() {
                self.advance();
                alias = Some(a);
            } else {
                self.error(self.span(), "expected an alias name after `as`");
            }
        } else {
            self.error(
                start,
                "a `use` import requires an alias: write `use \"…\" as <name>`, then reference imported names qualified as `<name>/Thing`",
            );
        }
        let end = self.tokens[self.pos.saturating_sub(1)].span;
        Decl {
            span: start.merge(end),
            kind: DeclKind::Import,
            name,
            alias,
            params: Vec::new(),
            satisfies: Vec::new(),
            items: Vec::new(),
        }
    }

    /// `( name [: type] (, name [: type])* )`. Types captured as raw text.
    fn parse_params(&mut self) -> Vec<Param> {
        let mut out = Vec::new();
        if !matches!(self.cur().tok, Tok::LParen) {
            return out;
        }
        self.advance(); // (
        while !matches!(self.cur().tok, Tok::RParen | Tok::Eof) {
            let start = self.span();
            let name = self.cur_ident().unwrap_or_default();
            if name.is_empty() {
                self.advance();
                continue;
            }
            self.advance();
            let mut ty = String::new();
            if matches!(self.cur().tok, Tok::Colon) {
                self.advance();
                // Read the type up to a TOP-LEVEL comma or closing bracket, so a comma-separated list
                // (`satisfies (s : store/X, g : gl/Y)`) parses into one param per entry. `read_raw` stops
                // at `)` but not at `,`, which would collapse the whole list into the first param's type.
                // Mirrors `capture_params`; brackets nest so a parametric type `f(Account)` is intact.
                let ty_start = self.span().start;
                let mut ty_end = ty_start;
                let mut depth = 0i32;
                loop {
                    match &self.cur().tok {
                        Tok::Eof => break,
                        Tok::LParen | Tok::LBrace | Tok::LBracket => depth += 1,
                        Tok::RParen | Tok::RBrace | Tok::RBracket if depth == 0 => break,
                        Tok::RParen | Tok::RBrace | Tok::RBracket => depth -= 1,
                        Tok::Comma if depth == 0 => break,
                        _ => {}
                    }
                    ty_end = self.span().end;
                    self.advance();
                }
                ty = self.source.get(ty_start..ty_end).unwrap_or("").trim().to_string();
            }
            let end = self.tokens[self.pos.saturating_sub(1)].span;
            out.push(Param { span: start.merge(end), name, ty });
            if matches!(self.cur().tok, Tok::Comma) {
                self.advance();
            }
        }
        self.eat(Tok::RParen);
        out
    }

    fn eat(&mut self, t: Tok) -> bool {
        if std::mem::discriminant(&self.cur().tok) == std::mem::discriminant(&t) {
            self.advance();
            true
        } else {
            false
        }
    }

    /// Capture the NAMES in a `(name [: type], …)` list, for scope. Types are
    /// consumed but not returned. Empty if there is no `(`.
    /// Returns (param names, param types parallel to names). A param with no `: T` gets an empty
    /// type string (e.g. an observable domain `f(Account)`, where the sole "param" is the type name).
    fn capture_params(&mut self) -> (Vec<String>, Vec<String>) {
        let mut names = Vec::new();
        let mut types = Vec::new();
        if !matches!(self.cur().tok, Tok::LParen) {
            return (names, types);
        }
        self.advance(); // (
        while !matches!(self.cur().tok, Tok::RParen | Tok::Eof) {
            if let Tok::Ident(n) = &self.cur().tok {
                let mut name = n.clone();
                self.advance();
                // A namespaced sort in a NAME position (a state domain `vote(Q/Node, …)`): keep `Q/Node` as
                // one param rather than splitting on `/` into two. (In a TYPE position, after `:`, the type
                // reader below already keeps the `/`.)
                while matches!(self.cur().tok, Tok::Slash) {
                    if let Some(Tok::Ident(seg)) = self.tokens.get(self.pos + 1).map(|t| t.tok.clone()) {
                        self.advance(); // '/'
                        self.advance(); // segment
                        name.push('/');
                        name.push_str(&seg);
                    } else {
                        break;
                    }
                }
                names.push(name);
            } else {
                self.advance();
                continue;
            }
            let mut ty = String::new();
            if matches!(self.cur().tok, Tok::Colon) {
                self.advance();
                let ty_start = self.span().start;
                let mut ty_end = ty_start;
                let mut depth = 0i32;
                loop {
                    match &self.cur().tok {
                        Tok::Eof => break,
                        Tok::LParen | Tok::LBrace | Tok::LBracket => depth += 1,
                        Tok::RParen | Tok::RBrace | Tok::RBracket if depth == 0 => break,
                        Tok::RParen | Tok::RBrace | Tok::RBracket => depth -= 1,
                        Tok::Comma if depth == 0 => break,
                        _ => {}
                    }
                    ty_end = self.span().end;
                    self.advance();
                }
                ty = self.source[ty_start..ty_end].trim().to_string();
            }
            types.push(ty);
            if matches!(self.cur().tok, Tok::Comma) {
                self.advance();
            }
        }
        self.eat(Tok::RParen);
        (names, types)
    }

    fn parse_item(&mut self) -> Option<Item> {
        let start = self.span();
        let mut modifiers = Vec::new();
        while self.is_ident("pub")
            || self.is_ident("abstract")
            || self.is_ident("readable")
            || self.is_ident("monitored")
        {
            modifiers.push(self.cur_ident().unwrap());
            self.advance();
        }

        let kw = self.cur_ident();
        let mut item = match kw.as_deref() {
            Some("entity") => {
                self.advance();
                let mut it = Item::new(ItemKind::Entity, start);
                it.name = self.take_name();
                if matches!(self.cur().tok, Tok::LBrace) {
                    it.body = self.record_balanced(); // retain the body span; expanded into attribute observables in `parse`
                }
                it
            }
            Some("observable") => {
                self.advance();
                self.eat_ident("state");
                self.parse_named_typed(ItemKind::State, start)
            }
            Some("state") => {
                self.advance();
                self.parse_named_typed(ItemKind::State, start)
            }
            Some("given") => {
                self.advance();
                self.parse_named_typed(ItemKind::Given, start)
            }
            // `let name [(params)] = <expr>` — OCaml-style reference definition, sugar for
            // `given name [(params)] means <expr>`. The natural form authors/models reach for.
            Some("let") => {
                self.advance();
                let mut it = Item::new(ItemKind::Given, start);
                it.name = self.take_name();
                (it.params, it.param_types) = self.capture_params();
                if matches!(self.cur().tok, Tok::Eq) {
                    self.advance();
                    it.body = self.read_raw(ITEM_STARTERS, false);
                }
                it
            }
            Some("action") => {
                self.advance();
                self.parse_action(start)
            }
            Some("init") => {
                self.advance();
                let mut it = Item::new(ItemKind::Init, start);
                it.body = self.read_raw(ITEM_STARTERS, false);
                it
            }
            Some("terminal") => {
                self.advance();
                let mut it = Item::new(ItemKind::Terminal, start);
                it.body = self.read_raw(ITEM_STARTERS, false);
                it
            }
            // `transitions <obs>(<var>)` then edge lines and an optional `terminal: <tag>`. Captured whole
            // (stopping only at a real item starter or `end`, not at the block's own inner `terminal:`) so
            // the block is not shredded into junk items; a pass warns it is not yet modelled.
            Some("transitions") => {
                self.advance();
                let mut it = Item::new(ItemKind::Transitions, start);
                it.body = self.read_raw(TRANSITION_STOPS, false);
                it
            }
            // `objective <goal> within <bound> [measure <obs> decreasing] [under <env>]` and
            // `budget <metric> <cmp> <thr> over <window>`. Body captured whole for now (the inner
            // `within`/`measure`/`under`/`over` clauses are not item starters, so they ride along);
            // structuring and checking the clauses is a later increment. PROVISIONAL names.
            Some("objective") => {
                self.advance();
                let mut it = Item::new(ItemKind::Objective, start);
                it.body = self.read_raw(ITEM_STARTERS, false);
                it
            }
            Some("budget") => {
                self.advance();
                let mut it = Item::new(ItemKind::Budget, start);
                it.body = self.read_raw(ITEM_STARTERS, false);
                it
            }
            Some(role) if role_kind(role).is_some() => {
                let kind = role_kind(role).unwrap();
                self.advance();
                self.parse_role_pred(kind, start)
            }
            Some("establish") => {
                self.advance();
                self.parse_establish(start)
            }
            // `prevent <fault>` — cite a fault to prove unreachable. Nameless so it never clashes with
            // the cited fault; the fault name rides in `witnesses`.
            Some("prevent") => {
                self.advance();
                let mut it = Item::new(ItemKind::Prevent, start);
                if let Some(n) = self.take_name() {
                    it.witnesses.push(n);
                }
                // Optional discharge citation: `prevent <fault> by inv1, inv2` — the invariants cited as
                // the reason the fault is unreachable. Mirrors `establish … by …`; the cited names ride in
                // `cited` (the fault stays in `witnesses`).
                if self.eat_ident("by") {
                    while let Some(n) = self.cur_ident() {
                        if is_starter(&n) {
                            break;
                        }
                        // a cited name may be namespaced (`Q/intersect`), read it whole
                        it.cited.push(self.take_qualified().unwrap_or(n));
                        if !self.eat(Tok::Comma) {
                            break;
                        }
                    }
                }
                it
            }
            Some(_) => {
                // A bare projection/helper: `name(args) : type` or `name [(args)] means <body>`
                // (e.g. `readable balance(Handle) : Cur.Amount`). Accept it as an item ONLY if the name
                // is actually followed by `(`, `:`, or `means`. A lone bare identifier is not an item;
                // returning None (consuming nothing) lets the item loop report it loudly rather than
                // swallowing it as a phantom bodyless given.
                let next = self.tokens.get(self.pos + 1).map(|t| &t.tok);
                let is_item_head = matches!(next, Some(Tok::LParen | Tok::Colon))
                    || matches!(next, Some(Tok::Ident(k)) if k == "means");
                if is_item_head {
                    self.parse_named_typed(ItemKind::Given, start)
                } else {
                    return None;
                }
            }
            // Not the start of any item. Consume nothing and let the item loop report it once, with
            // recovery, so unexpected input is loud but does not derail the rest of the declaration.
            None => return None,
        };
        item.modifiers = modifiers;
        item.span = start.merge(self.tokens[self.pos.saturating_sub(1)].span);
        Some(item)
    }

    fn take_name(&mut self) -> Option<String> {
        if let Some(n) = self.cur_ident() {
            self.advance();
            Some(n)
        } else {
            None
        }
    }

    /// Read an identifier plus any `/segment` continuation as one qualified name, e.g. `Q/intersect`.
    /// Mirrors the namespaced-name handling in `capture_params`. Advances past the whole name.
    fn take_qualified(&mut self) -> Option<String> {
        let mut name = self.cur_ident()?;
        self.advance();
        while matches!(self.cur().tok, Tok::Slash) {
            if let Some(Tok::Ident(seg)) = self.tokens.get(self.pos + 1).map(|t| t.tok.clone()) {
                self.advance(); // '/'
                self.advance(); // segment
                name.push('/');
                name.push_str(&seg);
            } else {
                break;
            }
        }
        Some(name)
    }

    /// `name [(args)] [: type]`.
    fn parse_named_typed(&mut self, kind: ItemKind, start: Span) -> Item {
        let mut it = Item::new(kind, start);
        it.name = self.take_name();
        (it.params, it.param_types) = self.capture_params();
        if matches!(self.cur().tok, Tok::Colon) {
            self.advance();
            it.body = self.read_raw(TYPE_STOPS, false); // raw type text, stopping at `where`
            // Optional refinement: `: T where <pred>` constrains the value.
            if self.eat_ident("where") {
                it.where_pred = self.read_raw(ITEM_STARTERS, false);
            }
        } else if self.eat_ident("means") {
            // A defined relation/value: `name(args) means <pred>` (the head-once
            // `means` definitional form, DECISIONS 2026-07-31).
            it.body = self.read_raw(ITEM_STARTERS, false);
        }
        it
    }

    /// A role-tagged named predicate: `<role> <name> [means <pred>]`. The `means`
    /// body is optional so a contract can DECLARE a promise (e.g. `guarantee foo`)
    /// whose proof lives in the satisfying component (SEAL-1).
    fn parse_role_pred(&mut self, kind: ItemKind, start: Span) -> Item {
        let mut it = Item::new(kind, start);
        it.name = self.take_name();
        (it.params, it.param_types) = self.capture_params(); // parameterised role predicate, e.g. `fault f(i, j) means …`
        // Rely-conditioned invariant (#37): `invariant X assuming Y means B` — the effective invariant is
        // `Y implies B` (B holds whenever the rely Y holds). `assuming` reuses the assume-guarantee rely
        // keyword; the clause runs up to `means`.
        if self.eat_ident("assuming") {
            it.assuming = self.read_raw(ASSUMING_STOPS, false);
        }
        if self.eat_ident("means") {
            it.body = self.read_raw(ITEM_STARTERS, false);
        }
        it
    }

    /// `name [(params)] [requires <pred>] [;] [ensures <pred>]`.
    fn parse_action(&mut self, start: Span) -> Item {
        let mut it = Item::new(ItemKind::Action, start);
        it.name = self.take_name();
        (it.params, it.param_types) = self.capture_params();
        if self.eat_ident("requires") {
            // Stop at a second `requires` (CLAUSES includes it) so the first guard parses cleanly
            // rather than swallowing the next line into a malformed predicate.
            it.requires = self.read_raw(ITEM_STARTERS_PLUS_CLAUSES, true);
        }
        // A repeated `requires` is not supported (unlike `ensures`, which conjoins). Flag it loudly
        // and keep the first guard, rather than silently dropping the guard into a mis-parse.
        while self.is_ident("requires") {
            let sp = self.span();
            self.eat_ident("requires");
            let _ = self.read_raw(ITEM_STARTERS_PLUS_CLAUSES, true);
            self.error(sp, "an action takes a single `requires`; combine guards into one clause with `and` (e.g. `requires a and b`)");
        }
        self.eat(Tok::Semi);
        // One or more `ensures` clauses; multiple clauses read as their conjunction (Item::ensures_expr).
        while self.eat_ident("ensures") {
            if let Some(sp) = self.read_raw(ITEM_STARTERS_PLUS_CLAUSES, false) {
                it.ensures.push(sp);
            }
            self.eat(Tok::Semi);
        }
        it
    }

    /// `<goal> [assuming <pred>] [by a, b, ...] [except when <pred>]` (P4). The goal may be a qualified
    /// promise (`nal.no_acked_loss`). The three clauses may appear in any order after the goal.
    fn parse_establish(&mut self, start: Span) -> Item {
        let mut it = Item::new(ItemKind::Establish, start);
        it.body = self.read_raw(ESTABLISH_STOPS, false);
        loop {
            if self.eat_ident("assuming") {
                it.assuming = self.read_raw(ESTABLISH_STOPS, false);
            } else if self.eat_ident("except") {
                self.eat_ident("when"); // `except when <pred>`; tolerate a bare `except`
                it.residual = self.read_raw(ESTABLISH_STOPS, false);
            } else if self.eat_ident("by") {
                while let Some(n) = self.cur_ident() {
                    // Stop at an item starter or at another establish clause, so `by` never swallows one.
                    if is_starter(&n) || matches!(n.as_str(), "assuming" | "except" | "by") {
                        break;
                    }
                    it.witnesses.push(n);
                    self.advance();
                    if !self.eat(Tok::Comma) {
                        break;
                    }
                }
            } else {
                break;
            }
        }
        it
    }

    /// Consume tokens until a stop word (identifier in `stops`) at bracket depth 0,
    /// or `;` if `stop_semi`, or a closing bracket at depth 0, or EOF. Returns the
    /// covering span, or None if nothing was consumed.
    fn read_raw(&mut self, stops: &[&str], stop_semi: bool) -> Option<Span> {
        let start = self.span().start;
        let mut end = start;
        let mut depth: i32 = 0;
        let mut consumed = false;
        loop {
            // A BARE item head (`name means …`, `name(params) means …`, `name : T`) begins a new item
            // but is not a keyword, so no `stops` list can name it. Stop when one starts a fresh line, so
            // a type or `means`/`ensures` body does not swallow the next bare helper. Newline-gated and
            // depth-0 only, so in-line function applications and bracketed content are unaffected.
            if depth == 0 && consumed {
                let cur_start = self.cur().span.start;
                if self.source.get(end..cur_start).is_some_and(|s| s.contains('\n'))
                    && self.at_bare_item_head()
                {
                    break;
                }
            }
            match &self.cur().tok {
                Tok::Eof => break,
                Tok::LParen | Tok::LBrace | Tok::LBracket => depth += 1,
                Tok::RParen | Tok::RBrace | Tok::RBracket => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                Tok::Semi if stop_semi && depth == 0 => break,
                Tok::Ident(s) if depth == 0 && stops.contains(&s.as_str()) => break,
                _ => {}
            }
            end = self.cur().span.end;
            self.advance();
            consumed = true;
        }
        if consumed {
            Some(Span::new(start, end))
        } else {
            None
        }
    }

    /// True if the current token begins a new BARE (keyword-less) item: an identifier — not a
    /// predicate-continuation word — optionally followed by a balanced `(…)`, then `means` or `:`.
    /// This precisely matches `name means …`, `name(params) means …` and `name[(dom)] : T`, and does
    /// NOT match an in-body function application like `f(t)` (nothing, or an operator, follows the `)`).
    fn at_bare_item_head(&self) -> bool {
        let Tok::Ident(s) = &self.cur().tok else { return false };
        // A modifier or `prevent` at a line start begins a new item, so a preceding body stops here.
        // (Plain keyword item-starters are handled by each caller's own `stops` list, which correctly
        // varies by context — e.g. a `transitions` block deliberately does NOT stop at its inner
        // `terminal:` line — so we must not force-stop on all starters here.)
        if matches!(s.as_str(), "monitored" | "pub" | "abstract" | "readable" | "prevent") {
            return true;
        }
        if matches!(
            s.as_str(),
            "and" | "or" | "implies" | "not" | "in" | "then" | "else" | "when"
                | "every" | "some" | "no" | "all" | "each" | "forall" | "exists"
                | "sum" | "count" | "fraction" | "old" | "if"
        ) {
            return false;
        }
        // A bare defined helper head: `name means …` or `name(params) means …`. Only `means` — NOT `:`
        // — so a quantifier binder (`t : T`) or a transitions `terminal:` line is never misread.
        let mut i = self.pos + 1;
        if matches!(self.tokens.get(i).map(|t| &t.tok), Some(Tok::LParen)) {
            let mut depth = 0i32;
            while let Some(t) = self.tokens.get(i) {
                match &t.tok {
                    Tok::LParen => depth += 1,
                    Tok::RParen => {
                        depth -= 1;
                        if depth == 0 {
                            i += 1;
                            break;
                        }
                    }
                    Tok::Eof => return false,
                    _ => {}
                }
                i += 1;
            }
        }
        matches!(self.tokens.get(i).map(|t| &t.tok), Some(Tok::Ident(k)) if k == "means")
    }

    /// Skip a balanced `(...)`, `{...}` or `[...]` starting at the current token.
    /// Like `skip_balanced`, but returns the span of the content BETWEEN the brackets (exclusive),
    /// so an entity body `{ … }` can be retained and parsed into attributes rather than discarded.
    fn record_balanced(&mut self) -> Option<Span> {
        let open = self.cur().tok.clone();
        let close = match open {
            Tok::LParen => Tok::RParen,
            Tok::LBrace => Tok::RBrace,
            Tok::LBracket => Tok::RBracket,
            _ => return None,
        };
        let inner_start = self.span().end; // just past the opening bracket
        let mut inner_end = inner_start;
        let mut depth = 0i32;
        loop {
            match &self.cur().tok {
                Tok::Eof => break,
                t if *t == open => depth += 1,
                t if std::mem::discriminant(t) == std::mem::discriminant(&close) => {
                    depth -= 1;
                    if depth == 0 {
                        inner_end = self.span().start; // just before the closing bracket
                        self.advance();
                        break;
                    }
                    self.advance();
                    continue;
                }
                _ => {}
            }
            self.advance();
        }
        Some(Span::new(inner_start, inner_end))
    }

    fn skip_balanced(&mut self) {
        let open = self.cur().tok.clone();
        let close = match open {
            Tok::LParen => Tok::RParen,
            Tok::LBrace => Tok::RBrace,
            Tok::LBracket => Tok::RBracket,
            _ => return,
        };
        let mut depth = 0i32;
        loop {
            match &self.cur().tok {
                Tok::Eof => break,
                t if *t == open => depth += 1,
                t if std::mem::discriminant(t) == std::mem::discriminant(&close) => {
                    depth -= 1;
                    self.advance();
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                _ => {}
            }
            self.advance();
        }
    }
}

/// Stops for a rely-conditioned invariant's `assuming` clause: it runs up to `means` (or, defensively, the
/// next item) so `invariant X assuming Y means B` splits into Y and B.
const ASSUMING_STOPS: &[&str] = &[
    "means", "entity", "observable", "state", "given", "let", "action", "init", "invariant", "guarantee",
    "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget",
    "terminal", "transitions", "prevent", "monitored", "contract", "component", "use", "end",
];
const ITEM_STARTERS_PLUS_ENSURES: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "pub", "abstract", "readable", "contract", "component", "use", "end",
    "satisfies", "ensures",
];

const ITEM_STARTERS_PLUS_CLAUSES: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "pub", "abstract", "readable", "contract", "component", "use", "end",
    "satisfies", "ensures", "requires",
];

const ITEM_STARTERS_PLUS_BY: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "pub", "abstract", "readable", "contract", "component", "use", "end",
    "satisfies", "by",
];

/// Stops for an `establish`'s goal/assuming/residual bodies: every item starter plus the three establish
/// clause words, so each clause body ends where the next clause (or the next item) begins.
const ESTABLISH_STOPS: &[&str] = &[
    "entity", "observable", "state", "given", "let", "action", "init", "invariant",
    "guarantee", "expects", "fault", "requirement", "axiom", "rely", "relies", "establish", "objective", "budget", "terminal",
    "pub", "abstract", "readable", "contract", "component", "use", "end",
    "satisfies", "by", "assuming", "except",
];

/// Maps a role keyword to its item kind (CONSTRUCTS.md P2 roles). `None` if the
/// word is not a role, so `parse_item` falls through to the projection case.
fn role_kind(s: &str) -> Option<ItemKind> {
    Some(match s {
        "invariant" => ItemKind::Invariant,
        "guarantee" => ItemKind::Guarantee,
        // consumer-obligation direction of a contract; parses exactly like guarantee (named predicate body)
        "expects" => ItemKind::Expects,
        "fault" => ItemKind::Fault,
        "requirement" => ItemKind::Requirement,
        "axiom" => ItemKind::Axiom,
        "rely" | "relies" => ItemKind::Rely,
        _ => return None,
    })
}

/// Own version detection over the `-- allium: N` marker (no shared call to v3).
pub fn detect_version(source: &str) -> Option<u32> {
    for line in source.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if let Some(rest) = t.strip_prefix("--") {
            if let Some(v) = rest.trim().strip_prefix("allium:") {
                return v.trim().parse().ok();
            }
            continue; // other comment before the marker
        }
        break; // first non-comment line
    }
    None
}

/// Expand each entity's body attributes into observable-function items on the same declaration:
/// `entity E { a : T }` yields a synthetic `observable state a(E) : T` (the calculus reading). A
/// standalone `observable state a(E)` already present is left as the source of truth (no duplicate).
fn expand_entity_attributes(module: &mut Module, src: &str) {
    for d in &mut module.decls {
        // Observables are keyed by (name, domain): `id(Account)` and `id(Transfer)` are DISTINCT.
        // Only an exact (name, domain) match with an existing standalone observable is suppressed.
        let existing: std::collections::HashSet<(String, String)> = d
            .items
            .iter()
            .filter(|it| it.kind == ItemKind::State)
            .filter_map(|it| it.name.clone().map(|n| (n, it.params.first().cloned().unwrap_or_default())))
            .collect();
        let mut synth: Vec<Item> = Vec::new();
        for it in d.items.iter().filter(|it| it.kind == ItemKind::Entity) {
            let (Some(ename), Some(bsp)) = (it.name.clone(), it.body) else { continue };
            for (attr, tyspan) in parse_entity_fields(bsp, src) {
                if existing.contains(&(attr.clone(), ename.clone())) {
                    continue;
                }
                let mut s = Item::new(ItemKind::State, tyspan);
                s.name = Some(attr);
                s.params = vec![ename.clone()];
                s.param_types = vec![String::new()];
                s.body = Some(tyspan);
                synth.push(s);
            }
        }
        d.items.extend(synth);
    }
}

/// Parse an entity body span into `(attribute name, type span)` pairs. Comments are stripped;
/// fields split on top-level newline/comma/semicolon (respecting `(){}[]` nesting, so a
/// `set { A | B }` type stays whole). Non-attribute body content (nested `invariant`/`transitions`
/// blocks, `Derived` expression fields, generic `<…>` types) is skipped — see the module docs for the
/// current limits — rather than mis-parsed.
fn parse_entity_fields(body: Span, src: &str) -> Vec<(String, Span)> {
    let text = &src[body.start..body.end];
    // Blank ASCII comment bytes to spaces (length- and offset-preserving; keeps UTF-8 valid).
    let orig = text.as_bytes();
    let mut clean = orig.to_vec();
    let mut i = 0;
    while i < orig.len() {
        if orig[i] == b'-' && i + 1 < orig.len() && orig[i + 1] == b'-' {
            let mut j = i;
            while j < orig.len() && orig[j] != b'\n' {
                if orig[j] < 128 {
                    clean[j] = b' ';
                }
                j += 1;
            }
            i = j;
        } else {
            i += 1;
        }
    }
    let cleaned = String::from_utf8(clean).unwrap_or_else(|_| text.to_string());
    let bytes = cleaned.as_bytes();
    let n = bytes.len();

    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut field_start = 0usize;
    let mut push_field = |lo: usize, hi: usize, out: &mut Vec<(String, Span)>| {
        if let Some((name, tstart, tend)) = split_entity_field(&cleaned[lo..hi]) {
            out.push((name, Span::new(body.start + lo + tstart, body.start + lo + tend)));
        }
    };
    let mut idx = 0usize;
    while idx < n {
        match bytes[idx] as char {
            '(' | '{' | '[' => depth += 1,
            ')' | '}' | ']' => depth -= 1,
            '\n' | ',' | ';' if depth <= 0 => {
                push_field(field_start, idx, &mut out);
                field_start = idx + 1;
            }
            _ => {}
        }
        idx += 1;
    }
    push_field(field_start, n, &mut out);
    out
}

/// Split one entity-body field `name : Type` into (name, type-start, type-end) byte offsets within
/// the slice. Returns None for anything that is not a simple typed attribute.
fn split_entity_field(seg: &str) -> Option<(String, usize, usize)> {
    let colon = seg.find(':')?;
    let name = seg[..colon].trim();
    if name.is_empty() || !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return None; // nested block header (`invariant X {`), qualified path, etc.
    }
    if matches!(name, "invariant" | "transitions" | "terminal" | "init" | "action") {
        return None;
    }
    let rest = &seg[colon + 1..];
    let trimmed = rest.trim();
    if trimmed.is_empty() || trimmed.contains('=') || trimmed.contains('!') {
        return None; // a `Derived` expression field, not a type
    }
    let leading = rest.len() - rest.trim_start().len();
    let tstart = colon + 1 + leading;
    let tend = tstart + trimmed.len();
    Some((name.to_string(), tstart, tend))
}

#[cfg(test)]
mod entity_body_tests {
    use super::*;

    // The literal TigerBeetle-ledger entity syntax (entity-body attributes, incl. a `set { … }`),
    // plus an action and fault referencing them.
    const LEDGER: &str = r#"-- allium: 4
component Ledger
  entity Account {
    id              : Id
    ledger          : LedgerId
    debits_posted   : Nat          -- cumulative posted debits
    credits_posted  : Nat
    debits_pending  : Nat
    credits_pending : Nat
    flags           : set { DebitsMustNotExceedCredits | CreditsMustNotExceedDebits }
  }
  entity Transfer {
    id             : Id
    debit_account  : Account
    credit_account : Account
    amount         : Nat
    flags          : set { Pending }
  }
  fault overdrawn(a : Account) means debits_posted(a) > credits_posted(a)
  action post_single(t : Transfer)
    requires amount(t) > 0
    ensures debits_posted(debit_account(t)) = old(debits_posted(debit_account(t))) + amount(t)
end
"#;

    fn observable<'a>(d: &'a Decl, name: &str) -> Option<&'a Item> {
        d.items.iter().find(|it| it.kind == ItemKind::State && it.name.as_deref() == Some(name))
    }

    #[test]
    fn entity_attributes_become_observables() {
        let r = parse(LEDGER);
        let d = &r.module.decls[0];
        // Account attributes, with domain Account and their declared range.
        for (n, dom, ty) in [
            ("debits_posted", "Account", "Nat"),
            ("credits_posted", "Account", "Nat"),
            ("debits_pending", "Account", "Nat"),
            ("credits_pending", "Account", "Nat"),
            ("id", "Account", "Id"),
            ("ledger", "Account", "LedgerId"),
        ] {
            let it = observable(d, n).unwrap_or_else(|| panic!("missing observable `{n}`"));
            assert_eq!(it.params, vec![dom.to_string()], "{n} domain");
            assert_eq!(it.body.unwrap().slice(LEDGER).trim(), ty, "{n} range");
        }
        // Transfer attributes, including entity-typed ones.
        let da = observable(d, "debit_account").unwrap();
        assert_eq!(da.params, vec!["Transfer".to_string()]);
        assert_eq!(da.body.unwrap().slice(LEDGER).trim(), "Account");
        assert_eq!(observable(d, "amount").unwrap().body.unwrap().slice(LEDGER).trim(), "Nat");
    }

    #[test]
    fn set_enum_attribute_parses_whole() {
        let r = parse(LEDGER);
        let d = &r.module.decls[0];
        // `flags` appears on both entities; overloaded per domain, both survive with their own type.
        let over = |name: &str, dom: &str| {
            d.items.iter().find(|it| {
                it.kind == ItemKind::State
                    && it.name.as_deref() == Some(name)
                    && it.params.first().map(String::as_str) == Some(dom)
            })
        };
        assert_eq!(
            over("flags", "Account").unwrap().body.unwrap().slice(LEDGER).trim(),
            "set { DebitsMustNotExceedCredits | CreditsMustNotExceedDebits }"
        );
        assert_eq!(over("flags", "Transfer").unwrap().body.unwrap().slice(LEDGER).trim(), "set { Pending }");
    }

    #[test]
    fn param_types_are_retained() {
        let r = parse(LEDGER);
        let d = &r.module.decls[0];
        let act = d.items.iter().find(|it| it.kind == ItemKind::Action).unwrap();
        assert_eq!(act.params, vec!["t".to_string()]);
        assert_eq!(act.param_types, vec!["Transfer".to_string()], "action param type retained");
        let flt = d.items.iter().find(|it| it.kind == ItemKind::Fault).unwrap();
        assert_eq!(flt.param_types, vec!["Account".to_string()], "fault param type retained");
    }

    #[test]
    fn multi_contract_satisfies_splits_on_commas() {
        // `satisfies (s : store/X, g : gl/Y)` must parse into one param per contract. Regression:
        // the type reader stopped at `)` but not at a top-level comma, collapsing the whole list
        // into the first param's type (which was then looked up as one bogus contract name).
        let src = "-- allium: 4\ncomponent C satisfies (s : store/LoanAccountStore, g : gl/GeneralLedger)\n  entity Post\n  observable state committed(Post) : bool\nend\n";
        let d = &parse(src).module.decls[0];
        assert_eq!(d.satisfies.len(), 2, "two contracts, two params: {:?}", d.satisfies);
        assert_eq!(d.satisfies[0].name, "s");
        assert_eq!(d.satisfies[0].ty, "store/LoanAccountStore");
        assert_eq!(d.satisfies[1].name, "g");
        assert_eq!(d.satisfies[1].ty, "gl/GeneralLedger");
    }
}
