//! Recursive-descent parser for the new surface, with a precedence-climbing expression parser.
//!
//! Layout never matters. Every declaration starts with a keyword and runs until its grammar is
//! complete; the next token must then start another declaration, a placeholder, or the `end`
//! that closes the container. Lists inside a clause are separated by commas, so a line break
//! never changes meaning.
//!
//! On an error the parser records it and skips to the next declaration keyword, placeholder or
//! `end`, so one pass reports every broken declaration.

use crate::ast::*;
use crate::error::ParseError;
use crate::lexer::{is_keyword, lex, Tok, Token};

/// The result of a parse: the tree that could be built, and every problem found.
#[derive(Debug)]
pub struct Parsed {
    pub spec: Spec,
    pub errors: Vec<ParseError>,
}

/// Parse a whole file, recovering from errors.
pub fn parse_with_recovery(src: &str) -> Parsed {
    let (toks, mut errors) = lex(src);
    let mut p = Parser { toks, pos: 0, errors: Vec::new(), decl: None };
    let spec = p.spec();
    errors.extend(p.errors);
    errors.sort_by_key(|e| (e.line, e.column));
    Parsed { spec, errors }
}

/// Parse a whole file; any error fails the parse.
pub fn parse(src: &str) -> Result<Spec, Vec<ParseError>> {
    let parsed = parse_with_recovery(src);
    if parsed.errors.is_empty() {
        Ok(parsed.spec)
    } else {
        Err(parsed.errors)
    }
}

const MEMBER_KEYWORDS: &[&str] = &[
    "requires", "type", "dimension", "entity", "given", "state", "setting", "action", "hazard",
    "rely", "guarantee", "watch",
];

/// Marker that an error has been recorded and the caller should recover.
struct Failed;
type PResult<T> = Result<T, Failed>;

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    errors: Vec<ParseError>,
    /// The declaration being read, e.g. "action `apply`", for error context.
    decl: Option<String>,
}

impl Parser {
    // ── token access ───────────────────────────────────────────────────────────────────────

    fn tok(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn tok_at(&self, n: usize) -> &Tok {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_end(&self) -> usize {
        if self.pos == 0 {
            0
        } else {
            self.toks[self.pos - 1].span.end
        }
    }

    fn span_from(&self, start: Span) -> Span {
        Span { end: self.prev_end().max(start.start), ..start }
    }

    fn advance(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn at_kw(&self, kw: &str) -> bool {
        matches!(self.tok(), Tok::Ident(s) if s == kw)
    }

    fn at_sym(&self, sym: &str) -> bool {
        matches!(self.tok(), Tok::Sym(s) if *s == sym)
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.at_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn eat_sym(&mut self, sym: &str) -> bool {
        if self.at_sym(sym) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn at_member_start(&self) -> bool {
        match self.tok() {
            Tok::Ident(s) => MEMBER_KEYWORDS.contains(&s.as_str()),
            Tok::Placeholder(_) => true,
            _ => false,
        }
    }

    fn at_container_boundary(&self) -> bool {
        self.at_kw("end") || self.at_kw("component") || self.at_kw("deploy") || *self.tok() == Tok::Eof
    }

    /// How the current token reads in a message.
    fn found(&self) -> String {
        describe(self.tok())
    }

    /// " in action `apply`", or nothing outside a declaration.
    fn in_decl(&self) -> String {
        match &self.decl {
            Some(d) => format!(" in {d}"),
            None => String::new(),
        }
    }

    fn decl_name(&self) -> String {
        self.decl.clone().unwrap_or_else(|| "this declaration".to_string())
    }

    fn fail(&mut self, message: String) -> Failed {
        let span = self.span();
        self.errors.push(ParseError {
            line: span.line,
            column: span.column,
            declaration: self.decl.clone(),
            message,
        });
        Failed
    }

    /// Record "expected {what}, found {token}" at the current token.
    fn expected(&mut self, what: &str) -> Failed {
        let found = self.found();
        self.fail(format!("expected {what}, found {found}"))
    }

    fn expect_sym(&mut self, sym: &str, what: &str) -> PResult<()> {
        if self.eat_sym(sym) {
            Ok(())
        } else {
            Err(self.expected(what))
        }
    }

    /// A name that is not a reserved word.
    fn name(&mut self, what: &str) -> PResult<Name> {
        if let Tok::Ident(s) = self.tok() {
            if !is_keyword(s) {
                let t = self.advance();
                let Tok::Ident(text) = t.tok else { unreachable!() };
                return Ok(Name { text, span: t.span });
            }
        }
        Err(self.expected(what))
    }

    // ── recovery ───────────────────────────────────────────────────────────────────────────

    fn sync_member(&mut self) {
        while !self.at_member_start() && !self.at_container_boundary() {
            self.advance();
        }
    }

    fn sync_top(&mut self) {
        while !(self.at_kw("component")
            || self.at_kw("deploy")
            || matches!(self.tok(), Tok::Placeholder(_) | Tok::Eof))
        {
            self.advance();
        }
    }

    // ── file and containers ────────────────────────────────────────────────────────────────

    fn spec(&mut self) -> Spec {
        let mut items = Vec::new();
        loop {
            self.decl = None;
            match self.tok().clone() {
                Tok::Eof => break,
                Tok::Placeholder(_) => items.push(Item::Placeholder(self.placeholder())),
                Tok::Ident(s) if s == "component" => items.push(Item::Component(self.component())),
                Tok::Ident(s) if s == "deploy" => items.push(Item::Deploy(self.deploy())),
                _ => {
                    let found = self.found();
                    self.fail(format!(
                        "expected `component`, `deploy` or a placeholder at the top level, found {found}"
                    ));
                    self.advance();
                    self.sync_top();
                }
            }
        }
        Spec { items }
    }

    fn placeholder(&mut self) -> Placeholder {
        let t = self.advance();
        let Tok::Placeholder(text) = t.tok else { unreachable!() };
        Placeholder { text, span: t.span }
    }

    /// The name after `component` or `deploy`; on failure, a stand-in so the body can still be read.
    fn container_name(&mut self, keyword: &str) -> Name {
        let span = self.span();
        match self.name(&format!("a name after `{keyword}`")) {
            Ok(n) => n,
            Err(Failed) => Name { text: "?".to_string(), span },
        }
    }

    fn close_container(&mut self, what: &str) {
        self.decl = Some(what.to_string());
        if self.eat_kw("end") {
            return;
        }
        // Do not consume a following `component`/`deploy`: it starts the next item.
        self.expected(&format!("`end` to close {what}"));
    }

    fn component(&mut self) -> Component {
        let start = self.advance().span;
        let name = self.container_name("component");
        let what = format!("component `{}`", name.text);
        let mut members = Vec::new();
        let mut last: Option<String> = None;
        while !self.at_container_boundary() {
            if let Tok::Placeholder(_) = self.tok() {
                members.push(Member::Placeholder(self.placeholder()));
                last = Some("a placeholder".to_string());
                continue;
            }
            if !self.at_member_start() {
                self.decl = Some(last.clone().unwrap_or_else(|| what.clone()));
                let found = self.found();
                let msg = match &last {
                    Some(prev) => format!(
                        "expected a new declaration or `end` after {prev}, found {found}"
                    ),
                    None => format!("expected a declaration or `end` in {what}, found {found}"),
                };
                self.fail(msg);
                self.advance();
                self.sync_member();
                last = None;
                continue;
            }
            match self.member() {
                Ok(m) => {
                    members.push(m);
                    last = self.decl.clone();
                }
                Err(Failed) => {
                    self.sync_member();
                    last = None;
                }
            }
        }
        self.close_container(&what);
        Component { name, members, span: self.span_from(start) }
    }

    fn deploy(&mut self) -> Deploy {
        let start = self.advance().span;
        let name = self.container_name("deploy");
        let what = format!("deploy `{}`", name.text);
        let mut members = Vec::new();
        while !self.at_container_boundary() {
            self.decl = Some(what.clone());
            if let Tok::Placeholder(_) = self.tok() {
                members.push(DeployMember::Placeholder(self.placeholder()));
                continue;
            }
            let result = self.binding(&what).and_then(|b| {
                if self.at_container_boundary() || self.at_binding_start() {
                    Ok(b)
                } else {
                    let found = self.found();
                    Err(self.fail(format!(
                        "expected a new binding or `end` after `{}` in {what}, found {found}",
                        b.boundary.text
                    )))
                }
            });
            match result {
                Ok(b) => members.push(DeployMember::Binding(b)),
                Err(Failed) => {
                    // Skip to something that can start a binding again.
                    self.advance();
                    while !(self.at_container_boundary() || self.at_binding_start()) {
                        self.advance();
                    }
                }
            }
        }
        self.close_container(&what);
        Deploy { name, members, span: self.span_from(start) }
    }

    fn at_binding_start(&self) -> bool {
        matches!(self.tok(), Tok::Placeholder(_))
            || (matches!(self.tok(), Tok::Ident(s) if !is_keyword(s))
                && matches!(self.tok_at(1), Tok::Sym("=")))
    }

    fn binding(&mut self, what: &str) -> PResult<Binding> {
        let start = self.span();
        let boundary = self.name(&format!("a binding or `end` in {what}"))?;
        self.expect_sym("=", &format!("`=` after the boundary `{}` in {what}", boundary.text))?;
        // A provider is a value such as `Kafka(retention: 7d)`. It is read without top-level
        // comparisons, so in `a = 3 b = X` the second `=` is an error, not a comparison.
        let what_provider = format!("a provider after `=` for `{}` in {what}", boundary.text);
        if !self.can_start_expr() {
            return Err(self.expected(&what_provider));
        }
        let provider = self.expr_level(BinaryOp::Range.level())?;
        Ok(Binding { boundary, provider, span: self.span_from(start) })
    }

    // ── component members ──────────────────────────────────────────────────────────────────

    fn member(&mut self) -> PResult<Member> {
        let Tok::Ident(kw) = self.tok().clone() else { unreachable!() };
        let start = self.advance().span;
        self.decl = Some(format!("`{kw}`"));
        let name = self.name(&format!("a name after `{kw}`"))?;
        self.decl = Some(format!("{kw} `{}`", name.text));
        let m = match kw.as_str() {
            "requires" => {
                self.expect_sym(":", &format!("`:` and a contract after `requires {}`", name.text))?;
                let contract = self.type_expr(&format!("a contract after `:` in {}", self.decl_name()))?;
                Member::Requires(Requires { name, contract, span: self.span_from(start) })
            }
            "type" => {
                let definition = if self.eat_sym("=") {
                    Some(self.type_expr(&format!("a type after `=` in {}", self.decl_name()))?)
                } else {
                    None
                };
                Member::Type(TypeDecl { name, definition, span: self.span_from(start) })
            }
            "entity" => Member::Entity(Entity { name, span: self.span_from(start) }),
            "dimension" => {
                let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
                self.expect_sym(
                    "=",
                    &format!("`=` before the carrier type of {}", self.decl_name()),
                )?;
                let carrier = self.type_expr(&format!("a carrier type after `=` in {}", self.decl_name()))?;
                let where_clause = self.where_clause()?;
                Member::Dimension(Dimension { name, params, carrier, where_clause, span: self.span_from(start) })
            }
            "given" => {
                let params = if self.at_sym("(") { Some(self.params()?) } else { None };
                self.expect_sym(":", &format!("`:` before the result type of {}", self.decl_name()))?;
                let result = self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?;
                let where_clause = self.where_clause()?;
                Member::Given(Given { name, params, result, where_clause, span: self.span_from(start) })
            }
            "state" => {
                let params = if self.at_sym("(") { Some(self.params()?) } else { None };
                let result = if self.eat_sym(":") {
                    Some(self.type_expr(&format!("a result type after `:` in {}", self.decl_name()))?)
                } else {
                    None
                };
                Member::State(State { name, params, result, span: self.span_from(start) })
            }
            "setting" => Member::Setting(self.setting(name, start)?),
            "action" => Member::Action(self.action(name, start)?),
            "hazard" => {
                let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
                if !self.eat_kw("withdraws") {
                    return Err(self.expected(&format!(
                        "`withdraws` after the name of {}",
                        self.decl_name()
                    )));
                }
                let withdraws = self.expr(&format!(
                    "what {} withdraws after `withdraws`",
                    self.decl_name()
                ))?;
                Member::Hazard(Hazard { name, params, withdraws, span: self.span_from(start) })
            }
            "rely" => Member::Claim(self.claim(ClaimKind::Rely, name, start)?),
            "guarantee" => Member::Claim(self.claim(ClaimKind::Guarantee, name, start)?),
            "watch" => Member::Claim(self.claim(ClaimKind::Watch, name, start)?),
            _ => unreachable!("not a member keyword: {kw}"),
        };
        Ok(m)
    }

    fn where_clause(&mut self) -> PResult<Option<Expr>> {
        if self.eat_kw("where") {
            Ok(Some(self.expr(&format!("a condition after `where` in {}", self.decl_name()))?))
        } else {
            Ok(None)
        }
    }

    /// `( p, p, ... )` where each `p` is `name` or `name : Type`.
    fn params(&mut self) -> PResult<Vec<Param>> {
        self.advance(); // `(`
        let mut params = Vec::new();
        if self.eat_sym(")") {
            return Ok(params);
        }
        loop {
            let name = self.name(&format!("a parameter name in {}", self.decl_name()))?;
            let ty = if self.eat_sym(":") {
                Some(self.type_expr(&format!(
                    "a type after `{} :` in {}",
                    name.text,
                    self.decl_name()
                ))?)
            } else {
                None
            };
            params.push(Param { name, ty });
            if self.eat_sym(",") {
                continue;
            }
            self.expect_sym(")", &format!("`)` to close the parameters of {}", self.decl_name()))?;
            return Ok(params);
        }
    }

    fn type_expr(&mut self, what: &str) -> PResult<TypeExpr> {
        let start = self.span();
        let name = self.name(what)?;
        let mut args = Vec::new();
        if self.eat_sym("(") {
            loop {
                args.push(self.expr(&format!(
                    "a type argument of `{}`{}",
                    name.text,
                    self.in_decl()
                ))?);
                if self.eat_sym(",") {
                    continue;
                }
                self.expect_sym(
                    ")",
                    &format!("`)` to close the arguments of type `{}`{}", name.text, self.in_decl()),
                )?;
                break;
            }
        }
        Ok(TypeExpr { name, args, span: self.span_from(start) })
    }

    fn setting(&mut self, name: Name, start: Span) -> PResult<Setting> {
        self.expect_sym(":", &format!("`:` after the name of {}", self.decl_name()))?;
        let ty = self.type_expr(&format!("a type after `:` in {}", self.decl_name()))?;
        let mut alternatives = Vec::new();
        if self.eat_sym("=") {
            let mut after = "`=`";
            loop {
                let alt = self.name(&format!("an alternative after {after} in {}", self.decl_name()))?;
                let payload = if self.at_sym("(") { self.params()? } else { Vec::new() };
                alternatives.push(Alternative { name: alt, payload });
                if !self.eat_sym("|") {
                    break;
                }
                after = "`|`";
            }
        }
        Ok(Setting { name, ty, alternatives, span: self.span_from(start) })
    }

    fn action(&mut self, name: Name, start: Span) -> PResult<Action> {
        let d = self.decl_name();
        let params = if self.at_sym("(") { self.params()? } else { Vec::new() };
        self.expect_sym("=", &format!("`=` before the body of {d}"))?;
        let mut guard = Vec::new();
        if self.eat_kw("when") {
            guard.push(self.expr(&format!("a condition after `when` in {d}"))?);
            while self.eat_sym(",") {
                guard.push(self.expr(&format!("a condition after `,` in the guard of {d}"))?);
            }
            if !self.eat_kw("then") {
                return Err(self.expected(&format!("`then` after the guard of {d}")));
            }
        } else if !self.eat_kw("then") {
            return Err(self.expected(&format!("`when` or `then` after `=` in {d}")));
        }
        let mut effects = vec![self.effect(&format!("an effect after `then` in {d}"))?];
        while self.eat_sym(",") {
            effects.push(self.effect(&format!("an effect after `,` in {d}"))?);
        }
        Ok(Action { name, params, guard, effects, span: self.span_from(start) })
    }

    fn effect(&mut self, what: &str) -> PResult<Effect> {
        let target = self.expr(what)?;
        if self.eat_kw("becomes") {
            let value = self.expr(&format!("an expression after `becomes` in {}", self.decl_name()))?;
            Ok(Effect::Becomes { target, value })
        } else {
            Ok(Effect::Bare(target))
        }
    }

    fn claim(&mut self, kind: ClaimKind, name: Name, start: Span) -> PResult<Claim> {
        let d = self.decl_name();
        self.expect_sym(":", &format!("`:` after the name of {d}"))?;
        let body = self.expr(&format!("the body of {d} after `:`"))?;
        let (mut by, mut tolerates, mut assuming) = (Vec::new(), Vec::new(), Vec::new());
        loop {
            if self.eat_kw("by") {
                by.extend(self.name_list(&format!("a guarantee name after `by` in {d}"))?);
            } else if self.eat_kw("tolerates") {
                tolerates.extend(self.name_list(&format!("a hazard name after `tolerates` in {d}"))?);
            } else if self.eat_kw("assuming") {
                assuming.push(self.expr(&format!("a condition after `assuming` in {d}"))?);
            } else {
                break;
            }
        }
        Ok(Claim { kind, name, body, by, tolerates, assuming, span: self.span_from(start) })
    }

    fn name_list(&mut self, what: &str) -> PResult<Vec<Name>> {
        let mut names = vec![self.name(what)?];
        while self.eat_sym(",") {
            names.push(self.name(what)?);
        }
        Ok(names)
    }

    // ── expressions ────────────────────────────────────────────────────────────────────────

    /// A whole expression. `what` describes it for the message when it cannot even start.
    fn expr(&mut self, what: &str) -> PResult<Expr> {
        if !self.can_start_expr() {
            return Err(self.expected(what));
        }
        self.expr_level(0)
    }

    fn can_start_expr(&self) -> bool {
        match self.tok() {
            Tok::Ident(s) => !is_keyword(s) || matches!(s.as_str(), "not" | "every" | "some" | "no"),
            Tok::Number(_) | Tok::Placeholder(_) => true,
            Tok::Sym(s) => *s == "(",
            Tok::Eof => false,
        }
    }

    fn binary_op(&self) -> Option<BinaryOp> {
        Some(match self.tok() {
            Tok::Ident(s) => match s.as_str() {
                "implies" => BinaryOp::Implies,
                "or" => BinaryOp::Or,
                "and" => BinaryOp::And,
                "within" => BinaryOp::Within,
                "over" => BinaryOp::Over,
                _ => return None,
            },
            Tok::Sym(s) => match *s {
                "=" => BinaryOp::Eq,
                "<>" => BinaryOp::NotEq,
                "<" => BinaryOp::Lt,
                "<=" => BinaryOp::Le,
                ">" => BinaryOp::Gt,
                ">=" => BinaryOp::Ge,
                ".." => BinaryOp::Range,
                "+" => BinaryOp::Add,
                "-" => BinaryOp::Sub,
                "*" => BinaryOp::Mul,
                "/" => BinaryOp::Div,
                _ => return None,
            },
            _ => return None,
        })
    }

    /// Precedence climbing: parse operators binding at least as tightly as `min`.
    fn expr_level(&mut self, min: u8) -> PResult<Expr> {
        let mut lhs = self.prefix()?;
        let mut last_non_assoc: Option<BinaryOp> = None;
        while let Some(op) = self.binary_op() {
            let level = op.level();
            if level < min {
                break;
            }
            if let Some(prev) = last_non_assoc {
                if prev.level() == level {
                    return Err(self.fail(format!(
                        "`{}` cannot follow `{}` without parentheses{}; add parentheses to show which comes first",
                        op.symbol(),
                        prev.symbol(),
                        self.in_decl()
                    )));
                }
            }
            self.advance();
            if !self.can_start_expr() {
                return Err(self.expected(&format!(
                    "an expression after `{}`{}",
                    op.symbol(),
                    self.in_decl()
                )));
            }
            let rhs = match op.assoc() {
                Assoc::Right => self.expr_level(level)?,
                Assoc::Left | Assoc::None => self.expr_level(level + 1)?,
            };
            last_non_assoc = if op.assoc() == Assoc::None { Some(op) } else { None };
            let span = Span { end: self.prev_end(), ..lhs.span };
            lhs = Expr {
                kind: ExprKind::Binary { op, left: Box::new(lhs), right: Box::new(rhs) },
                span,
            };
        }
        Ok(lhs)
    }

    fn prefix(&mut self) -> PResult<Expr> {
        let start = self.span();
        if self.eat_kw("not") {
            if !self.can_start_expr() {
                return Err(self.expected(&format!("an expression after `not`{}", self.in_decl())));
            }
            let operand = self.expr_level(NOT_LEVEL + 1)?;
            return Ok(Expr { kind: ExprKind::Not(Box::new(operand)), span: self.span_from(start) });
        }
        let quantifier = if self.at_kw("every") {
            Some(Quantifier::Every)
        } else if self.at_kw("some") {
            Some(Quantifier::Some)
        } else if self.at_kw("no") {
            Some(Quantifier::No)
        } else {
            None
        };
        if let Some(q) = quantifier {
            self.advance();
            return self.quantified(q, start);
        }
        let primary = self.primary()?;
        self.postfix(primary, true)
    }

    /// `every t u. body`, `every (n : Node) r. body`. The body runs as far right as it can.
    fn quantified(&mut self, quantifier: Quantifier, start: Span) -> PResult<Expr> {
        let kw = quantifier.keyword();
        let mut binders = Vec::new();
        loop {
            if self.eat_sym("(") {
                let name = self.name(&format!("a name to bind after `{kw} (`{}", self.in_decl()))?;
                self.expect_sym(":", &format!("`:` and a type after `{kw} ({}`", name.text))?;
                let ty = self.type_expr(&format!("a type for `{}`{}", name.text, self.in_decl()))?;
                self.expect_sym(")", &format!("`)` after the type of `{}`", name.text))?;
                binders.push(Param { name, ty: Some(ty) });
            } else if matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
                let name = self.name("a name")?;
                binders.push(Param { name, ty: None });
            } else {
                break;
            }
        }
        if binders.is_empty() {
            return Err(self.expected(&format!("a name to bind after `{kw}`{}", self.in_decl())));
        }
        self.expect_sym(".", &format!("`.` after the names bound by `{kw}`{}", self.in_decl()))?;
        if !self.can_start_expr() {
            return Err(self.expected(&format!("the body of `{kw}` after `.`{}", self.in_decl())));
        }
        let body = self.expr_level(0)?;
        Ok(Expr {
            kind: ExprKind::Quantified { quantifier, binders, body: Box::new(body) },
            span: self.span_from(start),
        })
    }

    fn primary(&mut self) -> PResult<Expr> {
        let start = self.span();
        match self.tok().clone() {
            Tok::Ident(s) if !is_keyword(&s) => {
                self.advance();
                Ok(Expr { kind: ExprKind::Name(s), span: start })
            }
            Tok::Number(value) => {
                self.advance();
                // A number followed by a name is a quantity with a unit: `2 steps`, `80ms`.
                if let Tok::Ident(unit) = self.tok().clone() {
                    if !is_keyword(&unit) {
                        self.advance();
                        return Ok(Expr {
                            kind: ExprKind::Quantity { value, unit },
                            span: self.span_from(start),
                        });
                    }
                }
                Ok(Expr { kind: ExprKind::Number(value), span: start })
            }
            Tok::Placeholder(text) => {
                self.advance();
                Ok(Expr { kind: ExprKind::Placeholder(text), span: start })
            }
            Tok::Sym("(") => {
                self.advance();
                let inner = self.expr(&format!("an expression after `(`{}", self.in_decl()))?;
                if !self.eat_sym(")") {
                    return Err(self.expected(&format!(
                        "`)` to match the `(` at {}:{}",
                        start.line, start.column
                    )));
                }
                Ok(inner)
            }
            _ => Err(self.expected(&format!("an expression{}", self.in_decl()))),
        }
    }

    /// Application `f(args)`, field access `.name` and the context `@ ctx`.
    fn postfix(&mut self, mut e: Expr, allow_at: bool) -> PResult<Expr> {
        loop {
            if self.at_sym("(") {
                let open = self.advance().span;
                let callee = match &e.kind {
                    ExprKind::Name(n) => format!("`{n}`"),
                    _ => "this application".to_string(),
                };
                let mut args = Vec::new();
                if !self.eat_sym(")") {
                    loop {
                        let label = match (self.tok().clone(), self.tok_at(1)) {
                            (Tok::Ident(l), Tok::Sym(":")) if !is_keyword(&l) => {
                                self.advance();
                                self.advance();
                                Some(l)
                            }
                            _ => None,
                        };
                        let value =
                            self.expr(&format!("an argument of {callee}{}", self.in_decl()))?;
                        args.push(Arg { label, value });
                        if self.eat_sym(",") {
                            continue;
                        }
                        if !self.eat_sym(")") {
                            return Err(self.expected(&format!(
                                "`,` or `)` to close the arguments of {callee} opened at {}:{}",
                                open.line, open.column
                            )));
                        }
                        break;
                    }
                }
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::Apply { function: Box::new(e), args },
                };
            } else if self.at_sym(".") && matches!(self.tok_at(1), Tok::Ident(s) if !is_keyword(s)) {
                self.advance();
                let field = self.name("a field name")?;
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::Field { target: Box::new(e), field: field.text },
                };
            } else if allow_at && self.at_sym("@") {
                self.advance();
                let ctx = self.primary_for_context()?;
                e = Expr {
                    span: Span { end: self.prev_end(), ..e.span },
                    kind: ExprKind::At { expr: Box::new(e), context: Box::new(ctx) },
                };
            } else {
                return Ok(e);
            }
        }
    }

    fn primary_for_context(&mut self) -> PResult<Expr> {
        if !matches!(self.tok(), Tok::Ident(s) if !is_keyword(s)) {
            return Err(self.expected(&format!(
                "a context after `@` (such as `previous` or `initial`){}",
                self.in_decl()
            )));
        }
        let p = self.primary()?;
        self.postfix(p, false)
    }
}

fn describe(tok: &Tok) -> String {
    match tok {
        Tok::Ident(s) => format!("`{s}`"),
        Tok::Number(n) => format!("`{n}`"),
        Tok::Placeholder(_) => "a placeholder".to_string(),
        Tok::Sym(s) => format!("`{s}`"),
        Tok::Eof => "the end of the file".to_string(),
    }
}
