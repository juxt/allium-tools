//! The typed syntax tree for Allium's new surface.
//!
//! Node names follow the surface's own words (`action`, `guard`, `becomes`, `requires`,
//! `satisfies`, ...). Every node that a later tool may want to point at carries a [`Span`].
//!
//! Spans are deliberately ignored by equality: two trees are equal when they have the same
//! structure, wherever their parts sit in the source. This is what lets the tests compare the
//! tree of a re-laid-out spec, or of the printer's output, against the original.

use std::fmt;

/// A source position: byte range plus the 1-based line and column of its start.
#[derive(Clone, Copy, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: u32,
    pub column: u32,
}

impl PartialEq for Span {
    fn eq(&self, _other: &Span) -> bool {
        true
    }
}
impl Eq for Span {}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.column)
    }
}

/// An identifier as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

/// A whole file: components, contracts, deployments, reopenings and placeholders, in source
/// order.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Spec {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// `component ... end` or `contract ... end` (see [`Component::kind`]).
    Component(Component),
    Deploy(Deploy),
    Placeholder(Placeholder),
    /// `library store` (provisional): the file is the library `store`. Its version lives in the
    /// library's manifest, not here; `library store version 1`, the earlier form, is still read.
    Library(Library),
    /// `import log refer DurableLog, Kafka-3-7-1 as Kafka` (provisional): names taken from another
    /// library. Versions never appear here; they live in the manifest and the lock file.
    Import(Import),
    /// `reopen VolatileStore version 1 ... end` (provisional): a team's own additions to a provider.
    Reopen(Reopen),
    /// A declaration of the world outside any component (`type`, `dimension`, `entity`, `given`;
    /// 2026-12-11), so that a component's header can refer to it.
    Member(Member),
}

/// `library store`, or the earlier `library store version 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    pub name: Name,
    /// The version written in the file (the earlier form), or, for a library read through a lock
    /// file, the version the lock selected, filled in by the reader.
    pub version: Option<u32>,
    pub span: Span,
}

/// `import log refer DurableLog, Kafka-3-7-1 as Kafka`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// The library, by name.
    pub library: Name,
    pub names: Vec<Referred>,
    pub span: Span,
}

/// One name an import takes: `DurableLog`, or `DurableLog as MyDurableLog`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Referred {
    /// The name as the library declares it.
    pub name: Name,
    /// The local name, when it differs.
    pub local: Option<Name>,
}

impl Referred {
    /// The name this spec uses.
    pub fn local_name(&self) -> &Name {
        self.local.as_ref().unwrap_or(&self.name)
    }
}

/// `reopen Provider version N ... end`: claims a team adds to a provider, made against the
/// provider's library version `N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reopen {
    pub provider: Name,
    pub version: u32,
    pub members: Vec<Member>,
    pub span: Span,
}

/// `<placeholder: text>`: something the surface cannot yet express. The text has its runs of
/// whitespace collapsed to single spaces, so line breaks inside it carry no meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placeholder {
    pub text: String,
    pub span: Span,
}

/// Which container: a component (behaviour) or a contract (what any provider of it guarantees).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComponentKind {
    Component,
    Contract,
}

impl ComponentKind {
    pub fn keyword(self) -> &'static str {
        match self {
            ComponentKind::Component => "component",
            ComponentKind::Contract => "contract",
        }
    }
}

/// `component Name[(header)] [satisfies Contract | extends P, K1, K2] ... end`, or
/// `contract Name[(header)] ... end`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Component {
    pub kind: ComponentKind,
    pub name: Name,
    /// The header: typed parameters, each of which may refer to earlier ones (a telescope,
    /// 2026-12-11): `component PaymentIntake(source : DurableLog, ack-point : AckPoint, ...)`.
    /// `None` for a component written without a header.
    pub params: Option<Vec<Param>>,
    /// `satisfies DurableLog`, with arguments (`satisfies AppendLog(Entry)`), or several
    /// (`satisfies DurableLog, AppendLog`; provisional, 2026-12-11).
    pub satisfies: Vec<TypeExpr>,
    /// `extends VolatileStore` (provisional, 2026-12-11): one provider plus any number of
    /// knowledge blocks, extended additively.
    pub extends: Vec<Name>,
    pub members: Vec<Member>,
    pub span: Span,
}

impl Component {
    /// The header's parameters, or none.
    pub fn header(&self) -> &[Param] {
        self.params.as_deref().unwrap_or(&[])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Member {
    Requires(Requires),
    Type(TypeDecl),
    Dimension(Dimension),
    Entity(Entity),
    Given(Given),
    State(State),
    Setting(Setting),
    Action(Action),
    Claim(Claim),
    Placeholder(Placeholder),
}

/// A type as written: `Account`, `decimal(2)`, `Money(ccy(from(t)))`, `source.Record`,
/// `Answer?`. Arguments are expressions, so a type may be indexed by a value. A qualified type
/// (`source.Record`, a type of what `source` is bound to) keeps its dot in `name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub name: Name,
    pub args: Vec<Expr>,
    /// `T?`: a maybe, `some(x)` or `none` (provisional, 2026-12-11).
    pub maybe: bool,
    pub span: Span,
}

impl TypeExpr {
    /// The type `name` with no arguments.
    pub fn named(name: Name) -> TypeExpr {
        let span = name.span;
        TypeExpr { name, args: Vec::new(), maybe: false, span }
    }
}

/// `name` or `name : Type`, in a parameter list, binder list or alternative payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: Name,
    pub ty: Option<TypeExpr>,
}

/// `requires source : MessageSource`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Requires {
    pub name: Name,
    pub contract: TypeExpr,
    pub span: Span,
}

/// `type Currency`, `type Value(s : Slot)`, `type Name = Type`, or a sum
/// `type Reply = accepted(t : Transfer) | answered(t : Transfer, a : Answer)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: Name,
    /// `type Value(s : Slot)`: an open type indexed by values.
    pub params: Vec<Param>,
    pub definition: Option<TypeDef>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDef {
    /// `type Name = Type`.
    Alias(TypeExpr),
    /// `a | b(x : X)`: a sum, each alternative with named, typed fields; a later field's type
    /// may refer to an earlier field (`debited(a : Account, m : Money(ccy(a)), t : Transfer)`).
    Sum(Vec<Alternative>),
}

/// `dimension Money(ccy : Currency) of Natural` (2026-12-11), or the earlier
/// `dimension Money(ccy : Currency) = decimal(2) where amount >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dimension {
    pub name: Name,
    pub params: Vec<Param>,
    pub carrier: TypeExpr,
    /// Written with `of` (the decided form) rather than `=`.
    pub of: bool,
    pub where_clause: Option<Expr>,
    pub span: Span,
}

/// `entity Account`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entity {
    pub name: Name,
    pub span: Span,
}

/// `given to(t : Transfer) : Account where ...`. `params` is `None` for a bare constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub name: Name,
    pub params: Option<Vec<Param>>,
    pub result: TypeExpr,
    pub where_clause: Option<Expr>,
    pub span: Span,
}

/// `state balance(a : Account) : Money(ccy(a))`; the result type is optional
/// (`state seen(k : IdempotencyKey)`). `ghost state` (provisional) marks bookkeeping state: it
/// exists for the claims, is never stored, and so is never placed and survives every restart.
///
/// The form of 2026-12-11 declares state through the store that holds it and gives its start
/// value: `state ledger.balance(a : Account) : Money(ccy(a)) = opening-balance(a)`. It is used
/// by its bare name, `balance(a)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub ghost: bool,
    /// The store parameter it is declared through: `ledger` in `state ledger.balance(...)`.
    pub store: Option<Name>,
    pub name: Name,
    pub params: Option<Vec<Param>>,
    pub result: Option<TypeExpr>,
    /// `= start`: the value every slot starts at.
    pub start: Option<Expr>,
    pub span: Span,
}

/// `setting dedup_memory : DedupMemory = forever | ttl(window : Steps)`. `alternatives` is
/// empty when the setting names its type without listing a finite choice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Setting {
    pub name: Name,
    pub ty: TypeExpr,
    pub alternatives: Vec<Alternative>,
    pub span: Span,
}

/// One alternative of a finite choice, with an optional payload: `ttl(window : Steps)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Alternative {
    pub name: Name,
    pub payload: Vec<Param>,
}

/// `action name(args) with source.hand(...) when g1, g2 then e1, e2`. No `=` follows the
/// name (decided 2026-12-08): an action is a list of keyword-led clauses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub name: Name,
    pub params: Vec<Param>,
    /// `with source.hand(me, carried-by(t))` (provisional): a provider's action this one happens
    /// together with.
    pub with: Option<Expr>,
    /// The guard: comma-separated conditions, all of which must hold. Empty when `when` is omitted.
    pub guard: Vec<Expr>,
    /// `None` when there is no `then`; `Some(vec![])` for `then nothing changes`.
    pub effects: Option<Vec<Effect>>,
    pub span: Span,
}

impl Action {
    /// The effects, or none.
    pub fn effect_list(&self) -> &[Effect] {
        self.effects.as_deref().unwrap_or(&[])
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    /// `target becomes value`.
    Becomes { target: Expr, value: Expr },
    /// `target := value` (provisional, 2026-12-11): a change of state. As in Event-B, every
    /// right-hand side of one action reads the state before the action.
    Assign { target: Expr, value: Expr },
    /// `match e` with indented arms `pattern -> effects`: the effects of the arm whose pattern
    /// the value matches. A match must cover every case.
    Match(Match),
    /// A bare atom (`seen(key(t))`, "becomes true") or its negation (`not seen(k)`).
    Bare(Expr),
    /// `every k. not held(k)`: the inner effect for every value of the binders.
    Every { binders: Vec<Param>, effect: Box<Effect> },
}

/// `match scrutinee` and its arms. Layout decides which arms belong to which match: the arms
/// of one match start at the same column, each on its own line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Match {
    pub scrutinee: Expr,
    pub arms: Vec<Arm>,
    pub span: Span,
}

/// `pattern -> e1, e2`. A pattern is a constructor, applied to names it binds
/// (`some(t)`, `answered(t, a)`), or a constructor alone (`none`, `true`, `on-take`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Expr,
    pub effects: Vec<Effect>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    Guarantee,
    /// `guarantees`, in a contract: what every provider of the contract promises.
    Guarantees,
    Watch,
    /// `asserts` (provisional, 2026-12-11), in a component that extends a provider: knowledge a
    /// team asserts about it, never proved.
    Asserts,
}

impl ClaimKind {
    pub fn keyword(self) -> &'static str {
        match self {
            ClaimKind::Guarantee => "guarantee",
            ClaimKind::Guarantees => "guarantees",
            ClaimKind::Watch => "watch",
            ClaimKind::Asserts => "asserts",
        }
    }
}

/// `guarantee name : body`, with `by`. The body is absent where a provider keeps a guarantee of
/// the contract it satisfies as the contract states it (`guarantee in-order`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub kind: ClaimKind,
    pub name: Name,
    pub body: Option<Expr>,
    pub by: Vec<Name>,
    pub span: Span,
}

/// `deploy Name ... end`, or (2026-12-11) `deploy ... end` with call-style bindings
/// (`intake = PaymentIntake(source: ..., ack-point: on-take | on-applied)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deploy {
    pub name: Option<Name>,
    pub members: Vec<DeployMember>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeployMember {
    Binding(Binding),
    Placeholder(Placeholder),
}

/// A binding: `source = Kafka-3-7-1(acks: all)`, `balance, seen = db`,
/// `db = VolatileStore | DurableStore`, `intake = process(waiting, db)`. Several names share
/// one right-hand side; alternatives after `|` are explored as the design space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub names: Vec<Name>,
    pub alternatives: Vec<Expr>,
    pub span: Span,
}

/// An expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Name(String),
    /// A numeric literal, kept as written (`0`, `2`, `0.025`).
    Number(String),
    /// A number with a unit: `2 steps`, `80ms`, `7d`.
    Quantity { value: String, unit: String },
    /// `f(a, b)`, `Kafka(retention: 7d)`.
    Apply { function: Box<Expr>, args: Vec<Arg> },
    /// `x.field`.
    Field { target: Box<Expr>, field: String },
    /// `expr @ context`, e.g. `total(balance, c) @ initial`.
    At { expr: Box<Expr>, context: Box<Expr> },
    Not(Box<Expr>),
    Binary { op: BinaryOp, left: Box<Expr>, right: Box<Expr> },
    /// `every t. P`, `some q. P`, `no v1 v2. P`.
    Quantified { quantifier: Quantifier, binders: Vec<Param>, body: Box<Expr> },
    /// `answer before frame passes bound`: a bound in a frame (PRIN-8). `answer` must hold
    /// before `frame` moves past `bound`.
    Before { answer: Box<Expr>, frame: Box<Expr>, bound: Box<Expr> },
    Placeholder(String),
    /// `a | b | c` inside a deployment's call: alternatives explored as the design space
    /// (`ack-point: on-take | on-applied`).
    Choice(Vec<Expr>),
    /// PROVISIONAL claim form over a log's contents (for the authority, 2026-12-11):
    /// `x in log`, the message `x` appears among the log's entries; `x in log before y`, it
    /// appears earlier than the first `y`.
    In { item: Box<Expr>, log: Box<Expr>, before: Option<Box<Expr>> },
    /// PROVISIONAL: `every answered(t, a) in replies. P` / `some ... in log. P`: over the log's
    /// entries that match the pattern. A name in the pattern that is not yet bound binds the
    /// entry's field; a bound name or any other expression must equal it.
    OverLog { quantifier: Quantifier, pattern: Box<Expr>, log: Box<Expr>, before: Option<Box<Expr>>, body: Box<Expr> },
    /// PROVISIONAL: `sum(m for each [distinct] debited(a, m, u) in log [before y] [where c])`:
    /// the sum of `value` over the matching entries (each distinct entry once, with `distinct`).
    Sum {
        value: Box<Expr>,
        distinct: bool,
        pattern: Box<Expr>,
        log: Box<Expr>,
        before: Option<Box<Expr>>,
        filter: Option<Box<Expr>>,
    },
}

/// A call argument, optionally labelled: `retention: 7d`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub label: Option<String>,
    pub value: Expr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quantifier {
    Every,
    Some,
    No,
}

impl Quantifier {
    pub fn keyword(self) -> &'static str {
        match self {
            Quantifier::Every => "every",
            Quantifier::Some => "some",
            Quantifier::No => "no",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    /// `P within W`: some instant of the window (also the subset operator on sets). Withdrawn
    /// as a bound in steps (PRIN-8); still read so it can be reported.
    Within,
    /// `X over W`: the samples of X in the window, or P throughout it.
    Over,
    Eq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Range,
    Add,
    Sub,
    Mul,
    Div,
}

/// How a binary operator groups with its neighbours.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    Left,
    Right,
    /// `a = b = c` is an error; the author must add parentheses.
    None,
}

/// Binding strength of prefix `not`: looser than comparison, tighter than `and`.
pub const NOT_LEVEL: u8 = 4;
/// Binding strength of `before ... passes ...` (with `within` and `over`).
pub const BEFORE_LEVEL: u8 = 5;
/// Binding strength of application, field access and `@`.
pub const POSTFIX_LEVEL: u8 = 10;

impl BinaryOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::Implies => "implies",
            BinaryOp::Or => "or",
            BinaryOp::And => "and",
            BinaryOp::Within => "within",
            BinaryOp::Over => "over",
            BinaryOp::Eq => "=",
            BinaryOp::NotEq => "<>",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::Range => "..",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
        }
    }

    /// Binding strength, loosest first (SURFACE.md "Operator precedence", with `within`/`over`
    /// placed between comparison and `not`).
    pub fn level(self) -> u8 {
        match self {
            BinaryOp::Implies => 1,
            BinaryOp::Or => 2,
            BinaryOp::And => 3,
            BinaryOp::Within | BinaryOp::Over => 5,
            BinaryOp::Eq
            | BinaryOp::NotEq
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => 6,
            BinaryOp::Range => 7,
            BinaryOp::Add | BinaryOp::Sub => 8,
            BinaryOp::Mul | BinaryOp::Div => 9,
        }
    }

    pub fn assoc(self) -> Assoc {
        match self {
            BinaryOp::Implies => Assoc::Right,
            BinaryOp::Or | BinaryOp::And => Assoc::Left,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div => Assoc::Left,
            _ => Assoc::None,
        }
    }
}
