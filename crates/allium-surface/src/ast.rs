//! The typed syntax tree for Allium's new surface.
//!
//! Node names follow the surface's own words (`action`, `guard`, `becomes`, `withdraws`,
//! `tolerates`, ...). Every node that a later tool may want to point at carries a [`Span`].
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

/// A whole file: components, deployments and placeholders, in source order.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Spec {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Component(Component),
    Deploy(Deploy),
    Placeholder(Placeholder),
}

/// `<placeholder: text>`: something the surface cannot yet express. The text has its runs of
/// whitespace collapsed to single spaces, so line breaks inside it carry no meaning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Placeholder {
    pub text: String,
    pub span: Span,
}

/// `component Name ... end`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Component {
    pub name: Name,
    pub members: Vec<Member>,
    pub span: Span,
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
    Hazard(Hazard),
    Claim(Claim),
    Placeholder(Placeholder),
}

/// A type as written: `Account`, `decimal(2)`, `Money(ccy(from(t)))`. Arguments are
/// expressions, so a type may be indexed by a value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub name: Name,
    pub args: Vec<Expr>,
    pub span: Span,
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

/// `type Currency`, or `type Name = Type`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: Name,
    pub definition: Option<TypeExpr>,
    pub span: Span,
}

/// `dimension Money(ccy : Currency) = decimal(2) where amount >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dimension {
    pub name: Name,
    pub params: Vec<Param>,
    pub carrier: TypeExpr,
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
/// (`state seen(k : IdempotencyKey)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub name: Name,
    pub params: Option<Vec<Param>>,
    pub result: Option<TypeExpr>,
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

/// `action name(args) = when g1, g2 then e1, e2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub name: Name,
    pub params: Vec<Param>,
    /// The guard: comma-separated conditions, all of which must hold. Empty when `when` is omitted.
    pub guard: Vec<Expr>,
    pub effects: Vec<Effect>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    /// `target becomes value`.
    Becomes { target: Expr, value: Expr },
    /// A bare atom (`seen(key(t))`, "becomes true") or its negation (`not seen(k)`).
    Bare(Expr),
}

/// `hazard crash withdraws persistence(seen)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hazard {
    pub name: Name,
    pub params: Vec<Param>,
    pub withdraws: Expr,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimKind {
    Rely,
    Guarantee,
    Watch,
}

impl ClaimKind {
    pub fn keyword(self) -> &'static str {
        match self {
            ClaimKind::Rely => "rely",
            ClaimKind::Guarantee => "guarantee",
            ClaimKind::Watch => "watch",
        }
    }
}

/// `guarantee name : body` with its trailing clauses `by`, `tolerates`, `assuming`.
/// The same shape serves `rely` and `watch`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub kind: ClaimKind,
    pub name: Name,
    pub body: Expr,
    pub by: Vec<Name>,
    pub tolerates: Vec<Name>,
    pub assuming: Vec<Expr>,
    pub span: Span,
}

/// `deploy Name ... end`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Deploy {
    pub name: Name,
    pub members: Vec<DeployMember>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeployMember {
    Binding(Binding),
    Placeholder(Placeholder),
}

/// `source = Kafka(retention: 7d)`: a boundary bound to a provider.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub boundary: Name,
    pub provider: Expr,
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
    Placeholder(String),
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
    /// `P within W`: some instant of the window (also the subset operator on sets).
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
