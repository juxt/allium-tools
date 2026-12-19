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
#[derive(Clone, Debug, Eq, Default)]
pub struct Spec {
    pub items: Vec<Item>,
    /// The surface the file was read in, as `yyyymmdd` from its `(surface: ...)` line; 0 for
    /// the current surface. Withdrawn forms read in an older file are accepted there only.
    pub surface: u32,
}

/// Two specs are equal when their items are: the surface a file was read in is how it was read,
/// not what it says (a dated file printed and read again is the same spec).
impl PartialEq for Spec {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items
    }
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
    /// 2026-12-11), so that a component's header can refer to it. Also a promise linked to its
    /// proof (`same-key-same-answer by replies-match-store`, [`Member::Link`]).
    Member(Member),
    /// `proof replies-match-store satisfies Invariant(PaymentIntake, same-key-same-answer) ... end`
    /// (provisional, 2026-12-12): a proof is a block that satisfies a library contract, supplying
    /// the pieces the contract leaves open.
    Proof(Proof),
    /// `@[check fast: 2, thorough: 3]` before a declaration (decided 2026-12-12, spelling open): an
    /// instruction to the tool about how to check, never part of the spec's meaning. It belongs to
    /// the declaration that follows it.
    Attribute(Attribute),
}

/// `@[check fast: 2, thorough: 3]`: a tool instruction, its name and labelled arguments, and the
/// name of the declaration it is written on (the next item).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attribute {
    pub name: Name,
    pub args: Vec<Arg>,
    /// The name the following declaration declares (`Payment`, `production`).
    pub target: Name,
    pub span: Span,
}

/// `proof NAME satisfies C(args) ... end` (2026-12-12; `proof` provisional). Its blocks supply
/// what the contract leaves open; what they do not supply goes to automation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub name: Name,
    pub satisfies: TypeExpr,
    pub blocks: Vec<Supply>,
    /// Placeholders among the blocks (`<placeholder: in the cells where ...>`), read as stated
    /// and listed (2026-12-13).
    pub placeholders: Vec<Placeholder>,
    pub span: Span,
}

/// `name(params) ... end` inside a `satisfies` block (a proof or a component; 2026-12-12,
/// surface provisional): supplies a name the contract leaves open. The body is an
/// expression for a definition (`holds(s) ... end`), or a proof for a guarantee: `auto`, or
/// `match` by cases with a proof in each arm (`step(s, e) match e ... end end`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Supply {
    pub name: Name,
    pub params: Vec<Param>,
    pub body: Expr,
    pub span: Span,
}

/// `same-key-same-answer by replies-match-store` (2026-12-12): a promise linked to the proof that
/// keeps it, at the top level or in the component. Type-checked: the proof must satisfy
/// `Invariant(that component, that promise)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    pub promise: Name,
    pub proof: Name,
    pub span: Span,
}

/// `def holds(s : sys.State) : Prop` with no body, in a contract (2026-12-12; provisional): a
/// definition the contract leaves open, for whatever satisfies it to supply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    pub name: Name,
    pub params: Vec<Param>,
    pub result: ResultType,
    pub span: Span,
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
    /// `import core exclude count, filter` (scoping rule S-9, spelling provisional 2026-12-16):
    /// core names this file does not see bare. Empty for every other import.
    pub exclude: Vec<Name>,
    pub span: Span,
}

impl Import {
    /// `import core exclude ...`: about the core names, not a library.
    pub fn is_core(&self) -> bool {
        self.library.text == "core"
    }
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
    /// The arguments written after each name `extends` lists (`extends AppendLog(Entry, order)`,
    /// 2026-12-12), one list per name, empty where none are written. Read; not yet used.
    pub extends_args: Vec<Vec<Expr>>,
    /// The name each extended component is given, `extends Queue as q` (decided 2026-12-13, S-11:
    /// an extension names what it extends), one per entry of `extends`; `None` where the older
    /// form `extends Queue` gave none. With a name, the extension uses the extended component's
    /// names only through it (`q.deliver`).
    pub extends_as: Vec<Option<Name>>,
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
    /// `def ledger-balance(a : Account, s) : T = body`: a pure definition (2026-12-11; spelling
    /// provisional).
    Definition(Definition),
    Placeholder(Placeholder),
    /// `name(params) ... end`: supplies a name a contract the component satisfies leaves open (`do`
    /// withdrawn from it, 2026-12-17, question 9).
    Supply(Supply),
    /// `promise by proof`.
    Link(Link),
    /// `def name(params) : T` with no body: left open by a contract.
    Open(Open),
    /// `desk = PaymentDesk(requests: requests, ...)`: an instance of another component, inside a
    /// composition (2026-12-12).
    Instance(Instance),
}

/// `name = Component(param: arg, ...)` inside a component: the composition holds one instance of
/// `Component`, its parameters given from the composition's own (decided 2026-12-12: a
/// composition is a component made of components, providers left as parameters).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    pub name: Name,
    pub call: Expr,
    pub span: Span,
}

/// A type as written: `Account`, `decimal(2)`, `Money(ccy(from(t)))`, `source.Record`,
/// `Answer?`. Arguments are expressions, so a type may be indexed by a value. A qualified type
/// (`source.Record`, a type of what `source` is bound to) keeps its dot in `name`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub name: Name,
    /// The positional arguments: `Debit` in `Queue(Debit, capacity: 8)`. A maybe written as an
    /// argument, `Distribution(DeskName?)`, is `$Maybe(DeskName)` (2026-12-13).
    pub args: Vec<Expr>,
    /// The labelled arguments, after the positional ones: `capacity: 8, full: block` in
    /// `Queue(Debit, capacity: 8, full: block)`; `_` leaves one open (2026-12-13, provisional).
    pub labelled: Vec<(Name, Expr)>,
    /// `T?`: a maybe, `some(x)` or `none` (provisional, 2026-12-11).
    pub maybe: bool,
    /// `A -> B`: a function type, this the result `B` (2026-12-12; read in a library contract's
    /// header, `promise : sys.State -> Prop`).
    pub to: Option<Box<TypeExpr>>,
    pub span: Span,
}

impl TypeExpr {
    /// The type `name` with no arguments.
    pub fn named(name: Name) -> TypeExpr {
        let span = name.span;
        TypeExpr { name, args: Vec::new(), labelled: Vec::new(), maybe: false, to: None, span }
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
    /// `type Value(s : Slot) = <placeholder: ...>`: read as an open type (any set of values),
    /// and listed in what every verdict rests on (2026-12-12, for the authority).
    Placeholder(Placeholder),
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

/// `entity Account`, or `entity Transfer(key : IdempotencyKey)` (decided 2026-12-12; form
/// provisional): a thing with identity. Its parameters, where given, are its business identity:
/// two values are the same exactly when these are equal, so uniqueness holds by construction
/// (replacing `given key(t) : K where every u. key(u) = key(t) implies u = t`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entity {
    pub name: Name,
    pub identity: Vec<Param>,
    pub span: Span,
}

/// `given to(t : Transfer) : Account |> filter(...)`, or `given key(t : Transfer) : K where ...`.
/// `params` is `None` for a bare constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    pub name: Name,
    pub params: Option<Vec<Param>>,
    pub result: TypeExpr,
    /// The steps that narrow the result type, each the right-hand side of a `|>`
    /// (`filter(same-currency-as(from(t)))`, `filter(a -> a <> from(t))`): a type is a
    /// collection of values, so the combinators on logs apply to it (2026-12-11).
    pub narrowed: Vec<Expr>,
    /// A condition across values (`where every u. key(u) = key(t) implies u = t`).
    pub where_clause: Option<Expr>,
    /// `given decodes-big-endian : every r. ...`: a fact taken as given, in place of a result
    /// type (2026-12-13, provisional); `result` is then `Prop`.
    pub fact: Option<Expr>,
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

/// `action name(args) when g1, g2 then e1, e2`: a component's own step (internal: its own choice,
/// whenever its guard holds); or `on event(args) then e1, e2`: an input (decided 2026-12-12,
/// PRIN-10). No `=` follows the name (decided 2026-12-08): an action is a list of keyword-led
/// clauses.
///
/// An input is read into the same record: `on source.hand(r)` has the name `source.hand`, the
/// names its patterns bind as `params` (`r`), and the event as written in `on`. An input has no
/// guard (it cannot be refused): the handler decides inside with `match`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub name: Name,
    pub params: Vec<Param>,
    /// `on source.hand(r)`, `on pay(p)`, `on requests.deliver(pay(p))`: the event this handler
    /// takes, its arguments patterns over the event's content. `None` for an internal action.
    pub on: Option<Expr>,
    /// `with source.hand(me, carried-by(t))`: withdrawn 2026-12-12 in favour of `on`; read only
    /// where the parser is asked to read the older surface ([`crate::parser::reading_withdrawn_with`]).
    pub with: Option<Expr>,
    /// The guard: comma-separated conditions, all of which must hold. Empty when `when` is omitted.
    pub guard: Vec<Expr>,
    /// `None` when there is no `then`; `Some(vec![])` for `then nothing changes`.
    pub effects: Option<Vec<Effect>>,
    /// `on crash stops`, `on recover starts`, in a contract (2026-12-18, downtime: provisional
    /// spelling): what taking this input does to whether the component is ready. `None` for every
    /// other input and action.
    pub readiness: Option<Readiness>,
    pub span: Span,
}

/// What an input a contract declares does to its taker's readiness (decided 2026-12-18, R2: a
/// component between its crash and its recovery is on but not ready, and takes no steps). The
/// spelling is provisional.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Readiness {
    /// `on crash stops`: from this input on, the component takes no steps.
    Stops,
    /// `on recover starts`: the component takes steps again. With `within(clock, n)`, an
    /// opt-in bound: this input comes within `n` ticks of `clock` after the component stopped,
    /// an assumption every verdict resting on it lists.
    Starts { within: Option<Expr> },
}

impl Action {
    /// Is this an input handler (`on event(args) then ...`)?
    pub fn is_input(&self) -> bool {
        self.on.is_some()
    }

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
    /// `()` (unit, as in OCaml and Haskell; decided 2026-12-12): the effect that changes nothing.
    /// An input whose handler takes a `()` branch is reported as ignored.
    Nothing(Span),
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

/// `def name(params) : T = body`: a pure definition, not state: a value any reader can compute from
/// its arguments (`ledger-balance`). Written as types are (2026-12-11; provisional). The
/// parameters and the result type may be left out (`def quick = scope(...)`,
/// `def same-currency-as(b : Account) = a -> ccy(a) = ccy(b)`); an empty parameter list prints
/// without parentheses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    pub name: Name,
    pub params: Vec<Param>,
    pub result: ResultType,
    pub body: Expr,
    pub span: Span,
}

/// A definition's result type: a type, a placeholder for one the surface cannot yet say, or none
/// written (the tool infers it from the body).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResultType {
    Type(TypeExpr),
    Placeholder(String),
    Omitted,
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
    /// A claim made at the deployment, about the instances it binds (read so that one naming a
    /// private item can be refused).
    Claim(Claim),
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
    /// `pattern -> body`: a match arm used as a function (`answered(_, a) -> a`), as an argument
    /// of a sequence combinator (2026-12-11; spelling provisional).
    ArmFn { pattern: Box<Expr>, body: Box<Expr> },
    /// `match e` with arms `pattern -> value` on lines of their own: a value chosen by the arm
    /// whose pattern the scrutinee matches (2026-12-11; spelling provisional).
    Match { scrutinee: Box<Expr>, arms: Vec<ExprArm> },
    /// `(n, _)`: the parameters of a function of several arguments, read only before `->`
    /// (`(n, _) -> n + 1`, as `reduce`'s step; 2026-12-12, provisional).
    Tuple(Vec<Expr>),
    /// `x : T`: a parameter with its type, read only among the parameters of a function before
    /// `->` (`(a : Window, e : Event(Request)) -> ...`; 2026-12-15, provisional).
    Typed { expr: Box<Expr>, ty: Box<TypeExpr> },
    /// `{ Transfer: 1, Account: 2 }`: a map, keyed by expressions (types, in a scope's sizes;
    /// 2026-12-11).
    Map(Vec<(Expr, Expr)>),
}

/// One arm of a `match` used as an expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprArm {
    pub pattern: Expr,
    pub body: Expr,
}

impl Expr {
    /// `x |> f(a)` read as `f(a, x)` (with `self` the right-hand side `f(a)` or `f`); none
    /// where the right-hand side is not a name applied to arguments.
    pub fn piped(&self, value: &Expr) -> Option<Expr> {
        let arg = Arg { label: None, value: value.clone() };
        let kind = match &self.kind {
            ExprKind::Name(_) => ExprKind::Apply { function: Box::new(self.clone()), args: vec![arg] },
            ExprKind::Apply { function, args } if matches!(function.kind, ExprKind::Name(_)) => {
                let mut args = args.clone();
                args.push(arg);
                ExprKind::Apply { function: function.clone(), args }
            }
            _ => return None,
        };
        Some(Expr { kind, span: Span { start: value.span.start, line: value.span.line, column: value.span.column, end: self.span.end } })
    }

    /// The expressions directly inside this one, in reading order.
    pub fn children(&self) -> Vec<&Expr> {
        match &self.kind {
            ExprKind::Name(_) | ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_) => Vec::new(),
            ExprKind::Apply { function, args } => std::iter::once(&**function).chain(args.iter().map(|a| &a.value)).collect(),
            ExprKind::Field { target, .. } => vec![target],
            ExprKind::At { expr, context } => vec![expr, context],
            ExprKind::Not(x) => vec![x],
            ExprKind::Binary { left, right, .. } => vec![left, right],
            ExprKind::Quantified { body, .. } => vec![body],
            ExprKind::Before { answer, frame, bound } => vec![answer, frame, bound],
            ExprKind::Choice(xs) => xs.iter().collect(),
            ExprKind::ArmFn { pattern, body } => vec![pattern, body],
            ExprKind::Match { scrutinee, arms } => {
                std::iter::once(&**scrutinee).chain(arms.iter().flat_map(|a| [&a.pattern, &a.body])).collect()
            }
            ExprKind::Map(entries) => entries.iter().flat_map(|(k, v)| [k, v]).collect(),
            ExprKind::Tuple(xs) => xs.iter().collect(),
            ExprKind::Typed { expr, .. } => vec![expr],
        }
    }

    /// This expression with each expression directly inside it replaced by `f` of it.
    pub fn map_children(&self, f: &mut dyn FnMut(&Expr) -> Expr) -> Expr {
        let b = |f: &mut dyn FnMut(&Expr) -> Expr, x: &Expr| Box::new(f(x));
        let kind = match &self.kind {
            k @ (ExprKind::Name(_) | ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_)) => k.clone(),
            ExprKind::Apply { function, args } => ExprKind::Apply {
                function: b(f, function),
                args: args.iter().map(|a| Arg { label: a.label.clone(), value: f(&a.value) }).collect(),
            },
            ExprKind::Field { target, field } => ExprKind::Field { target: b(f, target), field: field.clone() },
            ExprKind::At { expr, context } => ExprKind::At { expr: b(f, expr), context: b(f, context) },
            ExprKind::Not(x) => ExprKind::Not(b(f, x)),
            ExprKind::Binary { op, left, right } => ExprKind::Binary { op: *op, left: b(f, left), right: b(f, right) },
            ExprKind::Quantified { quantifier, binders, body } => {
                ExprKind::Quantified { quantifier: *quantifier, binders: binders.clone(), body: b(f, body) }
            }
            ExprKind::Before { answer, frame, bound } => ExprKind::Before { answer: b(f, answer), frame: b(f, frame), bound: b(f, bound) },
            ExprKind::Choice(xs) => ExprKind::Choice(xs.iter().map(&mut *f).collect()),
            ExprKind::ArmFn { pattern, body } => ExprKind::ArmFn { pattern: b(f, pattern), body: b(f, body) },
            ExprKind::Match { scrutinee, arms } => ExprKind::Match {
                scrutinee: b(f, scrutinee),
                arms: arms.iter().map(|a| ExprArm { pattern: f(&a.pattern), body: f(&a.body) }).collect(),
            },
            ExprKind::Map(entries) => ExprKind::Map(entries.iter().map(|(k, v)| (f(k), f(v))).collect()),
            ExprKind::Tuple(xs) => ExprKind::Tuple(xs.iter().map(&mut *f).collect()),
            ExprKind::Typed { expr, ty } => ExprKind::Typed { expr: b(f, expr), ty: ty.clone() },
        };
        Expr { kind, span: self.span }
    }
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
    /// `x |> f(a)`: `f(a, x)`, the value passed on as the last argument (2026-12-11, as in F#,
    /// Elm and OCaml).
    Pipe,
    Range,
    Add,
    Sub,
    Mul,
    Div,
    /// `a ++ b`: `a` followed by every message of `b` (2026-12-12, provisional).
    Concat,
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
pub const POSTFIX_LEVEL: u8 = 11;

impl BinaryOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::Implies => "implies",
            BinaryOp::Or => "or",
            BinaryOp::And => "and",
            BinaryOp::Within => "within",
            BinaryOp::Over => "over",
            BinaryOp::Eq => "==",
            BinaryOp::NotEq => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::Pipe => "|>",
            BinaryOp::Range => "..",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Concat => "++",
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
            // Looser than arithmetic, tighter than comparison: `x |> f = y` compares `x |> f`.
            BinaryOp::Pipe => 7,
            BinaryOp::Range => 8,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Concat => 9,
            BinaryOp::Mul | BinaryOp::Div => 10,
        }
    }

    pub fn assoc(self) -> Assoc {
        match self {
            BinaryOp::Implies => Assoc::Right,
            BinaryOp::Or | BinaryOp::And => Assoc::Left,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Pipe | BinaryOp::Concat => Assoc::Left,
            _ => Assoc::None,
        }
    }
}
