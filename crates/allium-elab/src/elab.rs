//! The elaborator's state, and the world: types, dimensions, givens and settings.

use crate::core::{self, Core, Ex, E};
use crate::error::ElabError;
use allium_kernel::{Decl, InductiveDecl, InductiveType, Name, Term};
use allium_surface::ast::*;
use std::collections::{HashMap, HashSet};

/// Something the elaborator recorded instead of elaborating, or assumed, or found.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub kind: NoteKind,
    pub line: u32,
    pub column: u32,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NoteKind {
    /// A part of the spec this increment does not elaborate (watches, statistical claims).
    NotElaborated,
    /// A placeholder, or a construct the surface cannot yet say precisely.
    NotYetExpressible,
    /// Deferred to a later piece of work (`within`, `@ initial`, sums).
    Deferred,
    /// An assumption the elaborator made where the spec is silent. Reported, never silent.
    Assumed,
    /// Something about the spec the elaborator noticed while elaborating it.
    Finding,
}

impl NoteKind {
    pub fn heading(self) -> &'static str {
        match self {
            NoteKind::NotElaborated => "not elaborated",
            NoteKind::NotYetExpressible => "not yet expressible",
            NoteKind::Deferred => "deferred",
            NoteKind::Assumed => "assumed where the spec is silent",
            NoteKind::Finding => "noticed while elaborating",
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum TypeKind {
    /// An open type, an entity, a setting's choice or a sum: a declared constant.
    Const(Ex),
    /// `Count`, `Steps`, `Natural`: natural numbers.
    Number,
    /// `Boolean`: a truth value.
    Truth,
    Dim(usize),
}

/// A constructor of a sum (`answered`, `debited`), applied like a given.
#[derive(Clone, Debug)]
pub(crate) struct CtorInfo {
    pub kname: String,
    pub nfields: usize,
    /// Its fields' names, in order (`n`, `first`, `ok` of `window(n, first, ok)`): what `x.n`
    /// reads where `x` is of a sum with this one alternative (2026-12-15).
    pub fields: Vec<String>,
    /// The sum it builds, as the spec names it.
    pub sum: String,
}

#[derive(Clone, Debug)]
pub(crate) struct DimInfo {
    pub name: String,
    pub kname: String,
    /// Carried by `Integer` (`dimension Balance(ccy : Currency) of Integer`, 2026-12-13): a
    /// signed whole number of minor units, with no non-negativity to keep.
    pub int: bool,
    /// Declared with no index (`dimension Ticks of Natural` in `Clock`, a unit of its own):
    /// elaborated as a dimension indexed by a fixed number, so it is a type apart from every
    /// other dimension and from `Natural`, and written with no argument.
    pub unindexed: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct GivenInfo {
    pub kname: String,
    pub nparams: usize,
}

/// Where a refinement of a given comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Refinement {
    /// `where`: a condition across values (`key ... where every u. ...`).
    Where,
    /// `|> filter(p)`: the result type narrowed (2026-12-11).
    Filter,
    /// `entity Transfer(key : IdempotencyKey)`: business identity, unique by construction
    /// (2026-12-12): two values are the same exactly when their keys are equal.
    Identity,
}

impl Refinement {
    fn suffix(self) -> &'static str {
        match self {
            Refinement::Where => "where",
            Refinement::Filter => "filter",
            Refinement::Identity => "identity",
        }
    }
}

/// One conjunct of a `where` refinement, found by following `path` through its `and`s
/// (`false` the left side, `true` the right). An equation is usable to cast along; a `<>` shows
/// two values differ.
#[derive(Clone, Debug)]
pub(crate) struct Equation {
    pub axiom: String,
    pub path: Vec<bool>,
}

#[derive(Clone, Debug)]
pub(crate) struct SettingInfo {
    pub name: String,
    pub kty: String,
    pub alts: Vec<AltInfo>,
    pub shown: String,
}

#[derive(Clone, Debug)]
pub(crate) struct AltInfo {
    pub name: String,
    pub kname: String,
    pub payload: Vec<Ex>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StateKind {
    /// A truth value per parameter: `state seen(k : IdempotencyKey)`.
    Predicate,
    Number,
    Other,
}

#[derive(Clone, Debug)]
pub(crate) struct StateInfo {
    pub name: String,
    pub params: Vec<u32>,
    pub result: Ex,
    pub kind: StateKind,
    /// The stand-in for the projection, a local of type `State → field type`, replaced by the
    /// generated projection once the state record is declared.
    pub stub: u32,
    pub span: Span,
    /// Kept by the composition for its own working; the spec cannot name it.
    pub internal: bool,
    /// Bookkeeping state: exists for the claims, never stored.
    pub ghost: bool,
    /// Starts as the named state starts.
    pub start_from: Option<String>,
    /// The start value the declaration gives (`= opening-balance(a)`), over `params`.
    pub start: Option<Ex>,
}

/// A bound in a frame (`P before F passes B`), kept as a hidden marker state that records a
/// miss: the frame moved past the bound while P did not hold.
#[derive(Clone, Debug)]
pub(crate) struct Marker {
    /// The marker's index among the states.
    pub state: usize,
    /// Its witness: set where the frame passes the bound with the answer given (non-vacuity).
    pub met: usize,
    /// The claim's state local, and the binders the marker is indexed by.
    pub s: u32,
    pub binders: Vec<u32>,
    pub answer: Ex,
    pub frame: Ex,
    pub bound: Ex,
}

pub struct Elab<'s> {
    pub core: Core,
    pub comp: String,
    /// The settings record's own name in the component's namespace: `Settings`, or `$Settings`
    /// where the spec or a library declares a type `Settings` of its own (2026-12-19: the name is
    /// no longer reserved).
    pub settings_name: String,
    pub(crate) component: &'s Component,
    pub(crate) spec: &'s Spec,
    pub errors: Vec<ElabError>,
    pub notes: Vec<Note>,
    pub(crate) types: HashMap<String, TypeKind>,
    pub(crate) dims: Vec<DimInfo>,
    pub(crate) givens: HashMap<String, GivenInfo>,
    /// The constructors of the spec's sums, by name.
    pub(crate) ctors: HashMap<String, CtorInfo>,
    pub(crate) equations: Vec<Equation>,
    pub(crate) distinctions: Vec<Equation>,
    pub(crate) settings: Vec<SettingInfo>,
    pub(crate) alts: HashMap<String, (usize, usize)>,
    pub(crate) states: Vec<StateInfo>,
    pub(crate) state_stub: u32,
    /// The one configuration every action, step and claim is elaborated under.
    pub(crate) cfg_local: u32,
    pub(crate) stubs: HashSet<u32>,
    pub(crate) decided: HashSet<String>,
    /// Spec names to the kernel constants generated for them, for proofs to refer to.
    pub aliases: HashMap<String, String>,
    /// World declarations the claims rest on, in the spec's words.
    pub world: Vec<String>,
    pub(crate) declared: HashSet<String>,
    /// The composition this spec was flattened from, if it was.
    pub(crate) info: Option<&'s crate::compose::Composition>,
    /// Stands for the start state in `e @ initial`; replaced by `start` once declared.
    pub(crate) initial_local: u32,
    pub(crate) markers: Vec<Marker>,
    /// Per claim with a frame bound: the state that witnesses it is exercised.
    pub(crate) witnesses: HashMap<String, String>,
    pub(crate) offset_noted: bool,
    /// The definitions being expanded, innermost last (a definition may not refer to itself).
    pub(crate) def_stack: Vec<String>,
    /// Inside a `match` read as a test (`m -> match m P -> b _ -> false end`): each arm's body is
    /// a test, decided as a truth value.
    pub(crate) arm_tests: bool,
    /// Each entity's identity fields: (the entity's type, the field) to the given that reads it
    /// (`p.key`, decided 2026-12-16).
    pub(crate) identity_fields: HashMap<(String, String), String>,
    /// Each alternative two or more of the spec's sums declare, with those sums (S-7: resolved by
    /// the expected type, scoping stock-take SC-4).
    pub(crate) shared: HashMap<String, Vec<String>>,
    /// Sums over types (`type Answer(E : Type) = acknowledged(e : E) | ...`, 2026-12-19), by
    /// name: each use with its types (`Answer(Custody)`) is declared once as a sum of its own,
    /// `Answer$Custody`, its alternatives shared between the uses and read by the type expected.
    pub(crate) generics: HashMap<String, TypeDecl>,
}

/// The settings record's name: `$Settings` where the spec or a library declares a type
/// `Settings` (a name a spec cannot write), else `Settings` as before.
pub(crate) fn settings_name(spec: &Spec, component: &Component) -> String {
    use allium_surface::ast::{Item, Member};
    let declares = |m: &Member| matches!(m, Member::Type(t) if t.name.text == "Settings") || matches!(m, Member::Entity(e) if e.name.text == "Settings");
    let anywhere = spec.items.iter().any(|i| match i {
        Item::Member(m) => declares(m),
        Item::Component(c) => c.members.iter().any(declares),
        _ => false,
    }) || component.members.iter().any(declares);
    if anywhere { "$Settings".into() } else { "Settings".into() }
}

/// Names the elaborator generates inside a component's namespace.
pub(crate) const RESERVED: &[&str] = &[
    "State", "Action", "Environment", "start", "system", "relies", "fires", "happens",
];

impl<'s> Elab<'s> {
    pub fn new(core: Core, spec: &'s Spec, component: &'s Component, info: Option<&'s crate::compose::Composition>) -> Elab<'s> {
        let mut core = core;
        let settings_name = settings_name(spec, component);
        let state_stub = core.fresh_local("State", core::type0());
        let initial_local = core.fresh_local("initial", core::local(state_stub));
        let cfg_local = core.fresh_local(
            "cfg",
            core::cnst(&format!("{}.{settings_name}", component.name.text)),
        );
        Elab {
            core,
            settings_name,
            comp: component.name.text.clone(),
            component,
            spec,
            errors: Vec::new(),
            notes: Vec::new(),
            types: HashMap::new(),
            dims: Vec::new(),
            givens: HashMap::new(),
            ctors: HashMap::new(),
            equations: Vec::new(),
            distinctions: Vec::new(),
            settings: Vec::new(),
            alts: HashMap::new(),
            states: Vec::new(),
            state_stub,
            cfg_local,
            stubs: HashSet::new(),
            decided: HashSet::new(),
            aliases: HashMap::new(),
            world: Vec::new(),
            declared: HashSet::new(),
            info,
            initial_local,
            markers: Vec::new(),
            witnesses: HashMap::new(),
            offset_noted: false,
            def_stack: Vec::new(),
            arm_tests: false,
            identity_fields: HashMap::new(),
            shared: HashMap::new(),
            generics: HashMap::new(),
        }
    }

    /// The kernel name for a spec-level name.
    pub fn k(&self, name: &str) -> String {
        format!("{}.{}", self.comp, name)
    }

    pub(crate) fn note(&mut self, kind: NoteKind, span: Span, text: impl Into<String>) {
        let text = text.into();
        self.notes.push(Note {
            kind,
            line: span.line,
            column: span.column,
            text: if text.contains('$') { crate::compose::call::shown(&text) } else { text },
        });
    }

    pub(crate) fn err(&mut self, span: Span, decl: &str, msg: impl Into<String>) {
        self.errors
            .push(ElabError::at(span, Some(decl), msg.into()));
    }

    /// Register a spec name, rejecting duplicates and the elaborator's reserved names.
    pub(crate) fn claim_name(&mut self, name: &allium_surface::ast::Name, decl: &str) -> bool {
        if RESERVED.contains(&name.text.as_str()) {
            self.err(
                name.span,
                decl,
                format!(
                    "the name `{}` is used by the elaborator for now; choose another",
                    name.text
                ),
            );
            return false;
        }
        if !self.declared.insert(name.text.clone()) {
            self.err(name.span, decl, format!("`{}` is declared twice", name.text));
            return false;
        }
        true
    }

    /// Add a declaration the elaborator built. A rejection is a bug in the elaborator, not in
    /// the spec, and is reported as one.
    pub(crate) fn add_decl(&mut self, span: Span, what: &str, decl: Decl) -> bool {
        match self.core.env.add(decl) {
            Ok(()) => true,
            Err(e) => {
                self.errors.push(ElabError {
                    line: span.line,
                    column: span.column,
                    declaration: Some(what.to_string()),
                    message: "internal error: the elaborator produced something the proof checker \
                              rejected (a bug in the elaborator, not in the spec)"
                        .to_string(),
                    internal: Some(e.to_string()),
                });
                false
            }
        }
    }

    pub(crate) fn add_axiom(&mut self, span: Span, what: &str, name: &str, ty: &Ex) -> bool {
        let ty = self.core.to_kernel(ty);
        self.add_decl(
            span,
            what,
            Decl::Axiom {
                name: Name::new(name),
                ty,
            },
        )
    }

    pub(crate) fn add_def(&mut self, span: Span, what: &str, name: &str, ty: &Ex, value: &Ex) -> bool {
        let ty = self.core.to_kernel(ty);
        let value = self.core.to_kernel(value);
        self.add_decl(
            span,
            what,
            Decl::Definition {
                name: Name::new(name),
                ty,
                value,
            },
        )
    }

    // ---- The world ------------------------------------------------------------------------

    pub(crate) fn members(&self) -> &'s [Member] {
        &self.component.members
    }

    pub(crate) fn elaborate_world(&mut self) {
        self.types.insert("Count".into(), TypeKind::Number);
        self.types.insert("Steps".into(), TypeKind::Number);
        self.types.insert("Natural".into(), TypeKind::Number);
        self.types.insert("Boolean".into(), TypeKind::Truth);
        // A signed whole number (provisional; the fixture's signed amount, 2026-12-11).
        self.types.insert("Integer".into(), TypeKind::Const(core::cnst("Int")));
        // A position in a log (the library's `Offset`), not declared by any library yet.
        self.types.insert("Offset".into(), TypeKind::Number);
        let members = self.members();
        for m in members {
            match m {
                // A sum whose alternatives carry values waits for what its fields mention.
                Member::Type(t) if matches!(&t.definition, Some(TypeDef::Sum(alts)) if alts.iter().any(|a| !a.payload.is_empty())) => {}
                Member::Type(t) => self.type_decl(t),
                Member::Entity(en) => {
                    let decl = format!("entity `{}`", en.name.text);
                    if self.claim_name(&en.name, &decl) {
                        self.open_type(&en.name.text, en.span, &decl);
                        self.world.push(format!("entity {} (any number of them)", en.name.text));
                    }
                }
                _ => {}
            }
        }
        for m in members {
            if let Member::Dimension(d) = m {
                self.dimension(d);
            }
        }
        for m in members {
            if let Member::Setting(s) = m {
                self.setting_type(s);
            }
        }
        self.settings_record();
        self.identities();
        self.givens_in_order();
    }

    /// Whether an undeclared type is an error (the form of 2026-12-11, PRIN-1) rather than
    /// assumed open and reported (the earlier form).
    fn strict_types(&self) -> bool {
        self.info.is_some_and(|c| c.strict_types)
    }

    fn open_type(&mut self, name: &str, span: Span, decl: &str) {
        let k = self.k(name);
        if self.add_axiom(span, decl, &k, &core::type0()) {
            self.types.insert(name.to_string(), TypeKind::Const(core::cnst(&k)));
            self.aliases.insert(name.to_string(), k);
        }
    }

    pub(crate) fn type_decl(&mut self, t: &TypeDecl) {
        let decl = format!("type `{}`", t.name.text);
        if !self.claim_name(&t.name, &decl) {
            return;
        }
        // A sum over types: kept, and declared for each use (`Answer(Custody)`).
        if !t.params.is_empty() && t.params.iter().all(|p| p.ty.as_ref().is_some_and(|ty| ty.name.text == "Type" && ty.args.is_empty())) && matches!(t.definition, Some(TypeDef::Sum(_))) {
            self.generics.insert(t.name.text.clone(), t.clone());
            self.world.push(format!("type {}({}) (a sum over types; declared for each use)", t.name.text, t.params.iter().map(|p| p.name.text.clone()).collect::<Vec<_>>().join(", ")));
            return;
        }
        if !t.params.is_empty() {
            self.err(t.span, &decl, "an open type indexed by values (`type T(x : X)`) is not yet supported by the elaborator");
            return;
        }
        match &t.definition {
            None => {
                self.open_type(&t.name.text, t.span, &decl);
                self.world.push(format!("type {} (open: any set of values)", t.name.text));
            }
            Some(TypeDef::Placeholder(p)) => {
                self.open_type(&t.name.text, t.span, &decl);
                self.note(NoteKind::NotYetExpressible, p.span, format!("`type {} = <placeholder: {}>` is read as an open type (any set of values); every verdict rests on it", t.name.text, p.text));
                self.world.push(format!("type {} (a placeholder; open)", t.name.text));
            }
            Some(TypeDef::Sum(alts)) => self.sum_type(t, alts, &decl),
            Some(TypeDef::Alias(_)) => self.err(
                t.span,
                &decl,
                "a type defined as another type is not yet supported by the elaborator",
            ),
        }
    }

    /// `type Reply = accepted(t : Transfer) | answered(t : Transfer, a : Answer)`: an inductive
    /// type, one constructor per alternative. A field's type may mention earlier fields.
    fn sum_type(&mut self, t: &TypeDecl, alts: &[Alternative], decl: &str) {
        let k = self.k(&t.name.text);
        let mut ctors = Vec::new();
        let mut infos = Vec::new();
        for a in alts {
            if alts.iter().filter(|b| b.name.text == a.name.text).count() > 1 || self.alts.contains_key(&a.name.text) || matches!(a.name.text.as_str(), "some" | "true" | "false") {
                self.err(a.name.span, decl, format!("the alternative `{}` is declared twice", a.name.text));
                return;
            }
            let mut cx = crate::expr::Cx::new(decl);
            let mut fields = Vec::new();
            for p in &a.payload {
                let Some(ty) = &p.ty else {
                    self.err(p.name.span, decl, format!("the field `{}` of `{}` needs a type", p.name.text, a.name.text));
                    return;
                };
                let Ok(fty) = self.type_expr(&mut cx, ty) else { return };
                let id = self.core.fresh_local(&p.name.text, fty);
                cx.locals.push((p.name.text.clone(), id));
                fields.push(id);
            }
            let ty = self.core.pis(&fields, core::cnst(&k));
            if !self.all_solved(&cx, &ty, a.name.span) {
                return;
            }
            let kname = format!("{k}.{}", a.name.text);
            ctors.push((Name::new(&kname), self.core.to_kernel(&ty)));
            infos.push((a.name.text.clone(), CtorInfo { kname, nfields: fields.len(), fields: a.payload.iter().map(|p| p.name.text.clone()).collect(), sum: t.name.text.clone() }));
        }
        let ind = InductiveDecl {
            params: vec![],
            types: vec![InductiveType { name: Name::new(&k), ty: Term::type_(0), ctors }],
        };
        if !self.add_decl(t.span, decl, Decl::Inductive(ind)) {
            return;
        }
        for (n, info) in infos {
            // `none` is also the maybe's (2026-12-14, specimen 04's `type Retry = none | ...`):
            // kept apart, and read only where the value matched is of this sum (provisional).
            if n == "none" {
                let key = shared_ctor_key(&t.name.text, &n);
                self.aliases.insert(key.clone(), info.kname.clone());
                self.ctors.insert(key, info);
                self.note(NoteKind::Assumed, t.span, format!("`{}` declares `none`, which is also the maybe's: a pattern `none` matching a `{}` is this one; a value `none` is the maybe's (provisional, 2026-12-14; a question for the authority)", t.name.text, t.name.text));
                continue;
            }
            // An alternative another sum declares too (S-7): each kept under its sum, and read
            // by the type a use expects (scoping stock-take SC-4).
            if let Some(other) = self.ctors.remove(&n) {
                self.aliases.remove(&n);
                let key = shared_ctor_key(&other.sum, &n);
                self.aliases.insert(key.clone(), other.kname.clone());
                self.shared.entry(n.clone()).or_default().push(other.sum.clone());
                self.ctors.insert(key, other);
            }
            if let Some(sums) = self.shared.get_mut(&n) {
                sums.push(t.name.text.clone());
                let key = shared_ctor_key(&t.name.text, &n);
                self.aliases.insert(key.clone(), info.kname.clone());
                self.ctors.insert(key, info);
                continue;
            }
            self.aliases.insert(n.clone(), info.kname.clone());
            self.ctors.insert(n, info);
        }
        self.types.insert(t.name.text.clone(), TypeKind::Const(core::cnst(&k)));
        self.aliases.insert(t.name.text.clone(), k);
        let shown: Vec<String> = alts
            .iter()
            .map(|a| if a.payload.is_empty() { a.name.text.clone() } else { format!("{}{}", a.name.text, params_text(Some(&a.payload))) })
            .collect();
        self.world.push(format!("type {} = {}", t.name.text, shown.join(" | ")));
    }

    fn dimension(&mut self, d: &Dimension) {
        let decl = format!("dimension `{}`", d.name.text);
        if !self.claim_name(&d.name, &decl) {
            return;
        }
        if d.params.len() > 1 {
            self.err(
                d.span,
                &decl,
                "a dimension with more than one index is not yet supported by the elaborator",
            );
            return;
        }
        let unindexed = d.params.is_empty();
        let synthetic = Param { name: allium_surface::ast::Name { text: "unit".into(), span: d.span }, ty: Some(TypeExpr::named(allium_surface::ast::Name { text: "Natural".into(), span: d.span })) };
        // The carrier: `of Natural` (2026-12-11), or `decimal(n)` with a non-negativity
        // refinement: a natural number of minor units.
        let carrier = &d.carrier;
        let of_natural = d.of && carrier.name.text == "Natural" && carrier.args.is_empty() && d.where_clause.is_none();
        let of_integer = d.of && carrier.name.text == "Integer" && carrier.args.is_empty() && d.where_clause.is_none();
        if !of_natural && !of_integer && carrier.name.text != "decimal" {
            self.err(
                carrier.span,
                &decl,
                format!(
                    "the carrier `{}` is not yet supported; only `Natural`, `Integer` and `decimal(n)` are",
                    allium_surface::printer::type_expr(carrier)
                ),
            );
            return;
        }
        let non_negative = of_natural || of_integer || matches!(&d.where_clause, Some(Expr { kind: ExprKind::Binary { op: BinaryOp::Ge, right, .. }, .. })
            if matches!(&right.kind, ExprKind::Number(n) if n == "0"));
        if !non_negative {
            self.err(
                d.span,
                &decl,
                "a dimension whose values may be negative is not yet supported; add `where amount >= 0`",
            );
            return;
        }
        let p = d.params.first().unwrap_or(&synthetic);
        let Some(pty) = &p.ty else {
            self.err(p.name.span, &decl, format!("the index `{}` needs a type", p.name.text));
            return;
        };
        let mut cx = crate::expr::Cx::new(&decl);
        let Ok(pty) = self.type_expr(&mut cx, pty) else { return };
        let k = self.k(&d.name.text);
        let of = format!("{k}.of");
        let pname = Name::new(&p.name.text);
        let pty_k = self.core.to_kernel(&pty);
        let num = if of_integer { "Int" } else { "Nat" };
        let ind = InductiveDecl {
            params: vec![(pname.clone(), pty_k)],
            types: vec![InductiveType {
                name: Name::new(&k),
                ty: Term::type_(0),
                ctors: vec![(
                    Name::new(&of),
                    Term::arrow(
                        Term::constant(num, vec![]),
                        Term::app(Term::constant(k.as_str(), vec![]), Term::var(0)),
                    ),
                )],
            }],
        };
        if !self.add_decl(d.span, &decl, Decl::Inductive(ind)) {
            return;
        }
        // value, add, sub: the operations the surface's `+`, `-` and comparisons use. Over
        // `Integer`, subtraction is total.
        let src = if of_integer {
            format!(
                "(kernel-format 1)
(def {k}.value (pi ((c {pt})) (-> ({k} c) Int))
  (fun ((c {pt}) (m ({k} c))) ((const {k}.rec 1) c (fun ((_ ({k} c))) Int) (fun ((n Int)) n) m)))
(def {k}.add (pi ((c {pt})) (-> ({k} c) ({k} c) ({k} c)))
  (fun ((c {pt}) (x ({k} c)) (y ({k} c))) ({of} c (Int.add ({k}.value c x) ({k}.value c y)))))
(def {k}.sub (pi ((c {pt})) (-> ({k} c) ({k} c) ({k} c)))
  (fun ((c {pt}) (x ({k} c)) (y ({k} c))) ({of} c (Int.sub ({k}.value c x) ({k}.value c y)))))",
                pt = allium_kernel::print_term(&self.core.to_kernel(&pty), &[]),
            )
        } else {
            format!(
            "(kernel-format 1)
(def {k}.value (pi ((c {pt})) (-> ({k} c) Nat))
  (fun ((c {pt}) (m ({k} c))) ((const {k}.rec 1) c (fun ((_ ({k} c))) Nat) (fun ((n Nat)) n) m)))
(def {k}.add (pi ((c {pt})) (-> ({k} c) ({k} c) ({k} c)))
  (fun ((c {pt}) (x ({k} c)) (y ({k} c))) ({of} c (Nat.add ({k}.value c x) ({k}.value c y)))))
(def {k}.sub (pi ((c {pt}) (x ({k} c)) (y ({k} c))) (-> (Nat.le ({k}.value c y) ({k}.value c x)) ({k} c)))
  (fun ((c {pt}) (x ({k} c)) (y ({k} c)) (h (Nat.le ({k}.value c y) ({k}.value c x))))
    ({of} c (Nat.sub-covered ({k}.value c x) ({k}.value c y) h))))",
                pt = allium_kernel::print_term(&self.core.to_kernel(&pty), &[]),
            )
        };
        if let Err(e) = self.core.env.add_source(&src) {
            self.errors.push(ElabError {
                line: d.span.line,
                column: d.span.column,
                declaration: Some(decl.clone()),
                message: "internal error: the elaborator produced something the proof checker rejected"
                    .into(),
                internal: Some(e.to_string()),
            });
            return;
        }
        self.dims.push(DimInfo {
            name: d.name.text.clone(),
            kname: k.clone(),
            int: of_integer,
            unindexed,
        });
        self.types
            .insert(d.name.text.clone(), TypeKind::Dim(self.dims.len() - 1));
        self.aliases.insert(d.name.text.clone(), k);
        self.world.push(if of_integer {
            format!(
                "dimension {}({} : {}) of Integer: a whole number of minor units, which may be negative",
                d.name.text,
                p.name.text,
                allium_surface::printer::type_expr(p.ty.as_ref().unwrap()),
            )
        } else if of_natural {
            format!(
                "dimension {}({} : {}) of Natural: a whole number of minor units, never negative",
                d.name.text,
                p.name.text,
                allium_surface::printer::type_expr(p.ty.as_ref().unwrap()),
            )
        } else {
            format!(
                "dimension {}({} : {}): a natural number of minor units (decimal({}) scale not modelled), never negative",
                d.name.text,
                p.name.text,
                allium_surface::printer::type_expr(p.ty.as_ref().unwrap()),
                carrier.args.first().map(allium_surface::printer::expr).unwrap_or_default()
            )
        });
    }

    fn setting_type(&mut self, s: &Setting) {
        let decl = format!("setting `{}`", s.name.text);
        if !self.claim_name(&s.name, &decl) {
            return;
        }
        if s.alternatives.is_empty() {
            self.err(
                s.span,
                &decl,
                "a setting without a finite choice of alternatives is not yet supported",
            );
            return;
        }
        let ty_name = s.ty.name.text.clone();
        let kty = self.k(&ty_name);
        let mut alts = Vec::new();
        let mut ctors = Vec::new();
        let mut cx = crate::expr::Cx::new(&decl);
        for a in &s.alternatives {
            if self.alts.contains_key(&a.name.text) {
                self.err(
                    a.name.span,
                    &decl,
                    format!("the alternative `{}` is declared twice", a.name.text),
                );
                return;
            }
            let mut payload = Vec::new();
            for p in &a.payload {
                let Some(t) = &p.ty else {
                    self.err(p.name.span, &decl, format!("`{}` needs a type", p.name.text));
                    return;
                };
                let Ok(t) = self.type_expr(&mut cx, t) else { return };
                payload.push(t);
            }
            let kname = format!("{kty}.{}", a.name.text);
            let mut cty = Term::constant(kty.as_str(), vec![]);
            for t in payload.iter().rev() {
                cty = Term::arrow(self.core.to_kernel(t), cty);
            }
            ctors.push((Name::new(&kname), cty));
            alts.push(AltInfo {
                name: a.name.text.clone(),
                kname,
                payload,
            });
        }
        let ind = InductiveDecl {
            params: vec![],
            types: vec![InductiveType {
                name: Name::new(&kty),
                ty: Term::type_(0),
                ctors,
            }],
        };
        if !self.add_decl(s.span, &decl, Decl::Inductive(ind)) {
            return;
        }
        let idx = self.settings.len();
        for (j, a) in alts.iter().enumerate() {
            self.alts.insert(a.name.clone(), (idx, j));
            self.aliases.insert(a.name.clone(), a.kname.clone());
        }
        self.types
            .insert(ty_name.clone(), TypeKind::Const(core::cnst(&kty)));
        self.aliases.insert(ty_name.clone(), kty.clone());
        self.settings.push(SettingInfo {
            name: s.name.text.clone(),
            kty,
            alts,
            shown: s
                .alternatives
                .iter()
                .map(|a| {
                    if a.payload.is_empty() {
                        a.name.text.clone()
                    } else {
                        let ps: Vec<&str> = a.payload.iter().map(|p| p.name.text.as_str()).collect();
                        format!("{}({})", a.name.text, ps.join(", "))
                    }
                })
                .collect::<Vec<_>>()
                .join(" | "),
        });
    }

    /// One record holds every setting; the system is a function of it.
    fn settings_record(&mut self) {
        let k = self.k(&self.settings_name.clone());
        let mk = format!("{k}.mk");
        let mut cty = Term::constant(k.as_str(), vec![]);
        for s in self.settings.iter().rev() {
            cty = Term::pi(s.name.as_str(), Term::constant(s.kty.as_str(), vec![]), cty);
        }
        let ind = InductiveDecl {
            params: vec![],
            types: vec![InductiveType {
                name: Name::new(&k),
                ty: Term::type_(0),
                ctors: vec![(Name::new(&mk), cty)],
            }],
        };
        let span = self.component.span;
        if !self.add_decl(span, "the settings", Decl::Inductive(ind)) {
            return;
        }
        let n = self.settings.len();
        for i in 0..n {
            let s = self.settings[i].clone();
            let binders: Vec<String> = self
                .settings
                .iter()
                .map(|t| format!("({} {})", t.name, t.kty))
                .collect();
            let src = format!(
                "(kernel-format 1)\n(def {pn} (-> {k} {ty}) (fun ((cfg {k})) ((const {k}.rec 1) (fun ((_ {k})) {ty}) (fun ({b}) {field}) cfg)))",
                pn = self.k(&s.name),
                ty = s.kty,
                b = binders.join(" "),
                field = s.name,
            );
            let src = if n == 0 { String::new() } else { src };
            if let Err(e) = self.core.env.add_source(&src) {
                self.errors.push(ElabError {
                    line: span.line,
                    column: span.column,
                    declaration: Some(format!("setting `{}`", s.name)),
                    message: "internal error: the elaborator produced something the proof checker rejected".into(),
                    internal: Some(e.to_string()),
                });
            }
            self.aliases.insert(s.name.clone(), self.k(&s.name));
        }
        if self.settings_name == "Settings" {
            self.aliases.insert("Settings".into(), k.clone());
            self.aliases.insert("Settings.mk".into(), mk);
        }
    }

    /// Givens, and sums whose alternatives carry values, each once everything its types
    /// mention is declared.
    fn givens_in_order(&mut self) {
        let givens: Vec<&'s Given> = self
            .members()
            .iter()
            .filter_map(|m| match m {
                Member::Given(g) if g.fact.is_none() => Some(g),
                _ => None,
            })
            .collect();
        // `given decodes-big-endian : every r. ...`: a fact taken as given, once every given it
        // can mention is declared.
        let facts: Vec<&'s Given> = self
            .members()
            .iter()
            .filter_map(|m| match m {
                Member::Given(g) if g.fact.is_some() => Some(g),
                _ => None,
            })
            .collect();
        enum Item<'a> {
            Given(&'a Given),
            Sum(&'a TypeDecl),
        }
        let mut pending: Vec<(String, Item, HashSet<String>)> = Vec::new();
        for g in &givens {
            let mut deps = HashSet::new();
            for p in g.params.iter().flatten() {
                if let Some(t) = &p.ty {
                    type_mentions(t, &mut deps);
                }
            }
            type_mentions(&g.result, &mut deps);
            pending.push((g.name.text.clone(), Item::Given(g), deps));
        }
        for m in self.members() {
            if let Member::Type(t) = m {
                if let Some(TypeDef::Sum(alts)) = &t.definition {
                    if alts.iter().any(|a| !a.payload.is_empty()) {
                        let mut deps = HashSet::new();
                        for a in alts {
                            for p in &a.payload {
                                if let Some(ty) = &p.ty {
                                    type_mentions(ty, &mut deps);
                                    // The type a field names waits too, when it is a sum
                                    // declared here (`m : Answer(Custody)` waits for `Answer`).
                                    deps.insert(ty.name.text.clone());
                                }
                            }
                        }
                        pending.push((t.name.text.clone(), Item::Sum(t), deps));
                    }
                }
            }
        }
        let names: HashSet<String> = pending.iter().map(|(n, _, _)| n.clone()).collect();
        let mut done: HashSet<String> = HashSet::new();
        loop {
            let before = pending.len();
            let mut rest = Vec::new();
            for (name, item, mut deps) in pending {
                deps.remove(&name);
                if deps.iter().all(|d| !names.contains(d) || done.contains(d)) {
                    match item {
                        Item::Given(g) => self.given_signature(g),
                        Item::Sum(t) => self.type_decl(t),
                    }
                    done.insert(name);
                } else {
                    rest.push((name, item, deps));
                }
            }
            pending = rest;
            if pending.is_empty() {
                break;
            }
            if pending.len() == before {
                for (name, item, _) in &pending {
                    let (span, what) = match item {
                        Item::Given(g) => (g.span, format!("given `{name}`")),
                        Item::Sum(t) => (t.span, format!("type `{name}`")),
                    };
                    self.err(span, &what, "its type refers to itself through other declarations");
                }
                break;
            }
        }
        for g in facts {
            self.given_fact(g);
        }
        for g in givens {
            if let Some(w) = &g.where_clause {
                self.given_where(g, w, Refinement::Where);
            }
            if !g.narrowed.is_empty() {
                match crate::filters::conditions(g, self.members()) {
                    Ok(w) => self.given_where(g, &w, Refinement::Filter),
                    Err((span, m)) => self.err(span, &format!("given `{}`", g.name.text), m),
                }
            }
        }
    }

    /// `entity Transfer(key : IdempotencyKey)` (2026-12-12): `key` is a function of each
    /// transfer, and two transfers are the same exactly when their keys are equal. Uniqueness is
    /// part of the declaration (not an assumption a verdict rests on), so it is kept as the
    /// identity of the entity: `key.identity`.
    fn identities(&mut self) {
        let ents: Vec<Entity> = self.members().iter().filter_map(|m| match m { Member::Entity(e) if !e.identity.is_empty() => Some(e.clone()), _ => None }).collect();
        // A field name two entities share is read by a given of each, named for its entity
        // (`key-of-Payment`); one only one declares keeps its name, as the ledger shows it.
        let mut shared: HashMap<String, usize> = HashMap::new();
        for en in &ents {
            for id in &en.identity {
                *shared.entry(id.name.text.clone()).or_default() += 1;
            }
        }
        for en in ents {
            for id in &en.identity {
                let span = id.name.span;
                let given_name = if shared[&id.name.text] > 1 { format!("{}-of-{}", id.name.text, en.name.text) } else { id.name.text.clone() };
                self.identity_fields.insert((en.name.text.clone(), id.name.text.clone()), given_name.clone());
                let id = &Param { name: allium_surface::ast::Name { text: given_name, span }, ty: id.ty.clone() };
                let ty = TypeExpr::named(en.name.clone());
                let x = allium_surface::ast::Name { text: "$t".into(), span };
                let y = allium_surface::ast::Name { text: "$u".into(), span };
                let g = Given {
                    name: id.name.clone(),
                    params: Some(vec![Param { name: x.clone(), ty: Some(ty.clone()) }]),
                    result: id.ty.clone().unwrap(),
                    narrowed: Vec::new(),
                    where_clause: None,
                    fact: None,
                    span: en.span,
                };
                let ex = |k: ExprKind| Expr { kind: k, span };
                let call = |v: &str| ex(ExprKind::Apply { function: Box::new(ex(ExprKind::Name(id.name.text.clone()))), args: vec![Arg { label: None, value: ex(ExprKind::Name(v.into())) }] });
                let same_key = ex(ExprKind::Binary { op: BinaryOp::Eq, left: Box::new(call("$u")), right: Box::new(call("$t")) });
                let same = ex(ExprKind::Binary { op: BinaryOp::Eq, left: Box::new(ex(ExprKind::Name("$u".into()))), right: Box::new(ex(ExprKind::Name("$t".into()))) });
                let w = ex(ExprKind::Quantified {
                    quantifier: Quantifier::Every,
                    binders: vec![Param { name: y, ty: Some(ty) }],
                    body: Box::new(ex(ExprKind::Binary { op: BinaryOp::Implies, left: Box::new(same_key), right: Box::new(same) })),
                });
                self.given_signature(&g);
                self.given_where(&g, &w, Refinement::Identity);
            }
        }
    }

    fn given_signature(&mut self, g: &Given) {
        let decl = format!("given `{}`", g.name.text);
        if !self.claim_name(&g.name, &decl) {
            return;
        }
        let mut cx = crate::expr::Cx::new(&decl);
        let mut ids = Vec::new();
        for p in g.params.iter().flatten() {
            let Some(t) = &p.ty else {
                self.err(p.name.span, &decl, format!("the parameter `{}` needs a type", p.name.text));
                return;
            };
            let Ok(t) = self.type_expr(&mut cx, t) else { return };
            let id = self.core.fresh_local(&p.name.text, t);
            cx.locals.push((p.name.text.clone(), id));
            ids.push(id);
        }
        let Ok(r) = self.type_expr(&mut cx, &g.result) else { return };
        let ty = self.core.pis(&ids, r);
        let k = self.k(&g.name.text);
        if self.add_axiom(g.span, &decl, &k, &ty) {
            self.givens.insert(
                g.name.text.clone(),
                GivenInfo {
                    kname: k.clone(),
                    nparams: ids.len(),
                },
            );
            self.aliases.insert(g.name.text.clone(), k);
            self.world.push(format!(
                "given {}{} : {}",
                g.name.text,
                params_text(g.params.as_deref()),
                allium_surface::printer::type_expr(&g.result)
            ));
        }
    }

    /// A condition on a given's values, as a fact the proofs may use: `X.where` for a condition
    /// across values, `X.filter` for the conditions a filtered result type imposes on the value
    /// (2026-12-11), both checked on every instance the explorer builds.
    /// A fact taken as given: an axiom named by the given, which every verdict resting on it
    /// lists, and which `by` may name (2026-12-13, provisional).
    fn given_fact(&mut self, g: &Given) {
        let decl = if g.result.name.text == crate::compose::ASSUMPTION { format!("asserts `{}`", g.name.text) } else { format!("given `{}`", g.name.text) };
        if !self.claim_name(&g.name, &decl) {
            return;
        }
        let Some(f) = &g.fact else { return };
        if g.params.is_some() {
            self.err(g.span, &decl, "a fact taken as given has no parameters: quantify inside it (`Record |> all(r -> ...)`)");
            return;
        }
        let mut cx = crate::expr::Cx::new(&decl);
        let Ok(body) = self.prop_expr(&mut cx, f) else { return };
        if !self.all_solved(&cx, &body, f.span) {
            return;
        }
        // A named assumption of the world (`asserts name : ...` at the top level, core forms
        // Q10): `name.assumption`, which the proofs' search may use and the explorer checks on
        // every instance, as a `where` was; every verdict resting on it names it (PRIN-11).
        if g.result.name.text == crate::compose::ASSUMPTION {
            let k = self.k(&format!("{}.assumption", g.name.text));
            if self.add_axiom(f.span, &format!("asserts `{}`", g.name.text), &k, &body) {
                self.aliases.insert(g.name.text.clone(), k.clone());
                self.aliases.insert(format!("{}.assumption", g.name.text), k);
                self.world.push(format!("asserts {} : {} (assumed, not proved)", g.name.text, allium_surface::printer::expr(f)));
            }
            return;
        }
        let k = self.k(&g.name.text);
        if self.add_axiom(f.span, &decl, &k, &body) {
            self.aliases.insert(g.name.text.clone(), k);
            self.world.push(format!("given {} : {} (a fact taken as given)", g.name.text, allium_surface::printer::expr(f)));
        }
    }

    fn given_where(&mut self, g: &Given, w: &Expr, kind: Refinement) {
        let decl = format!("given `{}`", g.name.text);
        if !self.givens.contains_key(&g.name.text) {
            return;
        }
        let mut cx = crate::expr::Cx::new(&decl);
        let mut ids = Vec::new();
        for p in g.params.iter().flatten() {
            let Some(t) = &p.ty else { return };
            let Ok(t) = self.type_expr(&mut cx, t) else { return };
            let id = self.core.fresh_local(&p.name.text, t);
            cx.locals.push((p.name.text.clone(), id));
            ids.push(id);
        }
        let Ok(body) = self.prop_expr(&mut cx, w) else { return };
        if !self.all_solved(&cx, &body, w.span) {
            return;
        }
        let ty = self.core.pis(&ids, body.clone());
        let k = format!("{}.{}", self.k(&g.name.text), kind.suffix());
        if self.add_axiom(w.span, &decl, &k, &ty) {
            self.aliases
                .insert(format!("{}.{}", g.name.text, kind.suffix()), k.clone());
            self.world.push(match kind {
                Refinement::Where => format!("given {} where {}", g.name.text, allium_surface::printer::expr(w)),
                Refinement::Identity => format!(
                    "{}'s business identity is `{}` : two are the same exactly when their `{}` are equal (by construction)",
                    g.params.as_ref().and_then(|ps| ps.first()).and_then(|p| p.ty.as_ref()).map(allium_surface::printer::type_expr).unwrap_or_default(),
                    g.name.text,
                    g.name.text
                ),
                Refinement::Filter => format!(
                    "given {}{} : {} {} (built by filtering): {}",
                    g.name.text,
                    params_text(g.params.as_deref()),
                    allium_surface::printer::type_expr(&g.result),
                    g.narrowed.iter().map(|s| format!("|> {}", allium_surface::printer::expr(s))).collect::<Vec<_>>().join(" "),
                    allium_surface::printer::expr(w)
                ),
            });
            // An equation can be cast along, and a `<>` shows two values differ, also as one
            // side of an `and`.
            for (path, c) in conjuncts(&self.core.zonk(&body)) {
                let (head, args) = core::spine(&c);
                match core::const_name(&head) {
                    Some("Eq") if args.len() == 3 => {
                        self.equations.push(Equation { axiom: k.clone(), path });
                    }
                    Some("Not") if args.len() == 1 => {
                        let (h, a) = core::spine(&args[0]);
                        if core::const_name(&h) == Some("Eq") && a.len() == 3 {
                            self.distinctions.push(Equation { axiom: k.clone(), path });
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// The constructor `head` in the sum `ind` (a kernel inductive) where that sum declares a
    /// name it shares with the maybe (`none`).
    pub(crate) fn shared_ctor(&self, head: &str, ind: &str) -> Option<(String, String)> {
        self.ctors.iter().find(|(k, c)| k.as_str() == shared_ctor_key(&c.sum, head) && self.k(&c.sum) == ind).map(|(_, c)| (self.k(&c.sum), c.kname.clone()))
    }

    /// The kernel type for a type as written.
    pub(crate) fn type_expr(&mut self, cx: &mut crate::expr::Cx, t: &TypeExpr) -> Result<Ex, ()> {
        // `A -> B`: a function type (2026-12-15: a field of an accumulator, `first : Payment ->
        // Natural?`).
        if let Some(to) = &t.to {
            let dom = self.type_expr(cx, &TypeExpr { to: None, ..t.clone() })?;
            let cod = self.type_expr(cx, to)?;
            return Ok(self.core.arrow(dom, cod));
        }
        let name = &t.name.text;
        if name == "$List" {
            return self.sequence_type(cx, t);
        }
        // `Sequence(Event(Request))` (2026-12-13: a contract's parameter is what its claims talk
        // about): a sequence, read as the `$List` of a log's contents. An event is read by its
        // content; its identity is its position in the sequence it is read from (provisional,
        // 2026-12-14).
        if (name == "Sequence" || name == "Event") && t.args.len() == 1 && !self.types.contains_key(name) {
            let Some(inner) = type_of_expr(&t.args[0]) else {
                let decl = cx.decl.clone();
                self.err(t.span, &decl, format!("`{name}(...)` takes a type"));
                return Err(());
            };
            let a = self.type_expr(cx, &inner)?;
            let whole = if name == "Sequence" { core::app(core::cnst("List"), a) } else { a };
            return Ok(if t.maybe { core::app(core::cnst("Maybe"), whole) } else { whole });
        }
        // `List(T)` and `Distribution(T)` (2026-12-13, provisional), unless the spec declares
        // its own.
        if (name == "List" || name == "Distribution") && t.args.len() == 1 && !self.types.contains_key(name) {
            let Some(inner) = type_of_expr(&t.args[0]) else {
                let decl = cx.decl.clone();
                self.err(t.span, &decl, format!("`{name}(...)` takes a type"));
                return Err(());
            };
            let a = self.type_expr(cx, &inner)?;
            let whole = core::app(core::cnst(name), a);
            return Ok(if t.maybe { core::app(core::cnst("Maybe"), whole) } else { whole });
        }
        // A use of a sum over types (`Answer(Custody)`): its own sum, declared on first use.
        if let Some(g) = self.generics.get(name).cloned() {
            if t.args.len() != g.params.len() {
                let decl = cx.decl.clone();
                self.err(t.span, &decl, format!("`{name}` takes {} type(s), found {}", g.params.len(), t.args.len()));
                return Err(());
            }
            let mut shown = Vec::new();
            let mut by: Vec<(String, TypeExpr)> = Vec::new();
            for (p, a) in g.params.iter().zip(&t.args) {
                let Some(at) = type_of_expr(a) else {
                    let decl = cx.decl.clone();
                    self.err(t.span, &decl, format!("`{name}(...)` takes types"));
                    return Err(());
                };
                shown.push(allium_surface::printer::type_expr(&at).replace(['(', ')', ',', ' '], "$"));
                by.push((p.name.text.clone(), at));
            }
            let inst = format!("{name}${}", shown.join("$"));
            if !self.types.contains_key(&inst) {
                let Some(TypeDef::Sum(alts)) = &g.definition else { return Err(()) };
                let subst = |ty: &TypeExpr| -> TypeExpr {
                    match by.iter().find(|(n, _)| *n == ty.name.text) {
                        Some((_, to)) if ty.args.is_empty() => TypeExpr { maybe: ty.maybe || to.maybe, ..to.clone() },
                        _ => ty.clone(),
                    }
                };
                let alts: Vec<Alternative> = alts.iter().map(|a| Alternative { name: a.name.clone(), payload: a.payload.iter().map(|p| Param { name: p.name.clone(), ty: p.ty.as_ref().map(subst) }).collect() }).collect();
                let decl_t = TypeDecl { name: allium_surface::ast::Name { text: inst.clone(), span: g.name.span }, params: Vec::new(), definition: Some(TypeDef::Sum(alts.clone())), span: g.span };
                // Every use's alternatives are shared (read by the type expected), as two sums
                // declaring one alternative are (S-7).
                for a in &alts {
                    if let Some(info) = self.ctors.remove(&a.name.text) {
                        self.aliases.remove(&a.name.text);
                        let key = shared_ctor_key(&info.sum, &a.name.text);
                        self.aliases.insert(key.clone(), info.kname.clone());
                        self.shared.entry(a.name.text.clone()).or_default().push(info.sum.clone());
                        self.ctors.insert(key, info);
                    } else {
                        self.shared.entry(a.name.text.clone()).or_default();
                    }
                }
                let d = format!("type `{inst}`");
                self.sum_type(&decl_t, &alts, &d);
            }
            let inst_t = TypeExpr { name: allium_surface::ast::Name { text: inst, span: t.span }, args: Vec::new(), ..t.clone() };
            return self.type_expr(cx, &inst_t);
        }
        if name == "Offset" && !self.offset_noted {
            self.offset_noted = true;
            self.note(
                NoteKind::Assumed,
                t.span,
                "type `Offset` is not declared; read as a whole number from 0 (a position in a log)",
            );
        }
        let kind = match self.types.get(name) {
            Some(k) => k.clone(),
            None if self.strict_types() => {
                let decl = cx.decl.clone();
                self.err(
                    t.span,
                    &decl,
                    format!("unknown type `{name}`: declare it (`type {name}`), or import it (PRIN-1: nothing is assumed)"),
                );
                return Err(());
            }
            None if t.args.is_empty() && allium_surface::parser::is_placeholder_type(name) => {
                // A placeholder where a type goes: an opaque type (2026-12-12, for the authority).
                let decl = cx.decl.clone();
                self.open_type(name, t.span, &decl);
                self.note(NoteKind::NotYetExpressible, t.span, format!("the type `{name}` is read as an open type (any set of values, compared only for equality); every verdict rests on it"));
                self.world.push(format!("type {name} (a placeholder; open)"));
                match self.types.get(name) {
                    Some(k) => k.clone(),
                    None => return Err(()),
                }
            }
            None => {
                // Undeclared: an open type, declared here and reported.
                if t.args.is_empty() && name.chars().next().is_some_and(char::is_uppercase) {
                    let decl = cx.decl.clone();
                    self.open_type(name, t.span, &decl);
                    self.note(
                        NoteKind::Assumed,
                        t.span,
                        format!("type `{name}` is not declared; elaborated as an open type (any set of values)"),
                    );
                    self.world.push(format!("type {name} (undeclared; open)"));
                    match self.types.get(name) {
                        Some(k) => k.clone(),
                        None => return Err(()),
                    }
                } else {
                    let decl = cx.decl.clone();
                    self.err(t.span, &decl, format!("unknown type `{name}`"));
                    return Err(());
                }
            }
        };
        let arity = match kind {
            TypeKind::Dim(i) if self.dims[i].unindexed => 0,
            TypeKind::Dim(_) => 1,
            _ => 0,
        };
        if t.args.len() != arity {
            let decl = cx.decl.clone();
            self.err(
                t.span,
                &decl,
                format!("`{name}` takes {arity} argument(s), found {}", t.args.len()),
            );
            return Err(());
        }
        let ty = match kind {
            TypeKind::Const(c) => Ok(c),
            TypeKind::Number => Ok(core::cnst("Nat")),
            TypeKind::Truth => Ok(core::prop()),
            TypeKind::Dim(i) => {
                let k = self.dims[i].kname.clone();
                let dty = self.core.infer(&core::cnst(&k)).map_err(|_| ())?;
                let E::Pi(_, ity, _) = &*dty else { return Err(()) };
                let ity = ity.clone();
                let fixed;
                let arg = if self.dims[i].unindexed {
                    fixed = Expr { kind: ExprKind::Number("0".into()), span: t.span };
                    &fixed
                } else {
                    &t.args[0]
                };
                let (ix, ixty) = self.expr(cx, arg).map_err(|e| self.errors.push(e))?;
                let ix = self
                    .coerce(cx, ix, &ixty, &ity, arg.span, arg)
                    .map_err(|e| self.errors.push(e))?;
                Ok(core::app(core::cnst(&k), ix))
            }
        }?;
        if t.maybe {
            // `Boolean?`: a maybe of a truth value, `Maybe Prop` (2026-12-21).
            if matches!(&*ty, E::Sort(l) if l.is_zero().unwrap_or(false)) {
                return Ok(core::app(core::cnst("Maybe"), ty));
            }
            if core::const_name(&ty).is_none() && !matches!(&*ty, E::App(..)) {
                let decl = cx.decl.clone();
                self.err(t.span, &decl, format!("`{name}?`: a maybe of a truth value is not yet supported"));
                return Err(());
            }
            return Ok(core::app(core::cnst("Maybe"), ty));
        }
        Ok(ty)
    }

    /// Every metavariable in `e` solved, or an error naming what could not be worked out.
    pub(crate) fn all_solved(&mut self, cx: &crate::expr::Cx, e: &Ex, span: Span) -> bool {
        match self.core.has_unsolved(e) {
            None => true,
            Some(m) => {
                let what = self.core.meta_info(m).what.clone();
                self.err(span, &cx.decl, format!("cannot work out {what}"));
                false
            }
        }
    }

    pub(crate) fn decide_axiom(&mut self, sort: &Ex, span: Span, decl: &str) -> Option<Ex> {
        let sort = self.core.zonk(sort);
        // A type nothing fixes: say so, rather than blame the state.
        if let Some(m) = self.core.has_unsolved(&sort) {
            let what = self.core.meta_info(m).what.clone();
            self.err(span, decl, format!("cannot work out {what}: write it (`(x : T) -> ...`)"));
            return None;
        }
        let E::Const(n, _) = &*sort else {
            self.err(
                span,
                decl,
                "updating one value of this state needs its parameter's type to be a declared type",
            );
            return None;
        };
        let name = format!("{n}.decide");
        if !self.decided.contains(&name) {
            let x = self.core.fresh_local("x", sort.clone());
            let y = self.core.fresh_local("y", sort.clone());
            let eq = core::apps(core::cnst("Eq"), [sort.clone(), core::local(x), core::local(y)]);
            let ty = self.core.pis(&[x, y], core::app(core::cnst("Decision"), eq));
            if !self.add_axiom(span, decl, &name, &ty) {
                return None;
            }
            self.decided.insert(name.clone());
            let short = n.as_str().strip_prefix(&format!("{}.", self.comp)).unwrap_or(n.as_str());
            self.aliases.insert(format!("{short}.decide"), name.clone());
            self.world.push(format!(
                "any two values of {short} can be told apart (needed to update one of them at a time)"
            ));
        }
        Some(core::cnst(&name))
    }
}

/// A type written as an argument (`Alphanumeric`, `List(Alphanumeric)`, `DeskName?`).
pub(crate) fn type_of_expr(e: &allium_surface::ast::Expr) -> Option<TypeExpr> {
    use allium_surface::ast::ExprKind;
    match &e.kind {
        ExprKind::Name(n) => Some(TypeExpr::named(allium_surface::ast::Name { text: n.clone(), span: e.span })),
        // `T?`, read by the parser as `$Maybe(T)` (2026-12-13).
        ExprKind::Apply { function, args } if matches!(&function.kind, ExprKind::Name(n) if n == allium_surface::parser::MAYBE_TYPE) && args.len() == 1 => {
            let inner = type_of_expr(&args[0].value)?;
            (!inner.maybe).then_some(TypeExpr { maybe: true, ..inner })
        }
        ExprKind::Apply { function, args } => match &function.kind {
            ExprKind::Name(n) => Some(TypeExpr {
                name: allium_surface::ast::Name { text: n.clone(), span: function.span },
                args: args.iter().map(|a| a.value.clone()).collect(),
                labelled: Vec::new(),
                maybe: false,
                to: None,
                span: e.span,
            }),
            _ => None,
        },
        _ => None,
    }
}

/// The conjuncts of a statement, each with its path through the `and`s.
pub(crate) fn conjuncts(e: &Ex) -> Vec<(Vec<bool>, Ex)> {
    let (head, args) = core::spine(e);
    if core::const_name(&head) == Some("And") && args.len() == 2 {
        let mut out = Vec::new();
        for (side, a) in [(false, &args[0]), (true, &args[1])] {
            for (mut p, c) in conjuncts(a) {
                p.insert(0, side);
                out.push((p, c));
            }
        }
        out
    } else {
        vec![(Vec::new(), e.clone())]
    }
}

impl<'s> Elab<'s> {
    /// A `where` fact with its parameters left to unification, followed along `path`: the
    /// proof term and what it proves.
    pub(crate) fn fact(&mut self, eqn: &Equation) -> Option<(Ex, Ex)> {
        let ax = core::cnst(&eqn.axiom);
        let mut ty = self.core.infer(&ax).ok()?;
        let mut p = ax;
        while let E::Pi(y, dom, cod) = &*ty.clone() {
            let m = self.core.new_meta(dom.clone(), "an argument of a refinement");
            ty = core::instantiate(y, cod, &m);
            p = core::app(p, m);
        }
        for right in &eqn.path {
            let (head, args) = core::spine(&ty);
            if core::const_name(&head) != Some("And") || args.len() != 2 {
                return None;
            }
            let (a, b) = (args[0].clone(), args[1].clone());
            let proj = if *right { "And.right" } else { "And.left" };
            p = core::apps(core::cnst(proj), [a.clone(), b.clone(), p]);
            ty = if *right { b } else { a };
        }
        Some((p, ty))
    }

    /// Does a `where` fact show that `a` and `b` differ? The fact's given, if so.
    pub(crate) fn distinct_by_where(&mut self, a: &Ex, b: &Ex) -> Option<String> {
        for d in self.distinctions.clone() {
            for flipped in [false, true] {
                let Some((_, ty)) = self.fact(&d) else { continue };
                let (_, args) = core::spine(&ty);
                let Some(eq) = args.first() else { continue };
                let (_, sides) = core::spine(eq);
                if sides.len() != 3 {
                    continue;
                }
                let (x, y) = if flipped { (b, a) } else { (a, b) };
                let want = core::apps(core::cnst("Eq"), [sides[0].clone(), x.clone(), y.clone()]);
                if self.core.unify(eq, &want) {
                    let comp = format!("{}.", self.comp);
                    let g = d.axiom.strip_prefix(&comp).unwrap_or(&d.axiom);
                    return Some(g.to_string());
                }
            }
        }
        None
    }
}

fn type_mentions(t: &TypeExpr, out: &mut HashSet<String>) {
    for a in &t.args {
        expr_mentions(a, out);
    }
}

pub(crate) fn expr_mentions(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        ExprKind::Name(n) => {
            out.insert(n.clone());
        }
        ExprKind::Apply { function, args } => {
            expr_mentions(function, out);
            for a in args {
                expr_mentions(&a.value, out);
            }
        }
        ExprKind::Field { target, .. } => expr_mentions(target, out),
        ExprKind::At { expr, context } => {
            expr_mentions(expr, out);
            expr_mentions(context, out);
        }
        ExprKind::Not(x) => expr_mentions(x, out),
        ExprKind::Binary { left, right, .. } => {
            expr_mentions(left, out);
            expr_mentions(right, out);
        }
        ExprKind::Quantified { body, .. } => expr_mentions(body, out),
        ExprKind::Before { answer, frame, bound } => {
            expr_mentions(answer, out);
            expr_mentions(frame, out);
            expr_mentions(bound, out);
        }
        ExprKind::Choice(alts) => {
            for a in alts {
                expr_mentions(a, out);
            }
        }
        ExprKind::ArmFn { .. } | ExprKind::Match { .. } | ExprKind::Map(_) | ExprKind::Tuple(_) | ExprKind::Typed { .. } => {
            for c in e.children() {
                expr_mentions(c, out);
            }
        }
        ExprKind::Number(_) | ExprKind::Quantity { .. } | ExprKind::Placeholder(_) => {}
    }
}

pub(crate) fn params_text(params: Option<&[Param]>) -> String {
    match params {
        None => String::new(),
        Some(ps) => format!(
            "({})",
            ps.iter()
                .map(|p| match &p.ty {
                    Some(t) => format!("{} : {}", p.name.text, allium_surface::printer::type_expr(t)),
                    None => p.name.text.clone(),
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// The key of a constructor whose name is also the maybe's (`none`), declared by `sum`.
pub(crate) fn shared_ctor_key(sum: &str, ctor: &str) -> String {
    format!("{sum}::{ctor}")
}
