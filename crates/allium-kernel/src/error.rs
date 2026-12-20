//! Kernel errors. Each says what was expected and what was found, prints terms in the
//! textual kernel format (with the binder names in scope), and names the declaration that
//! failed.

use crate::format::{print_term, ParseError};
use crate::level::{Level, LevelError};
use crate::name::Name;
use crate::term::Term;
use std::fmt;
use std::rc::Rc;

/// A term together with the names of the binders it sits under, so it prints with names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub term: Term,
    /// Binder names, outermost first.
    pub names: Rc<[Name]>,
}

impl Shown {
    pub fn new(term: Term, names: &[Name]) -> Shown {
        Shown {
            term,
            names: names.into(),
        }
    }
}

impl fmt::Display for Shown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&print_term(&self.term, &self.names))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    UnboundVariable {
        index: u32,
        depth: u32,
    },
    UnknownConstant(Name),
    /// The quotient needs `Eq` declared first.
    QuotientNeedsEq,
    /// Only a definition can be made opaque.
    NotOpaqueable(Name),
    DuplicateDeclaration(Name),
    WrongLevelArity {
        name: Name,
        expected: usize,
        found: usize,
    },
    Level(LevelError),
    NotAFunction {
        app: Shown,
        func: Shown,
        found: Shown,
    },
    ArgumentMismatch {
        app: Shown,
        arg: Shown,
        expected: Shown,
        found: Shown,
    },
    TypeMismatch {
        term: Shown,
        expected: Shown,
        found: Shown,
    },
    NotAType {
        term: Shown,
        found: Shown,
    },
    /// A Π from a non-proposition into `Prop`, rejected while `Prop` is predicative.
    ImpredicativePi {
        pi: Shown,
        domain_level: Level,
    },
    /// Inductive declarations need `PropRule::Impredicative` (see [`crate::PropRule`]).
    InductiveNeedsImpredicativeProp(Name),
    /// Mutual inductive declarations are not supported yet.
    MutualInductive {
        types: usize,
    },
    /// The type former's type does not end in a sort after its parameters and indices.
    InductiveNotASort {
        inductive: Name,
        found: Shown,
    },
    /// A constructor's result is not the family being declared, applied to its parameters.
    WrongConstructorTarget {
        constructor: Name,
        inductive: Name,
        found: Shown,
    },
    /// The family occurs to the left of an arrow in a constructor field (strict positivity).
    NonPositive {
        constructor: Name,
        inductive: Name,
        field: usize,
        field_ty: Shown,
    },
    /// The family occurs in a field other than as its own application to its parameters
    /// (nested occurrence, non-uniform parameters, or an occurrence inside an index).
    InvalidOccurrence {
        constructor: Name,
        inductive: Name,
        field: usize,
        field_ty: Shown,
    },
    /// A constructor field lives in a higher universe than the family it constructs.
    FieldUniverseTooHigh {
        constructor: Name,
        field: usize,
        field_ty: Shown,
        field_sort: Level,
        inductive_sort: Level,
    },
    /// A recursor that eliminates only into `Prop` was used at a higher sort.
    LargeElimination {
        recursor: Name,
        inductive: Name,
        reason: String,
    },
    /// A number literal where `Nat` is not declared as the kernel's reference `Nat`.
    LiteralWithoutNat(Term),
    Parse(ParseError),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelError {
    /// The declaration being checked, if any.
    pub decl: Option<Name>,
    pub kind: ErrorKind,
}

impl From<ErrorKind> for KernelError {
    fn from(kind: ErrorKind) -> KernelError {
        KernelError { decl: None, kind }
    }
}

impl From<ParseError> for KernelError {
    fn from(e: ParseError) -> KernelError {
        ErrorKind::Parse(e).into()
    }
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorKind::UnboundVariable { index, depth } => write!(
                f,
                "unbound variable #{index}: only {depth} binder(s) in scope"
            ),
            ErrorKind::UnknownConstant(n) => write!(f, "unknown constant `{n}`"),
            ErrorKind::QuotientNeedsEq => write!(f, "the quotient needs `Eq` (two parameters, one index, one constructor) declared first"),
            ErrorKind::NotOpaqueable(n) => write!(f, "`{n}` is not a definition, so it cannot be made opaque"),
            ErrorKind::DuplicateDeclaration(n) => {
                write!(f, "duplicate declaration: `{n}` is already declared")
            }
            ErrorKind::WrongLevelArity {
                name,
                expected,
                found,
            } => write!(
                f,
                "constant `{name}` expects {expected} universe level argument(s), found {found}"
            ),
            ErrorKind::Level(e) => write!(f, "{e}"),
            ErrorKind::NotAFunction { app, func, found } => write!(
                f,
                "application of a non-function in `{app}`: expected `{func}` to have a Π type, found type `{found}`"
            ),
            ErrorKind::ArgumentMismatch {
                app,
                arg,
                expected,
                found,
            } => write!(
                f,
                "argument type mismatch in `{app}`: argument `{arg}` was expected to have type `{expected}`, found type `{found}`"
            ),
            ErrorKind::TypeMismatch {
                term,
                expected,
                found,
            } => write!(
                f,
                "type mismatch: `{term}` was expected to have type `{expected}`, found type `{found}`"
            ),
            ErrorKind::NotAType { term, found } => write!(
                f,
                "expected a type: `{term}` should have type `Sort u` for some level, found type `{found}`"
            ),
            ErrorKind::ImpredicativePi { pi, domain_level } => write!(
                f,
                "`{pi}` quantifies over a domain in `{}` to produce a proposition; Prop is predicative in this kernel, so the domain must itself be a proposition",
                crate::format::print_term(&Term::sort(domain_level.clone()), &[])
            ),
            ErrorKind::InductiveNeedsImpredicativeProp(n) => write!(
                f,
                "inductive `{n}` cannot be declared while Prop is predicative: its recursor quantifies over a motive into Prop"
            ),
            ErrorKind::MutualInductive { types } => write!(
                f,
                "mutual inductive declarations are not supported yet: expected one type former, found {types}"
            ),
            ErrorKind::InductiveNotASort { inductive, found } => write!(
                f,
                "the type of inductive `{inductive}` must be a sort after its parameters and indices, found `{found}`"
            ),
            ErrorKind::WrongConstructorTarget {
                constructor,
                inductive,
                found,
            } => write!(
                f,
                "constructor `{constructor}` must return `{inductive}` applied to its parameters (unchanged) and indices, found `{found}`"
            ),
            ErrorKind::NonPositive {
                constructor,
                inductive,
                field,
                field_ty,
            } => write!(
                f,
                "field {field} of constructor `{constructor}` has a non-positive occurrence of `{inductive}`: `{field_ty}` (`{inductive}` may not appear to the left of an arrow)"
            ),
            ErrorKind::InvalidOccurrence {
                constructor,
                inductive,
                field,
                field_ty,
            } => write!(
                f,
                "field {field} of constructor `{constructor}` uses `{inductive}` other than as `{inductive}` applied to its parameters and indices: `{field_ty}` (nested and non-uniform occurrences are not supported)"
            ),
            ErrorKind::FieldUniverseTooHigh {
                constructor,
                field,
                field_ty,
                field_sort,
                inductive_sort,
            } => write!(
                f,
                "field {field} of constructor `{constructor}` has type `{field_ty}` in `{}`, which is larger than the family's sort `{}`",
                crate::format::print_term(&Term::sort(field_sort.clone()), &[]),
                crate::format::print_term(&Term::sort(inductive_sort.clone()), &[])
            ),
            ErrorKind::LargeElimination {
                recursor,
                inductive,
                reason,
            } => write!(
                f,
                "`{recursor}` eliminates only into Prop: `{inductive}` is a proposition that {reason}, so it cannot be eliminated into a higher sort"
            ),
            ErrorKind::LiteralWithoutNat(t) => write!(
                f,
                "the number literal `{t}` needs `Nat` declared exactly as the kernel's reference declaration (zero and successor), and it is not"
            ),
            ErrorKind::Parse(e) => write!(f, "{e}"),
        }
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.decl {
            Some(d) => write!(f, "in declaration `{d}`: {}", self.kind),
            None => write!(f, "{}", self.kind),
        }
    }
}

impl std::error::Error for KernelError {}
