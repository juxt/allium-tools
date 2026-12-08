//! The global environment: checked declarations, in order.
//!
//! Every declaration is type-checked when it is added, against the declarations before it,
//! so a constant can never refer to itself or to a later constant. Axioms are recorded as
//! such, and [`Environment::axioms_of`] reports the axioms a constant rests on (Lean's
//! `#print axioms`): axioms are named, never ambient (growth check 5).

use crate::check::{self, Ctx};
use crate::conv;
use crate::error::{ErrorKind, KernelError};
use crate::name::Name;
use crate::term::Term;
use crate::value::{eval, Env, Value};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// A declaration as submitted to the kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decl {
    Axiom { name: Name, ty: Term },
    Definition { name: Name, ty: Term, value: Term },
}

impl Decl {
    pub fn name(&self) -> &Name {
        match self {
            Decl::Axiom { name, .. } | Decl::Definition { name, .. } => name,
        }
    }
}

/// What kind of constant a name denotes. Milestone 2 adds inductive types, constructors and
/// recursors here; reduction dispatches on this in [`conv::unfold`].
#[derive(Clone, Debug)]
pub enum ConstantKind {
    Axiom,
    Definition {
        value: Term,
        /// The value, evaluated once on entry.
        value_val: Value,
        /// 1 + the greatest height of any definition the value mentions (0 for none).
        /// Conversion unfolds the higher definition first, as Lean does.
        height: u32,
    },
}

#[derive(Clone, Debug)]
pub struct ConstantInfo {
    pub name: Name,
    /// Universe parameters. Always empty in milestone 1.
    pub level_params: Vec<Name>,
    pub ty: Term,
    pub ty_val: Value,
    pub kind: ConstantKind,
}

/// How Π types whose codomain is a proposition are sorted.
///
/// The Π rule is written with `imax` (`Π (x : A), B : Sort (imax u v)` for `A : Sort u`,
/// `B : Sort v`). The two rules differ only when `v = 0` and `u > 0`, that is, quantifying
/// over a non-proposition to produce a proposition.
///
/// * `Predicative` (the default) *rejects* that case. Every Π it accepts gets the same sort
///   under both rules, so switching to `Impredicative` later only makes more terms typecheck.
///   The alternative reading of "predicative" (sort the Π at `max u v`, so it lands in
///   `Type`) was not taken: with no cumulativity, a stored term relying on such a Π living
///   in `Type` would stop checking once `Prop` became impredicative, which would close a door.
/// * `Impredicative` is Lean's and Coq's rule (`imax`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum PropRule {
    #[default]
    Predicative,
    Impredicative,
}

#[derive(Debug, Default)]
pub struct Environment {
    constants: HashMap<Name, Rc<ConstantInfo>>,
    order: Vec<Name>,
    prop_rule: PropRule,
}

impl Environment {
    pub fn new() -> Environment {
        Environment::default()
    }

    pub fn with_prop_rule(prop_rule: PropRule) -> Environment {
        Environment {
            prop_rule,
            ..Environment::default()
        }
    }

    pub fn prop_rule(&self) -> PropRule {
        self.prop_rule
    }

    pub fn get(&self, name: &Name) -> Option<&Rc<ConstantInfo>> {
        self.constants.get(name)
    }

    /// Declared names, in the order they were added.
    pub fn names(&self) -> &[Name] {
        &self.order
    }

    pub fn add_axiom(&mut self, name: impl Into<Name>, ty: Term) -> Result<(), KernelError> {
        self.add(Decl::Axiom {
            name: name.into(),
            ty,
        })
    }

    pub fn add_definition(
        &mut self,
        name: impl Into<Name>,
        ty: Term,
        value: Term,
    ) -> Result<(), KernelError> {
        self.add(Decl::Definition {
            name: name.into(),
            ty,
            value,
        })
    }

    /// Check a declaration and add it. On error the environment is unchanged.
    pub fn add(&mut self, decl: Decl) -> Result<(), KernelError> {
        let name = decl.name().clone();
        let in_decl = |kind: ErrorKind| KernelError {
            decl: Some(name.clone()),
            kind,
        };
        if self.constants.contains_key(&name) {
            return Err(in_decl(ErrorKind::DuplicateDeclaration(name.clone())));
        }
        let (ty, value) = match &decl {
            Decl::Axiom { ty, .. } => (ty, None),
            Decl::Definition { ty, value, .. } => (ty, Some(value)),
        };
        let ctx = Ctx::empty();
        check::infer_sort(self, &ctx, ty).map_err(in_decl)?;
        let ty_val = eval(&Env::empty(), ty);
        let kind = match value {
            None => ConstantKind::Axiom,
            Some(value) => {
                check::check(self, &ctx, value, &ty_val).map_err(in_decl)?;
                ConstantKind::Definition {
                    value: value.clone(),
                    value_val: eval(&Env::empty(), value),
                    height: 1 + self.max_height(value),
                }
            }
        };
        let info = ConstantInfo {
            name: name.clone(),
            level_params: Vec::new(),
            ty: ty.clone(),
            ty_val,
            kind,
        };
        self.constants.insert(name.clone(), Rc::new(info));
        self.order.push(name);
        Ok(())
    }

    /// Add declarations in order, stopping at the first error.
    pub fn add_all(&mut self, decls: impl IntoIterator<Item = Decl>) -> Result<(), KernelError> {
        decls.into_iter().try_for_each(|d| self.add(d))
    }

    /// Parse a file in the textual kernel format and add its declarations in order.
    pub fn add_source(&mut self, src: &str) -> Result<(), KernelError> {
        let decls = crate::format::parse_file(src).map_err(KernelError::from)?;
        self.add_all(decls)
    }

    fn max_height(&self, t: &Term) -> u32 {
        let mut names = BTreeSet::new();
        t.constants(&mut names);
        names
            .iter()
            .filter_map(|n| match &self.constants.get(n)?.kind {
                ConstantKind::Definition { height, .. } => Some(*height),
                ConstantKind::Axiom => None,
            })
            .max()
            .unwrap_or(0)
    }

    /// The axioms a constant depends on, transitively through the types and values of the
    /// constants it mentions (including itself, if it is an axiom). Sorted by name.
    pub fn axioms_of(&self, name: &Name) -> Result<Vec<Name>, KernelError> {
        if !self.constants.contains_key(name) {
            return Err(ErrorKind::UnknownConstant(name.clone()).into());
        }
        let mut seen = BTreeSet::new();
        let mut axioms = BTreeSet::new();
        let mut stack = vec![name.clone()];
        while let Some(n) = stack.pop() {
            if !seen.insert(n.clone()) {
                continue;
            }
            // Every mentioned constant was checked to exist when its user was added.
            let info = &self.constants[&n];
            let mut mentioned = BTreeSet::new();
            info.ty.constants(&mut mentioned);
            match &info.kind {
                ConstantKind::Axiom => {
                    axioms.insert(n.clone());
                }
                ConstantKind::Definition { value, .. } => value.constants(&mut mentioned),
            }
            stack.extend(mentioned);
        }
        Ok(axioms.into_iter().collect())
    }

    // ---- Queries on closed terms -------------------------------------------------------

    /// Infer the type of a closed term. The type is returned without unfolding definitions.
    pub fn infer(&self, t: &Term) -> Result<Term, KernelError> {
        let ctx = Ctx::empty();
        let ty = check::infer(self, &ctx, t)?;
        Ok(conv::quote(self, 0, &ty, false))
    }

    /// Check a closed term against a closed type (the type is checked to be a type first).
    pub fn check(&self, t: &Term, ty: &Term) -> Result<(), KernelError> {
        let ctx = Ctx::empty();
        check::infer_sort(self, &ctx, ty)?;
        check::check(self, &ctx, t, &eval(&Env::empty(), ty))?;
        Ok(())
    }

    /// Are two closed, well-typed terms definitionally equal (β, δ, `let`)?
    pub fn is_def_eq(&self, a: &Term, b: &Term) -> Result<bool, KernelError> {
        let ctx = Ctx::empty();
        check::infer(self, &ctx, a)?;
        check::infer(self, &ctx, b)?;
        Ok(conv::conv(
            self,
            0,
            &eval(&Env::empty(), a),
            &eval(&Env::empty(), b),
        ))
    }

    /// The full normal form of a closed, well-typed term, unfolding definitions.
    pub fn normalise(&self, t: &Term) -> Result<Term, KernelError> {
        check::infer(self, &Ctx::empty(), t)?;
        Ok(conv::quote(self, 0, &eval(&Env::empty(), t), true))
    }

    /// Is the constant a definition (as opposed to an axiom)?
    pub fn is_definition(&self, name: &Name) -> bool {
        matches!(
            self.constants.get(name).map(|c| &c.kind),
            Some(ConstantKind::Definition { .. })
        )
    }
}
