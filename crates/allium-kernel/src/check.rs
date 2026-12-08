//! The type checker: `infer` and `check` for terms in a context of local binders.
//!
//! Typing rules (milestone 1):
//!
//! ```text
//!   Γ ⊢ Sort u : Sort (u+1)                                    (u closed)
//!   Γ ⊢ c : T                                                  (c : T declared)
//!   Γ ⊢ #i : Γ(i)
//!   Γ ⊢ A : Sort u    Γ, x:A ⊢ B : Sort v   ⟹  Γ ⊢ Π x:A, B : Sort (imax u v)
//!   Γ ⊢ A : Sort u    Γ, x:A ⊢ b : B        ⟹  Γ ⊢ λ x:A, b : Π x:A, B
//!   Γ ⊢ f : Π x:A, B  Γ ⊢ a : A             ⟹  Γ ⊢ f a : B[a/x]
//!   Γ ⊢ A : Sort u  Γ ⊢ v : A  Γ, x:=v:A ⊢ b : B  ⟹  Γ ⊢ let x:A:=v; b : B[v/x]
//!   Γ ⊢ t : A    A ≡ B                      ⟹  Γ ⊢ t : B
//! ```
//!
//! The Π rule is subject to [`PropRule`]. There is no cumulativity: `Sort u` is not a
//! subtype of `Sort (u+1)`, as in Lean.
//!
//! Types are values (see [`crate::value`]); a term is evaluated only after it has been
//! checked.

use crate::conv::{conv, quote, whnf};
use crate::env::{Environment, PropRule};
use crate::error::{ErrorKind, Shown};
use crate::level::Level;
use crate::name::Name;
use crate::term::{Term, TermKind};
use crate::value::{eval, Closure, Env, Lvl, Value};
use std::rc::Rc;

/// A typing context. Variables are bound either to a fresh neutral (λ, Π binders) or to a
/// value (`let`), and each has a type value.
#[derive(Clone, Debug, Default)]
pub struct Ctx {
    env: Env,
    /// Types by de Bruijn level.
    types: Vec<Value>,
    /// Binder names by de Bruijn level, for error messages.
    names: Vec<Name>,
}

impl Ctx {
    pub fn empty() -> Ctx {
        Ctx::default()
    }

    pub fn lvl(&self) -> Lvl {
        self.types.len() as Lvl
    }

    /// Extend with a variable of the given type.
    pub fn bind(&self, x: &Name, ty: Value) -> Ctx {
        let v = Value::var(self.lvl());
        self.extend(x, ty, v)
    }

    /// Extend with a `let`-bound variable.
    pub fn define(&self, x: &Name, ty: Value, value: Value) -> Ctx {
        self.extend(x, ty, value)
    }

    fn extend(&self, x: &Name, ty: Value, value: Value) -> Ctx {
        let mut types = self.types.clone();
        types.push(ty);
        let mut names = self.names.clone();
        names.push(x.clone());
        Ctx {
            env: self.env.push(value),
            types,
            names,
        }
    }

    fn show(&self, t: &Term) -> Shown {
        Shown::new(t.clone(), &self.names)
    }

    fn show_value(&self, genv: &Environment, v: &Value) -> Shown {
        self.show(&quote(genv, self.lvl(), v, false))
    }
}

pub fn infer(genv: &Environment, ctx: &Ctx, t: &Term) -> Result<Value, ErrorKind> {
    match t.kind() {
        TermKind::Var(i) => {
            let lvl = ctx.lvl();
            if *i >= lvl {
                return Err(ErrorKind::UnboundVariable {
                    index: *i,
                    depth: lvl,
                });
            }
            Ok(ctx.types[(lvl - 1 - i) as usize].clone())
        }
        TermKind::Sort(l) => {
            l.check_closed().map_err(ErrorKind::Level)?;
            Ok(Value::Sort(Level::succ(l.clone())))
        }
        TermKind::Const(name, levels) => {
            let info = genv
                .get(name)
                .ok_or_else(|| ErrorKind::UnknownConstant(name.clone()))?;
            if levels.len() != info.level_params.len() {
                return Err(ErrorKind::WrongLevelArity {
                    name: name.clone(),
                    expected: info.level_params.len(),
                    found: levels.len(),
                });
            }
            for l in levels {
                l.check_closed().map_err(ErrorKind::Level)?;
            }
            // With universe parameters, the type is instantiated with `levels` here.
            Ok(info.ty_val.clone())
        }
        TermKind::App(f, a) => {
            let f_ty = infer(genv, ctx, f)?;
            match whnf(genv, &f_ty) {
                Value::Pi(_, dom, cod) => {
                    let a_ty = infer(genv, ctx, a)?;
                    if !conv(genv, ctx.lvl(), &a_ty, &dom) {
                        return Err(ErrorKind::ArgumentMismatch {
                            app: ctx.show(t),
                            arg: ctx.show(a),
                            expected: ctx.show_value(genv, &dom),
                            found: ctx.show_value(genv, &a_ty),
                        });
                    }
                    Ok(cod.instantiate(eval(&ctx.env, a)))
                }
                // Report the type as inferred, before unfolding, so it reads as written.
                _ => Err(ErrorKind::NotAFunction {
                    app: ctx.show(t),
                    func: ctx.show(f),
                    found: ctx.show_value(genv, &f_ty),
                }),
            }
        }
        TermKind::Lam(x, ty, body) => {
            infer_sort(genv, ctx, ty)?;
            let ty_val = eval(&ctx.env, ty);
            let inner = ctx.bind(x, ty_val.clone());
            let body_ty = infer(genv, &inner, body)?;
            Ok(Value::Pi(
                x.clone(),
                Rc::new(ty_val),
                Closure {
                    env: ctx.env.clone(),
                    body: quote(genv, inner.lvl(), &body_ty, false),
                },
            ))
        }
        TermKind::Pi(x, ty, body) => {
            let u = infer_sort(genv, ctx, ty)?;
            let inner = ctx.bind(x, eval(&ctx.env, ty));
            let v = infer_sort(genv, &inner, body)?;
            Ok(Value::Sort(pi_level(genv, ctx, t, u, v)?))
        }
        TermKind::Let(x, ty, value, body) => {
            infer_sort(genv, ctx, ty)?;
            let ty_val = eval(&ctx.env, ty);
            check(genv, ctx, value, &ty_val)?;
            let inner = ctx.define(x, ty_val, eval(&ctx.env, value));
            // The let-bound variable is bound to its value in `inner.env`, so the body's type
            // never mentions it as a free variable and is valid in `ctx` as it stands.
            infer(genv, &inner, body)
        }
    }
}

/// The sort of a Π type with domain in `Sort u` and codomain in `Sort v`.
fn pi_level(
    genv: &Environment,
    ctx: &Ctx,
    t: &Term,
    u: Level,
    v: Level,
) -> Result<Level, ErrorKind> {
    let level = Level::imax(u.clone(), v.clone());
    if genv.prop_rule() == PropRule::Predicative
        && v.is_zero().map_err(ErrorKind::Level)?
        && !u.is_zero().map_err(ErrorKind::Level)?
    {
        return Err(ErrorKind::ImpredicativePi {
            pi: ctx.show(t),
            domain_level: u,
        });
    }
    level.normalise().map_err(ErrorKind::Level)
}

/// Infer the type of `t` and require it to be a sort; return the sort's level.
pub fn infer_sort(genv: &Environment, ctx: &Ctx, t: &Term) -> Result<Level, ErrorKind> {
    let ty = infer(genv, ctx, t)?;
    match whnf(genv, &ty) {
        Value::Sort(l) => Ok(l),
        _ => Err(ErrorKind::NotAType {
            term: ctx.show(t),
            found: ctx.show_value(genv, &ty),
        }),
    }
}

/// Check `t` against the type value `expected`.
pub fn check(genv: &Environment, ctx: &Ctx, t: &Term, expected: &Value) -> Result<(), ErrorKind> {
    let found = infer(genv, ctx, t)?;
    if conv(genv, ctx.lvl(), &found, expected) {
        Ok(())
    } else {
        Err(ErrorKind::TypeMismatch {
            term: ctx.show(t),
            expected: ctx.show_value(genv, expected),
            found: ctx.show_value(genv, &found),
        })
    }
}
