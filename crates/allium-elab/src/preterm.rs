//! Proof terms as written by an author, before elaboration.
//!
//! The form of a hand-written proof is an open surface question (allium-rnd
//! frontier/increments/surface-questions.md, item 4). Until it is settled, proofs are written
//! in the kernel's S-expression shape with what the kernel format lacks: holes (`_`) the
//! elaborator fills, implicit arguments it inserts, binders whose types it infers, and the
//! spec's own names for what was generated from it. The elaborator turns a pre-term into a
//! complete kernel term, which the kernel then checks.
//!
//! ```text
//! pre ::= NAME | _ | Prop | Type
//!       | (fun (binder+) pre)          binder ::= NAME | (NAME pre)
//!       | (pi (binder+) pre) | (-> pre+ pre)
//!       | (@ NAME)                     ; the constant with every argument explicit
//!       | (pre pre+)                   ; application
//! ```

use crate::core::{self, ArgKind, Core, Ex, E};
use std::rc::Rc;

// ---- S-expressions ----------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum Sexp {
    Atom(String, usize),
    Str(String, usize),
    List(Vec<Sexp>, usize),
}

impl Sexp {
    pub fn line(&self) -> usize {
        match self {
            Sexp::Atom(_, l) | Sexp::Str(_, l) | Sexp::List(_, l) => *l,
        }
    }
    pub fn atom(&self) -> Option<&str> {
        match self {
            Sexp::Atom(a, _) => Some(a),
            _ => None,
        }
    }
}

pub fn read_sexps(src: &str) -> Result<Vec<Sexp>, String> {
    let chars: Vec<char> = src.chars().collect();
    let mut pos = 0;
    let mut line = 1;
    let mut out = Vec::new();
    loop {
        skip(&chars, &mut pos, &mut line);
        if pos >= chars.len() {
            return Ok(out);
        }
        out.push(read_one(&chars, &mut pos, &mut line)?);
    }
}

fn skip(chars: &[char], pos: &mut usize, line: &mut usize) {
    while *pos < chars.len() {
        let c = chars[*pos];
        if c == ';' {
            while *pos < chars.len() && chars[*pos] != '\n' {
                *pos += 1;
            }
        } else if c.is_whitespace() {
            if c == '\n' {
                *line += 1;
            }
            *pos += 1;
        } else {
            return;
        }
    }
}

fn read_one(chars: &[char], pos: &mut usize, line: &mut usize) -> Result<Sexp, String> {
    skip(chars, pos, line);
    let start = *line;
    match chars.get(*pos) {
        None => Err(format!("line {start}: unexpected end of proof file")),
        Some('(') => {
            *pos += 1;
            let mut items = Vec::new();
            loop {
                skip(chars, pos, line);
                match chars.get(*pos) {
                    None => return Err(format!("line {start}: unclosed `(`")),
                    Some(')') => {
                        *pos += 1;
                        return Ok(Sexp::List(items, start));
                    }
                    _ => items.push(read_one(chars, pos, line)?),
                }
            }
        }
        Some(')') => Err(format!("line {start}: unexpected `)`")),
        Some('"') => {
            *pos += 1;
            let mut s = String::new();
            while let Some(&c) = chars.get(*pos) {
                *pos += 1;
                if c == '"' {
                    return Ok(Sexp::Str(s, start));
                }
                if c == '\n' {
                    *line += 1;
                }
                s.push(c);
            }
            Err(format!("line {start}: unclosed string"))
        }
        Some(_) => {
            let mut s = String::new();
            while let Some(&c) = chars.get(*pos) {
                if c.is_whitespace() || c == '(' || c == ')' || c == ';' {
                    break;
                }
                s.push(c);
                *pos += 1;
            }
            Ok(Sexp::Atom(s, start))
        }
    }
}

// ---- Pre-terms ----------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum Pre {
    Name(String),
    Hole,
    Sort(Ex),
    Fun(Vec<(String, Option<Pre>)>, Box<Pre>),
    Pi(Vec<(String, Option<Pre>)>, Box<Pre>),
    Arrow(Vec<Pre>),
    Explicit(String),
    App(Box<Pre>, Vec<Pre>),
    /// An already elaborated term (used by the elaborator's own generated proofs).
    Term(Ex),
}

pub fn to_pre(s: &Sexp) -> Result<Pre, String> {
    match s {
        Sexp::Atom(a, _) => Ok(match a.as_str() {
            "_" => Pre::Hole,
            "Prop" => Pre::Sort(core::prop()),
            "Type" => Pre::Sort(core::type0()),
            _ => Pre::Name(a.clone()),
        }),
        Sexp::Str(_, l) => Err(format!("line {l}: a string is not a proof term")),
        Sexp::List(items, l) => {
            let head = items
                .first()
                .ok_or_else(|| format!("line {l}: empty `()`"))?;
            match head.atom() {
                Some("fun") | Some("pi") if items.len() == 3 => {
                    let Sexp::List(bs, _) = &items[1] else {
                        return Err(format!("line {l}: expected a list of binders"));
                    };
                    let binders = bs
                        .iter()
                        .map(|b| match b {
                            Sexp::Atom(x, _) => Ok((x.clone(), None)),
                            Sexp::List(xt, _) if xt.len() == 2 => {
                                let x = xt[0]
                                    .atom()
                                    .ok_or_else(|| format!("line {l}: binder name expected"))?;
                                Ok((x.to_string(), Some(to_pre(&xt[1])?)))
                            }
                            _ => Err(format!("line {l}: malformed binder")),
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    let body = Box::new(to_pre(&items[2])?);
                    Ok(if head.atom() == Some("fun") {
                        Pre::Fun(binders, body)
                    } else {
                        Pre::Pi(binders, body)
                    })
                }
                Some("->") if items.len() >= 3 => Ok(Pre::Arrow(
                    items[1..].iter().map(to_pre).collect::<Result<_, _>>()?,
                )),
                Some("@") if items.len() == 2 => Ok(Pre::Explicit(
                    items[1]
                        .atom()
                        .ok_or_else(|| format!("line {l}: `@` takes a name"))?
                        .to_string(),
                )),
                _ if items.len() >= 2 => Ok(Pre::App(
                    Box::new(to_pre(head)?),
                    items[1..].iter().map(to_pre).collect::<Result<_, _>>()?,
                )),
                _ => to_pre(head),
            }
        }
    }
}

// ---- Elaboration ----------------------------------------------------------------------------

/// Names in scope while elaborating a pre-term: binders, then generated aliases, then globals.
pub struct Scope<'a> {
    pub locals: Vec<(String, u32)>,
    /// Resolves a spec name to the constant generated for it (`seen` → `PaymentIntake.seen`).
    pub alias: &'a dyn Fn(&str) -> Option<String>,
}

/// Elaborating proofs as written against the core: an extension of [`Core`], which lives in the
/// proof engine's crate (`allium-prover`).
pub trait Elaborate {
    fn elab_type(&mut self, scope: &mut Scope, p: &Pre) -> Result<Ex, String>;
    fn elab_infer(&mut self, scope: &mut Scope, p: &Pre) -> Result<(Ex, Ex), String>;
    fn elab_check(&mut self, scope: &mut Scope, p: &Pre, expected: &Ex) -> Result<Ex, String>;
}

/// The steps [`Elaborate`] is made of.
trait Steps {
    fn resolve(&mut self, scope: &Scope, x: &str) -> Result<(Ex, Option<Vec<ArgKind>>), String>;
    fn elab_app(
        &mut self,
        scope: &mut Scope,
        p: &Pre,
        expected: Option<&Ex>,
    ) -> Result<(Ex, Ex), String>;
}

impl Elaborate for Core {
    fn elab_type(&mut self, scope: &mut Scope, p: &Pre) -> Result<Ex, String> {
        let (t, ty) = self.elab_infer(scope, p)?;
        match &*self.whnf(&ty) {
            E::Sort(_) => Ok(t),
            _ => Err("expected a type".to_string()),
        }
    }

    fn elab_infer(&mut self, scope: &mut Scope, p: &Pre) -> Result<(Ex, Ex), String> {
        match p {
            Pre::Hole => {
                let ty = self.new_meta(core::type0(), "the type of a hole");
                let m = self.new_meta(ty.clone(), "a hole");
                Ok((m, ty))
            }
            Pre::Term(t) => Ok((t.clone(), self.infer(t)?)),
            Pre::Sort(s) => Ok((s.clone(), self.infer(s)?)),
            Pre::Name(_) | Pre::App(..) | Pre::Explicit(_) => self.elab_app(scope, p, None),
            Pre::Fun(binders, body) => {
                let mark = scope.locals.len();
                let mut ids = Vec::new();
                for (x, ty) in binders {
                    let ty = match ty {
                        Some(t) => self.elab_type(scope, t)?,
                        None => return Err(format!("cannot work out the type of `{x}`")),
                    };
                    let id = self.fresh_local(x, ty);
                    scope.locals.push((x.clone(), id));
                    ids.push(id);
                }
                let r = self.elab_infer(scope, body);
                scope.locals.truncate(mark);
                let (b, bt) = r?;
                Ok((self.lams(&ids, b), self.pis(&ids, bt)))
            }
            Pre::Pi(binders, body) => {
                let mark = scope.locals.len();
                let mut ids = Vec::new();
                for (x, ty) in binders {
                    let ty = match ty {
                        Some(t) => self.elab_type(scope, t)?,
                        None => return Err(format!("cannot work out the type of `{x}`")),
                    };
                    let id = self.fresh_local(x, ty);
                    scope.locals.push((x.clone(), id));
                    ids.push(id);
                }
                let r = self.elab_type(scope, body);
                scope.locals.truncate(mark);
                let t = self.pis(&ids, r?);
                let ty = self.infer(&t)?;
                Ok((t, ty))
            }
            Pre::Arrow(parts) => {
                let mut tys = Vec::new();
                for part in parts {
                    tys.push(self.elab_type(scope, part)?);
                }
                let mut t = tys.pop().unwrap();
                while let Some(a) = tys.pop() {
                    t = self.arrow(a, t);
                }
                let ty = self.infer(&t)?;
                Ok((t, ty))
            }
        }
    }

    fn elab_check(&mut self, scope: &mut Scope, p: &Pre, expected: &Ex) -> Result<Ex, String> {
        match p {
            Pre::Hole => Ok(self.new_meta(expected.clone(), "a hole")),
            Pre::Fun(binders, body) => {
                let mark = scope.locals.len();
                let mut ids = Vec::new();
                let mut goal = expected.clone();
                let mut result = Ok(());
                for (x, ann) in binders {
                    let w = self.whnf(&goal);
                    let E::Pi(y, dom, cod) = &*w else {
                        result = Err(format!(
                            "`fun` binds `{x}`, but the goal is not a function or a statement for every value"
                        ));
                        break;
                    };
                    if let Some(a) = ann {
                        let t = self.elab_type(scope, a)?;
                        if !self.unify(&t, dom) {
                            result = Err(format!("the binder `{x}` has the wrong type"));
                            break;
                        }
                    }
                    let id = self.fresh_local(x, dom.clone());
                    goal = core::instantiate(y, cod, &core::local(id));
                    scope.locals.push((x.clone(), id));
                    ids.push(id);
                }
                let r = result.and_then(|_| self.elab_check(scope, body, &goal));
                scope.locals.truncate(mark);
                Ok(self.lams(&ids, r?))
            }
            Pre::Name(_) | Pre::App(..) | Pre::Explicit(_) => {
                let (t, _) = self.elab_app(scope, p, Some(expected))?;
                Ok(t)
            }
            _ => {
                let (t, ty) = self.elab_infer(scope, p)?;
                if self.unify(&ty, expected) {
                    Ok(t)
                } else {
                    Err("a term does not have the type its position needs".to_string())
                }
            }
        }
    }
}

impl Steps for Core {
    fn resolve(&mut self, scope: &Scope, x: &str) -> Result<(Ex, Option<Vec<ArgKind>>), String> {
        if let Some((_, id)) = scope.locals.iter().rev().find(|(n, _)| n == x) {
            return Ok((core::local(*id), None));
        }
        let global = (scope.alias)(x).unwrap_or_else(|| x.to_string());
        let name = allium_kernel::Name::new(&global);
        if self.env.get(&name).is_none() {
            return Err(format!("unknown name `{x}`"));
        }
        let mask = self.implicits.get(&name).cloned();
        Ok((Rc::new(E::Const(name, vec![])), mask))
    }

    /// Application, with implicit arguments inserted and the expected type propagated into the
    /// arguments before they are elaborated.
    fn elab_app(
        &mut self,
        scope: &mut Scope,
        p: &Pre,
        expected: Option<&Ex>,
    ) -> Result<(Ex, Ex), String> {
        let (head, args): (&Pre, &[Pre]) = match p {
            Pre::App(h, a) => (h, a),
            _ => (p, &[]),
        };
        let (f, mask) = match head {
            Pre::Name(x) => self.resolve(scope, x)?,
            Pre::Explicit(x) => (self.resolve(scope, x)?.0, None),
            other => {
                let (f, _) = self.elab_infer(scope, other)?;
                (f, None)
            }
        };
        let head_name = match head {
            Pre::Name(x) | Pre::Explicit(x) => x.clone(),
            _ => "a function".to_string(),
        };
        let mask = mask.unwrap_or_default();
        let mut ty = self.infer(&f)?;
        // Arguments are taken in chunks: a chunk ends where the type stops being a function
        // until its arguments are known (`(And.right h x)`: the result of `And.right h` is a
        // function only once `h` has fixed it).
        let mut slots: Vec<(Ex, Ex, ArgKind)> = Vec::new();
        let mut next = 0;
        loop {
            let chunk_start = slots.len();
            let mut explicit = 0;
            loop {
                let kind = mask.get(slots.len()).copied().unwrap_or(ArgKind::Explicit);
                if kind == ArgKind::Explicit && next + explicit == args.len() {
                    break;
                }
                let w = self.whnf(&ty);
                let E::Pi(x, dom, cod) = &*w else { break };
                let m = self.new_meta(dom.clone(), &format!("an argument of `{head_name}`"));
                ty = core::instantiate(x, cod, &m);
                slots.push((m, dom.clone(), kind));
                if kind == ArgKind::Explicit {
                    explicit += 1;
                }
            }
            let last = next + explicit == args.len();
            if explicit == 0 && !last {
                return Err(format!("`{head_name}` is given too many arguments"));
            }
            let has_motive = slots
                .iter()
                .any(|s| matches!(s.2, ArgKind::Motive { .. }));
            // The result must fit where it is used: known before the arguments are elaborated.
            if let (Some(exp), true, false) = (expected, last, has_motive) {
                self.unify(&ty, exp);
            }
            for i in chunk_start..slots.len() {
                let (m, dom, kind) = slots[i].clone();
                if kind != ArgKind::Explicit {
                    continue;
                }
                let arg = &args[next];
                next += 1;
                let dom = self.zonk(&dom);
                let a = self.elab_check(scope, arg, &dom)?;
                if !self.unify(&m, &a) {
                    return Err(format!("an argument of `{head_name}` does not fit"));
                }
                // A motive whose argument is now known: abstract that argument from the goal.
                for j in 0..slots.len() {
                    let ArgKind::Motive { abstracts } = slots[j].2 else { continue };
                    let mj = slots[j].0.clone();
                    let target = self.zonk(&slots[abstracts].0);
                    if self.has_unsolved(&mj).is_none() || self.has_unsolved(&target).is_some() {
                        continue;
                    }
                    let Some(exp) = expected else {
                        return Err(format!("`{head_name}` needs to know the statement it proves"));
                    };
                    let goal = self.normalise(exp);
                    let target = self.normalise(&target);
                    let dom_j = self.zonk(&slots[j].1);
                    let E::Pi(_, arg_ty, _) = &*self.whnf(&dom_j) else {
                        return Err("malformed motive".to_string());
                    };
                    let x = self.fresh_local("_", arg_ty.clone());
                    let body = self.abstract_term(&goal, &target, x);
                    let motive = self.lam(x, body);
                    if !self.unify(&mj, &motive) {
                        return Err(format!("`{head_name}` cannot be used on this goal"));
                    }
                }
            }
            if last {
                break;
            }
            ty = self.zonk(&ty);
        }
        let t = core::apps(f, slots.iter().map(|s| s.0.clone()));
        if let Some(exp) = expected {
            if !self.unify(&ty, exp) {
                return Err(format!(
                    "`{head_name}` proves something other than what is needed here"
                ));
            }
        }
        Ok((t, ty))
    }
}
