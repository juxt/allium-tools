//! A second re-check path (allium-rnd night plan item 25, after Rattle): checked declarations
//! exported as a Lean 4 file, so Lean's kernel can check them again without Allium's elaborator or
//! kernel. Every declaration is declared again under `Allium.` (`Allium.Eq`, `Allium.List`), so no
//! name means one thing to Allium and another to Lean's library, except the kernel's reference
//! declarations of numbers (`Nat`, its constructors and recursor, `Nat.add`, `Nat.mul`, `Nat.pred`,
//! `Nat.sub`, `True`, `False`), which are Lean's own by construction (`crate::nat`) and are read as
//! Lean's, so that number literals are Lean's literals and compute as Allium's do. Inductive
//! families are written as `inductive` declarations and Lean generates their recursors, which
//! must agree with Allium's (the same arguments in the same order: parameters, motive, minor
//! premises, indices, major premise), or the re-check fails.
//!
//! Every application is written with `@` and every argument explicit, so Lean infers nothing:
//! what Lean checks is the term Allium checked.

use crate::env::{ConstantKind, Environment};
use crate::level::Level;
use crate::name::Name;
use crate::term::{Term, TermKind};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Lean's keywords and other words that cannot be a bare name component.
const RESERVED: &[&str] = &[
    "fun", "let", "in", "have", "show", "from", "do", "then", "else", "if", "match", "with", "end", "at", "by", "def", "theorem",
    "axiom", "inductive", "structure", "class", "instance", "where", "namespace", "section", "open", "import", "prelude",
    "variable", "universe", "Type", "Sort", "Prop", "forall", "exists", "λ", "Π", "deriving", "mutual", "abbrev", "example",
    "noncomputable", "partial", "unsafe", "private", "protected", "set_option", "attribute", "local", "macro", "syntax",
    "notation", "infix", "infixl", "infixr", "postfix", "prefix", "for", "unless", "return", "try", "catch", "finally", "mut",
    "break", "continue", "nat_lit", "true", "false",
];

/// The reference declarations Lean has under the same names and meanings ([`crate::nat`]).
const LEANS_OWN: &[&str] = &["Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Nat.add", "Nat.mul", "Nat.pred", "Nat.sub", "True", "True.intro", "True.rec", "False", "False.rec"];

/// Is this constant Lean's own: one of the reference declarations, recognised as such (a
/// constructor or recursor through its inductive)?
fn leans_own(env: &Environment, n: &Name) -> bool {
    if !LEANS_OWN.contains(&n.as_str()) {
        return false;
    }
    let owner = n.as_str().split('.').next().unwrap_or("");
    env.is_recognised(n) || env.is_recognised(&Name::new(owner))
}

/// A name as Lean reads it: each dot-separated part bare where it is an ordinary identifier,
/// else in `«»`, so `Eq.refl` stays `Eq.refl` (Lean's recursor naming depends on it) and
/// `PaymentIntake.receive [none].after` becomes `PaymentIntake.«receive [none]».after`.
pub fn lean_name(n: &Name) -> String {
    n.as_str().split('.').map(lean_part).collect::<Vec<_>>().join(".")
}

fn lean_part(p: &str) -> String {
    let plain = !p.is_empty()
        && p.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && p.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        && !RESERVED.contains(&p);
    if plain {
        p.to_string()
    } else {
        format!("«{p}»")
    }
}

fn level(l: &Level) -> Result<String, String> {
    l.eval().map(|n| n.to_string()).map_err(|e| e.to_string())
}

fn sort(l: &Level) -> Result<String, String> {
    let n = l.eval().map_err(|e| e.to_string())?;
    Ok(if n == 0 { "Prop".to_string() } else { format!("Sort {n}") })
}

/// Constants whose Lean name is not their Allium name: a constructor not named under its inductive
/// (`make_system` of `System`), which Lean names `System.make_system`.
type Renamed = std::collections::HashMap<Name, String>;

/// How a constant is written in the export: Lean's own under its root name, every other under
/// `Allium.`, a renamed constructor as renamed.
fn written(n: &Name, renamed: &Renamed) -> String {
    match renamed.get(n) {
        Some(r) => r.clone(),
        None => format!("Allium.{}", lean_name(n)),
    }
}

/// A term, its bound variables named by de Bruijn level (`x0` outermost), `depth` binders deep.
pub fn lean_term(t: &Term, depth: u32) -> Result<String, String> {
    term(t, depth, &Renamed::new())
}

fn term(t: &Term, depth: u32, renamed: &Renamed) -> Result<String, String> {
    let lean_term = |t: &Term, d: u32| term(t, d, renamed);
    Ok(match t.kind() {
        TermKind::Var(i) => {
            let lvl = depth.checked_sub(i + 1).ok_or_else(|| format!("a variable (index {i}) outside its binders"))?;
            format!("x{lvl}")
        }
        TermKind::Sort(l) => format!("({})", sort(l)?),
        TermKind::Const(n, ls) => {
            let name = written(n, renamed);
            if ls.is_empty() {
                format!("@{name}")
            } else {
                format!("@{name}.{{{}}}", ls.iter().map(level).collect::<Result<Vec<_>, _>>()?.join(", "))
            }
        }
        // One application with every argument: `(@f a b c)`. Lean's `@` makes every argument
        // explicit only within one application, so `((@f a) b)` would read `b` as an implicit's.
        TermKind::App(..) => {
            let mut args = Vec::new();
            let mut head = t.clone();
            while let TermKind::App(f, a) = head.kind() {
                args.push(a.clone());
                let f = f.clone();
                head = f;
            }
            args.reverse();
            let mut s = format!("({}", lean_term(&head, depth)?);
            for a in &args {
                s.push(' ');
                s.push_str(&lean_term(a, depth)?);
            }
            s.push(')');
            s
        }
        TermKind::Lam(_, ty, body) => format!("(fun (x{depth} : {}) => {})", lean_term(ty, depth)?, lean_term(body, depth + 1)?),
        TermKind::Pi(_, ty, body) => format!("((x{depth} : {}) → {})", lean_term(ty, depth)?, lean_term(body, depth + 1)?),
        TermKind::Let(_, ty, v, body) => format!("(let x{depth} : {} := {}; {})", lean_term(ty, depth)?, lean_term(v, depth)?, lean_term(body, depth + 1)?),
        TermKind::NatLit(n) => format!("({n} : _root_.Nat)"),
    })
}

/// The type of a Π-type's codomain after `n` binders, and those binders as Lean writes them
/// before a colon: `(x0 : A) (x1 : B)`.
fn split_binders(t: &Term, n: usize, renamed: &Renamed) -> Result<(String, Term), String> {
    let mut out = String::new();
    let mut cur = t.clone();
    for k in 0..n {
        let next = match cur.kind() {
            TermKind::Pi(_, ty, body) => {
                let _ = write!(out, " (x{k} : {})", term(ty, k as u32, renamed)?);
                body.clone()
            }
            _ => return Err("an inductive's type has fewer parameters than it declares".into()),
        };
        cur = next;
    }
    Ok((out, cur))
}

/// The declarations `names` rest on, in the order the environment added them, as a Lean 4 file
/// that declares each one again. Constructors and recursors are left to Lean, which generates
/// them with their inductive; Lean is told not to promote an index to a parameter (it would, for a
/// family no constructor fixes), so its recursors take their arguments as Allium's do.
pub fn export(env: &Environment, names: &[Name]) -> Result<String, String> {
    // Everything the names depend on, through types and values, and an inductive's constructors.
    let mut need: BTreeSet<Name> = BTreeSet::new();
    let mut stack: Vec<Name> = names.to_vec();
    while let Some(n) = stack.pop() {
        if !need.insert(n.clone()) {
            continue;
        }
        let info = env.get(&n).ok_or_else(|| format!("unknown constant `{n}`"))?;
        let mut mentioned = BTreeSet::new();
        info.ty.constants(&mut mentioned);
        match &info.kind {
            ConstantKind::Definition { value, .. } => value.constants(&mut mentioned),
            ConstantKind::Inductive(i) => mentioned.extend(i.ctors.iter().cloned()),
            ConstantKind::Constructor { inductive, .. } => {
                mentioned.insert(inductive.clone());
            }
            ConstantKind::Recursor(r) => {
                mentioned.insert(r.inductive.clone());
            }
            ConstantKind::Axiom | ConstantKind::Quot(_) => {}
        }
        stack.extend(mentioned);
    }
    // Lean's own reference declarations keep their root names; a constructor not named under its
    // inductive gets the inductive's prefix in Lean.
    let mut renamed = Renamed::new();
    for n in &need {
        if leans_own(env, n) {
            renamed.insert(n.clone(), format!("_root_.{}", lean_name(n)));
        }
    }
    for n in &need {
        if let Some(ConstantKind::Inductive(i)) = env.get(n).map(|c| &c.kind) {
            for c in &i.ctors {
                if !c.as_str().starts_with(&format!("{}.", n.as_str())) {
                    renamed.insert(c.clone(), format!("Allium.{}.{}", lean_name(n), lean_part(c.as_str())));
                }
            }
        }
    }
    let mut out = String::from("-- Exported from Allium's kernel (night plan item 25): checked again by Lean, with nothing inferred.\nset_option linter.unusedVariables false\nset_option linter.defProp false\nset_option inductive.autoPromoteIndices false\n\n");
    for n in env.names() {
        if !need.contains(n) {
            continue;
        }
        let info = env.get(n).expect("a declared name");
        if leans_own(env, n) {
            continue;
        }
        match &info.kind {
            ConstantKind::Axiom => {
                let _ = writeln!(out, "axiom Allium.{} : {}\n", lean_name(n), term(&info.ty, 0, &renamed)?);
            }
            ConstantKind::Definition { value, .. } => {
                // Reducible: Lean's elaborator unfolds only reducible definitions to see that a type
                // is a function type; the kernel's check is the same either way.
                let _ = writeln!(out, "@[reducible] noncomputable def Allium.{} : {} :=\n  {}\n", lean_name(n), term(&info.ty, 0, &renamed)?, term(value, 0, &renamed)?);
            }
            ConstantKind::Inductive(i) => {
                let (params, rest) = split_binders(&info.ty, i.nparams, &renamed)?;
                let _ = writeln!(out, "inductive Allium.{}{} : {} where", lean_name(n), params, term(&rest, i.nparams as u32, &renamed)?);
                for c in &i.ctors {
                    let short = c.as_str().strip_prefix(&format!("{}.", n.as_str())).unwrap_or(c.as_str());
                    let cinfo = env.get(c).ok_or_else(|| format!("unknown constructor `{c}`"))?;
                    let (_, ctype) = split_binders(&cinfo.ty, i.nparams, &renamed)?;
                    let short_name = if renamed.contains_key(c) { lean_part(short) } else { lean_name(&Name::new(short)) };
                    let _ = writeln!(out, "  | {} : {}", short_name, term(&ctype, i.nparams as u32, &renamed)?);
                }
                out.push('\n');
            }
            ConstantKind::Constructor { .. } | ConstantKind::Recursor(_) => {}
            ConstantKind::Quot(_) => return Err("the quotient is not exported to Lean yet".into()),
        }
    }
    Ok(out)
}
