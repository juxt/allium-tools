//! A second re-check path (allium-rnd night plan item 25, after Rattle): checked declarations
//! exported as a Lean 4 file, so Lean's kernel can check them again without Allium's elaborator or
//! kernel. The file is a `prelude` file: it declares everything it needs itself, under Allium's own
//! names (`Nat`, `Eq`, `List`, ...), so no name means one thing to Allium and another to Lean's
//! library. Inductive families are written as `inductive` declarations and Lean generates their
//! recursors, which must agree with Allium's (same arguments, in the same order: parameters,
//! motive, minor premises, indices, major premise), or the re-check fails. Number literals are raw
//! literals (`nat_lit 5`) of the `Nat` the file declares, which Lean's kernel reads as Allium's
//! does.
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

/// A term, its bound variables named by de Bruijn level (`x0` outermost), `depth` binders deep.
pub fn lean_term(t: &Term, depth: u32) -> Result<String, String> {
    Ok(match t.kind() {
        TermKind::Var(i) => {
            let lvl = depth.checked_sub(i + 1).ok_or_else(|| format!("a variable (index {i}) outside its binders"))?;
            format!("x{lvl}")
        }
        TermKind::Sort(l) => format!("({})", sort(l)?),
        TermKind::Const(n, ls) => {
            if ls.is_empty() {
                format!("@{}", lean_name(n))
            } else {
                format!("@{}.{{{}}}", lean_name(n), ls.iter().map(level).collect::<Result<Vec<_>, _>>()?.join(", "))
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
        TermKind::NatLit(n) => format!("(nat_lit {n})"),
    })
}

/// The type of a Π-type's codomain after `n` binders, and those binders as Lean writes them
/// before a colon: `(x0 : A) (x1 : B)`.
fn split_binders(t: &Term, n: usize) -> Result<(String, Term), String> {
    let mut out = String::new();
    let mut cur = t.clone();
    for k in 0..n {
        let next = match cur.kind() {
            TermKind::Pi(_, ty, body) => {
                let _ = write!(out, " (x{k} : {})", lean_term(ty, k as u32)?);
                body.clone()
            }
            _ => return Err("an inductive's type has fewer parameters than it declares".into()),
        };
        cur = next;
    }
    Ok((out, cur))
}

/// The declarations `names` rest on, in the order the environment added them, as a Lean 4
/// `prelude` file that declares each one again. Constructors and recursors are left to Lean,
/// which generates them with their inductive.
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
            ConstantKind::Axiom => {}
        }
        stack.extend(mentioned);
    }
    // `genCtorIdx`: Lean's constructor index needs `casesOn` and `Nat` from its own library, which a
    // `prelude` file does not have; it is not part of what is checked.
    let mut out = String::from("prelude\n-- Exported from Allium's kernel (night plan item 25): checked again by Lean, with nothing inferred.\nset_option genCtorIdx false\n\n");
    for n in env.names() {
        if !need.contains(n) {
            continue;
        }
        let info = env.get(n).expect("a declared name");
        match &info.kind {
            ConstantKind::Axiom => {
                let _ = writeln!(out, "axiom {} : {}\n", lean_name(n), lean_term(&info.ty, 0)?);
            }
            ConstantKind::Definition { value, .. } => {
                let _ = writeln!(out, "noncomputable def {} : {} :=\n  {}\n", lean_name(n), lean_term(&info.ty, 0)?, lean_term(value, 0)?);
            }
            ConstantKind::Inductive(i) => {
                let (params, rest) = split_binders(&info.ty, i.nparams)?;
                let _ = writeln!(out, "inductive {}{} : {} where", lean_name(n), params, lean_term(&rest, i.nparams as u32)?);
                for c in &i.ctors {
                    let short = c.as_str().strip_prefix(&format!("{}.", n.as_str())).ok_or_else(|| format!("constructor `{c}` is not named under `{n}`, as Lean names it"))?;
                    let cinfo = env.get(c).ok_or_else(|| format!("unknown constructor `{c}`"))?;
                    let (_, ctype) = split_binders(&cinfo.ty, i.nparams)?;
                    let _ = writeln!(out, "  | {} : {}", lean_part(short), lean_term(&ctype, i.nparams as u32)?);
                }
                out.push('\n');
            }
            ConstantKind::Constructor { .. } | ConstantKind::Recursor(_) => {}
        }
    }
    Ok(out)
}
