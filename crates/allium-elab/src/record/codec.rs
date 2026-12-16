//! A faithful text encoding of kernel terms, for the proof record's cache of proof terms.
//!
//! The kernel's text format prints a constant whose name is not an identifier in that format (the
//! elaborator's `PaymentIntake.settle [some(a)]`, say) in a form it cannot read back, so it cannot
//! carry a cached term. This encoding is one line, prefix notation, with every name written with
//! its length, so any name reads back as written:
//!
//! ```text
//! term  := 'v' NUM ';' | 's' level | 'c' NAME NUM ';' level* | 'a' term term
//!        | 'l' NAME term term | 'p' NAME term term | 'd' NAME term term term | 'n' DIGITS ';'
//! level := 'z' | 'S' level | 'M' level level | 'I' level level | 'P' NAME
//! NAME  := NUM ':' (NUM bytes)
//! ```
//!
//! Nothing here is trusted: a term read back still goes to the kernel.

use allium_kernel::{Level, Name, Natural, Term, TermKind};
use std::fmt::Write as _;

/// The term as one line.
pub fn encode(t: &Term) -> String {
    let mut out = String::new();
    term(t, &mut out);
    out
}

fn name(n: &Name, out: &mut String) {
    let _ = write!(out, "{}:{}", n.as_str().len(), n.as_str());
}

fn term(t: &Term, out: &mut String) {
    match t.kind() {
        TermKind::Var(i) => {
            let _ = write!(out, "v{i};");
        }
        TermKind::Sort(l) => {
            out.push('s');
            level(l, out);
        }
        TermKind::Const(c, ls) => {
            out.push('c');
            name(c, out);
            let _ = write!(out, "{};", ls.len());
            for l in ls {
                level(l, out);
            }
        }
        TermKind::App(f, a) => {
            out.push('a');
            term(f, out);
            term(a, out);
        }
        TermKind::Lam(x, ty, b) | TermKind::Pi(x, ty, b) => {
            out.push(if matches!(t.kind(), TermKind::Lam(..)) { 'l' } else { 'p' });
            name(x, out);
            term(ty, out);
            term(b, out);
        }
        TermKind::Let(x, ty, v, b) => {
            out.push('d');
            name(x, out);
            term(ty, out);
            term(v, out);
            term(b, out);
        }
        TermKind::NatLit(n) => {
            let _ = write!(out, "n{n};");
        }
    }
}

fn level(l: &Level, out: &mut String) {
    match l {
        Level::Zero => out.push('z'),
        Level::Succ(a) => {
            out.push('S');
            level(a, out);
        }
        Level::Max(a, b) | Level::IMax(a, b) => {
            out.push(if matches!(l, Level::Max(..)) { 'M' } else { 'I' });
            level(a, out);
            level(b, out);
        }
        Level::Param(n) => {
            out.push('P');
            name(n, out);
        }
    }
}

/// A term from its encoding; an error where the text is not one.
pub fn decode(s: &str) -> Result<Term, String> {
    let mut r = Reader { s, at: 0 };
    let t = r.term()?;
    if r.at != s.len() {
        return Err(format!("unexpected text at {}", r.at));
    }
    Ok(t)
}

struct Reader<'a> {
    s: &'a str,
    at: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, String> {
        let b = *self.s.as_bytes().get(self.at).ok_or("the encoding ends early")?;
        self.at += 1;
        Ok(b)
    }

    /// Digits up to `end`.
    fn digits(&mut self, end: u8) -> Result<&str, String> {
        let start = self.at;
        while self.byte()? != end {}
        Ok(&self.s[start..self.at - 1])
    }

    fn num(&mut self, end: u8) -> Result<usize, String> {
        let d = self.digits(end)?;
        d.parse().map_err(|_| format!("`{d}` is not a number"))
    }

    fn name(&mut self) -> Result<Name, String> {
        let len = self.num(b':')?;
        let text = self.s.get(self.at..self.at + len).ok_or("a name runs past the end")?;
        self.at += len;
        Ok(if text.is_empty() { Name::anonymous() } else { Name::new(text) })
    }

    fn term(&mut self) -> Result<Term, String> {
        Ok(match self.byte()? {
            b'v' => Term::var(u32::try_from(self.num(b';')?).map_err(|e| e.to_string())?),
            b's' => Term::sort(self.level()?),
            b'c' => {
                let n = self.name()?;
                let k = self.num(b';')?;
                let ls = (0..k).map(|_| self.level()).collect::<Result<Vec<_>, _>>()?;
                Term::constant(n, ls)
            }
            b'a' => {
                let f = self.term()?;
                Term::app(f, self.term()?)
            }
            b'l' | b'p' => {
                let lam = self.s.as_bytes()[self.at - 1] == b'l';
                let x = self.name()?;
                let ty = self.term()?;
                let b = self.term()?;
                if lam {
                    Term::lam(x, ty, b)
                } else {
                    Term::pi(x, ty, b)
                }
            }
            b'd' => {
                let x = self.name()?;
                let ty = self.term()?;
                let v = self.term()?;
                Term::let_(x, ty, v, self.term()?)
            }
            b'n' => {
                let d = self.digits(b';')?;
                Term::nat_lit(Natural::from_decimal(d).ok_or_else(|| format!("`{d}` is not a number"))?)
            }
            other => return Err(format!("unexpected `{}` at {}", other as char, self.at - 1)),
        })
    }

    fn level(&mut self) -> Result<Level, String> {
        Ok(match self.byte()? {
            b'z' => Level::Zero,
            b'S' => Level::succ(self.level()?),
            b'M' => {
                let a = self.level()?;
                Level::max(a, self.level()?)
            }
            b'I' => {
                let a = self.level()?;
                Level::imax(a, self.level()?)
            }
            b'P' => Level::param(self.name()?),
            other => return Err(format!("unexpected `{}` in a level at {}", other as char, self.at - 1)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The cache must give back exactly the term the kernel checked, names the kernel's own text
    /// format cannot read back included; otherwise a replay checks some other term.
    #[test]
    fn every_term_reads_back_as_it_was_written() {
        let odd = Term::constant("PaymentIntake.settle [some(a)]", vec![]);
        let lvl = Level::imax(Level::succ(Level::param(Name::new("u"))), Level::max(Level::zero(), Level::param(Name::new("v w"))));
        let body = Term::apps(odd, [Term::var(0), Term::nat_lit(Natural::from_decimal("123456789012345678901234567890").unwrap()), Term::sort(lvl.clone())]);
        let t = Term::let_(
            "x;y",
            Term::constant("Nat", vec![]),
            Term::nat_lit(3u64),
            Term::lam(Name::anonymous(), Term::pi("p:1", Term::sort(Level::zero()), Term::constant("List.cons", vec![lvl])), body),
        );
        let text = encode(&t);
        assert!(!text.contains('\n'));
        assert_eq!(decode(&text).unwrap(), t);
        assert!(decode(&text[..text.len() - 1]).is_err());
        assert!(decode(&format!("{text}v0;")).is_err());
    }
}
