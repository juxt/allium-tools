//! Discharging obligations for a choice of settings, and the verdicts that follow.
//!
//! A proof file names the settings it covers (the rest stay open: the proof is for every
//! value of them), may state lemmas, and gives a proof for each obligation that needs an
//! argument, by the obligation's printed headline. Every other obligation is left to the
//! small search. When all of a guarantee's obligations are discharged, the generated
//! `holds-if` turns them into the verdict, which the kernel checks.
//!
//! ```text
//! (proofs
//!   (settings (dedup-memory forever))           ; ack-point stays open
//!   (lemma NAME TYPE PROOF)                      ; optional, any number
//!   (prove "action `apply(t)` preserves `lockstep`" PROOF))
//! ```
//!
//! The file format is provisional (surface question 4: the form a hand-written proof takes).

use crate::core::{self, Ex};
use crate::preterm::{read_sexps, to_pre, Pre, Scope, Sexp};
use crate::Elaborated;
use allium_kernel::{Decl, Name};
use std::collections::HashMap;

pub struct ProofFile {
    pub settings: Vec<(String, String)>,
    pub lemmas: Vec<(String, Pre, Pre, usize)>,
    pub proofs: Vec<(String, Pre, usize)>,
}

pub fn read_proof_file(src: &str) -> Result<ProofFile, String> {
    let top = read_sexps(src)?;
    let [Sexp::List(items, _)] = top.as_slice() else {
        return Err("a proof file is one `(proofs ...)` form".into());
    };
    if items.first().and_then(Sexp::atom) != Some("proofs") {
        return Err("a proof file starts `(proofs`".into());
    }
    let mut file = ProofFile {
        settings: Vec::new(),
        lemmas: Vec::new(),
        proofs: Vec::new(),
    };
    for item in &items[1..] {
        let Sexp::List(parts, line) = item else {
            return Err(format!("line {}: expected `(settings ...)`, `(lemma ...)` or `(prove ...)`", item.line()));
        };
        match parts.first().and_then(Sexp::atom) {
            Some("settings") => {
                for p in &parts[1..] {
                    match p {
                        Sexp::List(kv, _) if kv.len() == 2 => {
                            let (Some(k), Some(v)) = (kv[0].atom(), kv[1].atom()) else {
                                return Err(format!("line {line}: expected `(setting alternative)`"));
                            };
                            file.settings.push((k.into(), v.into()));
                        }
                        _ => return Err(format!("line {line}: expected `(setting alternative)`")),
                    }
                }
            }
            Some("lemma") if parts.len() == 4 => {
                let name = parts[1]
                    .atom()
                    .ok_or_else(|| format!("line {line}: a lemma needs a name"))?;
                file.lemmas
                    .push((name.into(), to_pre(&parts[2])?, to_pre(&parts[3])?, *line));
            }
            Some("prove") if parts.len() == 3 => {
                let Sexp::Str(headline, _) = &parts[1] else {
                    return Err(format!("line {line}: `prove` takes the obligation's headline, in quotes"));
                };
                file.proofs.push((headline.clone(), to_pre(&parts[2])?, *line));
            }
            _ => return Err(format!("line {line}: expected `(settings ...)`, `(lemma NAME TYPE PROOF)` or `(prove \"...\" PROOF)`")),
        }
    }
    Ok(file)
}

/// How an obligation was discharged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Discharge {
    /// By the proof the file gives.
    Given,
    /// By the elaborator's search (bookkeeping: computation, contradiction, assumption).
    Search,
    /// Not discharged.
    Open(String),
}

#[derive(Clone, Debug)]
pub struct Verdict {
    pub guarantee: String,
    /// The settings covered, in the spec's words: "dedup-memory = forever, any ack-point".
    pub covers: String,
    pub obligations: Vec<(String, Discharge)>,
    /// The kernel-checked verdict, if every obligation was discharged.
    pub checked: Option<String>,
    /// The world declarations the verdict rests on, in the spec's words.
    pub rests_on: Vec<String>,
}

impl Elaborated {
    /// Resolves a spec name in a proof to the constant generated for it.
    fn alias_owned(&self) -> impl Fn(&str) -> Option<String> {
        let aliases = self.aliases.clone();
        let comp = self.component.clone();
        let names: std::collections::HashSet<String> =
            self.core.env.names().iter().map(|n| n.to_string()).collect();
        move |x: &str| {
            aliases.get(x).cloned().or_else(|| {
                let k = format!("{comp}.{x}");
                names.contains(&k).then_some(k)
            })
        }
    }

    /// The configuration a proof file covers, and the open settings it quantifies over.
    fn cell(&mut self, file: &ProofFile) -> Result<(Ex, Vec<u32>, String), String> {
        let mut args = Vec::new();
        let mut opens = Vec::new();
        let mut covers = Vec::new();
        for (k, _) in &file.settings {
            if !self.settings.iter().any(|s| &s.name == k) {
                return Err(format!("there is no setting `{k}`"));
            }
        }
        for s in self.settings.clone() {
            match file.settings.iter().find(|(k, _)| *k == s.name) {
                Some((_, v)) => {
                    let Some((_, kname)) = s.alternatives.iter().find(|(a, _)| a == v) else {
                        return Err(format!("`{v}` is not an alternative of `{}`", s.name));
                    };
                    let c = core::cnst(kname);
                    let ty = self.core.infer(&c)?;
                    if matches!(&*self.core.whnf(&ty), core::E::Pi(..)) {
                        return Err(format!(
                            "`{v}` carries a value; fixing it in a proof file is not yet supported"
                        ));
                    }
                    args.push(c);
                    covers.push(format!("{} = {v}", s.name));
                }
                None => {
                    let ty = self.core.infer(&core::cnst(&s.alternatives[0].1))?;
                    let ty = match &*self.core.whnf(&ty) {
                        core::E::Pi(..) => {
                            // the type is the result of the constructor
                            let mut t = ty.clone();
                            while let core::E::Pi(_, _, b) = &*t.clone() {
                                t = b.clone();
                            }
                            t
                        }
                        _ => ty,
                    };
                    let id = self.core.fresh_local(&s.name, ty);
                    opens.push(id);
                    args.push(core::local(id));
                    covers.push(format!("any {}", s.name));
                }
            }
        }
        let mk = core::apps(core::cnst(&format!("{}.Settings.mk", self.component)), args);
        Ok((mk, opens, covers.join(", ")))
    }

    fn add_def(&mut self, name: &str, ty: &Ex, value: &Ex) -> Result<(), String> {
        let decl = Decl::Definition {
            name: Name::new(name),
            ty: self.core.to_kernel(ty),
            value: self.core.to_kernel(value),
        };
        self.core.env.add(decl).map_err(|e| {
            // The checker's own words stay out of what an author reads (METHOD-1a); they are
            // kept for developers.
            self.internal.push(format!("{name}: {e}"));
            "the proof checker rejected it".to_string()
        })
    }

    /// Elaborate a proof against `target` and add it as `name`.
    fn prove_with(&mut self, name: &str, target: &Ex, pre: &Pre) -> Result<(), String> {
        let alias = self.alias_owned();
        let mut scope = Scope {
            locals: Vec::new(),
            alias: &alias,
        };
        let term = self.core.elab_check(&mut scope, pre, target)?;
        if let Some(m) = self.core.has_unsolved(&term) {
            return Err(format!("cannot work out {}", self.core.meta_info(m).what));
        }
        self.add_def(name, target, &term)
    }

    /// Discharge every obligation of the named guarantees for the settings the file covers,
    /// and check the verdicts.
    pub fn check_proofs(&mut self, file: &ProofFile, guarantees: &[&str]) -> Result<Vec<Verdict>, String> {
        let (cfg, opens, covers) = self.cell(file)?;
        let tag = self.core.env.names().len();
        // Lemmas.
        for (name, ty, proof, line) in &file.lemmas {
            let alias = self.alias_owned();
            let mut scope = Scope {
                locals: Vec::new(),
                alias: &alias,
            };
            let t = self
                .core
                .elab_type(&mut scope, ty)
                .map_err(|e| format!("line {line}: lemma `{name}`: {e}"))?;
            let kname = format!("{}.{name}", self.component);
            self.prove_with(&kname, &t, proof)
                .map_err(|e| format!("line {line}: lemma `{name}`: {e}"))?;
            self.aliases.insert(name.clone(), kname);
        }
        for (h, _, line) in &file.proofs {
            if !self.obligations.iter().any(|o| &o.headline == h) {
                return Err(format!("line {line}: no obligation reads \"{h}\""));
            }
        }
        let mut done: HashMap<usize, (String, Discharge)> = HashMap::new();
        let mut verdicts = Vec::new();
        for g in guarantees {
            let Some(info) = self.guarantees.iter().find(|x| &x.name == g).cloned() else {
                return Err(format!("there is no elaborated guarantee `{g}`"));
            };
            let mut proofs = Vec::new();
            let mut report = Vec::new();
            let mut all = true;
            for o in &info.obligations {
                let ob = self.obligations[*o].clone();
                if !done.contains_key(o) {
                    let name = format!("{}.proof.{tag}.{o}", self.component);
                    let stmt = core::app(core::cnst(&ob.kname), cfg.clone());
                    let target = self.core.pis(&opens, stmt);
                    let how = match file.proofs.iter().find(|(h, _, _)| *h == ob.headline) {
                        Some((_, pre, line)) => match self.prove_with(&name, &target, pre) {
                            Ok(()) => Discharge::Given,
                            Err(e) => Discharge::Open(format!("line {line}: {e}")),
                        },
                        None => match self.core.auto(&target, 12) {
                            Some(p) => match self.add_def(&name, &target, &p) {
                                Ok(()) => Discharge::Search,
                                Err(e) => Discharge::Open(e),
                            },
                            None => Discharge::Open("no proof given, and the search found none".into()),
                        },
                    };
                    done.insert(*o, (name, how));
                }
                let (name, how) = done[o].clone();
                if matches!(how, Discharge::Open(_)) {
                    all = false;
                }
                proofs.push(core::apps(core::cnst(&name), opens.iter().map(|x| core::local(*x))));
                report.push((ob.headline.clone(), how));
            }
            // The claims' assumptions, for these settings.
            let mut asm_proofs = Vec::new();
            for (c, i) in &info.assumptions {
                let claim = self.claims.iter().find(|x| &x.name == c).unwrap().clone();
                let a = self.core.subst(&claim.assuming[*i], self.cfg_local, &cfg);
                let target = self.core.pis(&opens, a);
                let name = format!("{}.proof.{tag}.assuming.{c}.{i}", self.component);
                let how = match self.core.auto(&target, 6) {
                    Some(p) => match self.add_def(&name, &target, &p) {
                        Ok(()) => Discharge::Search,
                        Err(e) => Discharge::Open(e),
                    },
                    None => Discharge::Open(format!(
                        "these settings do not meet its condition `{}`",
                        claim.assuming_text[*i]
                    )),
                };
                if matches!(how, Discharge::Open(_)) {
                    all = false;
                }
                report.push((format!("`{c}` is claimed only where {}", claim.assuming_text[*i]), how));
                asm_proofs.push(core::apps(core::cnst(&name), opens.iter().map(|x| core::local(*x))));
            }
            let mut checked = None;
            let mut rests_on = Vec::new();
            if all {
                let name = format!("{}.{g}.verdict.{tag}", self.component);
                // The system the guarantee is claimed for (without the hazards it does not tolerate).
                let sys = core::app(core::cnst(&info.system), cfg.clone());
                let pred = core::app(core::cnst(&format!("{}.{g}", self.component)), cfg.clone());
                let concl = core::apps(core::cnst("always"), [sys, pred]);
                let ty = self.core.pis(&opens, concl);
                let mut args = vec![cfg.clone()];
                args.extend(asm_proofs);
                args.extend(proofs);
                let value = self.core.lams(&opens, core::apps(core::cnst(&info.holds_if), args));
                self.add_def(&name, &ty, &value)?;
                let prefix = format!("{}.", self.component);
                rests_on = self
                    .core
                    .env
                    .axioms_of(&Name::new(&name))
                    .map_err(|e| e.to_string())?
                    .into_iter()
                    .map(|n| n.as_str().strip_prefix(&prefix).unwrap_or(n.as_str()).to_string())
                    .collect();
                checked = Some(name);
            }
            verdicts.push(Verdict {
                guarantee: g.to_string(),
                covers: covers.clone(),
                obligations: report,
                checked,
                rests_on,
            });
        }
        Ok(verdicts)
    }
}
