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
use crate::preterm::{read_sexps, to_pre, Elaborate, Pre, Scope, Sexp};
use crate::pending::PendingRoute;
use crate::system::GuaranteeInfo;
use crate::Elaborated;
use allium_kernel::Name;
use allium_prover::build::{self, Arg};
use allium_prover::gate::{gate, Proved, Rejected};

/// What an author reads where the kernel rejected a proof the tool built: a bug in the tool.
pub const ENGINE_REJECTED: &str = "internal error: the proof checker rejected a proof the tool built (a bug in the tool's proof engine, not a fault in the spec)";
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
    /// Each obligation discharged, by headline, with the kernel declaration that holds its proof.
    pub declarations: Vec<(String, String)>,
    /// The kernel-checked verdict, if every obligation was discharged.
    pub checked: Option<String>,
    /// The axioms the kernel-checked verdict rests on (`axioms_of`): world declarations, in
    /// the spec's words where it has them.
    pub rests_on: Vec<String>,
    /// What the kernel-checked verdict rests on that the kernel took without checking
    /// (`trusted_of`), each with why. Empty unless something was admitted on trust.
    pub trusted: Vec<(String, allium_kernel::TrustedAdmission)>,
    /// The stronger claim it was proved (or attempted) through, if not the claim as it stands.
    pub route: Option<RouteUsed>,
    /// The time the attempt took.
    pub time: std::time::Duration,
    /// Every stronger claim tried that did not close, with its obligations left open and why.
    pub tried: Vec<Tried>,
    /// For a promise linked to a proof (`promise by proof`, 2026-12-12): the proof, and what
    /// each of its obligations rested on.
    pub invariant: Option<crate::invariant::InvariantUsed>,
}

/// A stronger claim tried for a claim, and what it left open.
#[derive(Clone, Debug)]
pub struct Tried {
    pub route: RouteUsed,
    pub open: Vec<(String, String)>,
}

/// A stronger claim a verdict went through ([`crate::pending`]).
#[derive(Clone, Debug)]
pub struct RouteUsed {
    pub log: String,
    /// The queue of pending messages the stronger claim covers.
    pub queue: String,
    /// The component's own claims used as proof steps.
    pub steps: Vec<String>,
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
                            while let core::E::Pi(x, d, b) = &*t.clone() {
                                t = self.core.open(x, d, b).1;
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
        let mk = core::apps(core::cnst(&format!("{}.{}.mk", self.component, self.settings_name)), args);
        Ok((mk, opens, covers.join(", ")))
    }

    /// Hand `name : ty := value` to the kernel through the gate, recording it in the dump.
    fn gated(&mut self, name: &str, ty: &Ex, value: &Ex) -> Result<Proved, Rejected> {
        let kvalue = self.core.to_kernel(value);
        self.gated_term(name, ty, kvalue)
    }

    /// [`Self::gated`], with the value already a kernel term (a proof record's cached term).
    pub(crate) fn gated_term(&mut self, name: &str, ty: &Ex, kvalue: allium_kernel::Term) -> Result<Proved, Rejected> {
        let kty = self.core.to_kernel(ty);
        let r = gate(&mut self.core.env, name, kty.clone(), kvalue.clone());
        self.record_declaration(name, &kty, &kvalue, r.is_ok());
        r
    }

    /// Add a proof the tool built (the engine's, or an assembly of proofs the kernel checked):
    /// proved only where the kernel accepts it. A rejection is a bug in the tool, never a fault
    /// in the spec; the checker's own words stay out of what an author reads (METHOD-1a) and are
    /// kept for developers.
    pub(crate) fn add_def(&mut self, name: &str, ty: &Ex, value: &Ex) -> Result<Proved, String> {
        self.gated(name, ty, value).map_err(|r| {
            self.internal.push(format!("engine bug: the kernel rejected a proof the tool built: {}: {}", r.decl, r.kernel));
            ENGINE_REJECTED.to_string()
        })
    }

    /// Add a proof an author wrote: a rejection is an error in that proof.
    fn add_given(&mut self, name: &str, ty: &Ex, value: &Ex) -> Result<Proved, String> {
        self.gated(name, ty, value).map_err(|r| {
            self.internal.push(format!("{}: {}", r.decl, r.kernel));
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
        self.add_given(name, target, &term).map(|_| ())
    }

    /// Discharge every obligation of the named guarantees for the settings the file covers,
    /// and check the verdicts. A guarantee whose own obligations do not all close is tried
    /// through each stronger claim the elaborator stated for it ([`crate::pending`]): a verdict
    /// through one is the stronger claim's generated proof, then the stronger claim implies it,
    /// all checked by the kernel.
    pub fn check_proofs(&mut self, file: &ProofFile, guarantees: &[&str]) -> Result<Vec<Verdict>, String> {
        let (cfg, opens, covers) = self.cell(file)?;
        // Which run of the proofs in this elaboration: a count, not the size of the environment,
        // so the names of proofs do not move when the spec grows elsewhere (night plan item 24).
        let tag = self.proof_runs;
        self.proof_runs += 1;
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
            let started = std::time::Instant::now();
            // A promise linked to a proof (2026-12-12) is proved by that proof or not at all.
            if let Some(p) = self.link_of(g) {
                let v = self.verdict_by_invariant(g, &info, &p, file, &cfg, &opens, &covers, tag, &mut done, started)?;
                verdicts.push(v);
                continue;
            }
            let plain = self.discharge(&info, file, &cfg, &opens, tag, &mut done);
            let mut tried: Vec<Tried> = Vec::new();
            let mut checked = None;
            if plain.complete {
                checked = Some((self.verdict_plain(g, &info, &cfg, &opens, tag, &plain)?, None::<PendingRoute>));
            }
            let mut best: Option<(Attempt, Option<PendingRoute>)> = Some((plain, None));
            if checked.is_none() {
                let routes: Vec<PendingRoute> = self.routes.iter().filter(|r| &r.claim == g).cloned().collect();
                let mut shape_defeated: Vec<String> = Vec::new();
                for r in routes {
                    // Proof steps add hypotheses; they cannot help where the step's shape defeated
                    // the stronger claim over the same queue.
                    if !r.steps.is_empty() && shape_defeated.contains(&r.queue) {
                        continue;
                    }
                    let Some(rinfo) = self.guarantees.iter().find(|x| x.name == r.invariant).cloned() else { continue };
                    let a = self.discharge(&rinfo, file, &cfg, &opens, tag, &mut done);
                    if a.complete {
                        let name = self.verdict_via(g, &info, &rinfo, &r, &cfg, &opens, tag, &a)?;
                        checked = Some((name, Some(r.clone())));
                        best = Some((a, Some(r)));
                        break;
                    }
                    if a.report.iter().any(|(_, d)| matches!(d, Discharge::Open(w) if w.starts_with(crate::pending::SHAPE))) {
                        shape_defeated.push(r.queue.clone());
                    }
                    tried.push(Tried {
                        route: RouteUsed { log: r.log.clone(), queue: r.queue.clone(), steps: r.steps.clone() },
                        open: a.report.iter().filter_map(|(h, d)| match d {
                            Discharge::Open(w) => Some((h.clone(), w.clone())),
                            _ => None,
                        }).collect(),
                    });
                    // A stronger claim's attempt says more than the claim's own: on a log with a
                    // queue the claim alone always stops at the log's own step.
                    let fewer = match &best {
                        Some((_, None)) => true,
                        Some((b, Some(_))) => a.open() < b.open(),
                        None => true,
                    };
                    if fewer {
                        best = Some((a, Some(r)));
                    }
                }
            }
            let (attempt, route) = best.unwrap();
            let mut rests_on = Vec::new();
            let mut trusted = Vec::new();
            let checked_name = match checked {
                Some((name, _)) => {
                    let prefix = format!("{}.", self.component);
                    trusted = self.trusted_of(&name)?;
                    rests_on = self
                        .core
                        .env
                        .axioms_of(&Name::new(&name))
                        .map_err(|e| e.to_string())?
                        .into_iter()
                        .map(|n| n.as_str().strip_prefix(&prefix).unwrap_or(n.as_str()).to_string())
                        .collect();
                    Some(name)
                }
                None => None,
            };
            verdicts.push(Verdict {
                guarantee: g.to_string(),
                covers: covers.clone(),
                declarations: attempt.declarations(),
                obligations: attempt.report,
                checked: checked_name,
                rests_on,
                trusted,
                route: route.map(|r| RouteUsed { log: r.log, queue: r.queue, steps: r.steps }),
                time: started.elapsed(),
                tried,
                invariant: None,
            });
        }
        Ok(verdicts)
    }

    /// Discharge the obligations of a guarantee and of everything it rests on.
    pub(crate) fn discharge(&mut self, info: &GuaranteeInfo, file: &ProofFile, cfg: &Ex, opens: &[u32], tag: usize, done: &mut HashMap<usize, (String, Discharge)>) -> Attempt {
        let mut proofs = Vec::new();
        let mut report = Vec::new();
        let mut decls = Vec::new();
        let mut complete = true;
        for o in &info.obligations {
            let ob = self.obligations[*o].clone();
            if !done.contains_key(o) {
                let stem = ob.kname.split_once(".obligation.").map_or_else(|| o.to_string(), |(_, s)| s.to_string());
                let name = format!("{}.proof.{tag}.{stem}", self.component);
                let stmt = core::app(core::cnst(&ob.kname), cfg.clone());
                let target = self.core.pis(opens, stmt);
                let how = match file.proofs.iter().find(|(h, _, _)| *h == ob.headline) {
                    Some((_, pre, line)) => match self.prove_with(&name, &target, pre) {
                        Ok(()) => Discharge::Given,
                        Err(e) => Discharge::Open(format!("line {line}: {e}")),
                    },
                    // A proof's `holds` (2026-12-12): replayed from the proof record, else automation.
                    None if self.is_proof_claim(&ob.claim) => {
                        let this_ob = ob.clone();
                        let r = self.recorded(&ob.claim, &ob.headline, &name, &target, &mut |this: &mut Elaborated, only: Option<&[String]>| this.prove_holds(&this_ob, cfg, opens, only));
                        match r {
                            Ok(how) => {
                                self.proof_hows.insert(*o, how);
                                Discharge::Search
                            }
                            Err(why) => Discharge::Open(why),
                        }
                    }
                    None if crate::pending::strengthens(&ob.claim).is_some() => match self.prove_pending(&ob, cfg, opens) {
                        Ok(p) => match self.add_def(&name, &target, &p) {
                            Ok(_) => Discharge::Search,
                            Err(e) => Discharge::Open(e),
                        },
                        Err(why) => Discharge::Open(why),
                    },
                    None => {
                        let given = self.assumption_facts();
                        // A search that found nothing on exactly these inputs before is not run
                        // again (`FailedProofs`): its open obligation is reported as it was.
                        let key = self.failed.enabled.then(|| format!("{} {name} {}", self.failed.key, crate::record::sha256_hex(format!("{:?}", self.core.zonk(&target)).as_bytes())));
                        match key.as_ref().and_then(|k| self.failed.known.get(k).cloned()) {
                            Some((budget, why)) => {
                                self.failed.hits += 1;
                                self.failed.found.push((key.clone().unwrap(), budget.clone(), why.clone()));
                                *self.failed.reused_budgets.entry(budget).or_insert(0) += 1;
                                // Taken from the file, not searched: it can leave the obligation
                                // open, never prove it, but the run is not clean.
                                self.failed.reused.push((name.clone(), allium_kernel::TrustedAdmission::grant("a proof search not run again: the failed-proofs file says it found nothing on exactly these inputs")));
                                Discharge::Open(why)
                            }
                            None => {
                                let out = self.attempt(&given, &target, &crate::search::Options::plain(12));
                                match &out.proof {
                                    Some(p) => match self.add_def(&name, &target, p) {
                                        Ok(_) => Discharge::Search,
                                        Err(e) => Discharge::Open(e),
                                    },
                                    None => {
                                        let why = self.why_open("no proof given, and the search found none", &out, Some(&ob));
                                        if let Some(k) = key {
                                            self.failed.found.push((k, out.budget.clone(), why.clone()));
                                        }
                                        Discharge::Open(why)
                                    }
                                }
                            }
                        }
                    }
                };
                done.insert(*o, (name, how));
            }
            let (name, how) = done[o].clone();
            if matches!(how, Discharge::Open(_)) {
                complete = false;
            }
            proofs.push(core::apps(core::cnst(&name), opens.iter().map(|x| core::local(*x))));
            decls.push((ob.headline.clone(), name));
            report.push((ob.headline.clone(), how));
        }
        // The claims' assumptions, for these settings.
        let mut asm_proofs = Vec::new();
        for (c, i) in &info.assumptions {
            let Some(claim) = self.claims.iter().find(|x| &x.name == c || crate::pending::strengthens(c) == Some(x.name.as_str())).cloned() else {
                complete = false;
                continue;
            };
            let a = self.core.subst(&claim.assuming[*i], self.cfg_local, cfg);
            let target = self.core.pis(opens, a);
            let name = format!("{}.proof.{tag}.assuming.{c}.{i}", self.component);
            let how = match self.attempt(&[], &target, &crate::search::Options::plain(6)).proof {
                Some(p) => match self.add_def(&name, &target, &p) {
                    Ok(_) => Discharge::Search,
                    Err(e) => Discharge::Open(e),
                },
                None => Discharge::Open(format!("these settings do not meet its condition `{}`", claim.assuming_text[*i])),
            };
            if matches!(how, Discharge::Open(_)) {
                complete = false;
            }
            let headline = format!("{} is claimed only where {}", crate::pending::claim_words(c), claim.assuming_text[*i]);
            decls.push((headline.clone(), name.clone()));
            report.push((headline, how));
            asm_proofs.push(core::apps(core::cnst(&name), opens.iter().map(|x| core::local(*x))));
        }
        Attempt { report, complete, proofs, asm_proofs, decls }
    }

    /// `always (system cfg) g`, from the guarantee's own generated proof.
    fn verdict_plain(&mut self, g: &str, info: &GuaranteeInfo, cfg: &Ex, opens: &[u32], tag: usize, a: &Attempt) -> Result<String, String> {
        let name = format!("{}.{g}.verdict.{tag}", self.component);
        let sys = core::app(core::cnst(&info.system), cfg.clone());
        let pred = core::app(core::cnst(&format!("{}.{g}", self.component)), cfg.clone());
        let concl = core::apps(core::cnst("always"), [sys, pred]);
        let ty = self.core.pis(opens, concl);
        let mut args = vec![cfg.clone()];
        args.extend(a.asm_proofs.iter().cloned());
        args.extend(a.proofs.iter().cloned());
        let args: Vec<Arg> = args.into_iter().map(Arg::Value).collect();
        let holds = build::ok("a verdict", build::fact(&mut self.core, &info.holds_if, &args));
        let value = self.core.lams(opens, holds);
        self.add_def(&name, &ty, &value)?;
        Ok(name)
    }

    /// `always (system cfg) g` through a stronger claim: the stronger claim's generated proof,
    /// then `List.queue-now` (it implies the claim), joined by `always_implies`.
    #[allow(clippy::too_many_arguments)]
    fn verdict_via(&mut self, g: &str, info: &GuaranteeInfo, rinfo: &GuaranteeInfo, r: &PendingRoute, cfg: &Ex, opens: &[u32], tag: usize, a: &Attempt) -> Result<String, String> {
        let comp = self.component.clone();
        let k = |n: &str| format!("{comp}.{n}");
        let name = format!("{}.{g}.verdict.{tag}.through.{}", self.component, r.queue);
        let sys = core::app(core::cnst(&info.system), cfg.clone());
        let pred = core::app(core::cnst(&k(g)), cfg.clone());
        let inv = core::app(core::cnst(&k(&r.invariant)), cfg.clone());
        let mut args = vec![cfg.clone()];
        args.extend(a.asm_proofs.iter().cloned());
        args.extend(a.proofs.iter().cloned());
        let args: Vec<Arg> = args.into_iter().map(Arg::Value).collect();
        let holds = build::ok("a stronger claim's verdict", build::fact(&mut self.core, &rinfo.holds_if, &args));
        // implies: every s. inv s implies g s, by taking nothing of what is pending.
        let state = core::cnst(&k("State"));
        let s = self.core.fresh_local("s", state);
        let hs = self.core.fresh_local("h", core::app(inv.clone(), core::local(s)));
        let proj = |n: &str| core::app(core::cnst(&k(n)), core::local(s));
        let c = proj(&r.contents);
        let lty = self.core.infer(&c)?;
        let lty = self.core.whnf(&lty);
        let (_, largs) = core::spine(&lty);
        let m = largs.first().cloned().ok_or("internal error: a log's contents are not a sequence")?;
        let l = self.core.fresh_local("l", core::app(core::cnst("List"), m.clone()));
        let fields: Vec<Ex> = self.state.clone().iter().map(|n| if n == &r.contents { core::local(l) } else { proj(n) }).collect();
        let at = self.core.lam(l, core::app(pred.clone(), core::apps(core::cnst(&k("State.mk")), fields)));
        let now = build::fact(&mut self.core, "List.queue-now", &[Arg::Value(m), Arg::Value(at), Arg::Value(c), Arg::Value(proj(&r.queue)), Arg::Value(core::local(hs))]);
        let imp = self.core.lams(&[s, hs], build::ok("nothing pending taken", now));
        let proof = build::fact(&mut self.core, "always_implies", &[Arg::Value(sys.clone()), Arg::Value(inv), Arg::Value(pred.clone()), Arg::Value(holds), Arg::Value(imp)]);
        let proof = build::ok("a verdict through a stronger claim", proof);
        let ty = self.core.pis(opens, core::apps(core::cnst("always"), [sys, pred]));
        let value = self.core.lams(opens, proof);
        self.add_def(&name, &ty, &value)?;
        Ok(name)
    }
}

/// The obligations of one attempt at a guarantee, and their proofs.
pub(crate) struct Attempt {
    pub(crate) report: Vec<(String, Discharge)>,
    pub(crate) complete: bool,
    pub(crate) proofs: Vec<Ex>,
    pub(crate) asm_proofs: Vec<Ex>,
    /// For each obligation, by headline, the declaration its proof is (or would be) added as.
    pub(crate) decls: Vec<(String, String)>,
}

impl Attempt {
    /// The obligations discharged, each with the declaration that holds its proof.
    pub(crate) fn declarations(&self) -> Vec<(String, String)> {
        self.report
            .iter()
            .filter(|(_, d)| !matches!(d, Discharge::Open(_)))
            .filter_map(|(h, _)| self.decls.iter().find(|(x, _)| x == h).cloned())
            .collect()
    }

    fn open(&self) -> usize {
        self.report.iter().filter(|(_, d)| matches!(d, Discharge::Open(_))).count()
    }
}

impl Elaborated {
    /// What a kernel declaration rests on that the kernel took without checking, in the spec's
    /// words where it has them.
    pub(crate) fn trusted_of(&self, name: &str) -> Result<Vec<(String, allium_kernel::TrustedAdmission)>, String> {
        let prefix = format!("{}.", self.component);
        Ok(self
            .core
            .env
            .trusted_of(&Name::new(name))
            .map_err(|e| e.to_string())?
            .into_iter()
            .map(|(n, by)| (n.as_str().strip_prefix(&prefix).unwrap_or(n.as_str()).to_string(), by))
            .collect())
    }
}
