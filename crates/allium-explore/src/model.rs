//! What the explorer reads from an elaborated spec: the kernel declarations themselves.
//!
//! * The world: every axiom the elaborator declared in the component, classified by its kernel
//!   type. An axiom whose type is a type universe is an open type (a finite carrier in an
//!   instance); `X.where` is a refinement an instance must satisfy; `T.decide` decides
//!   equality; every other axiom (a `given`, an opening value) is interpreted by the instance.
//! * The state: the fields of the generated record `State.mk`.
//! * The steps: the constructors of the generated transition relations `fires` and `happens`.
//!   Each constructor's type is the step: its parameters and hidden choices, the state before,
//!   the guard conditions as hypotheses, and the state after (`X.after ...`).
//! * The claims: the generated predicates (`lockstep cfg s`), the relies (`relies cfg s t`) and
//!   the start state (`start`).

use crate::exec::{Cid, Code, Entry, Program};
use allium_elab::{ClaimRole, Elaborated, NoteKind, Origin};
use allium_kernel::{Term, TermKind};
use std::collections::BTreeSet;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct Carrier {
    pub cid: Cid,
    /// The type as the spec names it: `Account`.
    pub name: String,
    /// The prefix of its elements' names in traces: `a` (a1, a2).
    pub prefix: String,
}

#[derive(Clone, Debug)]
pub struct Interpreted {
    pub cid: Cid,
    /// As the spec reads: `key`, `balance.opening`.
    pub name: String,
    /// As traces show it: `key`, `balance at start`.
    pub shown: String,
}

#[derive(Clone, Debug)]
pub struct Refinement {
    pub cid: Cid,
    pub name: String,
    pub deps: BTreeSet<Cid>,
}

#[derive(Clone, Debug)]
pub struct StepInfo {
    pub ctor: Cid,
    pub is_action: bool,
    pub name: String,
    pub signature: String,
    /// A hazard the spec declares.
    pub hazard: bool,
    /// A hazard a `deploy` binding raises (`redelivery`).
    pub raised: bool,
    /// Where the step comes from, in the spec's words.
    pub origin: String,
    pub n_params: usize,
    pub n_hidden: usize,
    pub n_hyps: usize,
    /// Assumptions the elaborator made where the spec is silent, about this step.
    pub assumed: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct ClaimModel {
    pub name: String,
    pub role: ClaimRole,
    pub text: String,
    pub cid: Cid,
    /// The body, under `[cfg, s]`.
    pub body: Rc<Code>,
    /// Leading `every` binders, by name.
    pub binders: Vec<String>,
    pub by: Vec<String>,
    pub tolerates: Vec<String>,
    /// `assuming` clauses, each under `[cfg]`.
    pub assuming: Vec<(String, Rc<Code>)>,
    /// Per step: left out of the runs the claim is made for (a hazard it does not tolerate).
    pub excluded: Vec<bool>,
}

pub struct Model {
    pub component: String,
    pub prog: Program,
    pub carriers: Vec<Carrier>,
    pub interpreted: Vec<Interpreted>,
    pub refinements: Vec<Refinement>,
    pub deciders: Vec<Cid>,
    /// Axioms the explorer cannot interpret, by name (reported).
    pub unread: Vec<String>,
    pub fields: Vec<String>,
    /// Per field: kept by a contract for its own behaviour; not shown in traces.
    pub hidden_fields: Vec<bool>,
    pub state_mk: Cid,
    pub settings_ty: Cid,
    pub settings: Vec<(String, Vec<(String, Cid)>)>,
    pub steps: Vec<StepInfo>,
    pub claims: Vec<ClaimModel>,
    pub has_relies: bool,
}

fn strip_lams(t: &Term, n: usize) -> Option<Term> {
    let mut t = t.clone();
    for _ in 0..n {
        let TermKind::Lam(_, _, b) = t.kind() else { return None };
        t = b.clone();
    }
    Some(t)
}

fn leading_binders(t: &Term) -> Vec<String> {
    let mut out = Vec::new();
    let mut t = t.clone();
    while let TermKind::Pi(x, d, b) = t.kind() {
        if matches!(d.kind(), TermKind::Const(..)) {
            out.push(x.as_str().to_string());
            t = b.clone();
        } else {
            break;
        }
    }
    out
}

/// `IdempotencyKey` → `k`: the initial of the last word, lower case.
fn prefix_of(name: &str) -> String {
    let last = name
        .char_indices()
        .filter(|(_, c)| c.is_uppercase())
        .map(|(i, _)| i)
        .next_back()
        .unwrap_or(0);
    name[last..].chars().next().unwrap_or('x').to_lowercase().collect()
}

impl Model {
    pub fn new(e: &Elaborated) -> Result<Model, String> {
        let prog = Program::new(&e.core.env);
        let comp = e.component.clone();
        let pre = format!("{comp}.");
        let short = |n: &str| n.strip_prefix(&pre).unwrap_or(n).to_string();
        let mut carriers = Vec::new();
        let mut interpreted = Vec::new();
        let mut refinements = Vec::new();
        let mut deciders = Vec::new();
        let mut unread = Vec::new();
        for (i, n) in prog.names.iter().enumerate() {
            let n = n.as_str();
            if !n.starts_with(&pre) {
                continue;
            }
            let Entry::Axiom { ty } = &prog.entries[i] else { continue };
            let cid = i as Cid;
            let s = short(n);
            if let TermKind::Sort(l) = ty.kind() {
                if !l.is_zero().unwrap_or(true) {
                    carriers.push(Carrier { cid, prefix: prefix_of(&s), name: s });
                    continue;
                }
            }
            if s.ends_with(".where") {
                let mut cs = BTreeSet::new();
                ty.constants(&mut cs);
                let deps = cs.iter().filter_map(|c| prog.ids.get(c).copied()).collect();
                refinements.push(Refinement { cid, name: s, deps });
            } else if s.ends_with(".decide") {
                deciders.push(cid);
            } else if s.starts_with('$') || s.contains("$") {
                unread.push(s);
            } else {
                let shown = match s.strip_suffix(".opening") {
                    Some(x) => format!("{x} at start"),
                    None => s.clone(),
                };
                interpreted.push(Interpreted { cid, name: s, shown });
            }
        }
        // Element prefixes must differ.
        for i in 0..carriers.len() {
            let clash = carriers.iter().enumerate().any(|(j, c)| j != i && c.prefix == carriers[i].prefix);
            if clash {
                carriers[i].prefix = carriers[i].name.to_lowercase();
            }
        }
        let id = |n: &str| prog.id(&format!("{comp}.{n}")).ok_or_else(|| format!("the elaboration has no `{n}`"));
        let state_mk = id("State.mk")?;
        let settings_ty = id("Settings")?;
        let mut steps = Vec::new();
        for (rel, list, is_action) in [("fires", &e.actions, true), ("happens", &e.environment, false)] {
            let rid = id(rel)?;
            let Entry::Ind { ctors, .. } = &prog.entries[rid as usize] else {
                return Err(format!("`{rel}` is not a relation"));
            };
            if ctors.len() != list.len() {
                return Err(format!("`{rel}` has {} cases for {} steps", ctors.len(), list.len()));
            }
            for (c, t) in ctors.iter().zip(list.iter()) {
                let origin = match &t.origin {
                    Origin::Action => "action".to_string(),
                    Origin::Contract { boundary, contract } => format!("from `{boundary} : {contract}`"),
                    Origin::Raised { binding } => format!("raised by `{binding}`"),
                    Origin::Hazard => "hazard".to_string(),
                };
                let what = if is_action { format!("action `{}`", t.name) } else { format!("`{}`", t.name) };
                let assumed = e
                    .notes
                    .iter()
                    .filter(|n| n.kind == NoteKind::Assumed && n.text.contains(&format!("in {what}")))
                    .map(|n| n.text.clone())
                    .collect();
                steps.push(StepInfo {
                    ctor: *c,
                    is_action,
                    name: t.name.clone(),
                    signature: t.signature.clone(),
                    hazard: t.origin == Origin::Hazard,
                    raised: matches!(t.origin, Origin::Raised { .. }),
                    origin,
                    n_params: t.params.len(),
                    n_hidden: t.hidden.len(),
                    n_hyps: t.hyps.len(),
                    assumed,
                });
            }
        }
        let mut claims = Vec::new();
        for c in &e.claims {
            let cid = id(&c.name)?;
            let Entry::Def { term, .. } = &prog.entries[cid as usize] else {
                return Err(format!("`{}` is not a definition", c.name));
            };
            let body_t = strip_lams(term, 2).ok_or_else(|| format!("`{}` is not a predicate of a state", c.name))?;
            let assuming = c
                .assuming
                .iter()
                .zip(&c.assuming_text)
                .map(|(a, txt)| (txt.clone(), prog.compile(&e.core.to_kernel_under(a, &[c.cfg]))))
                .collect();
            let left_out: Vec<String> = e
                .guarantees
                .iter()
                .find(|g| g.name == c.name)
                .map(|g| g.excluded.clone())
                .unwrap_or_default();
            let excluded = steps.iter().map(|s| !s.is_action && left_out.contains(&s.name)).collect();
            claims.push(ClaimModel {
                name: c.name.clone(),
                role: c.role,
                text: c.text.clone(),
                cid,
                body: prog.compile(&body_t),
                binders: leading_binders(&body_t),
                by: c.by.clone(),
                tolerates: c.tolerates.clone(),
                assuming,
                excluded,
            });
        }
        let settings = e
            .settings
            .iter()
            .map(|s| {
                let alts = s
                    .alternatives
                    .iter()
                    .map(|(a, k)| (a.clone(), prog.id(k).unwrap_or(0)))
                    .collect();
                (s.name.clone(), alts)
            })
            .collect();
        let has_relies = e.claims.iter().any(|c| c.role == ClaimRole::Rely);
        Ok(Model {
            component: comp,
            carriers,
            interpreted,
            refinements,
            deciders,
            unread,
            fields: e.state.clone(),
            hidden_fields: e.internal_state.clone(),
            state_mk,
            settings_ty,
            settings,
            steps,
            claims,
            has_relies,
            prog,
        })
    }

    pub fn carrier_index(&self, cid: Cid) -> Option<usize> {
        self.carriers.iter().position(|c| c.cid == cid)
    }
}
