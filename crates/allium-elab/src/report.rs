//! The elaboration printed in the spec's words: what the spec became, what was recorded
//! instead of elaborated, and every proof obligation. Nothing here names a kernel construct.

use crate::behaviour::{ClaimRole, Origin, Transition};
use crate::elab::NoteKind;
use crate::proofs::{Discharge, Verdict};
use crate::Elaborated;
use std::fmt::Write;

fn step_line(t: &Transition) -> String {
    match &t.origin {
        Origin::Action => format!("action {}", t.signature),
        Origin::With(w) => format!("action {} ({w})", t.signature),
        Origin::Environment(d) => format!("{} (environment: {d})", t.signature),
    }
}

impl Elaborated {
    /// What the spec elaborated to, what was recorded instead, and the obligations.
    pub fn report(&self) -> String {
        let mut o = String::new();
        let _ = writeln!(o, "{}: elaborated", self.component);
        let _ = writeln!(o, "\nworld (the claims are for every size of it)");
        for w in &self.world {
            let _ = writeln!(o, "  {w}");
        }
        let state: Vec<&str> = self
            .state
            .iter()
            .zip(&self.internal_state)
            .filter(|(_, internal)| !**internal)
            .map(|(n, _)| n.as_str())
            .collect();
        let _ = writeln!(o, "\nstate: {}", state.join(", "));
        let settings: Vec<String> = self
            .settings
            .iter()
            .map(|s| format!("{} = {}", s.name, s.shown))
            .collect();
        let _ = writeln!(o, "settings: {}", settings.join("; "));
        let _ = writeln!(o, "\nsteps");
        for t in self.actions.iter().chain(&self.environment) {
            let _ = writeln!(o, "  {}", step_line(t));
        }
        let _ = writeln!(o, "\nclaims");
        for c in &self.claims {
            let role = match c.role {
                ClaimRole::Asserted => "asserted by this team",
                ClaimRole::Guarantee => "guarantee",
                ClaimRole::Liveness => "part of a liveness promise",
                ClaimRole::TwoRun => "a claim across two runs",
            };
            let mut extra = Vec::new();
            if !c.by.is_empty() {
                extra.push(format!("by {}", c.by.join(", ")));
            }
            if let Some(x) = &c.after {
                extra.push(format!("after every `{x}`"));
            }
            if !c.assuming_text.is_empty() {
                extra.push(format!("claimed only where {}", c.assuming_text.join(", ")));
            }
            if let Some(g) = self.guarantees.iter().find(|g| g.name == c.name) {
                if !g.excluded.is_empty() {
                    extra.push(format!(
                        "claimed only for runs without {}",
                        crate::system::and_list(&g.excluded.iter().map(|h| format!("`{h}`")).collect::<Vec<_>>())
                    ));
                }
            }
            let extra = if extra.is_empty() {
                String::new()
            } else {
                format!("  ({})", extra.join("; "))
            };
            let _ = writeln!(o, "  {role} {} : {}{extra}", c.name, c.text);
        }
        for kind in [
            NoteKind::NotElaborated,
            NoteKind::NotYetExpressible,
            NoteKind::Deferred,
            NoteKind::Assumed,
            NoteKind::Finding,
        ] {
            let notes: Vec<_> = self.notes.iter().filter(|n| n.kind == kind).collect();
            if notes.is_empty() {
                continue;
            }
            let _ = writeln!(o, "\n{}", kind.heading());
            for n in notes {
                let _ = writeln!(o, "  {}:{}  {}", n.line, n.column, n.text);
            }
        }
        let _ = writeln!(o, "\nobligations ({})", self.obligations.len());
        let mut current = String::new();
        let mut i = 0;
        for ob in &self.obligations {
            if ob.claim != current {
                current = ob.claim.clone();
                i = 0;
                let _ = writeln!(o, "  guarantee {current}");
            }
            i += 1;
            let _ = writeln!(o, "    {i}. {}", ob.headline);
            for d in &ob.details {
                let _ = writeln!(o, "         {d}");
            }
        }
        o
    }
}

/// A verdict in the spec's words.
pub fn verdict_text(v: &Verdict) -> String {
    let mut o = String::new();
    let given = v
        .obligations
        .iter()
        .filter(|(_, d)| *d == Discharge::Given)
        .count();
    let search = v
        .obligations
        .iter()
        .filter(|(_, d)| *d == Discharge::Search)
        .count();
    match &v.checked {
        Some(_) => {
            // Weakness is contagious (PRIN-11 as amended 2026-12-16): a proof using a named
            // assumption is a proof assuming it (wording provisional).
            let assumed: Vec<String> = v.rests_on.iter().filter(|n| n.ends_with(".assumption") || n.ends_with(".where")).map(|n| format!("{} (asserted, not proved)", world_word(n).replace(" (asserted, not proved)", ""))).collect();
            if assumed.is_empty() {
                let _ = writeln!(o, "guarantee {}: proved for every size  every size, every run length  ({})", v.guarantee, v.covers);
            } else {
                let _ = writeln!(o, "guarantee {}: proved, assuming  every size, every run length, assuming {}  ({})", v.guarantee, assumed.join("; "), v.covers);
            }
            let _ = writeln!(
                o,
                "  {} obligations: {given} by the proofs given, {search} by the elaborator's search; checked by the proof kernel",
                v.obligations.len()
            );
            let words: Vec<String> = v.rests_on.iter().map(|n| world_word(n)).collect();
            let _ = writeln!(o, "  rests on the world: {}", words.join("; "));
        }
        None => {
            let _ = writeln!(
                o,
                "guarantee {}: not proved  ({})  some obligations are not discharged",
                v.guarantee, v.covers
            );
        }
    }
    for (h, d) in &v.obligations {
        let how = match d {
            Discharge::Given => "proof given".to_string(),
            Discharge::Search => "by the elaborator's search".to_string(),
            Discharge::Open(why) => format!("NOT DISCHARGED: {why}"),
        };
        let _ = writeln!(o, "    {h}: {how}");
    }
    o
}

/// A world declaration a verdict rests on, in the spec's words.
fn world_word(n: &str) -> String {
    if let Some(x) = n.strip_suffix(".decide") {
        format!("values of {x} can be told apart")
    } else if let Some(x) = n.strip_suffix(".opening") {
        format!("the opening value of {x}")
    } else if let Some(x) = n.strip_suffix(".where") {
        format!("the `where` of {x}")
    } else if let Some(x) = n.strip_suffix(".assumption") {
        format!("the assumption `{x}` (asserted, not proved)")
    } else if let Some(x) = n.strip_suffix(".filter") {
        format!("the filter on the type of {x}")
    } else {
        n.to_string()
    }
}
