//! The proof search for obligations.
//!
//! Most obligations a spec generates carry no argument: an action that does not touch the
//! state a guarantee reads preserves it by computation, an action whose guard contradicts the
//! settings cannot fire, and an initial state with nothing recorded satisfies the guarantees
//! trivially. Proving a claim for every size (proof first, allium-rnd DECISIONS.md 2026-12-11)
//! also needs short arguments: a transfer is the one the action settled or another one, a key
//! is the one it updated or another one, keys are unique. This search finds both. It is outside
//! the trusted base: every term it produces is checked by the kernel.
//!
//! Moves, bounded in depth and in the number of goals tried:
//! * closing: assumption (up to computation), `True`, reflexivity, either side of a
//!   disjunction, contradiction (a false hypothesis, a hypothesis equating two different
//!   alternatives of a choice, two hypotheses giving one value two different alternatives);
//! * moves that lose nothing, taken without backtracking: introducing every-value statements
//!   and implications, splitting conjunctions, substituting a name equal to a value, deriving
//!   what a hypothesis `every x. A(x) implies B(x)` gives for an `A(t)` at hand (forward
//!   chaining, which is how a world fact such as "keys are unique" is used), reasoning by cases
//!   on a disjunction, and reasoning by cases on a choice the goal or a hypothesis is stuck on
//!   (two values are equal or not, a truth value is true or false);
//! * applying a hypothesis, or one of the prelude's facts about the combinators ([`LEMMAS`]),
//!   whose conclusion matches the goal once its every-value parameters are worked out.
//!
//! For proofs that satisfy `Invariant` (2026-12-12; [`Options::proof_moves`] set), three more, each
//! still checked by the kernel:
//! * equal alternatives have equal fields: from `some(x) = some(y)`, `x = y`;
//! * a fact's premise whose parameters its conclusion leaves unknown is matched against the
//!   hypotheses (the premise `first(u) = some(m)` finds `m` in a guard);
//! * the value a claim pins: where the goal is `all-equal` of a filtered, mapped sequence and a
//!   hypothesis says `every x... implies v = some(a)`, `List.agree-all-equal` is applied with `v`
//!   at the values in scope.
//!
//! What the proof found used is kept as data, the rule applications on its path in order
//! ([`Outcome::used`], [`crate::script::Used`]); the proof record (allium-elab src/record.rs) keeps
//! it, and replays a proof with every fact the search may apply restricted to the facts it used
//! ([`Options::only`]).
//!
//! **Where its state lives.** A search is a [`Search`] value: the core it works in (the terms,
//! their locals and metavariables, reduction), and the search's own state, which no other user of
//! the core sees: its budgets, its trail, the facts it applies, whether its extended moves are on,
//! and what it traces. [`run`] makes one for a goal and returns what it found; nothing of it
//! survives the call. Before 2026-12-16 this state lived in fields of [`Core`], and a mode flag
//! there changed what head computation meant for every caller while it was set.

use crate::build::{self, Arg};
use crate::diagnose::{Budget, Open, Residual};
use crate::script::Used;
use crate::core::{self, Core, Ex, LocalInfo, Transparency, E};
use allium_kernel::env::ConstantKind;
use allium_kernel::Name;
use std::rc::Rc;

/// How many goals one proof search of a bookkeeping obligation tries before it leaves the
/// obligation open (the plain obligations of a claim).
pub const SEARCH_STEPS: u64 = 1_000;

/// How many goals the search tries on one case of a step of a stronger claim (allium-elab
/// src/pending.rs). These cases carry the argument; past this, the case is left open, never
/// guessed.
pub const ARGUMENT_STEPS: u64 = 1_000;

/// The prelude's facts about the combinators the search may apply (each checked by the kernel
/// when the prelude loads; none is an axiom).
pub const LEMMAS: &[&str] = &["List.all-filter-none"];

/// The facts the search may apply in a proof that satisfies `Invariant` (2026-12-12): those above,
/// and those about a log followed by what is pending for it, and about values a claim pins.
/// `List.agree-all-equal` is applied by the move "the value a claim pins" (below).
pub const PROOF_LEMMAS: &[&str] = &["List.all-filter-none", "List.any-concat-left", "List.any-weaken-concat", "List.agree-all-equal"];

/// The facts the extended moves (2026-12-15) chain forward from, as hypotheses: each a fact of the
/// prelude (checked when it loads; none an axiom) whose premises are found among the hypotheses.
pub const FORWARD_LEMMAS: &[&str] = &["Nat.ble-past", "List.take-while-all"];

/// The facts the extended moves apply to the goal, besides the proof moves' own.
pub const EXTENDED_LEMMAS: &[&str] = &["Nat.le-step"];

/// [`FORWARD_LEMMAS`] as hypotheses: each fact and its statement; with `only`, those of them it
/// names.
pub fn forward_facts(core: &mut Core, only: Option<&[String]>) -> Vec<(Ex, Ex)> {
    let mut out = Vec::new();
    for l in FORWARD_LEMMAS {
        if only.is_some_and(|o| !o.iter().any(|f| f == l)) {
            continue;
        }
        if let Some(info) = core.env.get(&Name::new(l)) {
            let ty = info.ty.clone();
            let ty = core.from_kernel(&ty);
            out.push((core::cnst(l), ty));
        }
    }
    out
}

/// The facts moves apply by name, each with the statement the move was written for (in the
/// kernel's text format). A move applies such a fact only where the prelude's statement is this
/// one: a fact changed since would make the move build a term the kernel rejects.
pub const MOVE_FACTS: &[(&str, &str)] = &[
    ("Nat.le-trans", "(pi ((a Nat) (b Nat) (c Nat)) (-> (Nat.le a b) (Nat.le b c) (Nat.le a c)))"),
    ("Nat.le-of-succ-le", "(pi ((a Nat) (b Nat)) (-> (Nat.le (Nat.succ a) b) (Nat.le a b)))"),
    ("Nat.lt-irrefl", "(pi ((n Nat)) (Not (Nat.lt n n)))"),
    ("List.reduce-nil", "(pi ((A (Type 0)) (B (Type 0)) (z B) (f (-> B A B))) (Eq B (List.reduce A B z f (List.nil A)) z))"),
    (
        "List.reduce-snoc",
        "(pi ((A (Type 0)) (B (Type 0)) (z B) (f (-> B A B)) (h (List A)) (e A)) (Eq B (List.reduce A B z f (List.snoc A h e)) (f (List.reduce A B z f h) e)))",
    ),
    (
        "List.agree-all-equal",
        "(pi ((B (Type 0)) (k (Maybe B)) (A (Type 0)) (P (-> A Bool)) (g (-> A (Maybe B))) (l (List A))) (-> (pi ((b B)) (-> (List.any A (fun ((m A)) (And (Eq Bool (P m) Bool.true) (Eq (Maybe B) (g m) (Maybe.some B b)))) l) (Eq (Maybe B) k (Maybe.some B b)))) (List.all-equal B (List.filter-map A B g (List.filter A P l)))))",
    ),
    (
        "List.concat-take",
        "(pi ((A (Type 0)) (c (List A)) (u (List A)) (m A)) (-> (Eq (Maybe A) (List.first A u) (Maybe.some A m)) (Eq (List A) (List.concat A c u) (List.concat A (List.snoc A c m) (List.tail A u)))))",
    ),
];

/// Whether a move may apply the fact `name`: the prelude has it with the statement in
/// [`MOVE_FACTS`] (a fact not listed there passes on being present), and `only`, where set, names
/// it.
pub fn move_fact_fits(core: &Core, name: &str, only: Option<&[String]>) -> bool {
    if only.is_some_and(|o| !o.iter().any(|f| f == name)) {
        return false;
    }
    let Some(info) = core.env.get(&Name::new(name)) else { return false };
    match MOVE_FACTS.iter().find(|(n, _)| *n == name) {
        None => true,
        Some((_, stated)) => match allium_kernel::format::parse_term(stated) {
            Ok(t) => allium_kernel::format::print_term(&t, &[]) == allium_kernel::format::print_term(&info.ty, &[]),
            Err(_) => false,
        },
    }
}

/// Every fact the search may apply, by any move: the facts the proof record fingerprints are
/// among these.
pub fn every_fact() -> Vec<&'static str> {
    let mut out: Vec<&'static str> = Vec::new();
    for f in LEMMAS.iter().chain(PROOF_LEMMAS).chain(FORWARD_LEMMAS).chain(EXTENDED_LEMMAS).copied().chain(MOVE_FACTS.iter().map(|(n, _)| *n)) {
        if !out.contains(&f) {
            out.push(f);
        }
    }
    out
}

/// The most facts forward chaining adds at one goal.
const FORWARD_FACTS: usize = 12;

/// The most cases on a stuck choice along one path of the search: each multiplies the work, and
/// the arguments the intake needs take up to four.
const SPLITS: u32 = 4;

/// The same, in a proof that satisfies `Invariant` (2026-12-15): a step of a component nested in
/// a composition reads the key it updates, the payment it filters by and the maybe it matches,
/// each a choice of its own.
const PROOF_SPLITS: u32 = 12;

/// The moves that work out normal forms (case splits, applying a fact, forward chaining) are
/// costly on claims over logs, so each search has a separate allowance for them: small for a
/// plain obligation, larger for a case of a stronger claim's step, where the argument is.
pub const PLAIN_ALLOWANCE: u64 = 40;
pub const ARGUMENT_ALLOWANCE: u64 = 4000;

/// The goals and costly moves one search of an obligation of a proof that satisfies `Invariant`
/// may take (2026-12-12): each such obligation is the whole step at once, not split by the
/// prefix of a queue, so it carries the argument of every case.
pub const PROOF_STEPS: u64 = 5_000;
pub const PROOF_DEPTH: u32 = 24;
pub const PROOF_ALLOWANCE: u64 = 10_000;

/// What a search prints to standard error, for debugging only. Off by default; tests and the
/// explorer's command line may turn it on for one search.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    /// Every goal tried, every cut, case split and rewrite, and every dead end.
    pub goals: bool,
    /// With `goals`: every fact tried against a goal.
    pub facts: bool,
    /// With `goals`: the hypotheses at each dead end.
    pub dead_hyps: bool,
}

/// How one search runs: its budgets, its moves and what it traces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Options {
    /// How deep a goal's argument may nest.
    pub depth: u32,
    /// How many goals it may try.
    pub steps: u64,
    /// How many cases on a stuck choice it may take along one path.
    pub splits: u32,
    /// How many costly moves it may make.
    pub allowance: u64,
    /// The moves for proofs that satisfy `Invariant` (allium-elab src/invariant.rs): when set,
    /// the search applies these facts instead of [`LEMMAS`], and also takes the moves documented
    /// above as "for proofs" (equal alternatives have equal fields, a fact's premise matched
    /// against a hypothesis, the value a claim pins).
    pub proof_moves: Option<Vec<String>>,
    /// The extended moves for proofs that satisfy `Invariant` (2026-12-15): instantiating
    /// every-value hypotheses at the values in scope, rewriting by equations, cases that keep
    /// their equation, comparisons of numbers kept whole, folds kept whole, a statement's
    /// condition searched for. The callers try them only after a search without them fails, so
    /// every proof found before is found the same way.
    pub extended: bool,
    /// Replay (the proof record): where set, every fact the search may apply, by any move, is one
    /// of these. `None`: every fact its moves allow.
    pub only: Option<Vec<String>>,
    pub trace: Trace,
    /// How far computing at the head unfolds (step 5c: declared, not derived from `extended`).
    pub head: Transparency,
    /// How far the normal forms the search reads unfold.
    pub normal: Transparency,
}

impl Options {
    /// A bookkeeping obligation: at most [`SEARCH_STEPS`] goals and [`PLAIN_ALLOWANCE`] costly
    /// moves.
    pub fn plain(depth: u32) -> Options {
        Options { depth, steps: SEARCH_STEPS, splits: SPLITS, allowance: PLAIN_ALLOWANCE, proof_moves: None, extended: false, only: None, trace: Trace::default(), head: Transparency::All, normal: Transparency::All }
    }

    /// A case of a step of a stronger claim (allium-elab src/pending.rs), where the argument is.
    pub fn argument() -> Options {
        Options { steps: ARGUMENT_STEPS, allowance: ARGUMENT_ALLOWANCE, ..Options::plain(12) }
    }

    /// An obligation of a proof that satisfies `Invariant`, with the moves for proofs applying
    /// the facts `lemmas`.
    pub fn proof(lemmas: &[String]) -> Options {
        Options { steps: PROOF_STEPS, allowance: PROOF_ALLOWANCE, proof_moves: Some(lemmas.to_vec()), ..Options::plain(12) }
    }

    /// The same search with the extended moves, deeper ([`PROOF_DEPTH`]).
    pub fn extended(self) -> Options {
        Options { depth: PROOF_DEPTH, splits: PROOF_SPLITS, extended: true, head: Transparency::FoldsOpaque, normal: Transparency::ComparisonsAndFoldsOpaque, ..self }
    }

    /// The same search, applying only the facts `facts` (replay).
    pub fn only(self, facts: Option<&[String]>) -> Options {
        Options { only: facts.map(<[String]>::to_vec), ..self }
    }
}

/// What one search found.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// The proof, if it found one. It still goes to the kernel.
    pub proof: Option<Ex>,
    /// The rule applications on the path to the proof, in order (empty where it found none).
    pub used: Vec<Used>,
    /// How many goals it tried, and how many costly moves it made.
    pub goals: u64,
    pub costly: u64,
    /// Where it found no proof: the budgets it reached on the way (none: it tried every move it
    /// has within them, so a larger budget would find nothing more), and what was left to prove
    /// where it got furthest.
    pub open: Option<Open>,
}

impl Outcome {
    /// What the proof used, a sentence per rule application.
    pub fn trail(&self) -> Vec<String> {
        self.used.iter().map(Used::prose).collect()
    }
}

/// Try to prove `goal` from the hypotheses `given` (each a proof and its statement), as `opts`
/// says. Past its budgets an obligation is left open, never guessed.
pub fn run(core: &mut Core, given: &[(Ex, Ex)], goal: &Ex, opts: &Options) -> Outcome {
    let mut s = Search {
        core,
        steps: opts.steps,
        clock: 0,
        splits: 0,
        split_limit: opts.splits,
        reached_depth: false,
        reached_splits: false,
        residual: None,
        allowance: opts.allowance,
        lemmas: None,
        proof_moves: opts.proof_moves.clone(),
        only: opts.only.clone(),
        fits: Vec::new(),
        trail: Vec::new(),
        extended: opts.extended,
        head: opts.head,
        normal: opts.normal,
        trace: opts.trace,
    };
    let mut hyps = Vec::new();
    for (p, t) in given {
        s.push_hyp(&mut hyps, p.clone(), t.clone());
    }
    let proof = s.search(&mut hyps, goal, opts.depth, 0);
    let used = if proof.is_some() { std::mem::take(&mut s.trail) } else { Vec::new() };
    let open = proof.is_none().then(|| {
        let mut reached = Vec::new();
        if s.steps == 0 {
            reached.push(Budget::Goals(opts.steps));
        }
        if s.reached_depth {
            reached.push(Budget::Depth(opts.depth));
        }
        if s.reached_splits {
            reached.push(Budget::Splits(opts.splits));
        }
        if s.allowance == 0 {
            reached.push(Budget::Costly(opts.allowance));
        }
        Open { reached, residual: s.residual.take().map(|(_, r)| r) }
    });
    Outcome { proof, used, goals: opts.steps - s.steps, costly: opts.allowance - s.allowance, open }
}

/// One proof search: the core it works in, and its own state.
pub(crate) struct Search<'c> {
    core: &'c mut Core,
    /// Goals it may still try.
    steps: u64,
    /// Counts hypotheses as the search adds them (which pairs forward chaining has tried).
    clock: u64,
    /// Cases on a stuck choice taken along the current path.
    splits: u32,
    /// See [`Options::splits`].
    split_limit: u32,
    /// Whether some path reached the depth limit, or the limit on cases.
    reached_depth: bool,
    reached_splits: bool,
    /// The furthest goal no move applied to, by how far it got (cases taken, then depth used).
    residual: Option<((u32, u32), Residual)>,
    /// The costly moves it may still make.
    allowance: u64,
    /// The statements of the prelude facts it applies, once read.
    lemmas: Option<Vec<(String, Ex)>>,
    /// See [`Options::proof_moves`].
    proof_moves: Option<Vec<String>>,
    /// See [`Options::only`].
    only: Option<Vec<String>>,
    /// Which facts named by moves the search may apply, as worked out ([`move_fact_fits`]).
    fits: Vec<(&'static str, bool)>,
    /// What its proof used, as it stands (moves on abandoned paths removed).
    trail: Vec<Used>,
    /// See [`Options::extended`].
    extended: bool,
    /// See [`Options::head`] and [`Options::normal`].
    head: Transparency,
    normal: Transparency,
    trace: Trace,
}

#[derive(Clone)]
struct Hyp {
    proof: Ex,
    ty: Ex,
    /// Already split by cases (so it is not split again).
    used: bool,
    /// When it joined: forward chaining at a goal tries only pairs with one member newer than
    /// the last chaining above it.
    born: u64,
    /// Its statement in normal form, once worked out.
    norm: Option<Ex>,
    /// Its statement in weak head normal form.
    w: Ex,
    /// For an every-value statement: the values it has been instantiated at (by local).
    inst: Vec<Vec<u32>>,
    /// For a condition on a statement about every value: whether its condition was searched for.
    mp_tried: bool,
}

/// The core's operations, as the search uses them: computing at the head, inferring a type and
/// unifying unfold as the search's moves say ([`Transparency::FoldsOpaque`] under the extended
/// moves); the rest are the core's own.
impl Search<'_> {
    fn transparency(&self) -> Transparency {
        self.head
    }
    fn whnf(&mut self, e: &Ex) -> Ex {
        let t = self.transparency();
        self.core.whnf_in(e, t)
    }
    fn infer(&mut self, e: &Ex) -> Result<Ex, String> {
        let t = self.transparency();
        self.core.infer_in(e, t)
    }
    fn is_prop(&mut self, ty: &Ex) -> bool {
        let t = self.transparency();
        self.core.is_prop_in(ty, t)
    }
    fn unify_normal(&mut self, a: &Ex, b: &Ex) -> bool {
        let t = self.transparency();
        self.core.unify_normal_in(a, b, t)
    }
    fn defeq(&self, a: &Ex, b: &Ex) -> bool {
        self.core.defeq(a, b)
    }
    fn fresh_local(&mut self, name: &str, ty: Ex) -> u32 {
        self.core.fresh_local(name, ty)
    }
    fn local_info(&self, id: u32) -> &LocalInfo {
        self.core.local_info(id)
    }
    fn new_meta(&mut self, ty: Ex, what: &str) -> Ex {
        self.core.new_meta(ty, what)
    }
    fn snapshot(&self) -> Vec<Option<Ex>> {
        self.core.snapshot()
    }
    fn restore(&mut self, snap: Vec<Option<Ex>>) {
        self.core.restore(snap)
    }
    fn lam(&self, x: u32, body: Ex) -> Ex {
        self.core.lam(x, body)
    }
    fn lams(&self, xs: &[u32], body: Ex) -> Ex {
        self.core.lams(xs, body)
    }
    fn pi(&self, x: u32, body: Ex) -> Ex {
        self.core.pi(x, body)
    }
    fn subst(&self, e: &Ex, x: u32, v: &Ex) -> Ex {
        self.core.subst(e, x, v)
    }
    fn zonk(&self, e: &Ex) -> Ex {
        self.core.zonk(e)
    }
    fn has_unsolved(&self, e: &Ex) -> Option<u32> {
        self.core.has_unsolved(e)
    }
    fn abstract_term(&self, e: &Ex, target: &Ex, x: u32) -> Ex {
        self.core.abstract_term(e, target, x)
    }
    fn abstract_term_alpha(&self, e: &Ex, target: &Ex, x: u32) -> Ex {
        self.core.abstract_term_alpha(e, target, x)
    }
    fn read_kernel(&mut self, t: &allium_kernel::Term) -> Ex {
        self.core.from_kernel(t)
    }
    fn shown_term(&self, e: &Ex) -> String {
        shown_term(self.core, e)
    }
    fn pretty(&self, e: &Ex) -> String {
        pretty(self.core, e)
    }
}

impl Search<'_> {
    /// The normal form the search reads: in a proof that satisfies `Invariant`, with comparisons
    /// of numbers kept whole ([`Core::normalise_arith`]).
    fn nf(&mut self, e: &Ex) -> Ex {
        let tr = self.normal;
        self.core.normalise_in(e, tr)
    }

    /// Keep the goal no move applied to, or where the argument got too deep (`hyps` and `goal`),
    /// if it got further than any before: more cases taken along its path, then deeper in the
    /// argument.
    fn note_dead_end(&mut self, hyps: &[Hyp], goal: &Ex, depth: u32) {
        let progress = (self.splits, u32::MAX - depth);
        if self.residual.as_ref().is_some_and(|(p, _)| *p >= progress) {
            return;
        }
        let hyps = hyps.iter().map(|h| self.zonk(&h.ty)).collect();
        let goal = self.zonk(goal);
        self.residual = Some((progress, Residual { hyps, goal }));
    }

    /// Take one costly move from the allowance, if any is left.
    fn costly(&mut self) -> bool {
        if self.allowance == 0 {
            return false;
        }
        self.allowance -= 1;
        true
    }

    /// A hypothesis's statement in normal form (worked out once).
    fn norm_of(&mut self, hyps: &mut [Hyp], i: usize) -> Ex {
        if let Some(n) = &hyps[i].norm {
            return n.clone();
        }
        let n = self.nf(&hyps[i].ty);
        hyps[i].norm = Some(n.clone());
        n
    }

    /// The statements of the facts the search applies ([`LEMMAS`], or the proof moves' own),
    /// read once.
    fn lemma_statements(&mut self) -> Vec<(String, Ex)> {
        if self.lemmas.is_none() {
            let mut out = Vec::new();
            let mut names: Vec<String> = match &self.proof_moves {
                Some(ls) => ls.iter().filter(|l| l.as_str() != "List.agree-all-equal").cloned().collect(),
                None => LEMMAS.iter().map(|l| l.to_string()).collect(),
            };
            if self.extended {
                names.extend(EXTENDED_LEMMAS.iter().map(|l| l.to_string()));
            }
            if let Some(only) = &self.only {
                names.retain(|l| only.contains(l));
            }
            for l in &names {
                if let Some(info) = self.core.env.get(&Name::new(l)) {
                    let ty = info.ty.clone();
                    let ty = self.read_kernel(&ty);
                    let w = self.whnf(&ty);
                    out.push((l.clone(), w));
                }
            }
            self.lemmas = Some(out);
        }
        self.lemmas.clone().unwrap_or_default()
    }

    /// Whether a move may apply the fact `name` it names ([`move_fact_fits`]), worked out once
    /// per search.
    fn fits(&mut self, name: &'static str) -> bool {
        if let Some((_, ok)) = self.fits.iter().find(|(n, _)| *n == name) {
            return *ok;
        }
        let ok = move_fact_fits(self.core, name, self.only.as_deref());
        self.fits.push((name, ok));
        ok
    }

    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    fn push_hyp(&mut self, hyps: &mut Vec<Hyp>, proof: Ex, ty: Ex) {
        let w = self.whnf(&ty);
        let born = self.tick();
        hyps.push(Hyp { proof: proof.clone(), ty, used: false, born, norm: None, w: w.clone(), inst: Vec::new(), mp_tried: false });
        let (head, args) = core::spine(&w);
        if core::const_name(&head) == Some("And") && args.len() == 2 {
            let (a, b) = (args[0].clone(), args[1].clone());
            let l = build::ok("the left of a conjunction", build::and_left(self.core, &a, &b, (&proof, &w)));
            let r = build::ok("the right of a conjunction", build::and_right(self.core, &a, &b, (&proof, &w)));
            self.push_hyp(hyps, l, a);
            self.push_hyp(hyps, r, b);
        } else if core::const_name(&head) == Some("Eq") && args.len() == 3 && self.proof_moves.is_some() {
            for (p, t) in self.injection(&args[0], &args[1], &args[2], (&proof, &w)) {
                self.push_hyp(hyps, p, t);
            }
        }
    }

    /// Equal alternatives have equal fields (a move for proofs): from `h : C(xs) = C(ys)`, each
    /// `xi = yi` whose type does not depend on an earlier field, proved by applying to `h` the
    /// function that reads field `i` (`xi` where the value is another alternative).
    fn injection(&mut self, ty: &Ex, a: &Ex, b: &Ex, h: build::Pf) -> Vec<(Ex, Ex)> {
        let mut out = Vec::new();
        let (wa, wb) = (self.whnf(a), self.whnf(b));
        let (ha, xs) = core::spine(&wa);
        let (hb, ys) = core::spine(&wb);
        let (Some(ca), Some(cb)) = (core::const_name(&ha), core::const_name(&hb)) else { return out };
        if ca != cb {
            return out;
        }
        let Some(info) = self.core.env.get(&Name::new(ca)) else { return out };
        let ConstantKind::Constructor { inductive, index, nparams, nfields } = info.kind.clone() else { return out };
        if xs.len() != nparams + nfields || ys.len() != xs.len() || nfields == 0 {
            return out;
        }
        let Some(ConstantKind::Inductive(ind)) = self.core.env.get(&inductive).map(|i| i.kind.clone()) else { return out };
        if ind.nindices != 0 {
            return out;
        }
        let params = &xs[..nparams];
        for i in 0..nfields {
            let (x, y) = (xs[nparams + i].clone(), ys[nparams + i].clone());
            if self.defeq(&x, &y) {
                continue;
            }
            let Ok(fty) = self.infer(&x) else { continue };
            // A field whose type mentions an earlier field is left alone.
            if xs[nparams..nparams + i].iter().any(|e| contains(&fty, e)) {
                continue;
            }
            let o = self.fresh_local("o", ty.clone());
            let m = self.fresh_local("_", ty.clone());
            let motive = self.lam(m, fty.clone());
            let tr = self.transparency();
            let Ok((mut f, mut fty_all)) = build::eliminator(self.core, &ind.recursor, Some(1), params, &motive, tr) else { continue };
            let mut ok = true;
            for k in 0..ind.ctors.len() {
                let Some(case) = build::next_case(self.core, &fty_all, tr) else {
                    ok = false;
                    break;
                };
                // The minor: its fields, then field `i` of this alternative, or `x` for another.
                let (fields, _) = build::case_fields(self.core, &case.dom, tr);
                let body = if k == index { core::local(fields[i]) } else { x.clone() };
                let minor = self.lams(&fields, body);
                (f, fty_all) = build::add_case(self.core, &f, &case, &minor);
            }
            if !ok {
                continue;
            }
            let read = self.lam(o, core::app(f, core::local(o)));
            let p = build::ok("equal alternatives have equal fields", build::eq_congr(self.core, ty, &fty, &read, a, b, h));
            let t = build::eq(&fty, &x, &y);
            self.trail.push(Used::Fields);
            out.push((p, t));
        }
        out
    }

    /// The value a claim pins (a move for proofs): where the goal is `all-equal` of a filtered,
    /// mapped sequence, and a hypothesis says `every x... (premises) implies v = some(a)` with `a`
    /// its last value, `List.agree-all-equal` applied with `v` at each choice of values in scope
    /// for the other `x`s.
    fn pinned(&mut self, hyps: &mut Vec<Hyp>, goal: &Ex, g: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        if !self.proof_moves.as_ref().is_some_and(|ls| ls.iter().any(|l| l == crate::script::PINS)) || !self.fits(crate::script::PINS) {
            return None;
        }
        // The goal, in normal form, is `all-equal` unfolded; look for the fact's conclusion there
        // rather than by name.
        let lemma = Name::new("List.agree-all-equal");
        self.core.env.get(&lemma)?;
        let mut in_scope = Vec::new();
        free_locals(&self.nf(goal), &[], &mut in_scope);
        for h in hyps.iter() {
            free_locals(&h.ty, &[], &mut in_scope);
        }
        in_scope.retain(|x| self.is_value_local(*x));
        let cands: Vec<(Ex, Ex)> = hyps.iter().map(|h| (h.proof.clone(), h.w.clone())).collect();
        for (_, w) in cands {
            // Its value binders, then its conclusion.
            let mut binders: Vec<(u32, Ex)> = Vec::new();
            let mut t = w.clone();
            while let E::Pi(x, dom, cod) = &*t.clone() {
                if self.is_prop(dom) {
                    t = cod.clone();
                    continue;
                }
                binders.push((*x, dom.clone()));
                t = cod.clone();
            }
            let concl = self.whnf(&t);
            let (head, args) = core::spine(&concl);
            if core::const_name(&head) != Some("Eq") || args.len() != 3 || binders.is_empty() {
                continue;
            }
            let (v, rhs) = (args[1].clone(), args[2].clone());
            let wr = self.whnf(&rhs);
            let (rh, rargs) = core::spine(&wr);
            if core::const_name(&rh) != Some("Maybe.some") || rargs.len() != 2 {
                continue;
            }
            let E::Local(last) = &*rargs[1] else { continue };
            let bty = rargs[0].clone();
            // The other binders, each at a value in scope of its type (a few choices at most).
            let others: Vec<(u32, Ex)> = binders.iter().filter(|(x, _)| x != last).cloned().collect();
            let mut choices: Vec<Vec<Ex>> = vec![vec![]];
            for (_, ty) in &others {
                let fits: Vec<Ex> = in_scope.iter().filter(|y| self.defeq(&self.local_info(**y).ty.clone(), ty)).map(|y| core::local(*y)).collect();
                choices = choices.iter().flat_map(|c| fits.iter().map(move |f| { let mut c = c.clone(); c.push(f.clone()); c })).take(8).collect();
            }
            for choice in choices {
                let mut k = v.clone();
                for ((x, _), val) in others.iter().zip(&choice) {
                    k = self.subst(&k, *x, val);
                }
                if mentions_local(&k, *last) || others.iter().any(|(x, _)| mentions_local(&k, *x)) {
                    continue;
                }
                let f = build::ok("the value a claim pins", build::fact(self.core, "List.agree-all-equal", &[Arg::Value(bty.clone()), Arg::Value(k.clone())]));
                let Ok(fty) = self.infer(&f) else { continue };
                let fw = self.whnf(&fty);
                let mark = self.trail.len();
                if let Some(p) = self.apply_fact(hyps, &f, &fw, g, depth, chained) {
                    let shown = self.shown_term(&k);
                    self.trail.insert(mark, Used::Pinned { value: shown });
                    return Some(p);
                }
            }
        }
        None
    }

    /// `chained`: the clock when forward chaining last ran above this goal. What a failed
    /// search noted in the trail is taken back out.
    fn search(&mut self, hyps: &mut Vec<Hyp>, goal: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        let mark = self.trail.len();
        let r = self.search_goal(hyps, goal, depth, chained);
        if r.is_none() {
            self.trail.truncate(mark);
        }
        r
    }

    fn search_goal(&mut self, hyps: &mut Vec<Hyp>, goal: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        if depth == 0 || self.steps == 0 {
            if depth == 0 && self.steps > 0 {
                // Where the argument got too deep: what was left there.
                self.reached_depth = true;
                self.note_dead_end(hyps, goal, depth);
            }
            if self.trace.goals {
                eprintln!("CUT depth={depth} steps={} splits={} costly={}", self.steps, self.splits, self.allowance);
            }
            return None;
        }
        self.steps -= 1;
        let g = self.whnf(goal);
        if self.trace.goals {
            let hs: Vec<String> = hyps.iter().map(|h| self.shown_term(&h.ty)).collect();
            eprintln!("GOAL d{depth} {}\n   HYPS {}", self.shown_term(&g), hs.join("\n        "));
        }
        for h in hyps.iter().rev() {
            // Two statements headed by different rigid names (after computing at the head)
            // are not the same: skip the full comparison.
            if rigid_clash(&h.w, &g) {
                continue;
            }
            if self.defeq(&h.ty, goal) {
                return Some(h.proof.clone());
            }
        }
        if let E::Pi(x, dom, cod) = &*g {
            let name = self.local_info(*x).name.clone();
            let id = self.fresh_local(&name, dom.clone());
            let mark = hyps.len();
            if self.is_prop(dom) {
                self.push_hyp(hyps, core::local(id), dom.clone());
            }
            let body_goal = self.subst(cod, *x, &core::local(id));
            let r = self.search(hyps, &body_goal, depth, chained);
            hyps.truncate(mark);
            return r.map(|b| self.lam(id, b));
        }
        let (head, args) = core::spine(&g);
        match (core::const_name(&head), args.len()) {
            (Some("True"), 0) => return Some(build::true_intro()),
            (Some("And"), 2) => {
                let pa = self.search(hyps, &args[0], depth - 1, chained)?;
                let pb = self.search(hyps, &args[1], depth - 1, chained)?;
                return Some(build::ok("both sides of `and`", build::and_intro(self.core, &args[0], &args[1], (&pa, &args[0]), (&pb, &args[1]))));
            }
            (Some("Eq"), 3) if self.defeq(&args[1], &args[2]) => {
                return Some(build::ok("reflexivity", build::eq_refl(self.core, &args[0], &args[1])));
            }
            (Some("Or"), 2) => {
                if let Some(pa) = self.search(hyps, &args[0], depth - 1, chained) {
                    return Some(build::ok("the left of `or`", build::or_inl(self.core, &args[0], &args[1], (&pa, &args[0]))));
                }
                if let Some(pb) = self.search(hyps, &args[1], depth - 1, chained) {
                    return Some(build::ok("the right of `or`", build::or_inr(self.core, &args[0], &args[1], (&pb, &args[1]))));
                }
            }
            _ => {}
        }
        // Contradictions among the hypotheses.
        if let Some(f) = self.contradiction_in(hyps) {
            return Some(build::ok("a contradiction", build::impossible(self.core, goal, (&f, &core::cnst("False")))));
        }
        // Comparisons of numbers that chain to a number above itself (proofs, 2026-12-15).
        if self.extended {
            if let Some((f, facts)) = self.comparisons_contradict(hyps) {
                self.trail.push(Used::Comparisons { facts });
                return Some(build::ok("comparisons that chain", build::impossible(self.core, goal, (&f, &core::cnst("False")))));
            }
        }
        // A fold over a log one message longer (or over no message): one step of it, by the
        // prelude's fold facts (proofs, 2026-12-15).
        if self.extended {
            if let Some(r) = self.fold_step(hyps, goal, depth, chained) {
                return r;
            }
        }

        // A name equal to a value: put the value in its place everywhere. In a proof (2026-12-15),
        // the goal as stated, not its weak head normal form, so that comparisons of numbers stay
        // whole in what follows.
        let stated = if self.extended { goal.clone() } else { g.clone() };
        if let Some(r) = self.substitute(hyps, &stated, depth) {
            return r;
        }
        // A stuck value known to be an alternative: put the alternative in its place (proofs).
        if self.extended {
            if let Some(r) = self.rewrite(hyps, goal, depth, chained) {
                return r;
            }
        }
        // A hypothesis, or the goal, that is itself a case analysis stuck on a choice: cases on
        // that choice first (proofs, 2026-12-15), as a person reads `match` in what they know.
        if self.extended {
            if let Some(r) = self.split_stuck_statement(hyps, goal, depth, chained) {
                return r;
            }
        }
        // Apply an implication whose conclusion is the goal (or false).
        for i in (0..hyps.len()).rev() {
            let h = hyps[i].clone();
            if let E::Pi(x, dom, cod) = &*h.w {
                if cod.as_ref() != &E::Local(*x) && !mentions_local(cod, *x) {
                    let concl_is_false = core::const_name(&self.whnf(cod)) == Some("False");
                    // `not P` is no help in proving `P`.
                    if (self.defeq(cod, goal) || concl_is_false) && !self.defeq(dom, goal) {
                        // In a proof (2026-12-15), `not P` where the goal is something else is
                        // used only where `P` is at hand: searching for `P` at every goal (a
                        // guard's `not`, say) spends the search on what the guard rules out.
                        let found = if self.extended && concl_is_false && !self.defeq(cod, goal) {
                            self.at_hand(hyps, dom)
                        } else {
                            self.search(hyps, dom, depth - 1, chained)
                        };
                        if let Some(pa) = found {
                            let p = build::ok("an implication applied", build::app_proof(self.core, &h.proof, &h.w, Arg::Proof(pa, dom.clone())));
                            return Some(if concl_is_false && !self.defeq(cod, goal) {
                                build::ok("an implication to `False`", build::impossible(self.core, goal, (&p, cod)))
                            } else {
                                p
                            });
                        }
                    }
                }
            }
        }
        // A hypothesis `(every x. P(x)) implies Q` (an invariant with a condition): its condition
        // searched for once, from what is at hand (proofs only); with it, `Q` joins.
        if self.extended && self.allowance > 0 {
            for i in 0..hyps.len() {
                if hyps[i].mp_tried {
                    continue;
                }
                let w = hyps[i].w.clone();
                let E::Pi(x, dom, cod) = &*w else { continue };
                if !self.is_prop(dom) || mentions_local(cod, *x) || !matches!(&*self.whnf(dom), E::Pi(..)) {
                    continue;
                }
                hyps[i].mp_tried = true;
                self.costly();
                let mark = hyps.len();
                if let Some(pd) = self.search(hyps, dom, depth - 1, chained) {
                    hyps.truncate(mark);
                    let p = build::ok("an invariant's condition", build::app_proof(self.core, &hyps[i].proof, &w, Arg::Proof(pd, dom.clone())));
                    let t = cod.clone();
                    if !hyps.iter().any(|h| self.defeq(&h.ty, &t)) {
                        self.push_hyp(hyps, p, t);
                        let r = self.search(hyps, goal, depth, chained);
                        hyps.truncate(mark);
                        hyps[i].mp_tried = false;
                        return r;
                    }
                }
                hyps.truncate(mark);
            }
        }
        // An every-value hypothesis with no premise at the values in scope (proofs only), then
        // the search goes on with what it gives.
        let now = self.clock;
        let mark = hyps.len();
        let inst_marks: Vec<usize> = hyps.iter().map(|h| h.inst.len()).collect();
        if self.extended && self.allowance > 0 && self.instantiate(hyps, &g) {
            self.costly();
            // Forward chaining has not run since `chained`: what instantiation adds is chained with
            // every hypothesis, old or new, not only with the new ones.
            let r = self.search(hyps, goal, depth, chained);
            hyps.truncate(mark);
            // The instances are gone with the path that made them: another path may make them
            // again.
            for (h, m) in hyps.iter_mut().zip(&inst_marks) {
                h.inst.truncate(*m);
            }
            return r;
        }
        // What the hypotheses give together (forward chaining), then the search goes on with it.
        if self.allowance > 0 && self.forward(hyps, chained) {
            self.costly();
            let r = self.search(hyps, goal, depth, now);
            hyps.truncate(mark);
            return r;
        }
        // Cases on a disjunctive hypothesis.
        for i in (0..hyps.len()).rev() {
            if hyps[i].used {
                continue;
            }
            let (head, args) = core::spine(&hyps[i].w);
            if core::const_name(&head) == Some("Or") && args.len() == 2 {
                hyps[i].used = true;
                let (proof, stated) = (hyps[i].proof.clone(), hyps[i].w.clone());
                let mut branches = Vec::new();
                for side in &args {
                    let id = self.fresh_local("case", side.clone());
                    let mark = hyps.len();
                    self.push_hyp(hyps, core::local(id), side.clone());
                    let r = self.search(hyps, goal, depth - 1, chained);
                    hyps.truncate(mark);
                    match r {
                        // Each case, and what it proves: the goal, from the case's side.
                        Some(b) => branches.push((self.lam(id, b), self.pi(id, goal.clone()))),
                        None => break,
                    }
                }
                hyps[i].used = false;
                if branches.len() == 2 {
                    let (r, rt) = branches.pop().unwrap();
                    let (l, lt) = branches.pop().unwrap();
                    return Some(build::ok("cases on `or`", build::or_elim(self.core, &args[0], &args[1], goal, (&proof, &stated), (&l, &lt), (&r, &rt))));
                }
                // Cases are taken without backtracking: if one fails, so does the goal.
                return None;
            }
        }
        // Apply a hypothesis, or a fact about the combinators, once its parameters are worked
        // out from the goal.
        // In a proof (2026-12-15), matched against the goal as stated, not its weak head normal
        // form: a comparison of numbers unfolds there and no longer matches a fact about it.
        let target = if self.extended { goal.clone() } else { g.clone() };
        for i in (0..hyps.len()).rev() {
            let (proof, w) = (hyps[i].proof.clone(), hyps[i].w.clone());
            if let Some(p) = self.apply_fact(hyps, &proof, &w, &target, depth, chained) {
                return Some(p);
            }
        }
        for (l, w) in self.lemma_statements() {
            let mark = self.trail.len();
            if let Some(p) = self.apply_fact(hyps, &core::cnst(&l), &w, &target, depth, chained) {
                self.trail.insert(mark, Used::Fact { fact: l });
                return Some(p);
            }
        }
        if let Some(p) = self.pinned(hyps, goal, &g, depth, chained) {
            return Some(p);
        }
        // Cases on a choice the goal or a hypothesis is stuck on.
        let before = self.steps;
        let r = self.split(hyps, &target, depth, chained);
        if r.is_none() && self.steps == before {
            self.note_dead_end(hyps, goal, depth);
        }
        if r.is_none() && self.trace.goals {
            let gnf = self.nf(goal); eprintln!("DEAD d{depth} splits={} costly={} {}", self.splits, self.allowance, self.pretty(&gnf));
            if self.trace.dead_hyps {
                for h in hyps.iter() {
                    let n = self.nf(&h.ty);
                    eprintln!("    DH{} {}", if h.used { "*" } else { "" }, self.pretty(&n));
                }
            }
        }
        r
    }

    /// A proof of `p` at hand, with no search: a hypothesis, `True`, or an equation whose sides
    /// compute to one value.
    fn at_hand(&mut self, hyps: &[Hyp], p: &Ex) -> Option<Ex> {
        if let Some(h) = hyps.iter().find(|h| self.defeq(&h.ty, p)) {
            return Some(h.proof.clone());
        }
        let w = self.whnf(p);
        let (head, args) = core::spine(&w);
        match (core::const_name(&head), args.len()) {
            (Some("True"), 0) => Some(build::true_intro()),
            (Some("Eq"), 3) if self.defeq(&args[1], &args[2]) => Some(build::ok("reflexivity", build::eq_refl(self.core, &args[0], &args[1]))),
            _ => None,
        }
    }

    // ---- Contradiction ---------------------------------------------------------------------

    /// A proof of `False` from comparisons among the hypotheses that chain (`a <= b`, `b <= c`,
    /// each step's two ends the same term) from a number to one below it (`x + k <= ... <= x + j`
    /// with `k > j`), along `Nat.le-trans`, `Nat.le-of-succ-le` and `Nat.lt-irrefl`; with the
    /// facts it applied, in that order.
    fn comparisons_contradict(&mut self, hyps: &mut [Hyp]) -> Option<(Ex, Vec<String>)> {
        if !self.fits("Nat.lt-irrefl") {
            return None;
        }
        let (chains, weakens) = (self.fits("Nat.le-trans"), self.fits("Nat.le-of-succ-le"));
        // Each comparison `a <= b` (or `a < b`, which is `a + 1 <= b`) with its proof.
        // Each edge: `a <= b`, its proof, and the statement its proof is known by.
        let mut edges: Vec<(Ex, Ex, Ex, Ex)> = Vec::new();
        for i in 0..hyps.len() {
            let n = self.norm_of(hyps, i);
            let (head, args) = core::spine(&n);
            match (core::const_name(&head), args.len()) {
                (Some("Nat.le"), 2) => edges.push((args[0].clone(), args[1].clone(), hyps[i].proof.clone(), n.clone())),
                (Some("Nat.lt"), 2) => edges.push((core::app(core::cnst("Nat.succ"), args[0].clone()), args[1].clone(), hyps[i].proof.clone(), n.clone())),
                _ => {}
            }
        }
        if edges.is_empty() || edges.len() > 40 {
            return None;
        }
        // Paths of up to three comparisons, each from the start of an edge, by their edges (the
        // proof is built only for the path used).
        let mut paths: Vec<(Ex, Ex, Vec<usize>)> = edges.iter().enumerate().map(|(k, (a, b, _, _))| (a.clone(), b.clone(), vec![k])).collect();
        let mut frontier = paths.clone();
        for _ in 0..2 {
            let mut next = Vec::new();
            for (a, b, via) in &frontier {
                for (k, (b2, c, _, _)) in edges.iter().enumerate() {
                    if core::alpha_eq(b, b2) {
                        let mut via = via.clone();
                        via.push(k);
                        next.push((a.clone(), c.clone(), via));
                    }
                }
            }
            if next.len() > 200 {
                next.truncate(200);
            }
            paths.extend(next.iter().cloned());
            frontier = next;
        }
        for (a, c, via) in paths {
            let (ba, ka) = succs(&a);
            let (bc, kc) = succs(&c);
            if ka <= kc || !core::alpha_eq(&ba, &bc) || (via.len() > 1 && !chains) || (ka > kc + 1 && !weakens) {
                continue;
            }
            let mut facts: Vec<String> = Vec::new();
            if via.len() > 1 {
                facts.push("Nat.le-trans".into());
            }
            if ka > kc + 1 {
                facts.push("Nat.le-of-succ-le".into());
            }
            facts.push("Nat.lt-irrefl".into());
            // The chain `a <= ... <= c`, along `Nat.le-trans`.
            let (_, mut to, mut proof, mut stated) = edges[via[0]].clone();
            for k in &via[1..] {
                let (_, c2, q, qs) = edges[*k].clone();
                proof = build::ok("comparisons chained", build::le_trans(self.core, &a, &to, &c2, (&proof, &stated), (&q, &qs)));
                stated = build::le(&a, &c2);
                to = c2;
            }
            // `x + k <= x + j`, `k > j`: down to `x + j + 1 <= x + j`, then no number is below itself.
            let x = nat_plus(&bc, kc);
            let mut m = ka;
            while m > kc + 1 {
                let lower = nat_plus(&ba, m - 1);
                proof = build::ok("a comparison weakened", build::fact(self.core, "Nat.le-of-succ-le", &[Arg::Value(lower.clone()), Arg::Value(c.clone()), Arg::Proof(proof, stated)]));
                stated = build::le(&lower, &c);
                m -= 1;
            }
            return Some((build::ok("no number is below itself", build::fact(self.core, "Nat.lt-irrefl", &[Arg::Value(x), Arg::Proof(proof, stated)])), facts));
        }
        None
    }

    /// A proof of `False` from the hypotheses, if they plainly contradict each other.
    fn contradiction_in(&mut self, hyps: &[Hyp]) -> Option<Ex> {
        for i in (0..hyps.len()).rev() {
            if let Some(f) = self.contradiction(&hyps[i]) {
                return Some(f);
            }
        }
        // Two equations giving one value two different alternatives: `a = x`, `a = y`.
        let eqs: Vec<(Ex, Ex, Ex, Ex, Ex)> = hyps
            .iter()
            .filter_map(|h| {
                let (head, args) = core::spine(&h.w);
                (core::const_name(&head) == Some("Eq") && args.len() == 3)
                    .then(|| (args[0].clone(), args[1].clone(), args[2].clone(), h.proof.clone(), h.w.clone()))
            })
            .collect();
        for i in 0..eqs.len() {
            for j in (i + 1)..eqs.len() {
                let (ty, a, x, hx, hxs) = &eqs[i];
                let (_, b, y, hy, hys) = &eqs[j];
                if !self.defeq(a, b) || !self.defeq(&eqs[i].0, &eqs[j].0) {
                    continue;
                }
                // x = a = y.
                let xa = build::ok("an equation turned round", build::eq_symm(self.core, ty, a, x, (hx, hxs)));
                let xy = build::ok("two equations chained", build::eq_trans(self.core, ty, x, a, y, (&xa, &build::eq(ty, x, a)), (hy, hys)));
                if let Some(f) = self.discriminate(ty, x, y, (&xy, &build::eq(ty, x, y))) {
                    return Some(f);
                }
            }
        }
        None
    }

    /// A proof of `False` from one hypothesis, if it is plainly contradictory.
    fn contradiction(&mut self, h: &Hyp) -> Option<Ex> {
        let (head, args) = core::spine(&h.w);
        match (core::const_name(&head), args.len()) {
            (Some("False"), 0) => Some(h.proof.clone()),
            (Some("Eq"), 3) => self.discriminate(&args[0], &args[1], &args[2], (&h.proof, &h.w)),
            _ => None,
        }
    }

    /// From `h : a = b`, where `a` and `b` are different alternatives of the same choice,
    /// a proof of `False`.
    fn discriminate(&mut self, ty: &Ex, a: &Ex, b: &Ex, h: build::Pf) -> Option<Ex> {
        let (_, ia) = self.ctor_of(a)?;
        let (_, ib) = self.ctor_of(b)?;
        if ia == ib {
            return None;
        }
        let w = self.whnf(ty);
        let (dhead, dparams) = core::spine(&w);
        let E::Const(dname, _) = &*dhead else { return None };
        let ConstantKind::Inductive(ind) = &self.core.env.get(dname)?.kind else {
            return None;
        };
        if ind.nindices != 0 || dparams.len() != ind.nparams {
            return None;
        }
        let nctors = ind.ctors.len();
        let recursor = ind.recursor.clone();
        // The discriminator: true on `a`'s alternative, false on every other.
        let x = self.fresh_local("x", ty.clone());
        let motive_x = self.fresh_local("_", ty.clone());
        let motive = self.lam(motive_x, core::prop());
        let tr = self.transparency();
        let (mut d, mut dty) = build::eliminator(self.core, &recursor, Some(1), &dparams, &motive, tr).ok()?;
        for k in 0..nctors {
            let case = build::next_case(self.core, &dty, tr)?;
            let minor = self.constant_minor(&case.dom, if k == ia { "True" } else { "False" });
            (d, dty) = build::add_case(self.core, &d, &case, &minor);
        }
        let disc = self.lam(x, core::app(d, core::local(x)));
        Some(build::ok("different alternatives", build::eq_subst(self.core, ty, &disc, a, b, h, (&build::true_intro(), &core::cnst("True")))))
    }

    /// The alternative a value computes to, if it computes to one.
    fn ctor_of(&mut self, e: &Ex) -> Option<(Name, usize)> {
        let w = self.whnf(e);
        let (head, _) = core::spine(&w);
        let E::Const(n, _) = &*head else { return None };
        match &self.core.env.get(n)?.kind {
            ConstantKind::Constructor { index, .. } => Some((n.clone(), *index)),
            _ => None,
        }
    }

    /// `fun (fields...) => c`, over the binders of a minor premise's type.
    fn constant_minor(&mut self, ty: &Ex, c: &str) -> Ex {
        match &**ty {
            E::Pi(y, dom, cod) => {
                let name = self.local_info(*y).name.clone();
                let id = self.fresh_local(&name, dom.clone());
                let cod = self.subst(cod, *y, &core::local(id));
                let body = self.constant_minor(&cod, c);
                self.lam(id, body)
            }
            _ => core::cnst(c),
        }
    }

    // ---- Substitution ----------------------------------------------------------------------

    /// Where a hypothesis says a name equals a value (`t = t0`), carry on with the value in the
    /// name's place, in the goal and every hypothesis. `None` if there is no such hypothesis;
    /// otherwise the result of the search that follows (no backtracking).
    fn substitute(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32) -> Option<Option<Ex>> {
        for i in (0..hyps.len()).rev() {
            let (head, args) = core::spine(&hyps[i].w);
            if core::const_name(&head) != Some("Eq") || args.len() != 3 {
                continue;
            }
            let (ty, a, b) = (args[0].clone(), args[1].clone(), args[2].clone());
            // A value, not a proof or a function.
            if self.is_prop(&ty) || matches!(&*self.whnf(&ty), E::Pi(..)) {
                continue;
            }
            let e = hyps[i].proof.clone();
            // `x = r` (forward) or `r = x`.
            let (x, r, forward) = match (&*a, &*b) {
                (E::Local(x), _) if !mentions_local(&b, *x) => (*x, b.clone(), true),
                (_, E::Local(x)) if !mentions_local(&a, *x) => (*x, a.clone(), false),
                _ => continue,
            };
            if !self.is_value_local(x) {
                continue;
            }
            // Nothing else in scope may have a type that mentions `x` (a proof of `x = t0`
            // from a case split, say): replacing `x` would leave it ill-typed.
            // Normal forms: a proof the goal or a hypothesis mentions only before it computes
            // (the evidence of a case already taken) does not count.
            let gn = self.nf(goal);
            let norms: Vec<Ex> = (0..hyps.len()).map(|j| self.norm_of(hyps, j)).collect();
            let mut free = Vec::new();
            free_locals(&gn, &[], &mut free);
            for (j, n) in norms.iter().enumerate() {
                if j != i {
                    free_locals(n, &[], &mut free);
                }
            }
            if free.iter().any(|y| *y != x && mentions_local(&self.local_info(*y).ty.clone(), x)) {
                continue;
            }
            // A proof of `x = r`, and of `r = x`.
            let xe = core::local(x);
            let stated = hyps[i].w.clone();
            let x_r = if forward { e.clone() } else { build::ok("an equation turned round", build::eq_symm(self.core, &ty, &r, &xe, (&e, &stated))) };
            let r_x = if forward { build::ok("an equation turned round", build::eq_symm(self.core, &ty, &xe, &r, (&e, &stated))) } else { e.clone() };
            // What each proves: the hypothesis's own statement, or the turned equation's.
            let (x_r_is, r_x_is) = if forward { (stated.clone(), build::eq(&ty, &r, &xe)) } else { (build::eq(&ty, &xe, &r), stated.clone()) };
            let mut next = Vec::new();
            for (j, h) in hyps.iter().enumerate() {
                if j == i {
                    continue;
                }
                if !mentions_local(&norms[j], x) {
                    next.push(h.clone());
                    continue;
                }
                // h : H(x) gives H(r).
                let motive = build::motive_of_local(self.core, &ty, &norms[j], x);
                let p = build::ok("a name replaced by its value", build::eq_subst(self.core, &ty, &motive, &xe, &r, (&x_r, &x_r_is), (&h.proof, &h.ty)));
                let t = self.subst(&norms[j], x, &r);
                if self.extended {
                    // Taken apart as any new hypothesis is (proofs, 2026-12-15).
                    let at = next.len();
                    self.push_hyp(&mut next, p, t);
                    next[at].inst = h.inst.clone();
                    next[at].mp_tried = h.mp_tried;
                    continue;
                }
                let born = self.tick();
                let w = self.whnf(&t);
                next.push(Hyp { proof: p, ty: t, used: false, born, norm: None, w, inst: h.inst.clone(), mp_tried: h.mp_tried });
            }
            let g2 = self.subst(&gn, x, &r);
            let res = self.search(&mut next, &g2, depth, 0).map(|pf| {
                // From G(r), G(x).
                let motive = build::motive_of_local(self.core, &ty, &gn, x);
                build::ok("a name replaced by its value", build::eq_subst(self.core, &ty, &motive, &r, &xe, (&r_x, &r_x_is), (&pf, &g2)))
            });
            return Some(res);
        }
        None
    }

    /// Where a hypothesis says a value that does not compute is an alternative (`v = C(xs)`, a
    /// case's equation, a guard), carry on with the alternative in its place, in the goal and
    /// every other hypothesis that mentions it (a move for proofs, 2026-12-15). `None` if there is
    /// no such hypothesis with anything to rewrite; otherwise the result of the search that
    /// follows (no backtracking).
    fn rewrite(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64) -> Option<Option<Ex>> {
        // Equations with an alternative or a number on the right first, then any other whose
        // right side does not contain its left (`taken = count(delivered)`).
        for general in [false, true] {
            if let Some(r) = self.rewrite_pass(hyps, goal, depth, chained, general) {
                return Some(r);
            }
        }
        None
    }

    fn rewrite_pass(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64, general: bool) -> Option<Option<Ex>> {
        for i in (0..hyps.len()).rev() {
            let (head, args) = core::spine(&hyps[i].w);
            if core::const_name(&head) != Some("Eq") || args.len() != 3 {
                continue;
            }
            let (ty, a, b) = (args[0].clone(), args[1].clone(), args[2].clone());
            if self.is_prop(&ty) || matches!(&*self.whnf(&ty), E::Pi(..)) || matches!(&*a, E::Local(_)) {
                continue;
            }
            let value = |this: &mut Self, e: &Ex| this.ctor_of(e).is_some() || matches!(&*this.whnf(e), E::Nat(_));
            if value(self, &a) || (!general && !value(self, &b)) {
                continue;
            }
            let a = self.nf(&a);
            if general {
                let bn = self.nf(&b);
                if contains_alpha(&bn, &a) || core::alpha_eq(&a, &bn) {
                    continue;
                }
            }
            let gn = self.nf(goal);
            let norms: Vec<Ex> = (0..hyps.len()).map(|j| self.norm_of(hyps, j)).collect();
            let in_goal = contains_alpha(&gn, &a);
            let in_hyps: Vec<usize> = (0..hyps.len()).filter(|j| *j != i && contains_alpha(&norms[*j], &a)).collect();
            if self.trace.goals {
                eprintln!("REWRITE? {} in_goal={in_goal} in_hyps={in_hyps:?}", self.shown_term(&a).chars().take(100).collect::<String>());
            }
            if !in_goal && in_hyps.is_empty() {
                continue;
            }
            let e = hyps[i].proof.clone();
            let stated = hyps[i].w.clone();
            return Some(self.rewrite_with(hyps, &gn, &norms, &in_hyps, &ty, &a, &b, (&e, &stated), depth, chained));
        }
        None
    }

    /// Carry on with `b` in place of `a` in the goal (in normal form, `gn`) and in the hypotheses
    /// `in_hyps` (with normal forms `norms`), along `e : a = b`.
    #[allow(clippy::too_many_arguments)]
    fn rewrite_with(&mut self, hyps: &mut [Hyp], gn: &Ex, norms: &[Ex], in_hyps: &[usize], ty: &Ex, a: &Ex, b: &Ex, e: build::Pf, depth: u32, chained: u64) -> Option<Ex> {
        let b_a = build::ok("an equation turned round", build::eq_symm(self.core, ty, a, b, e));
        let b_a_is = build::eq(ty, b, a);
        let mut next = Vec::new();
        for (j, h) in hyps.iter().enumerate() {
            if !in_hyps.contains(&j) {
                next.push(h.clone());
                continue;
            }
            let motive = build::motive(self.core, ty, &norms[j], a, true);
            let p = build::ok("a value rewritten", build::eq_subst(self.core, ty, &motive, a, b, e, (&h.proof, &h.ty)));
            // In normal form, not weak head normal form: a comparison of numbers stays whole.
            let t = self.nf(&core::app(motive, b.clone()));
            // What it now says is taken apart as any new hypothesis is (its conjuncts, the fields
            // of equal alternatives).
            let at = next.len();
            self.push_hyp(&mut next, p, t);
            next[at].inst = h.inst.clone();
            next[at].mp_tried = h.mp_tried;
        }
        let gmotive = build::motive(self.core, ty, gn, a, true);
        let g2 = self.nf(&core::app(gmotive.clone(), b.clone()));
        let pf = self.search(&mut next, &g2, depth, chained)?;
        Some(build::ok("a value rewritten", build::eq_subst(self.core, ty, &gmotive, b, a, (&b_a, &b_a_is), (&pf, &g2))))
    }

    // ---- Folds -------------------------------------------------------------------------------

    /// Where the goal or a hypothesis reads a fold over a log with one more message at its end,
    /// `List.reduce A B z f (List.snoc A h e)`, carry on with the step applied to the fold so far,
    /// `f (List.reduce A B z f h) e`, along `List.reduce-snoc` (and a fold over no message with its
    /// start value, along `List.reduce-nil`): the induction principle of a fold, which makes each
    /// step of a claim stated as a fold local (2026-12-15). `None` where there is no such fold.
    fn fold_step(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64) -> Option<Option<Ex>> {
        let gn = self.nf(goal);
        let norms: Vec<Ex> = (0..hyps.len()).map(|j| self.norm_of(hyps, j)).collect();
        let mut found = None;
        for t in std::iter::once(&gn).chain(norms.iter()) {
            if let Some(f) = find_fold(t) {
                found = Some(f);
                break;
            }
        }
        let (fold, args, last) = found?;
        let (a, b_ty, z, f) = (args[0].clone(), args[1].clone(), args[2].clone(), args[3].clone());
        let (lh, largs) = core::spine(&last);
        let (lemma, eq_proof, rhs) = match (core::const_name(&lh), largs.len()) {
            (Some("List.snoc"), 3) => {
                let (h, e) = (largs[1].clone(), largs[2].clone());
                let before = core::apps(core::cnst("List.reduce"), [a.clone(), b_ty.clone(), z.clone(), f.clone(), h.clone()]);
                let rhs = self.nf(&core::apps(f.clone(), [before, e.clone()]));
                ("List.reduce-snoc", vec![a, b_ty.clone(), z, f, h, e], rhs)
            }
            (Some("List.nil"), 1) => ("List.reduce-nil", vec![a, b_ty.clone(), z.clone(), f], z),
            _ => return None,
        };
        if !self.fits(lemma) {
            return None;
        }
        let eq_args: Vec<Arg> = eq_proof.into_iter().map(Arg::Value).collect();
        let eq_proof = build::ok("a step of a fold", build::fact(self.core, lemma, &eq_args));
        let in_hyps: Vec<usize> = (0..hyps.len()).filter(|j| contains_alpha(&norms[*j], &fold)).collect();
        if self.trace.goals {
            eprintln!("FOLD {lemma} in_goal={} in_hyps={in_hyps:?}", contains_alpha(&gn, &fold));
        }
        let mark = self.trail.len();
        let stated = build::statement(self.core, &eq_proof, || build::eq(&b_ty, &fold, &rhs));
        let r = self.rewrite_with(hyps, &gn, &norms, &in_hyps, &b_ty, &fold, &rhs, (&eq_proof, &stated), depth, chained);
        if r.is_some() {
            self.trail.insert(mark, Used::FoldStep { fact: lemma.to_string() });
        }
        Some(r)
    }

    /// Cases on the choice a hypothesis (newest first), or else the goal, is stuck on at its
    /// head: a statement that is itself a `match` on a value that does not compute (proofs,
    /// 2026-12-15). `None` where there is none, or no case may be taken.
    fn split_stuck_statement(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64) -> Option<Option<Ex>> {
        if self.splits >= self.split_limit {
            self.reached_splits = true;
            return None;
        }
        let mut scrut = None;
        for i in (0..hyps.len()).rev() {
            let w = hyps[i].w.clone();
            if let Some(m) = self.stuck_head(&w) {
                scrut = Some(m);
                break;
            }
        }
        if scrut.is_none() {
            scrut = self.stuck_head(goal);
        }
        let scrut = scrut?;
        if !self.costly() {
            return None;
        }
        let gn = self.nf(goal);
        let hn: Vec<Ex> = (0..hyps.len()).map(|i| self.norm_of(hyps, i)).collect();
        let scrut = self.nf(&scrut);
        self.splits += 1;
        let r = self.split_on(hyps, &gn, &hn, scrut, depth, chained);
        self.splits -= 1;
        Some(r)
    }

    /// The value a statement in weak head normal form is stuck on at its head, where it is a
    /// recursor of a choice worth splitting on applied to a value that is not an alternative.
    fn stuck_head(&mut self, w: &Ex) -> Option<Ex> {
        let (head, args) = core::spine(w);
        let E::Const(n, _) = &*head else { return None };
        let ConstantKind::Recursor(r) = &self.core.env.get(n)?.kind else { return None };
        let r = r.clone();
        let k = r.major_index();
        if args.len() <= k || r.nindices != 0 || r.prop_only.is_some() || !self.splittable(&r.inductive) {
            return None;
        }
        let major = args[k].clone();
        if self.ctor_of(&major).is_some() {
            return None;
        }
        Some(major)
    }

    /// A local naming a value (not a type, a proof or a function).
    fn is_value_local(&mut self, x: u32) -> bool {
        let ty = self.local_info(x).ty.clone();
        !self.is_prop(&ty) && !matches!(&*self.whnf(&ty), E::Pi(..) | E::Sort(_))
    }

    // ---- Forward chaining ------------------------------------------------------------------

    /// Add what `every x. A(x) implies B(x)` gives for each `A(t)` at hand, for pairs of
    /// hypotheses one of which joined after `chained`. Whether anything new was added.
    fn forward(&mut self, hyps: &mut Vec<Hyp>, chained: u64) -> bool {
        let mut added = 0;
        let n = hyps.len();
        let facts: Vec<usize> = (0..n).filter(|f| !matches!(&*hyps[*f].w, E::Pi(..))).collect();
        for r in 0..n {
            let rule = hyps[r].clone();
            let w = rule.w.clone();
            if !matches!(&*w, E::Pi(..)) {
                continue;
            }
            if rule.born <= chained && facts.iter().all(|f| hyps[*f].born <= chained) {
                continue;
            }
            // The rule's every-value parameters as unknowns, up to its first premise.
            let snap = self.snapshot();
            let mut proof = rule.proof.clone();
            let mut ty = w;
            let mut first = None;
            while let E::Pi(x, dom, cod) = &*ty.clone() {
                if self.is_prop(dom) {
                    first = Some((*x, dom.clone(), cod.clone()));
                    break;
                }
                let m = self.new_meta(dom.clone(), "a value forward chaining works out");
                proof = build::ok("a rule at an unknown", build::app_proof(self.core, &proof, &ty, Arg::Value(m.clone())));
                ty = self.whnf(&self.subst(cod, *x, &m));
            }
            let Some((x, dom, cod)) = first else {
                self.restore(snap);
                continue;
            };
            // A rule with no every-value parameter whose premise is itself a statement about
            // every value (`(every p. ...) implies ...`, an invariant with a condition): its
            // premise is matched against every hypothesis, as stated (proofs only).
            if self.extended && Rc::ptr_eq(&proof, &rule.proof) && matches!(&*self.whnf(&dom), E::Pi(..)) {
                let found = (0..n).filter(|j| *j != r).find(|j| self.defeq(&hyps[*j].ty, &dom));
                self.restore(snap);
                if let Some(j) = found {
                    let fp = hyps[j].proof.clone();
                    let applied = build::ok("a rule's premise", build::app_proof(self.core, &proof, &ty, Arg::Proof(fp.clone(), dom.clone())));
                    if let Some((p, t)) = self.finish_chain(applied, self.subst(&cod, x, &fp), hyps) {
                        if !hyps.iter().any(|h| self.defeq(&h.ty, &t)) {
                            self.push_hyp(hyps, p, t);
                            added += 1;
                        }
                    }
                }
                continue;
            }
            let want = self.nf(&dom);
            for f in &facts {
                if *f == r || (hyps[*f].born <= chained && rule.born <= chained) {
                    continue;
                }
                let have = self.norm_of(hyps, *f);
                let inner = self.snapshot();
                if !self.unify_normal(&want, &have) {
                    continue;
                }
                let fp = hyps[*f].proof.clone();
                let applied = build::ok("a rule's premise", build::app_proof(self.core, &proof, &ty, Arg::Proof(fp.clone(), dom.clone())));
                let got = self.finish_chain(applied, self.subst(&cod, x, &fp), hyps);
                self.restore(inner);
                if let Some((p, t)) = got {
                    if hyps.iter().any(|h| self.defeq(&h.ty, &t)) {
                        continue;
                    }
                    self.push_hyp(hyps, p, t);
                    added += 1;
                    if added >= FORWARD_FACTS {
                        self.restore(snap);
                        return true;
                    }
                }
            }
            self.restore(snap);
        }
        added > 0
    }

    /// An every-value hypothesis with no premise (`every p. Q(p)`: the invariant before the step)
    /// at each value in scope of its binders' types (a move for proofs, 2026-12-15: instantiation
    /// over the names in scope, as provers for the effectively propositional fragment do). Each
    /// instance is added once. Whether anything new was added.
    fn instantiate(&mut self, hyps: &mut Vec<Hyp>, goal: &Ex) -> bool {
        let mut in_scope = Vec::new();
        free_locals(&self.nf(goal), &[], &mut in_scope);
        for h in hyps.iter() {
            free_locals(&h.ty, &[], &mut in_scope);
        }
        in_scope.retain(|x| self.is_value_local(*x));
        let mut added = 0;
        let n = hyps.len();
        for i in 0..n {
            let (proof, w) = (hyps[i].proof.clone(), hyps[i].w.clone());
            // Its value binders, up to the body; a premise anywhere among them is forward
            // chaining's.
            let mut binders: Vec<(u32, Ex)> = Vec::new();
            let mut t = w.clone();
            let mut premise = false;
            while let E::Pi(x, dom, cod) = &*t.clone() {
                if self.is_prop(dom) {
                    premise = true;
                    break;
                }
                if matches!(&*self.whnf(dom), E::Pi(..) | E::Sort(_)) {
                    premise = true;
                    break;
                }
                binders.push((*x, dom.clone()));
                t = cod.clone();
            }
            if premise || binders.is_empty() {
                continue;
            }
            let mut choices: Vec<Vec<u32>> = vec![vec![]];
            for (_, ty) in &binders {
                let fits: Vec<u32> = in_scope.iter().filter(|y| self.defeq(&self.local_info(**y).ty.clone(), ty)).copied().collect();
                choices = choices.iter().flat_map(|c| fits.iter().map(move |f| { let mut c = c.clone(); c.push(*f); c })).take(16).collect();
            }
            for choice in choices {
                if choice.len() != binders.len() || hyps[i].inst.contains(&choice) {
                    continue;
                }
                hyps[i].inst.push(choice.clone());
                let mut body = t.clone();
                for ((x, _), v) in binders.iter().zip(&choice) {
                    body = self.subst(&body, *x, &core::local(*v));
                }
                if hyps.iter().any(|h| self.defeq(&h.ty, &body)) {
                    continue;
                }
                let at: Vec<Arg> = choice.iter().map(|v| Arg::Value(core::local(*v))).collect();
                let p = build::ok("an every-value fact instantiated", build::apply_typed(self.core, &proof, &w, &at));
                self.push_hyp(hyps, p, body);
                added += 1;
            }
        }
        if added > 0 && self.trace.goals {
            eprintln!("INSTANTIATED {added}");
        }
        if added > 0 {
            self.trail.push(Used::Instances);
        }
        added > 0
    }

    /// The rest of a rule after its first premise: further premises found among the
    /// hypotheses; a proof of its conclusion, and the conclusion, with nothing left unknown.
    fn finish_chain(&mut self, mut proof: Ex, ty: Ex, hyps: &[Hyp]) -> Option<(Ex, Ex)> {
        let mut stated = ty.clone();
        let mut ty = self.whnf(&ty);
        while let E::Pi(x, dom, cod) = &*ty.clone() {
            if !self.is_prop(dom) {
                return None;
            }
            let want = self.zonk(dom);
            if self.has_unsolved(&want).is_some() {
                return None;
            }
            let found = hyps.iter().find(|h| self.defeq(&h.ty, &want)).map(|h| h.proof.clone())?;
            proof = build::ok("a rule's further premise", build::app_proof(self.core, &proof, &ty, Arg::Proof(found.clone(), want.clone())));
            stated = self.subst(cod, *x, &found);
            ty = self.whnf(&stated);
        }
        // In a proof, the conclusion as stated (see `apply_fact`).
        let ty = if self.extended { stated } else { ty };
        let (proof, ty) = (self.zonk(&proof), self.zonk(&ty));
        if self.has_unsolved(&proof).is_some() || self.has_unsolved(&ty).is_some() {
            return None;
        }
        Some((proof, ty))
    }

    // ---- Applying a fact -------------------------------------------------------------------

    /// Apply `proof : every xs. P1 implies ... implies C` to the goal: its parameters worked
    /// out by matching `C` against the goal, its premises searched for.
    /// `w`: the fact's statement in weak head normal form.
    fn apply_fact(&mut self, hyps: &mut Vec<Hyp>, proof: &Ex, w: &Ex, goal: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        let w0 = w.clone();
        let w = w.clone();
        // Only facts with an every-value parameter: plain implications are applied above.
        let E::Pi(_, dom0, _) = &*w else { return None };
        if self.is_prop(dom0) || !self.costly() {
            return None;
        }
        let snap = self.snapshot();
        let mut args: Vec<(Ex, Option<Ex>)> = Vec::new();
        let mut t = w;
        // The conclusion as stated (its weak head normal form would unfold a comparison of numbers,
        // which then no longer matches the goal's).
        let mut stated = t.clone();
        while let E::Pi(x, dom, cod) = &*t.clone() {
            if self.is_prop(dom) {
                let hole = self.fresh_local("premise", dom.clone());
                args.push((core::local(hole), Some(dom.clone())));
                stated = self.subst(cod, *x, &core::local(hole));
            } else {
                let m = self.new_meta(dom.clone(), "a parameter of a fact the search applies");
                args.push((m.clone(), None));
                stated = self.subst(cod, *x, &m);
            }
            t = self.whnf(&stated);
        }
        let concl = if self.extended { self.nf(&stated) } else { self.nf(&t) };
        let target = self.nf(goal);
        if self.trace.goals && self.trace.facts {
            eprintln!("FACT? {} vs {}", self.pretty(&concl).chars().take(200).collect::<String>(), self.pretty(&target).chars().take(200).collect::<String>());
        }
        if !self.unify_normal(&concl, &target) {
            self.restore(snap);
            return None;
        }
        // Premises, in order, with every parameter known; for proofs, a premise whose
        // parameters are still unknown is matched against the hypotheses first.
        let mark = self.trail.len();
        let mut premise_map: Vec<(u32, Ex, Ex)> = Vec::new();
        for (a, prem) in &args {
            let Some(pty) = prem else { continue };
            let mut pty = self.zonk(pty);
            for (hole, pf, _) in &premise_map {
                pty = self.subst(&pty, *hole, pf);
            }
            let pf = if self.has_unsolved(&pty).is_some() {
                if self.proof_moves.is_none() {
                    self.restore(snap);
                    return None;
                }
                let pn = self.nf(&pty);
                let mut found = None;
                for j in (0..hyps.len()).rev() {
                    let hn = self.norm_of(hyps, j);
                    if self.unify_normal(&pn, &hn) {
                        found = Some(hyps[j].proof.clone());
                        break;
                    }
                }
                found
            } else {
                self.search(hyps, &pty, depth - 1, chained)
            };
            let Some(pf) = pf else {
                self.restore(snap);
                self.trail.truncate(mark);
                return None;
            };
            let E::Local(hole) = &**a else { unreachable!() };
            premise_map.push((*hole, pf, pty));
        }
        let mut at = Vec::new();
        for (a, prem) in &args {
            let v = match prem {
                None => self.zonk(a),
                Some(_) => {
                    let E::Local(hole) = &**a else { unreachable!() };
                    premise_map.iter().find(|(h, _, _)| h == hole).map(|(_, p, _)| p.clone()).unwrap()
                }
            };
            if self.has_unsolved(&v).is_some() {
                self.restore(snap);
                self.trail.truncate(mark);
                return None;
            }
            at.push(match prem {
                None => Arg::Value(v),
                Some(_) => {
                    let E::Local(hole) = &**a else { unreachable!() };
                    let pty = premise_map.iter().find(|(h, _, _)| h == hole).map(|(_, _, t)| self.zonk(t)).unwrap();
                    Arg::Proof(v, pty)
                }
            });
        }
        let (proof, w) = (self.zonk(proof), self.zonk(&w0));
        Some(build::ok("a fact applied", build::apply_typed(self.core, &proof, &w, &at)))
    }

    // ---- Cases on a stuck choice -----------------------------------------------------------

    /// Reason by cases on a value the goal or a hypothesis is stuck on (`T.decide(a, b)`, a
    /// truth value, a maybe): in each case it computes. The hypotheses that mention it go with
    /// the goal into each case.
    fn split(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        if self.splits >= self.split_limit {
            self.reached_splits = true;
            return None;
        }
        if !self.costly() {
            return None;
        }
        self.splits += 1;
        let r = self.split_in(hyps, goal, depth, chained);
        self.splits -= 1;
        r
    }

    fn split_in(&mut self, hyps: &mut [Hyp], goal: &Ex, depth: u32, chained: u64) -> Option<Ex> {
        let gn = self.nf(goal);
        let mut cands = Vec::new();
        self.stuck_in(&gn, &mut Vec::new(), &mut cands);
        let hn: Vec<Ex> = (0..hyps.len()).map(|i| self.norm_of(hyps, i)).collect();
        for t in &hn {
            self.stuck_in(t, &mut Vec::new(), &mut cands);
        }
        // A decision first (it carries its evidence), then any other choice; in a proof, a
        // decision whether a value equals itself before any (one case is at once contradictory,
        // so it is not counted against the cases a path may take).
        let refl = |this: &mut Self, e: &Ex| -> bool {
            let (h, a) = core::spine(e);
            this.extended && core::const_name(&h).is_some_and(|n| n.ends_with(".decide")) && a.len() == 2 && this.defeq(&a[0], &a[1])
        };
        let mut keyed: Vec<(u8, Ex)> = Vec::new();
        for (c, decision) in cands {
            let k = if refl(self, &c) { 0 } else if decision { 1 } else { 2 };
            keyed.push((k, c));
        }
        keyed.sort_by_key(|(k, _)| *k);
        let (rank, scrut) = keyed.into_iter().next()?;
        let free = rank == 0;
        if free {
            self.splits -= 1;
        }
        let r = self.split_on(hyps, &gn, &hn, scrut, depth, chained);
        if free {
            self.splits += 1;
        }
        r
    }

    fn split_on(&mut self, hyps: &mut [Hyp], gn: &Ex, hn: &[Ex], scrut: Ex, depth: u32, chained: u64) -> Option<Ex> {
        let gn = gn.clone();
        if self.trace.goals {
            eprintln!("SPLIT d{depth} on {}", self.shown_term(&scrut));
        }
        let sty = self.infer(&scrut).ok()?;
        let sty = self.whnf(&sty);
        let (ihead, iparams) = core::spine(&sty);
        let E::Const(iname, _) = &*ihead else { return None };
        let ConstantKind::Inductive(ind) = &self.core.env.get(iname)?.kind else { return None };
        let ind = ind.clone();
        let rec_info = self.core.env.get(&ind.recursor)?.clone();
        let level = if rec_info.level_params.is_empty() { None } else { Some(0) };
        // Revert the hypotheses that mention it.
        let mut reverted = Vec::new();
        let mut kept = Vec::new();
        for (h, n) in hyps.iter().zip(hn) {
            if (self.extended && contains_alpha(n, &scrut)) || contains(n, &scrut) {
                reverted.push((h.clone(), n.clone()));
            } else {
                kept.push(h.clone());
            }
        }
        if self.trace.goals {
            eprintln!("  reverted {} of {}", reverted.len(), hyps.len());
        }
        let o = self.fresh_local("o", sty.clone());
        let mut body = if self.extended { self.abstract_term_alpha(&gn, &scrut, o) } else { self.abstract_term(&gn, &scrut, o) };
        let mut rlocals = Vec::new();
        for (_, n) in reverted.iter().rev() {
            let abs = if self.extended { self.abstract_term_alpha(n, &scrut, o) } else { self.abstract_term(n, &scrut, o) };
            let r = self.fresh_local("h", abs);
            body = self.pi(r, body);
            rlocals.push(r);
        }
        // In a proof (2026-12-15), a case on a value that is not a name keeps what the value is in
        // that case, `v = C(fields)`, as a hypothesis: a later case or substitution may need it
        // (cases with an equation, as Lean's `cases h : v`).
        let keep_eq = self.extended && !matches!(&*scrut, E::Local(_)) && iname.as_str() != "Decision";
        if keep_eq {
            let eq = build::eq(&sty, &scrut, &core::local(o));
            let e = self.fresh_local("case", eq);
            body = self.pi(e, body);
        }
        let motive = self.lam(o, body);
        let tr = self.transparency();
        let (mut term, mut tty) = build::eliminator(self.core, &ind.recursor, level, &iparams, &motive, tr).ok()?;
        for _ in 0..ind.ctors.len() {
            let case_ty = build::next_case(self.core, &tty, tr)?;
            // The minor premise: its fields, then the case's goal.
            let (fields, mt) = build::case_fields(self.core, &case_ty.dom, tr);
            let mut sub = kept.clone();
            // The case's evidence (`a = b`, or that it is not so) is a hypothesis in it.
            for f in &fields {
                let fty = self.local_info(*f).ty.clone();
                if self.is_prop(&fty) {
                    self.push_hyp(&mut sub, core::local(*f), fty);
                }
            }
            let case = self.search(&mut sub, &mt, depth - 1, chained);
            if self.trace.goals {
                eprintln!("CASE d{depth} {} -> {}", self.shown_term(&mt).chars().take(200).collect::<String>(), case.is_some());
                if case.is_none() {
                    for h in sub.iter() {
                        let t = self.nf(&h.ty);
                        eprintln!("      H {}", self.pretty(&t).chars().take(3000).collect::<String>());
                    }
                    let t = self.nf(&mt);
                    eprintln!("      G {}", self.pretty(&t).chars().take(6000).collect::<String>());
                }
            }
            let case = case?;
            let minor = self.lams(&fields, case);
            (term, tty) = build::add_case(self.core, &term, &case_ty, &minor);
        }
        let on = self.split_words(&scrut, &sty);
        let mut rest = vec![Arg::Value(scrut.clone())];
        if keep_eq {
            let refl = build::ok("a case's equation", build::eq_refl(self.core, &sty, &scrut));
            rest.push(Arg::Proof(refl, build::eq(&sty, &scrut, &scrut)));
        }
        for (h, _) in &reverted {
            rest.push(Arg::Proof(h.proof.clone(), h.ty.clone()));
        }
        let term = build::ok("cases on a value", build::apply_typed(self.core, &term, &tty, &rest));
        self.trail.push(Used::Cases { on });
        Some(term)
    }

    /// What a case split is on, as the proof record shows it: "whether two `Transfer` are
    /// equal", "a `Reply`".
    fn split_words(&mut self, scrut: &Ex, sty: &Ex) -> String {
        let (head, _) = core::spine(scrut);
        if let Some(n) = core::const_name(&head) {
            if let Some(t) = n.strip_suffix(".decide") {
                return format!("whether two `{}` are equal", strip_component(t));
            }
        }
        format!("a `{}`", self.shown_term(sty))
    }

    /// Values a recursor is stuck on in `e` (free of the binders inside `e`), each with whether
    /// it is a decision of equality.
    fn stuck_in(&mut self, e: &Ex, bound: &mut Vec<u32>, out: &mut Vec<(Ex, bool)>) {
        match &**e {
            E::App(..) => {
                let (head, args) = core::spine(e);
                if let E::Const(n, _) = &*head {
                    if let Some(info) = self.core.env.get(n) {
                        if let ConstantKind::Recursor(r) = &info.kind {
                            let r = r.clone();
                            let k = r.major_index();
                            if args.len() > k && r.nindices == 0 && r.prop_only.is_none() {
                                let major = args[k].clone();
                                let splittable = self.splittable(&r.inductive);
                                // In a normal form a recursor applied to an alternative has
                                // already computed, so its value here is stuck.
                                if splittable && !mentions_any(&major, bound) && !out.iter().any(|(c, _)| c == &major) {
                                    let decision = r.inductive.as_str() == "Decision";
                                    out.push((major, decision));
                                }
                            }
                        }
                    }
                }
                self.stuck_in(&head, bound, out);
                for a in &args {
                    self.stuck_in(a, bound, out);
                }
            }
            E::Lam(x, t, b) | E::Pi(x, t, b) => {
                self.stuck_in(t, bound, out);
                bound.push(*x);
                self.stuck_in(b, bound, out);
                bound.pop();
            }
            _ => {}
        }
    }

    /// A choice worth splitting on: several alternatives, none of which holds another value
    /// of the same type (a sequence is not split: it would need induction).
    fn splittable(&self, ind: &Name) -> bool {
        let Some(info) = self.core.env.get(ind) else { return false };
        let ConstantKind::Inductive(v) = &info.kind else { return false };
        if v.nindices != 0 || v.ctors.len() < 2 {
            return false;
        }
        // The type itself appears in each constructor's result; a recursive field would make it
        // appear in a field too.
        v.ctors.iter().all(|c| self.core.env.get(c).is_some_and(|ci| count_const(&ci.ty, ind) <= 1))
    }
}

/// Debugging only: a term with each projection of the state (`State.rec ... field s`) shown
/// as `field s`.
pub fn pretty(core: &Core, e: &Ex) -> String {
    fn fold(e: &Ex) -> Ex {
        let (head, args) = core::spine(e);
        if core::const_name(&head).is_some_and(|n| n.ends_with("State.rec")) && args.len() >= 3 {
            let mut body = args[1].clone();
            let mut names = Vec::new();
            while let E::Lam(x, _, b) = &*body.clone() {
                names.push(*x);
                body = b.clone();
            }
            if let E::Local(f) = &*body {
                if names.contains(f) {
                    let mut out = core::local(*f);
                    for a in &args[2..] {
                        out = core::app(out, fold(a));
                    }
                    return out;
                }
            }
        }
        match &**e {
            E::App(f, a) => core::app(fold(f), fold(a)),
            E::Lam(x, t, b) => Rc::new(E::Lam(*x, fold(t), fold(b))),
            E::Pi(x, t, b) => Rc::new(E::Pi(*x, fold(t), fold(b))),
            _ => e.clone(),
        }
    }
    shown_term(core, &fold(e))
}

/// A term as the proof record shows it: the kernel's form, with the component's prefix off.
pub fn shown_term(core: &Core, e: &Ex) -> String {
    // Locals by their names.
    let mut free = Vec::new();
    free_locals(e, &[], &mut free);
    let mut e = e.clone();
    for x in free {
        let name = core.local_info(x).name.clone();
        e = core.subst(&e, x, &core::cnst(&name));
    }
    let t = core.to_kernel(&e);
    let s = allium_kernel::format::print_term(&t, &[]);
    strip_component(&s)
}

/// `PaymentIntake.Transfer` reads `Transfer`: the component's prefix off every generated name
/// (the first segment of a dotted name followed by an upper-case or lower-case word).
pub fn strip_component(s: &str) -> String {
    let mut out = String::new();
    for tok in s.split_inclusive([' ', '(', ')']) {
        let (word, rest) = match tok.char_indices().last() {
            Some((i, c)) if c == ' ' || c == '(' || c == ')' => (&tok[..i], &tok[i..]),
            _ => (tok, ""),
        };
        let w = match word.split_once('.') {
            Some((first, more)) if first.starts_with(|c: char| c.is_ascii_uppercase()) && !matches!(first, "List" | "Maybe" | "Bool" | "Eq" | "Nat" | "Int" | "Or" | "And" | "Decision" | "True" | "False") => more,
            _ => word,
        };
        out.push_str(w);
        out.push_str(rest);
    }
    out
}

fn count_const(t: &allium_kernel::Term, n: &Name) -> usize {
    use allium_kernel::term::TermKind;
    match t.kind() {
        TermKind::Const(m, _) => usize::from(m == n),
        TermKind::App(f, a) => count_const(f, n) + count_const(a, n),
        TermKind::Lam(_, ty, b) | TermKind::Pi(_, ty, b) => count_const(ty, n) + count_const(b, n),
        TermKind::Let(_, ty, v, b) => count_const(ty, n) + count_const(v, n) + count_const(b, n),
        _ => 0,
    }
}

/// `e` as `Nat.succ` applied `k` times to a base: a literal counts as that many applications to
/// zero.
fn succs(e: &Ex) -> (Ex, u64) {
    let mut cur = e.clone();
    let mut k = 0;
    loop {
        if let E::Nat(n) = &*cur {
            if let Some(v) = n.to_u64().filter(|v| *v < 10_000) {
                return (Rc::new(E::Nat(allium_kernel::Natural::from(0u64))), k + v);
            }
            return (cur, k);
        }
        let (head, args) = core::spine(&cur);
        if core::const_name(&head) == Some("Nat.succ") && args.len() == 1 {
            k += 1;
            cur = args[0].clone();
            continue;
        }
        return (cur, k);
    }
}

/// `Nat.succ` applied `k` times to `base`.
fn nat_plus(base: &Ex, k: u64) -> Ex {
    (0..k).fold(base.clone(), |acc, _| core::app(core::cnst("Nat.succ"), acc))
}

/// The first fold `List.reduce A B z f l` in `e` whose list `l` is built by `List.snoc` or is
/// `List.nil`, and its five arguments and its list.
fn find_fold(e: &Ex) -> Option<(Ex, Vec<Ex>, Ex)> {
    fn go(e: &Ex, bound: &mut Vec<u32>) -> Option<(Ex, Vec<Ex>, Ex)> {
        let (head, args) = core::spine(e);
        if core::const_name(&head) == Some("List.reduce") && args.len() == 5 && !mentions_any(e, bound) {
            let (lh, _) = core::spine(&args[4]);
            if matches!(core::const_name(&lh), Some("List.snoc") | Some("List.nil")) {
                return Some((e.clone(), args.clone(), args[4].clone()));
            }
        }
        match &**e {
            E::App(f, a) => go(f, bound).or_else(|| go(a, bound)),
            E::Lam(x, t, b) | E::Pi(x, t, b) => go(t, bound).or_else(|| {
                bound.push(*x);
                let r = go(b, bound);
                bound.pop();
                r
            }),
            _ => None,
        }
    }
    go(e, &mut Vec::new())
}

fn contains(e: &Ex, target: &Ex) -> bool {
    contains_by(e, target, &|a, b| a == b)
}

/// [`contains`] up to the names of bound variables (the extended moves, 2026-12-15).
fn contains_alpha(e: &Ex, target: &Ex) -> bool {
    contains_by(e, target, &core::alpha_eq)
}

/// Does `target` occur in `e`, where `same` finds it? Never below a binder of a local `target`
/// mentions, where it would mean something else (step 5b).
fn contains_by(e: &Ex, target: &Ex, same: &dyn Fn(&Ex, &Ex) -> bool) -> bool {
    let mut free = Vec::new();
    core::free_locals_of(target, &mut free);
    fn go(e: &Ex, target: &Ex, free: &[u32], same: &dyn Fn(&Ex, &Ex) -> bool) -> bool {
        if same(e, target) {
            return true;
        }
        match &**e {
            E::App(f, a) => go(f, target, free, same) || go(a, target, free, same),
            E::Lam(y, t, b) | E::Pi(y, t, b) => go(t, target, free, same) || (!free.contains(y) && go(b, target, free, same)),
            _ => false,
        }
    }
    go(e, target, &free, same)
}

/// Both heads are constants and they differ, and neither is a function or a recursor that
/// could still compute (both terms are in weak head normal form).
fn rigid_clash(a: &Ex, b: &Ex) -> bool {
    if matches!((&**a, &**b), (E::Pi(..), E::Pi(..))) {
        return false;
    }
    if matches!(&**a, E::Pi(..)) != matches!(&**b, E::Pi(..)) {
        return true;
    }
    let (ha, _) = core::spine(a);
    let (hb, _) = core::spine(b);
    match (&*ha, &*hb) {
        (E::Const(x, _), E::Const(y, _)) => x != y && !x.as_str().ends_with(".rec") && !y.as_str().ends_with(".rec"),
        _ => false,
    }
}

/// The locals free in `e` (step 5b: one walk, `core`'s, which respects shadowing).
fn free_locals(e: &Ex, bound: &[u32], out: &mut Vec<u32>) {
    let mut all = Vec::new();
    core::free_locals_of(e, &mut all);
    for x in all {
        if !bound.contains(&x) && !out.contains(&x) {
            out.push(x);
        }
    }
}

fn mentions_any(e: &Ex, xs: &[u32]) -> bool {
    xs.iter().any(|x| mentions_local(e, *x))
}

/// Is the local `x` free in `e`? A binder of `x` hides it (step 5b; it was counted before).
fn mentions_local(e: &Ex, x: u32) -> bool {
    match &**e {
        E::Local(y) => *y == x,
        E::Sort(_) | E::Const(..) | E::Meta(_) | E::Nat(_) => false,
        E::App(f, a) => mentions_local(f, x) || mentions_local(a, x),
        E::Lam(y, t, b) | E::Pi(y, t, b) => mentions_local(t, x) || (*y != x && mentions_local(b, x)),
    }
}
