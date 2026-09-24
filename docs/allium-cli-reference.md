# Allium CLI: what the tool checks

A reference for what the `allium` command-line tool does today. It is written to be accurate rather
than aspirational: every check listed is implemented and exercised, and the boundaries are stated as
plainly as the capabilities. Where a check is sound but bounded, or gated behind a build feature, that
is said.

Allium Tools ships as a single static Rust binary with no runtime dependencies. It reads `.allium`
specification files and does three kinds of work: it validates their structure, it analyses their
behaviour at design time, and it checks a running system's traces against them at runtime. Every
command emits JSON.

## Invocation and conventions

```
allium <command> [arguments]
```

| Command | What it does |
|---|---|
| `check` | Validate spec files and report structural diagnostics. |
| `analyse` | Everything `check` does, plus design-time behavioural analysis. |
| `parse` | Print the parsed AST as JSON. |
| `plan` | Derive the test obligations a spec implies. |
| `model` | Extract the domain model (entities, value types, generators). |
| `monitor` | Check a spec's invariants against an execution trace. |

**Severities.** `error` blocks and fails the run, `warning` is a problem to fix and also fails the
run, `info` is an advisory or a positive result and never fails the run. This matters: a proof that an
invariant holds and an advisory that a component states no objective are both `info`, so they inform
without gating.

**Exit codes.** `0` clean, `1` one or more errors or warnings, `2` bad arguments or no resolvable
input. `monitor` uses `1` specifically for a trace violation.

**Version routing.** A spec's first line declares its language version, `-- allium: 4`. The CLI routes
each file to the matching checker. Without the marker it falls back to an earlier parser, so the marker
is not optional for v4 work.

**The coverage account.** `analyse` returns, alongside `diagnostics`, a `coverage` array recording what
was verified and in which tier, and a tier report explaining anything it declined to check. The tool
does not pad its output with vacuous passes, and it does not stay silent about what it skipped. Silence
is never a proof.

## The commands in brief

`check` runs the structural and type layer: does every file parse, does every typed declaration have a
well-formed shape, does every name in a predicate resolve. `parse`, `model` and `plan` are projections
of a valid spec, the AST, the domain model, and the implied test obligations respectively, each
carrying the same diagnostics so a broken spec cannot be mistaken for one that legitimately has nothing
to report. `analyse` is where the behavioural reasoning lives and is documented in full below. `monitor`
is the runtime half.

## Design-time analysis

`analyse` reasons about a spec's behaviour before any code runs. Its native engines are a SAT solver, a
linear-real-arithmetic simplex, and an explicit-state search, with an optional Z3 backend for one
family of check. Everything here is sound: a reported violation is real, and where a proof is bounded
the tool says so rather than claiming more than it verified.

### Well-formedness and types

Structural and naming checks that always run: a typed annotation is a well-formed shape, a `given`,
`where` or predicate body parses, every free name resolves to a parameter, item, import, enum value or
builtin, and money and dimension types are shape-checked. A body that does not parse is a loud
error, not a silently ignored line.

### Consistency and satisfiability

Whether a spec's own statements can all hold at once.

| Check | What it establishes | Boundary |
|---|---|---|
| Rule satisfiability | The invariant, requirement and axiom set is jointly satisfiable, else a minimal conflicting core | Bounded, exact for independent boolean atoms; never false-alarms |
| Arithmetic satisfiability | Numeric invariants are jointly satisfiable over bounded periods, else a conflicting core | Linear arithmetic; partial verdict when nonlinear terms are present |
| Entailment and independence | Whether each invariant is forced by the others (redundant) or relies on an unstated assumption (with a counterexample) | Bounded linear arithmetic |
| Requirement feasibility | Some report can satisfy a requirement together with the contract axioms, else a minimal blocking core | Bounded SAT |

### Vacuity and triviality

The anti-vacuity floor, which catches specs that are technically satisfied by a system that does
nothing useful.

| Check | What it establishes |
|---|---|
| `vacuous-component` | A component has actions and constraints but no objective, budget or requirement, so "do nothing" satisfies it. It says what must not happen but not what must happen. |
| Non-vacuity probe | A guarded invariant `guard implies C` is not vacuously true because its guard can never hold; the tool forces the guard and checks the consequent is feasible. |
| Fault restatement | A fault defined as exactly the negation of an invariant adds nothing and is flagged. |

### Safety: inductive preservation

The core safety question: can any action carry the system from a good state to a bad one. The tool
checks each invariant against each action and reports it preserved, or gives the pre-state that breaks
it. Coverage spans several shapes:

- boolean invariants, one-step inductive and by k-induction within a bound,
- linear-arithmetic invariants, preserved by each action via the simplex,
- two-entity relational invariants (uniqueness, mutual exclusion, segregation),
- two-entity numeric ordering invariants,
- mixed enum-guarded arithmetic invariants, by case-splitting the enum guard,
- conservation invariants of the form `total = sum(p :: body(p))`, by checking the change in the total equals the change in contributions,
- arithmetic-guarded transition edges, which may not fire unless their guard holds.

Every one is sound and abandons a pair rather than guess when it meets a term outside its fragment. The
arithmetic preservation checks are unbounded within the linear fragment.

### Prevent-fault: prove or refute

The strongest design-time result, and the one that distinguishes proving a rule can never break from
merely checking a snapshot is consistent. For each `prevent <fault>` the tool takes every action that
can write the fault's state, assumes the bound holds beforehand, applies the action under its guard, and
asks whether the bound can be false afterwards.

- If no action can reach the fault, it is **proved unreachable across all actions**, an inductive safety
  argument over the behaviour.
- If some action can, it is **refuted with a concrete counterexample**, the minimal state that breaks
  it, naming the action that gets there.

This pass is compiled in only when the binary is built with `--features z3-solver` (see Building). The
default build omits it, and on the default build a `prevent` declaration is parsed but not discharged.

### Reachability, deadlock and dead code

Whether states are actually reachable, over a single state machine.

| Check | What it establishes | Boundary |
|---|---|---|
| Bounded model checking | A boolean invariant-violating state is reachable from `init`, with a minimal witness trace | Sound within the bound; silence is not a proof |
| Enum-lifecycle reachability | Explicit-state search over an enum lifecycle to a violating state, shortest action sequence | Exact within the reachable graph |
| `stuck-state` | A reachable non-terminal state where no action can fire, that is, a deadlock | Single state machine; reachability approximated |
| `action-never-enabled` | An action whose guard holds in no reachable state, that is, dead code | Bounded |
| `enum-value-unreachable` | A declared enum value no action or init ever produces | Conservative |

### Objectives and budgets: bounded liveness

Allium does not attempt open-ended liveness, but it does check bounded progress, the anti-vacuity
counterpart to safety.

| Check | What it establishes | Boundary |
|---|---|---|
| Disposition reports | Whether an objective is dischargeable at design time, monitorable on a trace, or statistical; and whether it is missing a bound or a valid measure | Report-only |
| Progress refutation | A measure declared decreasing is refuted if an action can increase it | Linear; refute-only |
| Termination | An integer measure that is bounded below and strictly decreases on every action is a well-founded variant, so the process terminates | Integer measures only; conditional on progress-fairness, which is assumed |
| Objective discharge | As termination, and the floor state entails the goal, so the goal is reached within the measure's bound | Same limits; entity-free goals |

### Case-split coverage

Where guarded actions form a case-split, the tool checks the guards are pairwise disjoint (no ambiguous
classification) and jointly exhaustive (no uncovered state). Plain actions and lifecycles are
deliberately not treated as case-splits.

### Cross-module

When specs import one another, the checker verifies the consumer honours the imported contract across the boundary.

A `contract` states two directions, now distinguished by role. A `guarantee` is what the contract provides to a consumer, which the consumer may `rely` on. An `expects` is an obligation the contract places on its consumer, which a `component ... satisfies (c : Contract)` must uphold. An `expects` is never offered as a provision, so a consumer cannot discharge a `rely` with a contract's `expects`.

| Check | What it establishes | Boundary |
|---|---|---|
| Contract satisfaction | A consumer that `satisfies` a contract upholds each of its obligations (`expects`, and legacy obligation-`guarantee`s): its invariants entail each, AND, for a state machine, **every action preserves each** | Behavioural for state machines (the promise is injected into the per-action preservation VC); boolean and linear-arithmetic fragments; relational/nonlinear obligations are reported not-checked, not silently passed |
| Rely discharge | A consumer's `rely` is backed by an imported library's `guarantee`, else it stays honestly assumed | Boolean via SAT and linear-arithmetic via the simplex; a rely in the consumer's own vocabulary is left honestly assumed |
| Circular reliance | The rely/discharge dependency graph is well-founded, no cycle in which A relies on B's guarantee while B relies on A's | Cycle detection over the graph; the legitimate strictly-guarded case (Abadi–Lamport machine-closure) is flagged for the author to verify, not yet auto-exempted |

Satisfaction is behavioural, not a paper check: declaring an obligation as an invariant is not enough, the consumer's actions must maintain it. A consumer whose action reaches a state that breaks a contract obligation is refused, naming the action, so a later change that violates the imported contract is caught at design time without ever running the other side.

Circular reliance is the dynamic half of the composition soundness condition: two well-owned promises can still lean on each other in a cycle, so neither is independently grounded, and a per-module reading never sees it. The check builds the graph whose edge A to B means a `rely` of A is discharged by B's guarantees, and reports any cycle.

### Promise weakening across a baseline

Passing `analyse <spec> --baseline <previous-spec>` adds a regression check across an edit. For each promised item present in both, matched by declaration, name and role, it verifies the new form still entails the old one. If it does not, the promise has been weakened, and if a baseline item is gone it has been removed. The check covers three roles and never crosses them (an invariant is only ever compared to an invariant of the same name).

| Check | What it establishes | Boundary |
|---|---|---|
| `guarantee-weakened` / `guarantee-removed` | A guarantee's new form no longer entails its baseline, or is gone | Decided cases only; anything outside the boolean and linear fragments is skipped, never flagged |
| `invariant-weakened` / `invariant-removed` | A safety ceiling has been loosened or dropped, so it now permits states the baseline forbade | Decided cases only |
| `requirement-weakened` / `requirement-removed` | A requirement now demands less than the baseline promised, or is gone | Decided cases only |
| `prevent-removed` / `fault-weakened` | A `prevent <fault>` safety obligation was dropped, or a fault's definition now catches fewer bad states | Structural; fault-weakening decided cases only |
| `objective-removed` / `objective-deadline-loosened` | A liveness objective was dropped, or its `within` deadline was increased so it demands less | Numeric bounds only; symbolic deadlines skipped |

This catches a regression that is otherwise invisible. A weaker promise admits more behaviours, so it has a larger model set, so every reachability and preservation check stays green. A weaker invariant is an easier ceiling to satisfy, so the same. The only way to see the loss is to compare against what was promised before, which is what the baseline gives. On a weakening or removal the message states the fact and requires an explicit sign-off from whoever owns the promise: it does not offer the model a self-approval step. The `--baseline` surface and the diagnostic names are provisional.

## Runtime monitoring

`monitor` checks a spec's invariants against a trace from a running system, one row per line. It
auto-detects the trace world from how rows are keyed, and dispatches each invariant to the evaluator its
form needs. Anything the detected world cannot faithfully evaluate is reported under `skipped`, never
guessed.

- **Event world**, rows keyed by entity and time (`t=<n> entity=<id> <pred>=T ...`): boolean, temporal
  (`old(...)`) and relational (quantified) invariants over entities across time.
- **Schedule world**, rows keyed by ordered period (`period=<i> <field>=<number> ...`): arithmetic and
  aggregate (`sum`) invariants, each reported with a numeric residual.

`--format` forces a world, `--tol` sets the numeric tolerance for the schedule world (default `0.005`).
Output is tagged with the world that ran, and `ok` is false on any violation.

## Soundness and its boundaries

The tool is sound, not complete. It reports only real problems, and where it cannot decide something it
says so rather than passing silently. Concretely: the SAT and arithmetic checks are bounded, exact
within their fragment; nonlinear terms are declared not-checked rather than approximated; bounded model
checking within its bound is a witness of reachability but its silence is not a proof of
unreachability; and termination reasoning is offered only for integer measures, because a bounded
rational measure can decrease forever, so rational termination is refused as unsound.

## What the tool deliberately does not do

Stated so the boundary is visible rather than discovered.

- **Open-ended liveness and fairness.** Only bounded response and termination, as above. General
  temporal properties are out of scope by decision.
- **Concurrency across processes.** Deadlock detection is over a single state machine. There is no
  interleaving exploration, parallel composition or cross-process deadlock.
- **Behavioural refinement.** Cross-module checks are entailment over guarantee sets, not trace
  inclusion or a data-refinement mapping.
- **Information flow and non-interference.** Provenance exists in the runtime story, but there is no
  design-time taint or non-interference check, which is a hyperproperty over pairs of executions.
- **Nonlinear arithmetic.** Every arithmetic pass abandons nonlinear terms and says so.
- **Unbounded proof outside the linear and termination fragments.** Model checking, k-induction,
  consistency and coverage are all bounded.

## Building

The default build needs no system dependencies:

```
cargo build --release -p allium-cli
```

The Z3-backed prove/refute pass is optional and off by default, because Z3 cannot target wasm and needs
a system libz3 (`brew install z3`). Enable it with:

```
cargo build --release -p allium-cli --features z3-solver
```

`allium --version` reports the binary version and the language versions it accepts, for example
`allium 3.6.0 (language versions: 1, 2, 3, 4)`.
