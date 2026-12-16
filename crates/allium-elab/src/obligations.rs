//! What a step leaves to prove (allium-rnd frontier/increments/proof-engine-architecture.md,
//! section 3, "obligations"; step 4 of section 5).
//!
//! For now this holds the one analysis that two routes used to make separately: how a step changes
//! a log and a queue of messages pending for it. Proof first (src/pending.rs) reads it to split a
//! step of a stronger claim into what remains: the claim for every prefix of the queue, the step
//! keeping the claim for any log, or one case per prefix the log may take. The rule for a log
//! taking a pending message in a proof that satisfies `Invariant` (src/invariant.rs) reads it to
//! close a step with no search at all. Before 2026-12-16 each route had its own copy of the test
//! "the log takes the queue's first message" (`take_rule` and `pending::shape`).

use crate::core::{self, Core, Ex};

/// How a step changes a log's contents and one queue pending for it.
#[derive(Clone, Debug)]
pub(crate) enum LogStep {
    /// Neither changes.
    Unchanged,
    /// The log takes the queue's first message `message`, by the guard `guard` (a local stating
    /// `first(queue) = some(message)`), and the queue loses it. `entry` is the message type as the
    /// log's append states it.
    Takes { entry: Ex, message: Ex, guard: u32 },
    /// The queue is emptied; the log is unchanged.
    Empties,
    /// Messages are added at the queue's end, in order; the log is unchanged.
    Adds { added: Vec<Ex> },
    /// Anything else, and why no rule carries the claim over it.
    Other(String),
}

/// What a step of a stronger claim leaves to prove, by how it changes the log and its queue
/// (proof first).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Remains {
    /// The claim after the step, whichever prefix of the queue the log takes.
    EveryPrefix,
    /// The step keeps the claim for any log (`List.queue-append`, `List.queue-drop` do the rest).
    Frame,
    /// One case per message added, where the log takes up to it, then the case where it takes
    /// none of them.
    PrefixCases { added: usize },
    /// The whole obligation, as stated.
    Whole,
}

impl LogStep {
    pub(crate) fn remains(&self) -> Remains {
        match self {
            LogStep::Unchanged => Remains::EveryPrefix,
            LogStep::Takes { .. } | LogStep::Empties => Remains::Frame,
            LogStep::Adds { added } => Remains::PrefixCases { added: added.len() },
            LogStep::Other(_) => Remains::Whole,
        }
    }

    /// What the analysis found, and what remains, in words (for the engine's dump).
    pub(crate) fn words(&self, core: &Core) -> String {
        let found = match self {
            LogStep::Unchanged => "neither changes".to_string(),
            LogStep::Takes { message, guard, .. } => {
                let p = crate::engine::printed(core, &[message, &core::local(*guard)]);
                format!("the log takes the queue's first message {} (by {}) and the queue loses it", p[0], p[1])
            }
            LogStep::Empties => "the queue is emptied".to_string(),
            LogStep::Adds { added } => {
                let refs: Vec<&Ex> = added.iter().collect();
                format!("adds {} at the queue's end", crate::engine::printed(core, &refs).join(", "))
            }
            LogStep::Other(why) => format!("other: {why}"),
        };
        let remains = match self.remains() {
            Remains::EveryPrefix => "the claim, whichever prefix of the queue the log takes".to_string(),
            Remains::Frame => "the step keeps the claim for any log".to_string(),
            Remains::PrefixCases { added } => format!("{added} case(s) where the log takes them, then the case where it takes none"),
            Remains::Whole => "the whole obligation".to_string(),
        };
        format!("{found}; remains: {remains}")
    }
}

/// The message type of a log's contents (`List M` gives `M`).
pub(crate) fn entry_type(core: &mut Core, l: &Ex) -> Option<Ex> {
    let ty = core.infer(l).ok()?;
    let ty = core.whnf(&ty);
    let (head, args) = core::spine(&ty);
    (core::const_name(&head) == Some("List") && args.len() == 1).then(|| args[0].clone())
}

/// How a step changes the log `contents` and the queue `queue` (named `queue_name` in what it
/// says), from `(contents, queue)` before to `(contents2, queue2)` after, with messages of type `m`
/// and the step's guards `guards`. Every comparison is the core's definitional equality.
pub(crate) fn log_step(core: &mut Core, queue_name: &str, (c, q): (&Ex, &Ex), (c2, q2): (&Ex, &Ex), m: &Ex, guards: &[u32]) -> LogStep {
    let c_same = core.defeq(c2, c);
    let q_same = core.defeq(q2, q);
    if c_same && q_same {
        return LogStep::Unchanged;
    }
    let nil = core::app(core::cnst("List.nil"), m.clone());
    let tail = core::apps(core::cnst("List.tail"), [m.clone(), q.clone()]);
    // The log takes one message.
    let w = core.whnf(c2);
    let (head, args) = core::spine(&w);
    if core::const_name(&head) == Some("List.snoc") && args.len() == 3 && core.defeq(&args[1], c) {
        let (entry, x) = (args[0].clone(), args[2].clone());
        let first = core::apps(core::cnst("Eq"), [
            core::app(core::cnst("Maybe"), m.clone()),
            core::apps(core::cnst("List.first"), [m.clone(), q.clone()]),
            core::apps(core::cnst("Maybe.some"), [m.clone(), x.clone()]),
        ]);
        let guard = guards.iter().copied().find(|g| {
            let ty = core.local_info(*g).ty.clone();
            core.defeq(&ty, &first)
        });
        return match guard {
            Some(guard) if core.defeq(q2, &tail) => LogStep::Takes { entry, message: x, guard },
            Some(_) if q_same => LogStep::Other(format!(
                "the log takes the first message of `{queue_name}` and it stays there, so it may be taken again (an outbox relays at least once): the stronger claim does not carry over unless the claim tolerates the repeat"
            )),
            _ => LogStep::Other(format!(
                "the log takes a message that is not the first of `{queue_name}` (one from another queue for the same log): the stronger claim over `{queue_name}` alone does not carry over"
            )),
        };
    }
    if !c_same {
        return LogStep::Other("the step changes the log other than by appending one message".into());
    }
    if core.defeq(q2, &nil) {
        return LogStep::Empties;
    }
    // Messages added at the end of the queue.
    let mut added = Vec::new();
    let mut cur = q2.clone();
    for _ in 0..8 {
        if core.defeq(&cur, q) {
            added.reverse();
            return if added.is_empty() { LogStep::Unchanged } else { LogStep::Adds { added } };
        }
        let w = core.whnf(&cur);
        let (head, args) = core::spine(&w);
        if core::const_name(&head) != Some("List.snoc") || args.len() != 3 {
            break;
        }
        added.push(args[2].clone());
        cur = args[1].clone();
    }
    if core.defeq(q2, &tail) {
        return LogStep::Other(format!(
            "`{queue_name}` loses its first message while the log does not take it (marked relayed after an earlier relay): the stronger claim does not carry over without knowing the log already holds it"
        ));
    }
    LogStep::Other(format!("the step changes `{queue_name}` other than by adding messages at its end, emptying it, or the log taking its first message"))
}
