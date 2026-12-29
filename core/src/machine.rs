//! Algorithms written as machines (decision 0033).
//!
//! A standard that describes parsing as an algorithm, such as HTML's, is specified by a state and one
//! function, the step: what the algorithm does next in each state. This module says what running such
//! a step gives. The state and the step are the format's own, copied from its standard.
//!
//! These definitions are part of the trusted spec of each format that uses them.
//! `interp::machine` has the lemmas that a format's proofs need, and small examples.

use vstd::prelude::*;

verus! {

/// What one step of a machine does, with states in `S` and results in `R`.
pub enum Next<S, R> {
    /// It goes on, from this state.
    Go(S),
    /// It ends, with this result.
    Done(R),
    /// It comes to a place that its standard says cannot be reached, or needs something that is not
    /// there, such as "the current tag token" when there is none. A format proves that no input
    /// leads here.
    Broken,
}

/// A machine: what it does next in each state.
pub type Step<S, R> = spec_fn(S) -> Next<S, R>;

/// Where the machine is `n` steps after `s`. Once it has ended, or is broken, it stays so.
pub open spec fn after<S, R>(step: Step<S, R>, s: S, n: nat) -> Next<S, R>
    decreases n,
{
    if n == 0 {
        Next::Go(s)
    } else {
        match step(s) {
            Next::Go(u) => after(step, u, (n - 1) as nat),
            end => end,
        }
    }
}

/// From `s`, the machine ends with the result `r`.
pub open spec fn gives<S, R>(step: Step<S, R>, s: S, r: R) -> bool {
    exists|n: nat| #[trigger] after(step, s, n) == Next::<S, R>::Done(r)
}

/// The result of running the machine from `s`: `None` if it breaks or never ends.
pub open spec fn outcome<S, R>(step: Step<S, R>, s: S) -> Option<R> {
    if exists|r: R| gives(step, s, r) {
        Some(choose|r: R| gives(step, s, r))
    } else {
        None
    }
}

} // verus!
