//! Lemmas about the machines of [`crate::machine`], and small examples.
//!
//! A format uses them in two proofs:
//!
//! - **Its machine is total**, by induction on whatever falls at each step: [`lemma_go`] where the
//!   machine goes on, [`lemma_done`] where it ends.
//! - **Its parser gives the machine's outcome**: the parser's loop keeps `outcome` of the state it
//!   stands for equal to `outcome` of the first one. [`lemma_go`] is for a turn of the loop that
//!   takes one step, and [`lemma_go_many`] for one that takes several, such as a run of plain text.

#[cfg(verus_only)]
use crate::machine::*;
use vstd::prelude::*;

verus! {

/// `m + n` steps are `m` steps and then `n`.
pub proof fn lemma_after_add<S, R>(step: Step<S, R>, s: S, m: nat, n: nat)
    ensures
        after(step, s, m + n) == match after(step, s, m) {
            Next::Go(u) => after(step, u, n),
            end => end,
        },
    decreases m,
{
    if m > 0 {
        if let Next::Go(u) = step(s) {
            lemma_after_add(step, u, (m - 1) as nat, n);
            assert((m + n - 1) as nat == (m - 1) as nat + n);
        }
    }
}

/// A machine gives one result: `outcome` is the only one there is.
pub proof fn lemma_gives<S, R>(step: Step<S, R>, s: S, r: R)
    requires
        gives(step, s, r),
    ensures
        outcome(step, s) == Some(r),
{
    let q = choose|q: R| gives(step, s, q);
    let m = choose|m: nat| #[trigger] after(step, s, m) == Next::<S, R>::Done(r);
    let n = choose|n: nat| #[trigger] after(step, s, n) == Next::<S, R>::Done(q);
    lemma_after_add(step, s, m, n);
    lemma_after_add(step, s, n, m);
    assert(m + n == n + m);
}

/// After some steps, the outcome is still the same.
pub proof fn lemma_go_many<S, R>(step: Step<S, R>, s: S, n: nat, u: S)
    requires
        after(step, s, n) == Next::<S, R>::Go(u),
    ensures
        outcome(step, s) == outcome(step, u),
{
    assert forall|r: R| gives(step, u, r) implies gives(step, s, r) by {
        let k = choose|k: nat| #[trigger] after(step, u, k) == Next::<S, R>::Done(r);
        lemma_after_add(step, s, n, k);
    }
    assert forall|r: R| gives(step, s, r) implies gives(step, u, r) by {
        let k = choose|k: nat| #[trigger] after(step, s, k) == Next::<S, R>::Done(r);
        lemma_after_add(step, s, n, k);
        lemma_after_add(step, s, k, n);
        assert(n + k == k + n);
    }
    if exists|r: R| gives(step, s, r) {
        let r = choose|r: R| gives(step, s, r);
        assert(gives(step, u, r));
        lemma_gives(step, s, r);
        lemma_gives(step, u, r);
    }
}

/// Where the machine goes on, the outcome is that of the next state.
pub proof fn lemma_go<S, R>(step: Step<S, R>, s: S)
    ensures
        step(s) matches Next::Go(u) ==> outcome(step, s) == outcome(step, u),
{
    if let Next::Go(u) = step(s) {
        assert(after(step, u, 0) == Next::<S, R>::Go(u));
        assert(after(step, s, 1) == Next::<S, R>::Go(u));
        lemma_go_many(step, s, 1, u);
    }
}

/// Where the machine ends, the outcome is its result.
pub proof fn lemma_done<S, R>(step: Step<S, R>, s: S)
    ensures
        step(s) matches Next::Done(r) ==> outcome(step, s) == Some(r),
{
    if let Next::Done(r) = step(s) {
        assert(after(step, s, 1) == Next::<S, R>::Done(r));
        lemma_gives(step, s, r);
    }
}

/// A machine that breaks has no outcome.
pub proof fn lemma_broken<S, R>(step: Step<S, R>, s: S)
    ensures
        step(s) is Broken ==> outcome(step, s) is None,
{
    if step(s) is Broken {
        assert forall|r: R| !gives(step, s, r) by {
            assert forall|n: nat| #[trigger] after(step, s, n) != Next::<S, R>::Done(r) by {}
        }
    }
}

/// A machine for the examples: it counts down to 0 and gives 7, breaks below 0, and circles at 100.
spec fn countdown() -> Step<int, int> {
    |s: int|
        if s < 0 {
            Next::Broken
        } else if s == 0 {
            Next::Done(7)
        } else if s == 100 {
            Next::Go(100)
        } else {
            Next::Go(s - 1)
        }
}

/// It is total from 0 up to 99, by induction: the shape of every proof that a machine is total.
proof fn example_total(s: int)
    requires
        0 <= s < 100,
    ensures
        outcome(countdown(), s) == Some(7int),
    decreases s,
{
    lemma_done(countdown(), s);
    lemma_go(countdown(), s);
    if s > 0 {
        example_total(s - 1);
    }
}

/// A machine that breaks has no outcome, and neither has one that never ends.
proof fn example_none()
    ensures
        outcome(countdown(), -1) is None,
        outcome(countdown(), 100) is None,
{
    lemma_broken(countdown(), -1);
    assert forall|n: nat| #[trigger] after(countdown(), 100, n) == Next::<int, int>::Go(100) by {
        example_circles(n);
    }
    assert forall|r: int| !gives(countdown(), 100, r) by {}
}

proof fn example_circles(n: nat)
    ensures
        after(countdown(), 100, n) == Next::<int, int>::Go(100),
    decreases n,
{
    if n > 0 {
        example_circles((n - 1) as nat);
    }
}

} // verus!
