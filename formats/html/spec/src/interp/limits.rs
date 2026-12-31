//! The limits only stop the parser: an input that gives a tree within some limits gives the same tree within
//! larger ones (`formats/html/docs/0004-tree-theorems.md`, section 7).

#[cfg(verus_only)]
use crate::builder::Builder;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use pruvo_core::interp::machine::lemma_gives;
#[cfg(verus_only)]
use pruvo_core::machine::{Next, after, gives, outcome};
use vstd::prelude::*;

verus! {

/// `l` allows all that `k` does.
pub open spec fn wider(k: Limits, l: Limits) -> bool {
    k.nesting <= l.nesting && k.size <= l.size
}

/// A step within the limits is the same step within wider ones.
proof fn lemma_step_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder)
    requires
        wider(k, l),
    ensures
        !(parser_step(x, k, b) matches Next::Done(Outcome::Limit(_))) ==> parser_step(x, l, b) == parser_step(x, k, b),
{
    hide(take_token);
    hide(crate::outcome::turn);
}

/// The same for `n` steps.
proof fn lemma_steps_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder, n: nat)
    requires
        wider(k, l),
        !(after(machine(x, k), b, n) matches Next::Done(Outcome::Limit(_))),
    ensures
        after(machine(x, l), b, n) == after(machine(x, k), b, n),
    decreases n,
{
    hide(parser_step);
    if n > 0 {
        assert(!(parser_step(x, k, b) matches Next::Done(Outcome::Limit(_)))) by {
            assert(machine(x, k)(b) == parser_step(x, k, b));
        }
        lemma_step_wider(x, k, l, b);
        assert(machine(x, l)(b) == machine(x, k)(b));
        if let Next::Go(c) = machine(x, k)(b) {
            lemma_steps_wider(x, k, l, c, (n - 1) as nat);
        }
    }
}

/// An outcome that is not about a limit is the same within wider limits.
pub proof fn lemma_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder)
    requires
        wider(k, l),
        outcome(machine(x, k), b) is Some,
        !(outcome(machine(x, k), b)->Some_0 is Limit),
    ensures
        outcome(machine(x, l), b) == outcome(machine(x, k), b),
{
    hide(parser_step);
    let r = outcome(machine(x, k), b)->Some_0;
    assert(gives(machine(x, k), b, r));
    let n = choose|n: nat| #[trigger] after(machine(x, k), b, n) == Next::<Builder, Outcome>::Done(r);
    lemma_steps_wider(x, k, l, b, n);
    lemma_gives(machine(x, l), b, r);
}

} // verus!
