//! The limits only stop the parser: an input that gives a tree within some limits gives the same tree within
//! larger ones (`formats/html/docs/0004-tree-theorems.md`, section 7). Copying into a `selectedcontent` stops at
//! the limit too, and [`super::frame`] shows that this makes no other difference.

#[cfg(verus_only)]
use crate::builder::Builder;
#[cfg(verus_only)]
use crate::document::*;
#[cfg(verus_only)]
use crate::interp::frame::{like, same, steady};
#[cfg(verus_only)]
use crate::interp::frame_modes::{li_take_token, li_the_end, st_the_end};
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

/// What `n` steps give from two builders that are the same but for the limit: the same, if the first are
/// within its limits.
spec fn matching(k: Limits, l: Limits, r: Next<Builder, Outcome>, s: Next<Builder, Outcome>) -> bool {
    match r {
        Next::Go(b) => s matches Next::Go(c) && same(b, c) && b.most == k.size && c.most == l.size,
        Next::Done(Outcome::Limit(_)) => true,
        Next::Done(o) => s == Next::<Builder, Outcome>::Done(o),
        Next::Broken => true,
    }
}

proof fn lemma_step_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder, c: Builder)
    requires
        wider(k, l),
        same(b, c),
        b.most == k.size,
        c.most == l.size,
    ensures
        matching(k, l, parser_step(x, k, b), parser_step(x, l, c)),
{
    hide(take_token);
    hide(the_end);
    hide(crate::outcome::turn);
    let t = crate::outcome::turn(x, b.tokenizer);
    let (d, e) = if b.tokenizer.emitted.len() > 0 {
        (take_token(b), take_token(c))
    } else {
        (Builder { tokenizer: t, ..b }, Builder { tokenizer: t, ..c })
    };
    if b.tokenizer.emitted.len() > 0 {
        li_take_token(b, c);
    }
    assert(like(d, e) && d.most == k.size && e.most == l.size);
    if d.nodes.size <= k.size {
        assert(same(d, e));
        st_the_end(d);
        st_the_end(e);
        li_the_end(d, e);
        let (y, z) = (the_end(d), the_end(e));
        if y.nodes.size <= k.size {
            assert(same(y, z));
            assert(tree_of(y) == tree_of(z));
        }
    }
}

/// The same for `n` steps.
proof fn lemma_steps_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder, c: Builder, n: nat)
    requires
        wider(k, l),
        same(b, c),
        b.most == k.size,
        c.most == l.size,
    ensures
        matching(k, l, after(machine(x, k), b, n), after(machine(x, l), c, n)),
    decreases n,
{
    hide(parser_step);
    if n > 0 {
        lemma_step_wider(x, k, l, b, c);
        assert(machine(x, k)(b) == parser_step(x, k, b));
        assert(machine(x, l)(c) == parser_step(x, l, c));
        if let Next::Go(d) = machine(x, k)(b) {
            if let Next::Go(e) = machine(x, l)(c) {
                lemma_steps_wider(x, k, l, d, e, (n - 1) as nat);
            }
        }
    }
}

/// An outcome that is not about a limit is the same within wider limits. `b` and `c` are the same but for the
/// limit that each has with it.
pub proof fn lemma_wider(x: Seq<u32>, k: Limits, l: Limits, b: Builder, c: Builder)
    requires
        wider(k, l),
        same(b, c),
        b.most == k.size,
        c.most == l.size,
        outcome(machine(x, k), b) is Some,
        !(outcome(machine(x, k), b)->Some_0 is Limit),
    ensures
        outcome(machine(x, l), c) == outcome(machine(x, k), b),
{
    hide(parser_step);
    let r = outcome(machine(x, k), b)->Some_0;
    assert(gives(machine(x, k), b, r));
    let n = choose|n: nat| #[trigger] after(machine(x, k), b, n) == Next::<Builder, Outcome>::Done(r);
    lemma_steps_wider(x, k, l, b, c, n);
    lemma_gives(machine(x, l), c, r);
}

} // verus!
