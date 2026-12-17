//! The cost of the outcome of expansion against T4b's `work_bound` (decisions 0017, 0019, 0020 and
//! 0021): the sizes the stages after the budgeted reading depend on, bounded by the input, the
//! budget and the reference graph's work.

#[cfg(verus_only)]
use pruvo_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, dtd_read_b, first_item, measure_inc, read_item_b, read_text_b};
#[cfg(verus_only)]
use pruvo_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

// --- The length of the DTD as read ------------------------------------------------------------------

/// Reading an item writes at most the item itself, or, for an inclusion, the replacement text as
/// read between two spaces: what the item's length and the measure's growth pay for, two for each
/// inclusion and the size of its text.
pub proof fn lemma_item_out(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    it: Seq<u32>,
)
    ensures
        read_item_b(f, sa, lim, pre, own, cut, stack, u, it) matches ReadB::Ok(o, _, u2) ==> o.len() + 2 * u.1 + u.2 <= it.len()
            + 2 * u2.1 + u2.2,
    decreases f, it.len(), 0nat,
{
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pruvo_spec::params::pe_rt_of(pre, n, r) {
            let r = pruvo_spec::params::pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let u1 = measure_inc(u, stack.len() + 1, r);
                lemma_text_out((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(n), u1, r);
                reveal_strlit(" ");
            }
        }
    }
}

/// Reading a text writes at most the text, plus two for each inclusion and the size of its text.
pub proof fn lemma_text_out(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    u: (nat, nat, nat),
    t: Seq<u32>,
)
    ensures
        read_text_b(f, sa, lim, pre, own, cut, stack, u, t) matches ReadB::Ok(o, _, u2) ==> o.len() + 2 * u.1 + u.2 <= t.len() + 2
            * u2.1 + u2.2,
    decreases f, t.len(), 1nat,
{
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            lemma_item_out(f, sa, lim, pre, own, cut, stack, u, it);
            match read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                ReadB::Ok(o1, c1, u1) => {
                    lemma_text_out(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
                },
                _ => {},
            }
        }
    }
}

/// **The DTD as read is at most the internal subset, plus two for each inclusion and the size of
/// its text**: `|o| ≤ |x| + 2 · count + size`, with the reading's measure, and so within
/// `|x| + 2 · max_count + max_size` for a reading within the budget.
pub proof fn lemma_dtd_out(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        dtd_read_b(sa, lim, x) matches ReadB::Ok(o, _, u) ==> o.len() <= x.len() + 2 * u.1 + u.2,
{
    lemma_text_out(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x);
}

} // verus!
