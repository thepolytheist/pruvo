//! **The sizes `parse` can rely on** (decision 0022): bounds on the parser's intermediate values
//! from the input's length and the budget, which the entry point's precondition makes small enough
//! for the stages' arithmetic and tables. First, Bind's declaration tree (decision 0019): each child
//! text is shorter than the item that declares it, so the tree's texts add up to at most the square
//! of the root's length, and it has at most one node more than that length.

#[cfg(verus_only)]
use crate::theorems::{kids_sum, tree_sum};
use vstd::prelude::*;

verus! {

/// **Bind's declaration tree is at most quadratic in its root**: its texts weigh at most
/// `n² + n + 1` and it has at most `n + 1` nodes, for a root of length `n`; the children of a node
/// weigh at most `n²` and number at most `n`.
pub proof fn lemma_tree_sum_bound(t: Seq<u32>)
    ensures
        tree_sum(t, true) <= t.len() * t.len() + t.len() + 1,
        kids_sum(t, true) <= t.len() * t.len(),
        tree_sum(t, false) <= t.len() + 1,
        kids_sum(t, false) <= t.len(),
    decreases t.len(), 1nat,
{
    lemma_kids_sum_bound(t);
}

/// The children of a node weigh at most the square of its length, and number at most its length.
pub proof fn lemma_kids_sum_bound(t: Seq<u32>)
    ensures
        kids_sum(t, true) <= t.len() * t.len(),
        kids_sum(t, false) <= t.len(),
    decreases t.len(), 0nat,
{
    if t.len() == 0 || !pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(t) {
    } else {
        let i = pruvo_xml_spec::params::first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let rest = t.subrange(i, t.len() as int);
            let n = t.len() as int;
            lemma_kids_sum_bound(rest);
            assert(rest.len() == n - i);
            if pruvo_xml_spec::interp::fuel::ipd_of(it) && pruvo_xml_spec::interp::fuel::ipd_rt(it).len() < it.len() {
                let rt = pruvo_xml_spec::interp::fuel::ipd_rt(it);
                let r = rt.len() as int;
                lemma_tree_sum_bound(rt);
                assert(r <= i - 1);
                assert(r * r + r + 1 <= i * i) by (nonlinear_arith)
                    requires
                        0 <= r <= i - 1,
                        i >= 1,
                ;
                assert((n - i) * (n - i) + i * i <= n * n) by (nonlinear_arith)
                    requires
                        1 <= i <= n,
                ;
            } else {
                assert((n - i) * (n - i) <= n * n) by (nonlinear_arith)
                    requires
                        1 <= i <= n,
                ;
            }
        }
    }
}

/// The longest input `parse` takes, and the largest budget field (decision 0022).
pub const MAX_INPUT: usize = 0x100_0000;

/// The internal subset of a skeleton is no longer than its text.
proof fn lemma_sub_len(t: Seq<u32>, s: crate::skeleton::Skeleton)
    requires
        crate::skeleton::skeleton_ok(t, s),
    ensures
        crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)).len() <= t.len(),
{
    hide(crate::skeleton::body_ok);
    hide(crate::skeleton::items_tile);
    hide(pruvo_xml_spec::outcome::split_at);
    hide(pruvo_xml_spec::entities::doctypedecl_with);
    hide(pruvo_xml_spec::dtd::p_int_subset);
    hide(pruvo_xml_spec::dtd::wfc_pes_in_internal_subset);
    hide(pruvo_xml_spec::prolog::p_xml_decl);
    if let Some(d) = s.doctype {
        assert(crate::skeleton::doctype_ok(t, d));
        if let Some(sb) = d.subset {
            assert(crate::skeleton::subset_ok(t, d.subset, d.name_end as int, d.end as int));
            assert(sb.start <= sb.end <= t.len());
        }
    }
}

/// **Bind's sizes** (`cascade::sizes_ok`): for a text no longer than `MAX_INPUT`, on a 64-bit
/// platform, the internal subset of every skeleton of it has a declaration tree within
/// `dtree::size_ok`.
pub proof fn lemma_sizes_ok(t: Seq<u32>)
    requires
        t.len() <= MAX_INPUT,
        usize::MAX == u64::MAX,
    ensures
        crate::cascade::sizes_ok(t),
{
    hide(crate::skeleton::skeleton_ok);
    hide(tree_sum);
    hide(kids_sum);
    assert forall|s: crate::skeleton::Skeleton| #[trigger] crate::skeleton::skeleton_ok(t, s) implies crate::dtree::size_ok(
        tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), true),
        tree_sum(crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s)), false),
    ) by {
        let x = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
        lemma_sub_len(t, s);
        lemma_tree_sum_bound(x);
        let n = x.len() as int;
        assert(n * n <= MAX_INPUT * MAX_INPUT) by (nonlinear_arith)
            requires
                0 <= n <= MAX_INPUT,
        ;
    }
}

// --- The DTD as read -----------------------------------------------------------------------------

/// What the reading has charged with the measure `u`: two spaces per inclusion, and the
/// replacement texts it copied.
pub open spec fn rbw(u: (nat, nat, nat)) -> nat {
    2 * u.1 + u.2
}

/// **What one item reads to** is no longer than the item and what the reading charges for it, and
/// the reading stays within the budget.
pub proof fn lemma_read_item_b_len(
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
    requires
        u.1 <= lim.1 && u.2 <= lim.2,
    ensures
        pruvo_xml_spec::params::read_item_b(f, sa, lim, pre, own, cut, stack, u, it) matches pruvo_xml_spec::params::ReadB::Ok(o, _, u2)
            ==> o.len() + rbw(u) <= it.len() + rbw(u2) && u2.1 <= lim.1 && u2.2 <= lim.2,
    decreases f, it.len(), 0nat,
{
    use pruvo_xml_spec::params::*;
    if pruvo_xml_spec::references::p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f == 0 {
            } else if stack.contains(n) {
            } else if !pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(r) {
            } else {
                let u1 = measure_inc(u, stack.len() + 1, r);
                if first_over(u1, lim) is None {
                    lemma_read_text_b_len((f - 1) as nat, sa, lim, pre + pruvo_xml_spec::grammar::str(" "), own, cut, stack.push(n), u1, r);
                    reveal_strlit(" ");
                }
            }
        }
    }
}

/// **What a text reads to** is no longer than the text and what the reading charges for it, and the
/// reading stays within the budget.
pub proof fn lemma_read_text_b_len(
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
    requires
        u.1 <= lim.1 && u.2 <= lim.2,
    ensures
        pruvo_xml_spec::params::read_text_b(f, sa, lim, pre, own, cut, stack, u, t) matches pruvo_xml_spec::params::ReadB::Ok(o, _, u2)
            ==> o.len() + rbw(u) <= t.len() + rbw(u2) && u2.1 <= lim.1 && u2.2 <= lim.2,
    decreases f, t.len(), 1nat,
{
    use pruvo_xml_spec::params::*;
    if t.len() == 0 || !pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(t) {
    } else {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let own2 = if stack.len() == 0 && !pruvo_xml_spec::references::p_pe_reference()(it) {
                own + it
            } else {
                own
            };
            lemma_read_item_b_len(f, sa, lim, pre, own, cut, stack, u, it);
            if let ReadB::Ok(o1, c1, u1) = read_item_b(f, sa, lim, pre, own, cut, stack, u, it) {
                lemma_read_text_b_len(f, sa, lim, pre + o1, own2, c1, stack, u1, t.subrange(i, t.len() as int));
            }
        }
    }
}

/// **The DTD as read is short**: no longer than the internal subset, two spaces per inclusion and
/// the replacement texts copied, which the budget caps.
pub proof fn lemma_dtd_read_b_len(sa: bool, lim: (nat, nat, nat), x: Seq<u32>)
    ensures
        pruvo_xml_spec::params::dtd_read_b(sa, lim, x) matches pruvo_xml_spec::params::ReadB::Ok(o, _, _) ==> o.len() <= x.len() + 2 * lim.1
            + lim.2,
{
    lemma_read_text_b_len(lim.0 + 1, sa, lim, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), x);
}

/// **The DTD as read fits the walk's tables** (`ptstage::tree_x`): for a text and a budget within
/// `MAX_INPUT`, the DTD as read of every skeleton's expansion state is shorter than `usize::MAX / 16`.
pub proof fn lemma_dtd_short(t: Seq<u32>, b: pruvo_xml_spec::expansion::Budget)
    requires
        t.len() <= MAX_INPUT,
        b.max_depth <= MAX_INPUT && b.max_count <= MAX_INPUT && b.max_size <= MAX_INPUT,
    ensures
        forall|s: crate::skeleton::Skeleton, x: crate::xoutcome::XState|
            crate::skeleton::skeleton_ok(t, s) && #[trigger] crate::xoutcome::xstate_ok(t, s, b, x) ==> x.o@.len() < usize::MAX / 16,
{
    hide(crate::skeleton::skeleton_ok);
    assert forall|s: crate::skeleton::Skeleton, x: crate::xoutcome::XState|
        crate::skeleton::skeleton_ok(t, s) && #[trigger] crate::xoutcome::xstate_ok(t, s, b, x) implies x.o@.len() < usize::MAX / 16 by {
        let sx = crate::skeleton::sub_x(t, crate::skeleton::skel_subset(s));
        let lim = pruvo_xml_spec::expansion::budget_lim(b);
        assert(crate::dtdb::rest_ok(t, s, b, x.o@, &x.d));
        lemma_dtd_read_b_len(x.d.sa, lim, sx);
        lemma_sub_len(t, s);
    }
}

// --- The tree's weight ----------------------------------------------------------------------------

/// An attribute list weighs its specified attributes and its defaulted ones.
pub proof fn lemma_avsz(a: Seq<pruvo_xml_spec::tree::RawAttribute>, k: int)
    requires
        0 <= k <= a.len(),
    ensures
        crate::nsptab::avsz(a, k) == pruvo_xml_spec::interp::wsim::spw(a, k) + pruvo_xml_spec::interp::wsim::dfw(a, k),
    decreases k,
{
    if k > 0 {
        lemma_avsz(a, k - 1);
    }
}

/// The events' weight in the namespace stages (`nsptab::vsz`) is at most the spec's weight of
/// their element types and their specified and defaulted attributes (`interp::wsim::esum`).
pub proof fn lemma_vsz_esum(e: Seq<pruvo_xml_spec::interp::content::Event>, i: int)
    requires
        0 <= i <= e.len(),
    ensures
        crate::nsptab::vsz(e, i) <= pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::waf(), e.subrange(0, i))
            + pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::wdf(), e.subrange(0, i)),
    decreases i,
{
    let wa = pruvo_xml_spec::interp::wsim::waf();
    let wd = pruvo_xml_spec::interp::wsim::wdf();
    if i == 0 {
        assert(e.subrange(0, 0) =~= Seq::<pruvo_xml_spec::interp::content::Event>::empty());
    } else {
        lemma_vsz_esum(e, i - 1);
        let ev = e[i - 1];
        assert(e.subrange(0, i) =~= e.subrange(0, i - 1) + seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(wa, e.subrange(0, i - 1), seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_cat(wd, e.subrange(0, i - 1), seq![ev]);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(wa, ev);
        pruvo_xml_spec::interp::wsim::lemma_esum_one(wd, ev);
        match ev {
            pruvo_xml_spec::interp::content::Event::Start(_, a) => {
                lemma_avsz(a, a.len() as int);
            },
            _ => {},
        }
    }
}

/// A document the cascade passes is within budget, and its tree is within the size limit.
proof fn lemma_passes(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget)
    requires
        crate::cascade::upto_limits(s0, b) is None,
    ensures
        pruvo_xml_spec::expansion::spec_expansion_result(pruvo_xml_spec::normalize::le_norm(s0), b)
            == pruvo_xml_spec::expansion::ExpansionResult::WithinBudget,
        !pruvo_xml_spec::outcome::tree_exceeds(
            pruvo_xml_spec::normalize::le_norm(s0),
            b,
            pruvo_xml_spec::model::Limit::EntityExpansionSize,
        ),
{
    hide(pruvo_xml_spec::expansion::spec_expansion_result);
    hide(pruvo_xml_spec::outcome::tree_exceeds);
    assert(crate::cascade::upto_oos(s0, b) is None);
}

/// **The tree's events fit the namespace stages' keys** (`nsuniq::UMAX`): for a text and a budget
/// within `MAX_INPUT`, the tree of a document that passes every rule through the tree's limits weighs
/// at most three times both (`interp::dweight::lemma_tree_weight`).
pub proof fn lemma_tree_light(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, e: pruvo_xml_spec::tree::RawElement)
    requires
        pruvo_xml_spec::normalize::le_norm(s0).len() <= MAX_INPUT,
        b.max_size <= MAX_INPUT,
        pruvo_xml_spec::tree::doc_tree(s0, e),
        crate::cascade::upto_limits(s0, b) is None,
    ensures
        crate::nsptab::vsz(
            pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
            pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)).len() as int,
        ) + 64 < crate::nsuniq::UMAX,
{
    hide(crate::cascade::upto_limits);
    hide(pruvo_xml_spec::expansion::spec_expansion_result);
    let ev = pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e));
    lemma_passes(s0, b);
    pruvo_xml_spec::interp::dweight::lemma_tree_weight(s0, e, b);
    lemma_vsz_esum(ev, ev.len() as int);
    assert(ev.subrange(0, ev.len() as int) =~= ev);
}

/// The tree's events, on a document the cascade passes, weigh at most three times its text and its
/// budget's size, and their weight in the namespace stages is at most that (`interp::dweight`).
pub proof fn lemma_ev_weight(s0: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, e: pruvo_xml_spec::tree::RawElement, ev: Seq<pruvo_xml_spec::interp::content::Event>)
    requires
        crate::cascade::upto_limits(s0, b) is None,
        pruvo_xml_spec::tree::doc_tree(s0, e),
        ev == pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
    ensures
        crate::nsptab::vsz(ev, ev.len() as int) <= pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::waf(), ev) + pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::wdf(), ev),
        pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::waf(), ev) + pruvo_xml_spec::interp::wsim::esum(pruvo_xml_spec::interp::wsim::wdf(), ev) <= 3 * pruvo_xml_spec::normalize::le_norm(s0).len() + 3 * b.max_size,
{
    hide(crate::cascade::upto_limits);
    hide(pruvo_xml_spec::expansion::spec_expansion_result);
    lemma_passes(s0, b);
    pruvo_xml_spec::interp::dweight::lemma_tree_weight(s0, e, b);
    assert(ev.subrange(0, ev.len() as int) =~= ev);
    crate::sizes::lemma_vsz_esum(ev, ev.len() as int);
}

/// **The sizes the stages after the cascade need** (`docresult::stage_sizes_ok`), for a text and a
/// budget within `MAX_INPUT`, on a 64-bit platform.
pub proof fn lemma_stage_sizes(t: Seq<u32>, b: pruvo_xml_spec::expansion::Budget, s0: Seq<u32>)
    requires
        t == pruvo_xml_spec::normalize::le_norm(s0),
        t.len() <= MAX_INPUT,
        b.max_depth <= MAX_INPUT && b.max_count <= MAX_INPUT && b.max_size <= MAX_INPUT,
        usize::MAX == u64::MAX,
    ensures
        crate::docresult::stage_sizes_ok(t, b, s0),
{
    lemma_sizes_ok(t);
    lemma_dtd_short(t, b);
    assert forall|e: pruvo_xml_spec::tree::RawElement|
        #[trigger] pruvo_xml_spec::tree::doc_tree(s0, e) && crate::cascade::upto_limits(s0, b) is None implies crate::nsptab::vsz(
        pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)),
        pruvo_xml_spec::interp::content::ser_node(pruvo_xml_spec::tree::RawNode::Element(e)).len() as int,
    ) + 64 < crate::nsuniq::UMAX by {
        lemma_tree_light(s0, b, e);
    }
}

} // verus!
