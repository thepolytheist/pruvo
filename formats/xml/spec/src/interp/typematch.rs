//! The checker of WFC Element Type Match in the replacement texts read in content
//! (`tree::entities_element_type_match`, ledger 0042). At the document's split, the references the
//! document element reaches in content, over the DTD as read, come from the reference graph of
//! `interp::refgraph`, as part (A) of `interp::unread` finds them; each replacement text of one is
//! checked with `interp::element::is_content_type_match`.

#[cfg(verus_only)]
use crate::element::{content_with, p_element, wfc_element_type_match};
#[cfg(verus_only)]
use crate::expansion::{doc_split_raw, element_refs, ref_path, rt_of};
use crate::interp::element::is_content_type_match;
use crate::interp::entities::{dtd_text_of, internal_entities_of, is_doc_standalone, seq_eq};
use crate::interp::normalize::le_norm_of;
use crate::interp::refgraph::{build_graph, reach_idx, tables_of};
#[cfg(verus_only)]
use crate::interp::refgraph::{from_roots, lemma_reach};
use crate::interp::refscan::element_refs_known;
#[cfg(verus_only)]
use crate::interp::refscan::{RefT, refs_view};
use crate::interp::split::document_split;
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::params::{doc_standalone, dtd_text};
#[cfg(verus_only)]
use crate::tree::{entities_element_type_match, reaches};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// `tree::entities_element_type_match` at the split `x0`, `t[i..j]`.
pub open spec fn type_match_at(t: Seq<u32>, x0: Seq<u32>, i: int, j: int) -> bool {
    let x = dtd_text(t, x0);
    forall|ns: Seq<(bool, Seq<u32>)>, k: int, n: Seq<u32>, r: Seq<u32>|
        #![trigger element_refs()(t.subrange(i, j), ns), ns[k], reaches(x, ns[k].0, ns[k].1, false, n), rt_of(x, n, r)]
        element_refs()(t.subrange(i, j), ns) && 0 <= k < ns.len() && reaches(x, ns[k].0, ns[k].1, false, n) && rt_of(x, n, r) ==> content_with(
            wfc_element_type_match(),
        )(r)
}

/// Every replacement text of a reference the roots `ns` reach in content, over `y`, is content
/// whose elements match.
pub open spec fn roots_type_match(y: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|n: Seq<u32>, r: Seq<u32>| #[trigger] from_roots(y, ns, false, n) && #[trigger] rt_of(y, n, r) ==> content_with(wfc_element_type_match())(r)
}

/// `type_match_at` is a question about the references the roots reach.
proof fn lemma_type_match_at(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        forall|ns2: Seq<RefT>| #[trigger] element_refs()(t.subrange(i, j), ns2) <==> ns2 == ns,
    ensures
        type_match_at(t, x0, i, j) <==> roots_type_match(dtd_text(t, x0), ns),
{
    let x = dtd_text(t, x0);
    if type_match_at(t, x0, i, j) {
        assert forall|n: Seq<u32>, r: Seq<u32>| #[trigger] from_roots(x, ns, false, n) && #[trigger] rt_of(x, n, r) implies content_with(
            wfc_element_type_match(),
        )(r) by {
            let k = choose|k: int|
                0 <= k < ns.len() && (ns[k] == (false, n) || exists|kk: nat| #[trigger] ref_path(x, ns[k].0, ns[k].1, false, n, kk));
            assert(reaches(x, ns[k].0, ns[k].1, false, n));
            assert(element_refs()(t.subrange(i, j), ns));
        }
    }
    if roots_type_match(x, ns) {
        assert forall|ns1: Seq<(bool, Seq<u32>)>, k: int, n: Seq<u32>, r: Seq<u32>|
            element_refs()(t.subrange(i, j), ns1) && 0 <= k < ns1.len() && reaches(x, ns1[k].0, ns1[k].1, false, n) && rt_of(
                x,
                n,
                r,
            ) implies content_with(wfc_element_type_match())(r) by {
            assert(ns1 == ns);
            if ns[k] != (false, n) {
                let kk = choose|kk: nat| #[trigger] ref_path(x, ns[k].0, ns[k].1, false, n, kk);
                assert(ref_path(x, ns[k].0, ns[k].1, false, n, kk));
            }
            assert(from_roots(x, ns, false, n));
        }
    }
}

/// Executable: `roots_type_match` (every replacement text reached in content is content whose
/// elements match).
fn reach_type_match_x(y: &[u32], roots: &[(bool, Vec<u32>)]) -> (r: bool)
    ensures
        r == roots_type_match(y@, refs_view(roots@)),
{
    let ghost ns = refs_view(roots@);
    let (names, rtx) = internal_entities_of(y);
    let tb = tables_of(Ghost(y@), names, rtx);
    let gr = build_graph(Ghost(y@), &tb, roots);
    let mk = reach_idx(gr.g.as_slice(), gr.starts.as_slice());
    let ghost nv = refs_view(gr.nodes@);
    proof {
        lemma_reach(y@, nv, gr.g@, ns, gr.starts@, mk@);
    }
    let mut v: usize = 0;
    while v < gr.nodes.len()
        invariant
            nv == refs_view(gr.nodes@),
            ns == refs_view(roots@),
            crate::interp::refgraph::rt_table(y@, tb.names@, tb.rts@),
            mk@.len() == gr.g@.len(),
            gr.g@.len() == nv.len(),
            nv.len() == gr.nodes@.len(),
            v <= nv.len(),
            forall|w: int, r: Seq<u32>| 0 <= w < v && mk@[w] && !nv[w].0 && #[trigger] rt_of(y@, nv[w].1, r) ==> content_with(
                wfc_element_type_match(),
            )(r),
            forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y@, ns, a, n) <==> exists|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n),
        decreases nv.len() - v,
    {
        if mk[v] && !gr.nodes[v].0 {
            let mut k: usize = 0;
            while k < tb.names.len()
                invariant
                    nv == refs_view(gr.nodes@),
                    ns == refs_view(roots@),
                    crate::interp::refgraph::rt_table(y@, tb.names@, tb.rts@),
                    mk@.len() == nv.len(),
                    mk@[v as int] && !nv[v as int].0,
                    forall|a: bool, n: Seq<u32>| #[trigger] from_roots(y@, ns, a, n) <==> exists|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (a, n),
                    v < nv.len(),
                    nv.len() == gr.nodes@.len(),
                    tb.names@.len() == tb.rts@.len(),
                    k <= tb.names@.len(),
                    forall|k2: int| 0 <= k2 < k && tb.names@[k2]@ == nv[v as int].1 ==> content_with(wfc_element_type_match())(
                        #[trigger] tb.rts@[k2]@,
                    ),
                decreases tb.names@.len() - k,
            {
                proof {
                    assert(nv[v as int].1 == gr.nodes@[v as int].1@);
                }
                if seq_eq(tb.names[k].as_slice(), gr.nodes[v].1.as_slice()) && !is_content_type_match(tb.rts[k].as_slice()) {
                    proof {
                        assert(tb.names@[k as int]@ == nv[v as int].1);
                        assert(rt_of(y@, nv[v as int].1, tb.rts@[k as int]@));
                        assert(nv[v as int] == (false, nv[v as int].1));
                        assert(from_roots(y@, ns, false, nv[v as int].1));
                    }
                    return false;
                }
                k += 1;
            }
            proof {
                assert forall|r: Seq<u32>| #[trigger] rt_of(y@, nv[v as int].1, r) implies content_with(wfc_element_type_match())(r) by {
                    let k2 = choose|k2: int| 0 <= k2 < tb.names@.len() && tb.names@[k2]@ == nv[v as int].1 && tb.rts@[k2]@ == r;
                }
            }
        }
        v += 1;
    }
    proof {
        assert forall|n: Seq<u32>, r: Seq<u32>| #[trigger] from_roots(y@, ns, false, n) && #[trigger] rt_of(y@, n, r) implies content_with(
            wfc_element_type_match(),
        )(r) by {
            let w = choose|w: int| 0 <= w < nv.len() && mk@[w] && nv[w] == (false, n);
            assert(rt_of(y@, nv[w].1, r));
        }
    }
    true
}

/// Executable: `type_match_at` at the split `x0`, `t[i..j]`.
pub fn type_match_at_x(t: &[u32], x0: &[u32], i: usize, j: usize, sa: bool) -> (r: bool)
    requires
        i <= j <= t@.len(),
        sa == doc_standalone(t@),
        p_element()(t@.subrange(i as int, j as int)),
    ensures
        r == type_match_at(t@, x0@, i as int, j as int),
{
    let x = dtd_text_of(sa, x0, Ghost(t@));
    let roots = element_refs_known(slice_subrange(t, i, j));
    proof {
        lemma_type_match_at(t@, x0@, i as int, j as int, refs_view(roots@));
    }
    reach_type_match_x(x.as_slice(), roots.as_slice())
}

/// Executable: `tree::entities_element_type_match` for the document `s`, at the split of
/// `le_norm(s)` (there is at most one, `split::lemma_doc_split_unique`).
pub fn entities_element_type_match_x(s: &[u32]) -> (r: bool)
    ensures
        r == entities_element_type_match(s@),
{
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            return true;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let r = type_match_at_x(t.as_slice(), x0.as_slice(), i, j, sa);
    proof {
        let tt = le_norm(s@);
        assert(tt == t@);
        if r {
            assert forall|x1: Seq<u32>, i1: int, j1: int, ns: Seq<(bool, Seq<u32>)>, k: int, n: Seq<u32>, rr: Seq<u32>|
                doc_split_raw(tt, x1, i1, j1) && p_element()(tt.subrange(i1, j1)) && element_refs()(tt.subrange(i1, j1), ns) && 0 <= k < ns.len()
                    && reaches(dtd_text(tt, x1), ns[k].0, ns[k].1, false, n) && rt_of(dtd_text(tt, x1), n, rr) implies content_with(
                wfc_element_type_match(),
            )(rr) by {
                crate::interp::split::lemma_doc_split_unique(tt, x1, i1, j1, x0@, i as int, j as int);
            }
        }
    }
    r
}

} // verus!
