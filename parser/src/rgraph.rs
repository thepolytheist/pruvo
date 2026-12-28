//! The reference graph of the DTD as read (decision 0018, step 5d; decision 0020): a node for each
//! general entity bound in it and each context, in content or in an attribute value, and an edge
//! for each reference of the entity's replacement text read in that context to a bound entity
//! (`expansion::ref_edge`). Node `2 * i + a` is entry `i` of Bind's table (`getab::GeTab`) in
//! context `a`, 1 for an attribute value. A reference to a name the DTD does not bind has no node:
//! such a reference reads nothing, so it breaks none of the constraints the graph serves.
//! The graph keeps each replacement text wrapped and read as an element (`pframe::RtW`), which every
//! later stage that reads the text as content reads instead of parsing it again.

#[cfg(verus_only)]
use crate::atts::att_name;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::entdecl::{find_pos, is_predef};
#[cfg(verus_only)]
use crate::gebinds::ge_declares;
#[cfg(verus_only)]
use crate::gerts::ids_ok;
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
use crate::getab::GeTab;
use crate::pframe::{RtW, rt_one};
#[cfg(verus_only)]
use crate::pframe::{lemma_rtx_push, rtw_at, rtx_ok};
use crate::rtrefs::{Spans, refs_of};
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
use crate::sortnames::cmp2;
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
#[cfg(verus_only)]
use pruvo_spec::entities::predefined_entity;
#[cfg(verus_only)]
use pruvo_spec::expansion::ref_path;
#[cfg(verus_only)]
use pruvo_spec::expansion::{ref_edge, replacement_text, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_spec::interp::refgraph::{edge, ipath};
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
use vstd::prelude::*;

verus! {

/// What the graph needs of Bind's table for `pre`: an entry's name is its own, and an entry has a
/// binding declaration exactly when `pre` declares its name.
pub open spec fn tab_ok(g: &GeTab, pre: Seq<u32>) -> bool {
    &&& g.gk@.len() == g.gnm@.len()
    &&& forall|j: int, l: int| 0 <= j < g.gnm@.len() && 0 <= l < g.gnm@.len() && #[trigger] g.gnm@[j] == #[trigger] g.gnm@[l] ==> j == l
    &&& forall|j: int| 0 <= j < g.gnm@.len() ==> ((#[trigger] g.gk@[j] != NONE) == ge_declares(pre, g.gnm@[j]))
    &&& forall|n: Seq<u32>| #[trigger] ge_declares(pre, n) ==> exists|j: int| 0 <= j < g.gnm@.len() && g.gnm@[j] == n
}

/// Bind's table meets `tab_ok`.
pub proof fn lemma_tab_ok(tr: &crate::bind::Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>)
    requires
        crate::getab::ge_ok(tr, g, pre, tv),
    ensures
        tab_ok(g, pre),
{
}

/// The sorted list of names bound in `pre`, with their entries of `g`.
pub open spec fn names_ok(nl: &Names, ids: Seq<usize>, g: &GeTab, pre: Seq<u32>) -> bool {
    &&& sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int)
    &&& spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int)
    &&& forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_declares(pre, n)
    &&& ids_ok(nl.u@, nl.v@, ids, g)
}

/// The node of entry `j` in context `b`.
pub open spec fn node(j: int, b: bool) -> int {
    2 * j + if b { 1int } else { 0int }
}

/// Each node is one entry in one context.
pub proof fn lemma_node_inj(j1: int, b1: bool, j2: int, b2: bool)
    requires
        node(j1, b1) == node(j2, b2),
    ensures
        j1 == j2 && b1 == b2,
{
    if b1 != b2 {
        assert(2 * j1 - 2 * j2 == 1 || 2 * j1 - 2 * j2 == -1);
        assert(false) by (nonlinear_arith)
            requires
                2 * j1 - 2 * j2 == 1 || 2 * j1 - 2 * j2 == -1,
        ;
    }
}

/// The edges `adj` of a node whose replacement text, read in its context, has the references `ns`:
/// one to each bound entity some reference names, in the reference's context, and no other.
pub open spec fn edges_ok(adj: Seq<usize>, ns: Seq<RefT>, g: &GeTab) -> bool {
    &&& forall|t: int| 0 <= t < adj.len() ==> (#[trigger] adj[t]) < 2 * g.gnm@.len() && g.gk@[(adj[t] / 2) as int] != NONE
    &&& forall|j: int, b: bool|
        #![trigger g.gk@[j], node(j, b)]
        0 <= j < g.gnm@.len() && g.gk@[j] != NONE ==> (adj.contains(node(j, b) as usize) <==> exists|k: int|
            0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]))
}

/// The name `n` is one the list `nl` holds, or a predefined one.
pub open spec fn dn(nl: &Names, n: Seq<u32>) -> bool {
    in_list(nl.u@, nl.v@, n) || predefined_entity(n)
}

/// The nodes of the references `sp` of `r`, as spans: one for each bound entity some reference
/// names, in the reference's context, and no other (`edges_ok`); and whether each names a declared
/// or predefined entity (`dn`). A lookup per reference, and a push per node or a test for a
/// predefined name.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::single_match)]
pub fn span_nodes(
    r: &[u32],
    sp: &Spans,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
) -> (res: (Vec<usize>, bool, Ghost<nat>))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
    ensures
        edges_ok(res.0@, spans_view(r@, sp@), g),
        res.0@.len() <= sp@.len(),
        res.1 == forall|k: int| 0 <= k < sp@.len() ==> dn(nl, #[trigger] spans_view(r@, sp@)[k].1),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + 3 * sp@.len() + 1,
{
    let ghost ns = spans_view(r@, sp@);
    let glen = g.gk.len();
    let mut adj: Vec<usize> = Vec::new();
    let mut all = true;
    let mut k: usize = 0;
    let ghost mut cost: int = 0;
    let ghost lg = clog(nl.v@.len() as nat);
    proof {
        assert(sp@.subrange(0, 0).len() == 0);
    }
    while k < sp.len()
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            glen == g.gk@.len() == g.gnm@.len(),
            glen < usize::MAX / 2,
            ns == spans_view(r@, sp@),
            forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
            k <= sp@.len(),
            forall|t: int| 0 <= t < adj@.len() ==> (#[trigger] adj@[t]) < 2 * glen && g.gk@[(adj@[t] / 2) as int] != NONE,
            forall|j: int, b: bool|
                #![trigger g.gk@[j], node(j, b)]
                0 <= j < glen && g.gk@[j] != NONE ==> (adj@.contains(node(j, b) as usize) <==> exists|q: int|
                    0 <= q < k && #[trigger] ns[q] == (b, g.gnm@[j])),
            lg == clog(nl.v@.len() as nat),
            adj@.len() <= k,
            all == forall|q: int| 0 <= q < k ==> dn(nl, #[trigger] ns[q].1),
            0 <= cost <= (lg + 1) * (ssum(sp@.subrange(0, k as int)) + 4 * k) + 3 * k,
        decreases sp@.len() - k,
    {
        let (b, s, e) = sp[k];
        let ghost adj0 = adj@;
        let ghost nm = r@.subrange(s as int, e as int);
        proof {
            assert(ns[k as int] == (b, nm));
        }
        let (p, Ghost(c1)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), r, s, e);
        // The lookup and the iteration, and one more for the edge appended or the test of the name.
        let ghost grow: int = 1;
        let ghost all0 = all;
        match p {
            Some(x) => {
                let j = ids[x];
                proof {
                    assert(ids@[x as int] < glen);
                    assert(att_name(nl.u@, nl.v@[x as int]) == g.gnm@[j as int]);
                    assert(j < usize::MAX / 2);
                    assert(in_list(nl.u@, nl.v@, nm));
                }
                let t = 2 * j + if b { 1 } else { 0 };
                proof {
                    assert(t / 2 == j);
                    assert(g.gk@[j as int] != NONE);
                }
                adj.push(t);
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if adj@.contains(node(j2, b2) as usize) {
                            let t2 = choose|t2: int| 0 <= t2 < adj@.len() && adj@[t2] == node(j2, b2) as usize;
                            if t2 < adj0.len() {
                                assert(adj0.contains(node(j2, b2) as usize));
                            } else {
                                assert(node(j2, b2) == node(j as int, b));
                                lemma_node_inj(j2, b2, j as int, b);
                                assert(ns[k as int] == (b2, g.gnm@[j2]));
                            }
                        }
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q < k {
                                let t2 = choose|t2: int| 0 <= t2 < adj0.len() && adj0[t2] == node(j2, b2) as usize;
                                assert(adj@[t2] == adj0[t2]);
                            } else {
                                assert(g.gnm@[j2] == g.gnm@[j as int]);
                                assert(j2 == j);
                                assert(adj@[adj0.len() as int] == node(j2, b2) as usize);
                            }
                        }
                    }
                }
            },
            None => {
                if !is_predef(r, s, e) {
                    all = false;
                }
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q == k {
                                assert(nm == g.gnm@[j2]);
                                assert(ge_declares(pre, nm));
                                assert(in_list(nl.u@, nl.v@, nm));
                                assert(false);
                            }
                        }
                    }
                }
            },
        }
        proof {
            assert(all == (all0 && dn(nl, ns[k as int].1)));
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            assert(c1 <= (lg + 1) * (e - s + 4) + 1);
            assert((lg + 1) * (ssum(p0) + 4 * k) + (lg + 1) * (e - s + 4) == (lg + 1) * (ssum(p1) + 4 * (k + 1))) by (nonlinear_arith)
                requires
                    ssum(p1) == ssum(p0) + (e - s),
            ;
            cost = cost + c1 + 1 + grow;
        }
        k += 1;
    }
    proof {
        assert(edges_ok(adj@, ns, g));
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
    }
    (adj, all, Ghost((cost + 1) as nat))
}

/// Each reference of the spans `sp` of `r` looked up in `nl`, in order: the position of its name
/// in `nl`, or `None` when `nl` does not hold it. Stages that read the same spans with the same
/// list read this instead of searching again.
pub open spec fn rs_ok(nl: &Names, r: Seq<u32>, sp: Seq<(bool, usize, usize)>, rs: Seq<Option<usize>>) -> bool {
    &&& rs.len() == sp.len()
    &&& forall|k: int|
        0 <= k < rs.len() ==> match #[trigger] rs[k] {
            Some(x) => x < nl.v@.len() && att_name(nl.u@, nl.v@[x as int]) == r.subrange(sp[k].1 as int, sp[k].2 as int),
            None => !in_list(nl.u@, nl.v@, r.subrange(sp[k].1 as int, sp[k].2 as int)),
        }
}

/// How many places `find_recent` remembers names in.
const RECENT: usize = 512;

/// The place of `find_recent` for the name `t[a0..a1]`, from its last three characters: most
/// documents' entity names differ there. A wrong place costs only a search.
#[inline(always)]
fn recent_slot(t: &[u32], a0: usize, a1: usize) -> (r: usize)
    requires
        a0 <= a1 <= t@.len(),
    ensures
        r < RECENT,
{
    let c1 = if a1 - a0 >= 1 { t[a1 - 1] } else { 0 };
    let c2 = if a1 - a0 >= 2 { t[a1 - 2] } else { 0 };
    let c3 = if a1 - a0 >= 3 { t[a1 - 3] } else { 0 };
    // By 11, two digits after a letter never share a place.
    c1.wrapping_add(c2.wrapping_mul(11)).wrapping_add(c3.wrapping_mul(121)) as usize % RECENT
}

/// `find_pos` in `nl`, looking first at the position found last for a name with the same place in
/// `recent`, when that has any: a comparison, and a step to remember what a search finds. `recent`
/// says nothing that is relied on, since the names are compared.
fn find_recent(nl: &Names, t: &[u32], a0: usize, a1: usize, recent: &mut Vec<usize>) -> (r: (Option<usize>, Ghost<nat>))
    requires
        sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        a0 <= a1 <= t@.len(),
    ensures
        match r.0 {
            Some(x) => x < nl.v@.len() && att_name(nl.u@, nl.v@[x as int]) == t@.subrange(a0 as int, a1 as int),
            None => !in_list(nl.u@, nl.v@, t@.subrange(a0 as int, a1 as int)),
        },
        r.1@ <= (clog(nl.v@.len() as nat) + 1) * (a1 - a0 + 4) + 1 + (a1 - a0 + 4),
{
    if recent.len() != RECENT {
        let (p, Ghost(c)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, a0, a1);
        return (p, Ghost(c));
    }
    let slot = recent_slot(t, a0, a1);
    let x = recent[slot];
    let ghost mut cost: nat = 0;
    if x < nl.v.len() {
        let v = nl.v[x];
        let (_, same, Ghost(c)) = cmp2(nl.u.as_slice(), v.start, v.name_end, t, a0, a1);
        proof {
            cost = c;
        }
        if same {
            proof {
                assert((clog(nl.v@.len() as nat) + 1) * (a1 - a0 + 4) >= 0) by (nonlinear_arith)
                    requires
                        a0 <= a1,
                ;
            }
            return (Some(x), Ghost(cost));
        }
    }
    let (p, Ghost(c)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, a0, a1);
    if let Some(y) = p {
        recent.set(slot, y);
    }
    (p, Ghost(cost + c + 1))
}

/// As `span_nodes`, with each reference's lookup kept (`rs_ok`): a push per reference more. With
/// `RECENT` references or more, a name looked up again is found in one comparison (`find_recent`). The
/// document element's references are looked up here once, and later stages read `rs`. With `made`,
/// the lookups were made before in the same list, and none is made here.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::single_match)]
pub fn span_nodes_rs(
    r: &[u32],
    sp: &Spans,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
    made: Option<&[Option<usize>]>,
) -> (res: (Vec<usize>, Vec<Option<usize>>, Ghost<nat>))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
        made matches Some(d) ==> rs_ok(nl, r@, sp@, d@),
    ensures
        edges_ok(res.0@, spans_view(r@, sp@), g),
        res.0@.len() <= sp@.len(),
        rs_ok(nl, r@, sp@, res.1@),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (ssum(sp@) + 4 * sp@.len()) + ssum(sp@) + 9 * sp@.len() + 1,
{
    let ghost ns = spans_view(r@, sp@);
    let glen = g.gk.len();
    let mut adj: Vec<usize> = Vec::new();
    let mut rs: Vec<Option<usize>> = Vec::new();
    let mut k: usize = 0;
    // The table is worth making only for many references, which also pay for it.
    let mut recent: Vec<usize> = if made.is_none() && sp.len() >= RECENT {
        vec![0; RECENT]
    } else {
        Vec::new()
    };
    let ghost mut cost: int = 0;
    let ghost lg = clog(nl.v@.len() as nat);
    proof {
        assert(sp@.subrange(0, 0).len() == 0);
    }
    while k < sp.len()
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            glen == g.gk@.len() == g.gnm@.len(),
            glen < usize::MAX / 2,
            ns == spans_view(r@, sp@),
            made matches Some(d) ==> rs_ok(nl, r@, sp@, d@),
            forall|k: int| 0 <= k < sp@.len() ==> (#[trigger] sp@[k]).1 <= sp@[k].2 <= r@.len(),
            k <= sp@.len(),
            forall|t: int| 0 <= t < adj@.len() ==> (#[trigger] adj@[t]) < 2 * glen && g.gk@[(adj@[t] / 2) as int] != NONE,
            forall|j: int, b: bool|
                #![trigger g.gk@[j], node(j, b)]
                0 <= j < glen && g.gk@[j] != NONE ==> (adj@.contains(node(j, b) as usize) <==> exists|q: int|
                    0 <= q < k && #[trigger] ns[q] == (b, g.gnm@[j])),
            lg == clog(nl.v@.len() as nat),
            adj@.len() <= k,
            rs@.len() == k,
            forall|q: int|
                0 <= q < k ==> match #[trigger] rs@[q] {
                    Some(x) => x < nl.v@.len() && att_name(nl.u@, nl.v@[x as int]) == r@.subrange(sp@[q].1 as int, sp@[q].2 as int),
                    None => !in_list(nl.u@, nl.v@, r@.subrange(sp@[q].1 as int, sp@[q].2 as int)),
                },
            0 <= cost <= (lg + 1) * (ssum(sp@.subrange(0, k as int)) + 4 * k) + ssum(sp@.subrange(0, k as int)) + 8 * k,
        decreases sp@.len() - k,
    {
        let (b, s, e) = sp[k];
        let ghost adj0 = adj@;
        let ghost nm = r@.subrange(s as int, e as int);
        proof {
            assert(ns[k as int] == (b, nm));
        }
        let (p, Ghost(c1)) = match made {
            Some(d) => (d[k], Ghost(0nat)),
            None => find_recent(nl, r, s, e, &mut recent),
        };
        let ghost rs0 = rs@;
        rs.push(p);
        proof {
            assert(sp@[k as int] == (b, s, e));
            assert forall|q: int|
                0 <= q < k + 1 implies match #[trigger] rs@[q] {
                    Some(x) => x < nl.v@.len() && att_name(nl.u@, nl.v@[x as int]) == r@.subrange(sp@[q].1 as int, sp@[q].2 as int),
                    None => !in_list(nl.u@, nl.v@, r@.subrange(sp@[q].1 as int, sp@[q].2 as int)),
                } by {
                if q < k {
                    assert(rs@[q] == rs0[q]);
                }
            }
        }
        // The lookup and the iteration, one more for its push, and one more when an edge is
        // appended.
        let ghost grow: int = if p is Some { 1 } else { 0 };
        match p {
            Some(x) => {
                let j = ids[x];
                proof {
                    assert(ids@[x as int] < glen);
                    assert(att_name(nl.u@, nl.v@[x as int]) == g.gnm@[j as int]);
                    assert(j < usize::MAX / 2);
                }
                let t = 2 * j + if b { 1 } else { 0 };
                proof {
                    assert(t / 2 == j);
                    assert(g.gk@[j as int] != NONE);
                }
                adj.push(t);
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if adj@.contains(node(j2, b2) as usize) {
                            let t2 = choose|t2: int| 0 <= t2 < adj@.len() && adj@[t2] == node(j2, b2) as usize;
                            if t2 < adj0.len() {
                                assert(adj0.contains(node(j2, b2) as usize));
                            } else {
                                assert(node(j2, b2) == node(j as int, b));
                                lemma_node_inj(j2, b2, j as int, b);
                                assert(ns[k as int] == (b2, g.gnm@[j2]));
                            }
                        }
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q < k {
                                let t2 = choose|t2: int| 0 <= t2 < adj0.len() && adj0[t2] == node(j2, b2) as usize;
                                assert(adj@[t2] == adj0[t2]);
                            } else {
                                assert(g.gnm@[j2] == g.gnm@[j as int]);
                                assert(j2 == j);
                                assert(adj@[adj0.len() as int] == node(j2, b2) as usize);
                            }
                        }
                    }
                }
            },
            None => {
                proof {
                    assert forall|j2: int, b2: bool|
                        #![trigger g.gk@[j2], node(j2, b2)]
                        0 <= j2 < glen && g.gk@[j2] != NONE implies (adj@.contains(node(j2, b2) as usize) <==> exists|q: int|
                            0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2])) by {
                        if exists|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]) {
                            let q = choose|q: int| 0 <= q < k + 1 && #[trigger] ns[q] == (b2, g.gnm@[j2]);
                            if q == k {
                                assert(nm == g.gnm@[j2]);
                                assert(ge_declares(pre, nm));
                                assert(in_list(nl.u@, nl.v@, nm));
                                assert(false);
                            }
                        }
                    }
                }
            },
        }
        proof {
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            assert(c1 <= (lg + 1) * (e - s + 4) + 1 + (e - s + 4));
            assert((lg + 1) * (ssum(p0) + 4 * k) + (lg + 1) * (e - s + 4) == (lg + 1) * (ssum(p1) + 4 * (k + 1))) by (nonlinear_arith)
                requires
                    ssum(p1) == ssum(p0) + (e - s),
            ;
            cost = cost + c1 + 2 + grow;
        }
        k += 1;
    }
    proof {
        assert(edges_ok(adj@, ns, g));
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
    }
    // The table's places, no more than the references.
    (adj, rs, Ghost((cost + 1 + (if made.is_none() && sp@.len() >= RECENT { RECENT as int } else { 0 })) as nat))
}

/// Every reference of the text `r`, read in an attribute value (`a`) or in content, names a declared
/// or predefined entity.
pub open spec fn refs_dn(a: bool, r: Seq<u32>, nl: &Names) -> bool {
    forall|ns: Seq<RefT>, k: int| #[trigger] rt_refs(a, r, ns) && 0 <= k < ns.len() ==> dn(nl, #[trigger] ns[k].1)
}

/// The edges of a node whose replacement text is `r`, read in an attribute value (`a`) or in
/// content: `None` when `r` is not in that context's grammar. `res.1` is `refs_dn` there. `x` is `r`
/// wrapped (`pframe::rt_one`).
#[allow(unused_variables)]
pub fn node_edges(
    r: &[u32],
    a: bool,
    x: &RtW,
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(pre): Ghost<Seq<u32>>,
) -> (res: (Option<Vec<usize>>, bool, Ghost<nat>))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        rtw_at(*x, r@),
    ensures
        match res.0 {
            None => forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r@, ns),
            Some(adj) => adj@.len() <= r@.len() && exists|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(adj@, ns, g),
        },
        res.1 == refs_dn(a, r@, nl),
        res.2@ <= (clog(nl.v@.len() as nat) + 1) * (5 * r@.len()) + 13 * r@.len() + 22,
{
    let (sp, Ghost(c0)) = refs_of(a, false, r, x);
    let sp = match sp {
        None => {
            proof {
                assert((clog(nl.v@.len() as nat) + 1) * (5 * r@.len()) >= 0) by (nonlinear_arith);
            }
            return (None, true, Ghost(c0 + 1));
        },
        Some(sp) => sp,
    };
    let ghost ns = spans_view(r@, sp@);
    proof {
        assert(rt_refs(a, r@, ns));
    }
    let (adj, all, Ghost(c1)) = span_nodes(r, &sp, nl, ids, g, Ghost(pre));
    proof {
        let lg = clog(nl.v@.len() as nat);
        let k = sp@.len();
        assert((lg + 1) * (ssum(sp@) + 4 * k) <= (lg + 1) * (5 * r@.len())) by (nonlinear_arith)
            requires
                ssum(sp@) <= r@.len(),
                k <= r@.len(),
                lg >= 0,
        ;
        assert(rt_refs(a, r@, ns) && edges_ok(adj@, ns, g));
        assert(all == refs_dn(a, r@, nl)) by {
            lemma_refs_scan();
            assert(ns.len() == sp@.len());
            if all {
                assert forall|ns2: Seq<RefT>, k: int| #[trigger] rt_refs(a, r@, ns2) && 0 <= k < ns2.len() implies dn(nl, #[trigger] ns2[k].1) by {
                    assert(ns2 == ns);
                }
            } else {
                let k = choose|k: int| 0 <= k < sp@.len() && !dn(nl, #[trigger] spans_view(r@, sp@)[k].1);
                assert(rt_refs(a, r@, ns) && 0 <= k < ns.len() && !dn(nl, ns[k].1));
            }
        }
    }
    (Some(adj), all, Ghost((c0 + c1 + 1) as nat))
}

// --- The graph ------------------------------------------------------------------------------------

/// The weight of the first `n` entries of the table of replacement texts: each text's length, and
/// one, for the entries that have one.
pub open spec fn rw(rts: Seq<Option<Vec<u32>>>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        rw(rts, n - 1) + match rts[n - 1] {
            Some(r) => r@.len() + 1,
            None => 0,
        }
    }
}

/// The number of edges of the first `n` nodes of `adj`.
pub open spec fn esum(adj: Seq<Vec<usize>>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        esum(adj, n - 1) + adj[n - 1]@.len()
    }
}

/// The edges of the first `n` nodes do not change when nodes are added after them.
pub proof fn lemma_esum_prefix(a: Seq<Vec<usize>>, b: Seq<Vec<usize>>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    ensures
        esum(a, n) == esum(b, n),
    decreases n,
{
    if n > 0 {
        lemma_esum_prefix(a, b, n - 1);
    }
}

/// The reference graph: the edges of each node, and whether its replacement text, read in its
/// context, is in that context's grammar. `rw` holds each text wrapped and read as an element, once
/// for the stages that read it as content (`pframe::rtx_ok`). `miss` lists the nodes whose text has a reference that names
/// neither a declared nor a predefined entity (`miss_ok`), which building the graph finds out.
pub struct RGraph {
    pub adj: Vec<Vec<usize>>,
    pub ok: Vec<bool>,
    pub miss: Vec<usize>,
    pub rw: Vec<RtW>,
}

/// The node of the entry `i` in the context `a` is listed in `miss` exactly when a reference of its
/// text names neither a declared nor a predefined entity.
pub open spec fn miss_node(miss: Seq<usize>, rts: Seq<Option<Vec<u32>>>, nl: &Names, i: int, a: bool) -> bool {
    miss.contains(node(i, a) as usize) == (rts[i] is Some && !refs_dn(a, rts[i]->Some_0@, nl))
}

/// The list `miss` is right for the first `n` entries of `rts`, and holds no other node.
#[verifier::opaque]
pub open spec fn miss_ok(miss: Seq<usize>, rts: Seq<Option<Vec<u32>>>, nl: &Names, n: int) -> bool {
    &&& miss.len() <= 2 * rw(rts, n)
    &&& forall|t: int| 0 <= t < miss.len() ==> (#[trigger] miss[t]) < 2 * n
    &&& forall|i: int, a: bool| 0 <= i < n ==> #[trigger] miss_node(miss, rts, nl, i, a)
}

/// One more entry: its two nodes are listed when they should be.
proof fn lemma_miss_step(m0: Seq<usize>, m1: Seq<usize>, rts: Seq<Option<Vec<u32>>>, nl: &Names, n: int, b0: bool, b1: bool)
    requires
        0 <= n < rts.len(),
        2 * n + 1 <= usize::MAX,
        miss_ok(m0, rts, nl, n),
        b0 == (rts[n] is Some && !refs_dn(false, rts[n]->Some_0@, nl)),
        b1 == (rts[n] is Some && !refs_dn(true, rts[n]->Some_0@, nl)),
        ({
            let ma = if b0 { m0.push((2 * n) as usize) } else { m0 };
            m1 == if b1 { ma.push((2 * n + 1) as usize) } else { ma }
        }),
    ensures
        miss_ok(m1, rts, nl, n + 1),
{
    hide(refs_dn);
    reveal(miss_ok);
    let ma = if b0 { m0.push((2 * n) as usize) } else { m0 };
    assert forall|v: usize| #[trigger] m1.contains(v) == (m0.contains(v) || (b0 && v == 2 * n) || (b1 && v == 2 * n + 1)) by {
        if m0.contains(v) {
            let t = choose|t: int| 0 <= t < m0.len() && m0[t] == v;
            assert(m1[t] == v);
        }
        if b0 && v == 2 * n {
            assert(m1[m0.len() as int] == v);
        }
        if b1 && v == 2 * n + 1 {
            assert(m1[ma.len() as int] == v);
        }
    }
    assert forall|i: int, a: bool| 0 <= i < n + 1 implies #[trigger] miss_node(m1, rts, nl, i, a) by {
        assert(0 <= node(i, a) <= 2 * n + 1);
        if i < n {
            assert(miss_node(m0, rts, nl, i, a));
            assert(node(i, a) < 2 * n);
        } else {
            assert(!m0.contains(node(i, a) as usize));
        }
    }
}

/// Node `v` of the graph is right for the table of replacement texts `rts`: no replacement text, no
/// edges; one in its context's grammar, the edges of its references; one not in it, no edges.
pub open spec fn node_ok(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, i: int, a: bool) -> bool {
    let v = node(i, a);
    match rts[i] {
        None => gr.adj@[v]@.len() == 0 && gr.ok@[v],
        Some(r) => if gr.ok@[v] {
            exists|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g)
        } else {
            gr.adj@[v]@.len() == 0 && forall|ns: Seq<RefT>| !#[trigger] rt_refs(a, r@, ns)
        },
    }
}

/// The graph is right for `rts`, its first `n` entries done.
pub open spec fn graph_at(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, n: int) -> bool {
    &&& gr.adj@.len() == 2 * n
    &&& gr.ok@.len() == 2 * n
    &&& forall|i: int, a: bool| 0 <= i < n ==> #[trigger] node_ok(gr, rts, g, i, a)
}

/// The reference graph of the replacement texts `rts`, entry by entry: at most
/// `(10 * clog(|names|) + 1000) * rw(rts) + 6 * |rts| + 2` steps: per entry, the iteration and
/// its five pushes, its replacement text wrapped and read as an element, and the two readings of its replacement text, with a push for each listed node.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn build_graph(rts: &[Option<Vec<u32>>], nl: &Names, ids: &[usize], g: &GeTab, Ghost(pre): Ghost<Seq<u32>>) -> (res: (
    RGraph,
    Ghost<nat>,
))
    requires
        tab_ok(g, pre),
        names_ok(nl, ids@, g, pre),
        g.gnm@.len() < usize::MAX / 2,
        rts@.len() == g.gnm@.len(),
    ensures
        graph_at(&res.0, rts@, g, rts@.len() as int),
        miss_ok(res.0.miss@, rts@, nl, rts@.len() as int),
        rtx_ok(res.0.rw@, rts@),
        esum(res.0.adj@, res.0.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        res.1@ <= (10 * clog(nl.v@.len() as nat) + 1000) * rw(rts@, rts@.len() as int) + 6 * rts@.len() + 2,
{
    let n = rts.len();
    let mut gr = RGraph { adj: Vec::new(), ok: Vec::new(), miss: Vec::new(), rw: Vec::new() };
    proof {
        assert(miss_ok(gr.miss@, rts@, nl, 0)) by {
            reveal(miss_ok);
        }
        assert(rtx_ok(gr.rw@, rts@.subrange(0, 0))) by {
            reveal(rtx_ok);
        }
    }
    let ghost lg = clog(nl.v@.len() as nat);
    let ghost mut cost: int = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            tab_ok(g, pre),
            names_ok(nl, ids@, g, pre),
            g.gnm@.len() < usize::MAX / 2,
            n == rts@.len() == g.gnm@.len(),
            lg == clog(nl.v@.len() as nat),
            i <= n,
            graph_at(&gr, rts@, g, i as int),
            miss_ok(gr.miss@, rts@, nl, i as int),
            rtx_ok(gr.rw@, rts@.subrange(0, i as int)),
            esum(gr.adj@, 2 * i) <= 2 * rw(rts@, i as int),
            0 <= cost <= (10 * lg + 1000) * rw(rts@, i as int) + 6 * i,
        decreases n - i,
    {
        let ghost gr0 = gr;
        let ghost w0 = rw(rts@, i as int);
        match &rts[i] {
            None => {
                gr.adj.push(Vec::new());
                gr.ok.push(true);
                gr.adj.push(Vec::new());
                gr.ok.push(true);
                let x = RtW { w: Vec::new(), evs: Vec::new(), atts: Vec::new(), ok: false };
                proof {
                    lemma_rtx_push(gr.rw@, x, rts@, i as int);
                }
                gr.rw.push(x);
                proof {
                    assert(rw(rts@, i + 1) == w0);
                    cost = cost + 6;
                }
            },
            Some(r) => {
                let (x, Ghost(cx)) = rt_one(r.as_slice());
                let (e0, d0, Ghost(c0)) = node_edges(r.as_slice(), false, &x, nl, ids, g, Ghost(pre));
                let (e1, d1, Ghost(c1)) = node_edges(r.as_slice(), true, &x, nl, ids, g, Ghost(pre));
                proof {
                    lemma_rtx_push(gr.rw@, x, rts@, i as int);
                }
                gr.rw.push(x);
                if !d0 {
                    gr.miss.push(2 * i);
                }
                if !d1 {
                    gr.miss.push(2 * i + 1);
                }
                match e0 {
                    Some(adj) => {
                        gr.adj.push(adj);
                        gr.ok.push(true);
                    },
                    None => {
                        gr.adj.push(Vec::new());
                        gr.ok.push(false);
                    },
                }
                match e1 {
                    Some(adj) => {
                        gr.adj.push(adj);
                        gr.ok.push(true);
                    },
                    None => {
                        gr.adj.push(Vec::new());
                        gr.ok.push(false);
                    },
                }
                proof {
                    let l = r@.len();
                    assert(rw(rts@, i + 1) == w0 + l + 1);
                    // The wrapped text, the two readings and the pushes onto `miss`.
                    assert(cx + c0 + c1 + 2 <= (10 * lg + 1000) * (l + 1)) by (nonlinear_arith)
                        requires
                            cx <= 42 * l + 360,
                            c0 <= (lg + 1) * (5 * l) + 13 * l + 22,
                            c1 <= (lg + 1) * (5 * l) + 13 * l + 22,
                            lg >= 0,
                            l >= 0,
                    ;
                    assert((10 * lg + 1000) * w0 + (10 * lg + 1000) * (l + 1) == (10 * lg + 1000) * (w0 + l + 1)) by (nonlinear_arith);
                    cost = cost + cx + c0 + c1 + 8;
                }
            },
        }
        proof {
            lemma_miss_step(
                gr0.miss@,
                gr.miss@,
                rts@,
                nl,
                i as int,
                rts@[i as int] is Some && !refs_dn(false, rts@[i as int]->Some_0@, nl),
                rts@[i as int] is Some && !refs_dn(true, rts@[i as int]->Some_0@, nl),
            );
            lemma_esum_prefix(gr0.adj@, gr.adj@, 2 * i);
            assert(esum(gr.adj@, 2 * i + 1) == esum(gr.adj@, 2 * i) + gr.adj@[2 * i]@.len());
            assert(esum(gr.adj@, 2 * i + 2) == esum(gr0.adj@, 2 * i) + gr.adj@[2 * i]@.len() + gr.adj@[2 * i + 1]@.len());
            assert forall|i2: int, a: bool| 0 <= i2 < i + 1 implies #[trigger] node_ok(&gr, rts@, g, i2, a) by {
                if i2 < i {
                    assert(node_ok(&gr0, rts@, g, i2, a));
                    assert(node(i2, a) < 2 * i);
                    assert(gr.adj@[node(i2, a)] == gr0.adj@[node(i2, a)]);
                    assert(gr.ok@[node(i2, a)] == gr0.ok@[node(i2, a)]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(rts@.subrange(0, n as int) =~= rts@);
    }
    (gr, Ghost((cost + 2) as nat))
}

// --- The graph is the spec's ---------------------------------------------------------------------------

/// A replacement text has at most one trace of references in a context.
pub proof fn lemma_refs_unique(a: bool, r: Seq<u32>, ns1: Seq<RefT>, ns2: Seq<RefT>)
    requires
        rt_refs(a, r, ns1),
        rt_refs(a, r, ns2),
    ensures
        ns1 == ns2,
{
    lemma_refs_scan();
}

/// In the DTD as read `o`, an entry's replacement text is the one `rt_of` gives.
pub proof fn lemma_rt_of(rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, i: int, r: Seq<u32>)
    requires
        atoms_ok(o, bs),
        rts.len() == g.gnm@.len(),
        0 <= i < g.gnm@.len(),
        rt_ok(rts, g, o, i),
    ensures
        rt_of(o, g.gnm@[i], r) == (rts[i] is Some && rts[i]->Some_0@ == r),
{
    crate::gebinds::lemma_ge_bridge(o, bs, g.gnm@[i], rt_def(r));
    assert(rt_def(r) == (|t: Seq<u32>| replacement_text(t, r)));
}

/// **The graph's edges are the spec's** (`expansion::ref_edge`) between bound entities of the DTD
/// as read `o`.
pub proof fn lemma_graph_edge(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    i: int,
    a: bool,
    j: int,
    b: bool,
)
    requires
        atoms_ok(o, bs),
        tab_ok(g, o),
        rts.len() == g.gnm@.len(),
        graph_at(gr, rts, g, rts.len() as int),
        forall|i2: int| 0 <= i2 < rts.len() ==> #[trigger] rt_ok(rts, g, o, i2),
        0 <= i < rts.len(),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
    ensures
        gr.adj@[node(i, a)]@.contains(node(j, b) as usize) == ref_edge(o, a, g.gnm@[i], b, g.gnm@[j]),
{
    let v = node(i, a);
    assert(node_ok(gr, rts, g, i, a));
    assert(rt_ok(rts, g, o, i));
    if gr.adj@[v]@.contains(node(j, b) as usize) {
        let r = rts[i]->Some_0;
        assert(rts[i] is Some);
        assert(gr.ok@[v]);
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g);
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (b, g.gnm@[j]);
        lemma_rt_of(rts, g, o, bs, i, r@);
        assert(rt_of(o, g.gnm@[i], r@) && rt_refs(a, r@, ns) && 0 <= k < ns.len() && ns[k] == (b, g.gnm@[j]));
    }
    if ref_edge(o, a, g.gnm@[i], b, g.gnm@[j]) {
        let (r2, ns2, k) = choose|r2: Seq<u32>, ns2: Seq<RefT>, k: int|
            rt_of(o, g.gnm@[i], r2) && #[trigger] rt_refs(a, r2, ns2) && 0 <= k < ns2.len() && #[trigger] ns2[k] == (b, g.gnm@[j]);
        lemma_rt_of(rts, g, o, bs, i, r2);
        let r = rts[i]->Some_0;
        assert(r@ == r2);
        assert(gr.ok@[v]);
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, r@, ns) && edges_ok(gr.adj@[v]@, ns, g);
        lemma_refs_unique(a, r2, ns, ns2);
        assert(ns[k] == (b, g.gnm@[j]));
    }
}

/// Each node is its entry's, in its context.
pub proof fn lemma_node_of(v: int)
    requires
        v >= 0,
    ensures
        node(v / 2, v % 2 == 1) == v,
{
}

/// A reference from an entity reads its replacement text, so the DTD as read declares it.
pub proof fn lemma_edge_declared(o: Seq<u32>, bs: Seq<int>, a: bool, n: Seq<u32>, b: bool, m: Seq<u32>)
    requires
        atoms_ok(o, bs),
        ref_edge(o, a, n, b, m),
    ensures
        ge_declares(o, n),
{
    let r = choose|r: Seq<u32>, ns: Seq<RefT>, k: int|
        rt_of(o, n, r) && #[trigger] rt_refs(a, r, ns) && 0 <= k < ns.len() && #[trigger] ns[k] == (b, m);
    let r = r.0;
    crate::gebinds::lemma_ge_bridge(o, bs, n, rt_def(r));
    assert(rt_def(r) == (|t: Seq<u32>| replacement_text(t, r)));
}

/// The hypotheses of the path lemmas.
pub open spec fn path_ctx(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>) -> bool {
    &&& atoms_ok(o, bs)
    &&& tab_ok(g, o)
    &&& rts.len() == g.gnm@.len()
    &&& g.gnm@.len() < usize::MAX / 2
    &&& graph_at(gr, rts, g, rts.len() as int)
    &&& rtx_ok(gr.rw@, rts)
    &&& forall|i2: int| 0 <= i2 < rts.len() ==> #[trigger] rt_ok(rts, g, o, i2)
}

/// A path of the spec's is one of the graph's.
#[verifier::spinoff_prover]
pub proof fn lemma_path_fwd(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    i: int,
    a: bool,
    j: int,
    b: bool,
    k: nat,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        0 <= i < rts.len(),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
        ref_path(o, a, g.gnm@[i], b, g.gnm@[j], k),
    ensures
        ipath(gr.adj@, node(i, a), node(j, b), k as int),
    decreases k,
{
    hide(ref_edge);
    hide(graph_at);
    hide(rt_ok);
    let adj = gr.adj@;
    let u = node(i, a);
    if k <= 1 {
        lemma_graph_edge(gr, rts, g, o, bs, i, a, j, b);
        let t = choose|t: int| 0 <= t < adj[u]@.len() && adj[u]@[t] == node(j, b) as usize;
        assert(u < adj.len()) by {
            reveal(graph_at);
        }
        assert(0 <= node(j, b) < 2 * g.gnm@.len());
        assert(adj[u]@[t] as int == node(j, b));
        assert(edge(adj, u, node(j, b)));
    } else {
        let k1 = (k - 1) as nat;
        let (a2, n2) = choose|a2: bool, n2: Seq<u32>| ref_edge(o, a, g.gnm@[i], a2, n2) && ref_path(o, a2, n2, b, g.gnm@[j], k1);
        if k1 <= 1 {
            lemma_edge_declared(o, bs, a2, n2, b, g.gnm@[j]);
        } else {
            let (a3, n3) = choose|a3: bool, n3: Seq<u32>| ref_edge(o, a2, n2, a3, n3) && ref_path(o, a3, n3, b, g.gnm@[j], (k1 - 1) as nat);
            lemma_edge_declared(o, bs, a2, n2, a3, n3);
        }
        let j2 = choose|j2: int| 0 <= j2 < g.gnm@.len() && g.gnm@[j2] == n2;
        assert(g.gk@[j2] != NONE);
        lemma_path_fwd(gr, rts, g, o, bs, j2, a2, j, b, k1);
        lemma_graph_edge(gr, rts, g, o, bs, i, a, j2, a2);
        let w = node(j2, a2);
        let t = choose|t: int| 0 <= t < adj[u]@.len() && adj[u]@[t] == w as usize;
        assert(u < adj.len()) by {
            reveal(graph_at);
        }
        assert(0 <= w < 2 * g.gnm@.len());
        assert(adj[u]@[t] as int == w);
        assert(edge(adj, u, w));
    }
}

/// A path of the graph's is one of the spec's.
#[verifier::spinoff_prover]
pub proof fn lemma_path_back(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    i: int,
    a: bool,
    j: int,
    b: bool,
    k: nat,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        0 <= i < rts.len(),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
        ipath(gr.adj@, node(i, a), node(j, b), k as int),
    ensures
        ref_path(o, a, g.gnm@[i], b, g.gnm@[j], k),
    decreases k,
{
    hide(ref_edge);
    hide(rt_ok);
    let adj = gr.adj@;
    let u = node(i, a);
    if k <= 1 {
        lemma_graph_edge(gr, rts, g, o, bs, i, a, j, b);
        let t = choose|t: int| 0 <= t < adj[u]@.len() && #[trigger] adj[u]@[t] as int == node(j, b);
        assert(adj[u]@[t] == node(j, b) as usize);
    } else {
        let k1 = (k - 1) as nat;
        let w = choose|w: int| #[trigger] edge(adj, u, w) && ipath(adj, w, node(j, b), k - 1);
        let t = choose|t: int| 0 <= t < adj[u]@.len() && #[trigger] adj[u]@[t] as int == w;
        assert(node_ok(gr, rts, g, i, a));
        assert(rts[i] is Some && gr.ok@[u]);
        let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(a, rts[i]->Some_0@, ns) && edges_ok(gr.adj@[u]@, ns, g);
        assert(w < 2 * g.gnm@.len() && g.gk@[w / 2] != NONE);
        let j2 = w / 2;
        let a2 = w % 2 == 1;
        lemma_node_of(w);
        lemma_path_back(gr, rts, g, o, bs, j2, a2, j, b, k1);
        lemma_graph_edge(gr, rts, g, o, bs, i, a, j2, a2);
        assert(adj[u]@.contains(node(j2, a2) as usize));
        assert(ref_edge(o, a, g.gnm@[i], a2, g.gnm@[j2]));
    }
}

/// **The graph's paths are the spec's** (`expansion::ref_path`) between bound entities of the DTD
/// as read `o`, of every length.
pub proof fn lemma_graph_path(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    i: int,
    a: bool,
    j: int,
    b: bool,
    k: nat,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        0 <= i < rts.len(),
        0 <= j < rts.len(),
        g.gk@[j] != NONE,
    ensures
        ref_path(o, a, g.gnm@[i], b, g.gnm@[j], k) == ipath(gr.adj@, node(i, a), node(j, b), k as int),
{
    if ref_path(o, a, g.gnm@[i], b, g.gnm@[j], k) {
        lemma_path_fwd(gr, rts, g, o, bs, i, a, j, b, k);
    }
    if ipath(gr.adj@, node(i, a), node(j, b), k as int) {
        lemma_path_back(gr, rts, g, o, bs, i, a, j, b, k);
    }
}

} // verus!
