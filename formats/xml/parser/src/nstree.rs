//! The tree side of the two namespace name rules (decision 0018, step 6): `namespaces::tree_qnames`
//! and `namespaces::tree_pi_targets`, without expanding. The tree's start tags and PIs are the own
//! ones of the document element and of every replacement text it reaches in content
//! (`interp::treeitems`, `interp::itemreach`); each is read once, from its events (`ownitems`).

#[cfg(verus_only)]
use crate::element::tiles;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::nametrace::{ev_seg, lemma_rt_names};
use crate::ownitems::own_walk;
#[cfg(verus_only)]
use crate::ownitems::{dflt_q, pi_ok_f, tag_qn_f, tag_qs_f};
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::{rtw_at, rtx_ok};
#[cfg(verus_only)]
use crate::rgraph::{lemma_rt_of, node, rw};
#[cfg(verus_only)]
use crate::rtrefs::wrap;
#[cfg(verus_only)]
use pruvo_xml_spec::defaults::{ref_tags, tag_element_t, tag_element_t_at, tags_at};
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_content, p_element};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::rt_of;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{doc_split_raw, element_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::{
    content_reach, cr, lemma_element_nref, lemma_nt_cl, lemma_reach_closed, nref,
};
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::tracerel::{g_at, g_content, g_tags, lemma_g_tags_at};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{
    all_of, g_names, gk, is_nm, lemma_fam_tags, lemma_items_closed, nt_ok, rt_names,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::{
    is_names_content, lemma_names_content_unique, names_of_content, own_all,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{ns_p_qname, tree_qnames};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{doc_standalone, dtd_text};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawElement;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::doc_tree;
use vstd::prelude::*;

verus! {

/// With the defaults' names `QName`s, the own start tags of `r`'s names trace have `tag_qnames`
/// exactly when they have `tag_qn`.
pub open spec fn qs_eq(r: Seq<u32>) -> bool {
    forall|sa: bool, x0: Seq<u32>| #[trigger] dflt_q(sa, x0) ==> own_all(true, tag_qs_f(sa, x0), names_of_content(r)) == own_all(
        true,
        tag_qn_f(),
        names_of_content(r),
    )
}

/// The names trace of a replacement text is what the events of it wrapped contribute.
pub proof fn lemma_names_of_wrap(r: Seq<u32>, evs: Seq<crate::element::Event>)
    requires
        tiles(wrap(r), evs, 0, wrap(r).len() as int),
        p_element()(wrap(r)),
    ensures
        is_names_content(r, names_of_content(r)),
        names_of_content(r) == ev_seg(wrap(r), evs, 1, evs.len() as int),
{
    lemma_rt_names(r, evs);
    let u = ev_seg(wrap(r), evs, 1, evs.len() as int);
    let d = evs.len() as nat;
    assert(is_names_content(r, u));
    let u2 = names_of_content(r);
    let d2 = choose|d2: nat| #[trigger] pruvo_xml_spec::interp::tracerel::g_content(
        pruvo_xml_spec::interp::treeitems::g_names(),
        pruvo_xml_spec::interp::tracerel::g_at(pruvo_xml_spec::interp::treeitems::g_names(), d2),
    )(r, u2);
    lemma_names_content_unique(d, d2, r, u, u2);
}

/// **The own start tags and PIs of a replacement text read in content**: whether every start tag's
/// names are `QName`s and every PI's target an `NCName`, over its names trace. `x` is the text
/// wrapped in `<a>` and `</a>` with its events (`pframe::rt_one`): `own_walk` after the first. At most `50 * r.len() + 400`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn content_own(Ghost(r): Ghost<Seq<u32>>, x: &RtW) -> (res: (bool, bool, Ghost<nat>))
    requires
        rtw_at(*x, r),
    ensures
        p_content()(r) ==> is_names_content(r, names_of_content(r)),
        p_content()(r) ==> res.0 == own_all(true, tag_qn_f(), names_of_content(r)),
        p_content()(r) ==> res.1 == own_all(false, pi_ok_f(), names_of_content(r)),
        p_content()(r) ==> qs_eq(r),
        res.2@ <= 50 * r.len() + 400,
{
    let (w, evs, atts, ok) = (&x.w, &x.evs, &x.atts, x.ok);
    proof {
        crate::rtrefs::lemma_wrap(r);
    }
    if !ok {
        return (false, false, Ghost(1));
    }
    let ghost len = w@.len();
    proof {
        lemma_rt_names(r, evs@);
    }
    let (tq, tp, Ghost(c2)) = own_walk(w.as_slice(), evs.as_slice(), atts.as_slice(), 1, Ghost(0), Ghost(len as int));
    proof {
        lemma_names_of_wrap(r, evs@);
        assert forall|sa: bool, x0: Seq<u32>| #[trigger] dflt_q(sa, x0) implies own_all(true, tag_qs_f(sa, x0), names_of_content(r)) == own_all(
            true,
            tag_qn_f(),
            names_of_content(r),
        ) by {
            crate::ownitems::lemma_qs_seg(sa, x0, w@, evs@, atts@, 0, len as int, 1, evs@.len() as int);
        }
    }
    (tq, tp, Ghost(c2 + 1))
}

// --- Every replacement text reached in content -------------------------------------------------------

/// The replacement text of `n` over `o`, if any, has its own items fine.
pub open spec fn own_at(k: bool, p: spec_fn(Seq<u32>) -> bool, o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> own_all(k, p, names_of_content(r))
}

/// The replacement text of `n` over `o`, if any, has a names trace.
pub open spec fn has_nt(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> is_names_content(r, names_of_content(r)) && qs_eq(r)
}

/// The own items at the entries marked in content (`marks`): `res.0` for start tags, `res.1` for
/// PIs. Per entry, its mark and, when marked with a replacement text, that text's check
/// (`content_own`). At most `60 * rw(rts) + 410 * |rts| + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
// `g`, `o` and `bs` are read only by the proof; normal builds erase it.
#[allow(unused_variables, clippy::single_match)]
pub fn own_checks(rts: &[Option<Vec<u32>>], tx: &[RtW], marks: &[bool], g: &GeTab, Ghost(o): Ghost<Seq<u32>>, Ghost(bs): Ghost<Seq<int>>) -> (res: (
    bool,
    bool,
    Ghost<nat>,
))
    requires
        atoms_ok(o, bs),
        rts@.len() == g.gnm@.len(),
        rtx_ok(tx@, rts@),
        forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
        marks@.len() == 2 * rts@.len(),
        forall|j: int|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] && rts@[j] is Some ==> p_content()(rts@[j]->Some_0@),
    ensures
        res.0 == forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j]),
        res.1 == forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j]),
        forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> has_nt(o, g.gnm@[j]),
        res.2@ <= 60 * rw(rts@, rts@.len() as int) + 410 * rts@.len() + 2,
{
    let n = rts.len();
    let ml = marks.len();
    let mut tq = true;
    let mut tp = true;
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    while j < n
        invariant
            ml == marks@.len(),
            atoms_ok(o, bs),
            n == rts@.len() == g.gnm@.len(),
            rtx_ok(tx@, rts@),
            forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
            marks@.len() == 2 * n,
            forall|j2: int|
                0 <= j2 < rts@.len() && #[trigger] marks@[node(j2, false)] && rts@[j2] is Some ==> p_content()(rts@[j2]->Some_0@),
            j <= n,
            tq == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j2]),
            tp == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j2]),
            forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> has_nt(o, g.gnm@[j2]),
            0 <= cost <= 60 * rw(rts@, j as int) + 410 * j,
        decreases n - j,
    {
        proof {
            crate::rtchecks::lemma_rw_step(rts@, j as int);
            crate::dfltall::lemma_rw_nonneg(rts@, j as int);
            assert(node(j as int, false) == 2 * j);
        }
        let ghost tq0 = tq;
        let ghost tp0 = tp;
        let ghost nm = g.gnm@[j as int];
        if marks[j + j] {
            match &rts[j] {
                Some(r) => {
                    proof {
                        assert(rts@[j as int] is Some && rts@[j as int]->Some_0@ == r@);
                        assert(marks@[node(j as int, false)]);
                        assert(p_content()(r@));
                        crate::pframe::lemma_rtx(tx@, rts@, j as int);
                    }
                    let (a, b, Ghost(c)) = content_own(Ghost(r@), &tx[j]);
                    proof {
                        assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) == (r2 == r@) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        assert(rt_of(o, nm, r@));
                        assert(a == own_at(true, tag_qn_f(), o, nm)) by {
                            if a {
                                assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies own_all(true, tag_qn_f(), names_of_content(r2)) by {
                                    assert(r2 == r@);
                                }
                            }
                        }
                        assert(b == own_at(false, pi_ok_f(), o, nm)) by {
                            if b {
                                assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies own_all(false, pi_ok_f(), names_of_content(r2)) by {
                                    assert(r2 == r@);
                                }
                            }
                        }
                        assert(has_nt(o, nm)) by {
                            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, nm, r2) implies is_names_content(r2, names_of_content(r2)) && qs_eq(r2) by {
                                assert(r2 == r@);
                            }
                        }
                        cost = cost + c + 3;
                    }
                    tq = tq && a;
                    tp = tp && b;
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !#[trigger] rt_of(o, nm, r2) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        cost = cost + 3;
                    }
                },
            }
        } else {
            proof {
                cost = cost + 3;
            }
        }
        proof {
            assert(tq == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j2])) by {
                if tq0 && !tq {
                    assert(marks@[node(j as int, false)]);
                }
                if !tq0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !own_at(true, tag_qn_f(), o, g.gnm@[j2]);
                }
            }
            assert(tp == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j2])) by {
                if tp0 && !tp {
                    assert(marks@[node(j as int, false)]);
                }
                if !tp0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !own_at(false, pi_ok_f(), o, g.gnm@[j2]);
                }
            }
        }
        j += 1;
    }
    (tq, tp, Ghost((cost + 2) as nat))
}

// --- The tree's names ------------------------------------------------------------------------------------

/// The entities reached in content from the document element's references have names traces, and
/// the names traces the spec reads (`treeitems::rt_names`) are theirs.
pub proof fn lemma_nt(o: Seq<u32>, ns: Seq<RefT>)
    requires
        forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> has_nt(o, n),
    ensures
        nt_ok(o, rt_names(o), cr(o, ns)),
{
    assert forall|n: Seq<u32>, r: Seq<u32>| cr(o, ns)(n) && #[trigger] rt_of(o, n, r) implies exists|d: nat|
        #[trigger] g_content(g_names(), g_at(g_names(), d))(r, rt_names(o)(n)) by {
        let r2 = choose|r2: Seq<u32>| #[trigger] rt_of(o, n, r2);
        pruvo_xml_spec::interp::entities::lemma_rt_of_unique(o, n, r, r2);
        assert(has_nt(o, n));
        assert(rt_names(o)(n) == names_of_content(r2));
        assert(is_names_content(r, names_of_content(r)));
        let d = choose|d: nat| #[trigger] g_content(g_names(), g_at(g_names(), d))(r, names_of_content(r));
        assert(g_content(g_names(), g_at(g_names(), d))(r, rt_names(o)(n)));
    }
    lemma_nt_cl(o, rt_names(o), ns);
}

/// The names of the document element's names trace are reached in content.
proof fn lemma_names_reached(o: Seq<u32>, ns: Seq<RefT>, u: Seq<Seq<u32>>)
    requires
        nref()(ns, u),
    ensures
        forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) ==> cr(o, ns)(u[q]),
{
    assert forall|q: int| 0 <= q < u.len() && is_nm(#[trigger] u[q]) implies cr(o, ns)(u[q]) by {
        let k = choose|k: int| 0 <= k < ns.len() && #[trigger] ns[k] == (false, u[q]);
        assert(content_reach(o, ns, u[q]));
    }
}

/// **`NS-P-7-QNAME` on the tree, from its parts**: the tree of the document has `QName`s exactly
/// when the start tags of its document element, from its events, and those of every replacement
/// text it reaches in content have, given that the DTD's names are `QName`s.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_tree_qnames_own(
    s: Seq<u32>,
    e: RawElement,
    x0: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    atts: Seq<crate::atts::Att>,
    ns: Seq<RefT>,
)
    requires
        doc_tree(s, e),
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        0 <= i <= j <= le_norm(s).len(),
        tiles(le_norm(s), evs, i, j),
        crate::element::tags_atts(le_norm(s), evs, atts),
        element_refs()(le_norm(s).subrange(i, j), ns),
        pruvo_xml_spec::dtd::wfc_pes_in_internal_subset()(x0),
        pruvo_xml_spec::nsnames::decls_n(ns_p_qname(), p_name_grammar())(dtd_text(le_norm(s), x0)),
        forall|n: Seq<u32>| #[trigger] content_reach(dtd_text(le_norm(s), x0), ns, n) ==> has_nt(dtd_text(le_norm(s), x0), n),
    ensures
        tree_qnames(e) == (own_all(true, tag_qn_f(), ev_seg(le_norm(s), evs, 0, evs.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(dtd_text(le_norm(s), x0), ns, n) ==> own_at(true, tag_qn_f(), dtd_text(le_norm(s), x0), n)),
{
    let t = le_norm(s);
    let o = dtd_text(t, x0);
    let sa = doc_standalone(t);
    let w = t.subrange(i, j);
    // The defaults have `QName`s.
    assert forall|n: Seq<u32>, a: Seq<u32>| #[trigger] pruvo_xml_spec::defaults::has_default(sa, x0, n, a) implies ns_p_qname()(a) by {
        crate::attnames::lemma_defaults_qnames(t, x0, n, a);
    }
    assert(dflt_q(sa, x0));
    let p = tag_qs_f(sa, x0);
    // A reading of the start tags.
    pruvo_xml_spec::interp::treetags::lemma_tree_tags(s, e);
    let (x1, i1, j1, f, ts) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>|
        #![trigger doc_split_raw(t, x1, i1, j1), tags_at(dtd_text(t, x1), f), ts.len()]
        doc_split_raw(t, x1, i1, j1) && tag_element_t(ref_tags(tags_at(dtd_text(t, x1), f)))(t.subrange(i1, j1), ts);
    let ec = ref_tags(tags_at(dtd_text(t, x1), f));
    let d1 = choose|d: nat| #[trigger] tag_element_t_at(ec, d)(t.subrange(i1, j1), ts);
    pruvo_xml_spec::interp::treetags::lemma_tl_tag_at(ec, d1);
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    pruvo_xml_spec::interp::treenames::lemma_tree_qnames_tags(s, e, x0, i, j, f, ts);
    assert(tree_qnames(e) == all_of(p, ts));
    // The reading, as a grammar of the framework; the names trace of the element.
    let fam = |f: nat| tags_at(o, f);
    lemma_fam_tags(o);
    assert(fam(f) == tags_at(o, f));
    lemma_g_tags_at(ec, d1);
    assert(gk(true, fam(f)) == g_tags(ec));
    crate::nametrace::lemma_events_names(t, i, j, evs);
    let u = ev_seg(t, evs, 0, evs.len() as int);
    let d2 = (evs.len() + 1) as nat;
    // Entity by entity.
    lemma_nt(o, ns);
    lemma_element_nref(w, ns, d2, u);
    lemma_names_reached(o, ns, u);
    lemma_items_closed(true, p, o, fam, rt_names(o), cr(o, ns), f, d1, d2, w, ts, u);
    lemma_reach_closed(true, p, o, rt_names(o), ns, u);
    crate::ownitems::lemma_qs_seg(sa, x0, t, evs, atts, i, j, 0, evs.len() as int);
    assert forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) implies ((exists|r: Seq<u32>| rt_of(o, n, r)) ==> own_all(true, p, rt_names(o)(n)))
        == own_at(true, tag_qn_f(), o, n) by {
        if exists|r: Seq<u32>| rt_of(o, n, r) {
            let r = choose|r: Seq<u32>| #[trigger] rt_of(o, n, r);
            assert(rt_names(o)(n) == names_of_content(r));
            assert(has_nt(o, n));
            assert(qs_eq(r));
            assert(own_all(true, p, names_of_content(r)) == own_all(true, tag_qn_f(), names_of_content(r)));
            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, n, r2) implies r2 == r by {
                pruvo_xml_spec::interp::entities::lemma_rt_of_unique(o, n, r, r2);
            }
        }
    }
}

/// **`NS-P-4-NCNAME` on the tree's PIs, from its parts**: the tree of the document has its PI
/// targets `NCName`s exactly when the PIs of its document element, from its events, and those of
/// every replacement text it reaches in content have.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_tree_pis_own(
    s: Seq<u32>,
    e: RawElement,
    x0: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    ns: Seq<RefT>,
)
    requires
        doc_tree(s, e),
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        0 <= i <= j <= le_norm(s).len(),
        tiles(le_norm(s), evs, i, j),
        element_refs()(le_norm(s).subrange(i, j), ns),
        forall|n: Seq<u32>| #[trigger] content_reach(dtd_text(le_norm(s), x0), ns, n) ==> has_nt(dtd_text(le_norm(s), x0), n),
    ensures
        pruvo_xml_spec::namespaces::tree_pi_targets(e) == (own_all(false, pi_ok_f(), ev_seg(le_norm(s), evs, 0, evs.len() as int))
            && forall|n: Seq<u32>| #[trigger] content_reach(dtd_text(le_norm(s), x0), ns, n) ==> own_at(false, pi_ok_f(), dtd_text(le_norm(s), x0), n)),
{
    use pruvo_xml_spec::interp::treepis::{pis_read, pis_at, ref_pis, pi_element_at, pis_ok};
    let t = le_norm(s);
    let o = dtd_text(t, x0);
    let w = t.subrange(i, j);
    let p = pi_ok_f();
    // A reading of the PIs.
    pruvo_xml_spec::interp::treepis::lemma_tree_pis(s, e);
    let (x1, i1, j1, f, ps) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ps: Seq<Seq<u32>>| #[trigger] pis_read(t, x1, i1, j1, f, ps);
    assert(pruvo_xml_spec::namespaces::tree_pi_targets(e) == pis_ok(ps));
    reveal(pis_read);
    let ec = ref_pis(pis_at(dtd_text(t, x1), f));
    let d1 = choose|d: nat| #[trigger] pi_element_at(ec, d)(t.subrange(i1, j1), ps);
    pruvo_xml_spec::interp::treepis::lemma_tl_pi_at(ec, d1);
    pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    assert(pis_ok(ps) == all_of(p, ps));
    // The reading, as a grammar of the framework; the names trace of the element.
    let fam = |f: nat| pis_at(o, f);
    pruvo_xml_spec::interp::treeitems::lemma_fam_pis(o);
    assert(fam(f) == pis_at(o, f));
    pruvo_xml_spec::interp::tracerel::lemma_g_pis_at(ec, d1);
    assert(gk(false, fam(f)) == pruvo_xml_spec::interp::tracerel::g_pis(ec));
    crate::nametrace::lemma_events_names(t, i, j, evs);
    let u = ev_seg(t, evs, 0, evs.len() as int);
    let d2 = (evs.len() + 1) as nat;
    // Entity by entity.
    lemma_nt(o, ns);
    lemma_element_nref(w, ns, d2, u);
    lemma_names_reached(o, ns, u);
    lemma_items_closed(false, p, o, fam, rt_names(o), cr(o, ns), f, d1, d2, w, ps, u);
    lemma_reach_closed(false, p, o, rt_names(o), ns, u);
    assert forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) implies ((exists|r: Seq<u32>| rt_of(o, n, r)) ==> own_all(false, p, rt_names(o)(n)))
        == own_at(false, p, o, n) by {
        if exists|r: Seq<u32>| rt_of(o, n, r) {
            let r = choose|r: Seq<u32>| #[trigger] rt_of(o, n, r);
            assert(rt_names(o)(n) == names_of_content(r));
            assert forall|r2: Seq<u32>| #[trigger] rt_of(o, n, r2) implies r2 == r by {
                pruvo_xml_spec::interp::entities::lemma_rt_of_unique(o, n, r, r2);
            }
        }
    }
}

// --- The marks of the search -------------------------------------------------------------------------------

/// **A property of the entities, vacuous without a replacement text, holds at every entry marked in
/// content exactly when it holds at every entity the document element reaches in content**, when
/// the marks are the search's from the element's references.
#[verifier::spinoff_prover]
pub proof fn lemma_marks_reach(
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    q: spec_fn(Seq<u32>) -> bool,
)
    requires
        crate::rgraph::path_ctx(gr, rts, g, o, bs),
        crate::rgraph::edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> pruvo_xml_spec::interp::refgraph::reach_from(gr.adj@, roots, v)),
        forall|n: Seq<u32>| !(exists|r: Seq<u32>| #[trigger] rt_of(o, n, r)) ==> #[trigger] q(n),
    ensures
        (forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> q(g.gnm@[j])) == (forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> q(n)),
{
    if forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> q(g.gnm@[j]) {
        assert forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) implies q(n) by {
            if !q(n) {
                let r = choose|r: Seq<u32>| #[trigger] rt_of(o, n, r);
                crate::rtchecks::lemma_rt_declared(o, bs, n, r);
                let j = crate::docroots::lemma_bound_entry(g, o, n);
                assert(crate::docroots::root_reach(o, ns, false, n));
                crate::docroots::lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, false);
                assert(marks[node(j, false)]);
            }
        }
    }
    if forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> q(n) {
        assert forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] implies q(g.gnm@[j]) by {
            if !q(g.gnm@[j]) {
                let r = choose|r: Seq<u32>| #[trigger] rt_of(o, g.gnm@[j], r);
                crate::rtchecks::lemma_rt_declared(o, bs, g.gnm@[j], r);
                assert(g.gk@[j] != crate::bind::NONE);
                crate::docroots::lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, false);
                assert(content_reach(o, ns, g.gnm@[j]));
            }
        }
    }
}

// --- The check ----------------------------------------------------------------------------------------------

/// The property that a replacement text, if any, is [43] `content`.
pub open spec fn rt_content(o: Seq<u32>) -> spec_fn(Seq<u32>) -> bool {
    |n: Seq<u32>| forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> p_content()(r)
}

/// **The tree side of the two name rules, from the parts**: over the element `t[b.el_start..b.el_end]`
/// and its events, with `res.2` its references, `res.0` says its own start tags, and those of every
/// replacement text it reaches in content, have `QName`s, and `res.1` the same of their PIs' targets
/// as `NCName`s. Those texts must be [43] `content` (expansion checks it).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
#[allow(clippy::too_many_arguments)]
// Some parameters are read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn tree_names_x(
    t: &[u32],
    b: &crate::skeleton::Body,
    roots: &[usize],
    Ghost(ns): Ghost<Seq<RefT>>,
    gr: &crate::rgraph::RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &crate::badnames::Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (bool, bool, Ghost<Seq<RefT>>, Ghost<nat>))
    requires
        crate::skeleton::body_ok(t@, *b),
        crate::rgraph::path_ctx(gr, rts@, g, o, bs),
        crate::rgraph::esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        crate::rgraph::names_ok(nl, ids@, g, o),
        forall|ns: Seq<RefT>, n: Seq<u32>|
            #[trigger] element_refs()(t@.subrange(b.el_start as int, b.el_end as int), ns) && #[trigger] content_reach(o, ns, n) ==> rt_content(o)(n),
        // The element's roots, found once by `xresult::ref_checks`.
        element_refs()(t@.subrange(b.el_start as int, b.el_end as int), ns),
        crate::rgraph::edges_ok(roots@, ns, g),
        roots@.len() <= b.el_end - b.el_start,
    ensures
        element_refs()(t@.subrange(b.el_start as int, b.el_end as int), res.2@),
        forall|n: Seq<u32>| #[trigger] content_reach(o, res.2@, n) ==> has_nt(o, n),
        res.0 == (own_all(true, tag_qn_f(), ev_seg(t@, b.events@, 0, b.events@.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, res.2@, n) ==> own_at(true, tag_qn_f(), o, n)),
        res.1 == (own_all(false, pi_ok_f(), ev_seg(t@, b.events@, 0, b.events@.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, res.2@, n) ==> own_at(false, pi_ok_f(), o, n)),
        res.3@ <= tree_names_cost(
            b.el_end - b.el_start,
            crate::sortnames::clog(nl.v@.len() as nat) as int,
            rw(rts@, rts@.len() as int),
            rts@.len() as int,
        ),
{
    hide(own_at);
    hide(has_nt);
    hide(content_reach);
    hide(ev_seg);
    hide(own_all);
    hide(crate::skeleton::items_tile);
    hide(pruvo_xml_spec::grammar::star);
    hide(tiles);
    hide(crate::element::tags_atts);
    hide(p_element);
    let i = b.el_start;
    let j = b.el_end;
    let ghost c0: nat = 0;
    proof {
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(crate::rgraph::graph_at);
        }
    }
    let (marks, Ghost(c1)) = crate::reach::reach_marks(gr.adj.as_slice(), roots);
    proof {
        lemma_marks_reach(gr, rts@, g, o, bs, ns, roots@, marks@, rt_content(o));
        assert forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) implies rt_content(o)(n) by {}
        assert forall|jj: int| 0 <= jj < rts@.len() && #[trigger] marks@[node(jj, false)] && rts@[jj] is Some implies p_content()(
            rts@[jj]->Some_0@,
        ) by {
            assert(rt_content(o)(g.gnm@[jj]));
            crate::rgraph::lemma_rt_of(rts@, g, o, bs, jj, rts@[jj]->Some_0@);
        }
    }
    let (aq, ap, Ghost(c2)) = own_checks(rts, gr.rw.as_slice(), marks.as_slice(), g, Ghost(o), Ghost(bs));
    let (eq, ep, Ghost(c3)) = own_walk(t, b.events.as_slice(), b.atts.as_slice(), 0, Ghost(i as int), Ghost(j as int));
    proof {
        lemma_marks_three(gr, rts@, g, o, bs, ns, roots@, marks@);
        assert(aq == (forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> own_at(true, tag_qn_f(), o, n)));
        assert(ap == (forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> own_at(false, pi_ok_f(), o, n)));
        assert(forall|n: Seq<u32>| #[trigger] content_reach(o, ns, n) ==> has_nt(o, n));
        let es = ev_seg(t@, b.events@, 0, b.events@.len() as int);
        assert((eq && aq) == (own_all(true, tag_qn_f(), es) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> own_at(true, tag_qn_f(), o, n)));
        assert((ep && ap) == (own_all(false, pi_ok_f(), es) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> own_at(false, pi_ok_f(), o, n)));
        let lg = crate::sortnames::clog(nl.v@.len() as nat) as int;
        let el = j - i;
        let w = rw(rts@, rts@.len() as int);
        crate::dfltall::lemma_rw_nonneg(rts@, rts@.len() as int);
        assert(c0 <= (lg + 1) * (5 * el) + 6 * el + 3);
        assert(c1 <= 8 * rts@.len() + el + 2 * w + 1);
    }
    let res = (eq && aq, ep && ap, Ghost(ns), Ghost(c0 + c1 + c2 + c3 + 1));
    proof {
        assert(res.2@ == ns);
        assert(res.0 == (own_all(true, tag_qn_f(), ev_seg(t@, b.events@, 0, b.events@.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, res.2@, n) ==> own_at(true, tag_qn_f(), o, n)));
        assert(res.1 == (own_all(false, pi_ok_f(), ev_seg(t@, b.events@, 0, b.events@.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(o, res.2@, n) ==> own_at(false, pi_ok_f(), o, n)));
    }
    res
}

/// The three properties of `own_checks`, from the marks to the entities reached in content.
#[verifier::spinoff_prover]
proof fn lemma_marks_three(
    gr: &crate::rgraph::RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
)
    requires
        crate::rgraph::path_ctx(gr, rts, g, o, bs),
        crate::rgraph::edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> pruvo_xml_spec::interp::refgraph::reach_from(gr.adj@, roots, v)),
    ensures
        (forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> own_at(true, tag_qn_f(), o, g.gnm@[j])) == (forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> own_at(true, tag_qn_f(), o, n)),
        (forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> own_at(false, pi_ok_f(), o, g.gnm@[j])) == (forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> own_at(false, pi_ok_f(), o, n)),
        (forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> has_nt(o, g.gnm@[j])) ==> (forall|n: Seq<u32>|
            #[trigger] content_reach(o, ns, n) ==> has_nt(o, n)),
{
    let q1 = |n: Seq<u32>| own_at(true, tag_qn_f(), o, n);
    let q2 = |n: Seq<u32>| own_at(false, pi_ok_f(), o, n);
    let q3 = |n: Seq<u32>| has_nt(o, n);
    lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, q1);
    lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, q2);
    lemma_marks_reach(gr, rts, g, o, bs, ns, roots, marks, q3);
}

/// The cost of `tree_names_x` on an element of length `el`, with `lg` the log of the names, `w` the
/// replacement texts' total and `n` the entries.
pub open spec fn tree_names_cost(el: int, lg: int, w: int, n: int) -> int {
    (lg + 1) * (5 * el) + 13 * el + 62 * w + 418 * n + 10
}

} // verus!
