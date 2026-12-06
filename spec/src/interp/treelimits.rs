//! The checker of the budget over the tree (decision 0012, point 3; `outcome::tree_exceeds`): the
//! measures of the document (`entities::doc_summary`) combined with those of the defaults its
//! elements receive, read from the names of the tree's start-tag events
//! (`interp::treetags::lemma_tree_measures_names`).

#[cfg(verus_only)]
use crate::defaults::{
    att_default_measure, has_default, ref_tags, tag_element_t, tag_names_t, tags_at, tree_measures,
};
#[cfg(verus_only)]
use crate::defaults::{tag_default_measure, tags_measure};
#[cfg(verus_only)]
use crate::element::p_element;
use crate::expansion::Budget;
#[cfg(verus_only)]
use crate::expansion::{
    budget_lim, combine_doc, combine_measures, doc_measures, doc_split_raw, over,
};
#[cfg(verus_only)]
use crate::interp::attrs::{attxs, specified_names};
use crate::interp::build::EventX;
#[cfg(verus_only)]
use crate::interp::build::evs;
#[cfg(verus_only)]
use crate::interp::content::{Event, ser_node};
use crate::interp::entities::dtd_text_of;
use crate::interp::entities::{doc_summary, is_doc_standalone};
use crate::interp::measure::{Sx, join_sx};
#[cfg(verus_only)]
use crate::interp::measure::{caps_of, comb, combine2, comp, cv, le_c, limit_comp, summ_ok, sv};
#[cfg(verus_only)]
use crate::interp::measure::{caps_ok, lemma_comb_summ, lemma_summ_ext, lemma_summ_over};
use crate::interp::normalize::le_norm_of;
use crate::interp::normalize::norm_ctx_of;
use crate::interp::params::{ReadBX, dtd_read_bx};
use crate::interp::split::document_split;
use crate::interp::tagread::element_tags_full;
use crate::interp::tags::tag_parts_of;
#[cfg(verus_only)]
use crate::interp::tags::vv;
use crate::interp::treefuel::doc_tree_full;
#[cfg(verus_only)]
use crate::interp::treemeasure::lemma_reorder;
use crate::interp::treemeasure::parts_summary;
#[cfg(verus_only)]
use crate::interp::treemeasure::{fold_upto, l_ok, pa};
#[cfg(verus_only)]
use crate::interp::treetags::*;
#[cfg(verus_only)]
use crate::model::Limit;
#[cfg(verus_only)]
use crate::normalize::le_norm;
#[cfg(verus_only)]
use crate::outcome::tree_exceeds;
#[cfg(verus_only)]
use crate::params::doc_standalone;
#[cfg(verus_only)]
use crate::params::dtd_read_b;
#[cfg(verus_only)]
use crate::tree::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use vstd::slice::slice_to_vec;

verus! {

// --- The names of the tree's start tags ------------------------------------------------------------

/// The view of lists of names.
pub open spec fn vvv(v: Seq<Vec<Vec<u32>>>) -> Seq<Seq<Seq<u32>>> {
    v.map_values(|w: Vec<Vec<u32>>| vv(w@))
}

/// The names of one event.
pub open spec fn ev_names1(e: Event) -> Seq<Seq<Seq<u32>>> {
    match e {
        Event::Start(n, ats) => seq![seq![n] + spec_names(ats)],
        _ => Seq::empty(),
    }
}

/// One more event.
proof fn lemma_ev_names_push(a: Seq<Event>, e: Event)
    ensures
        ev_names(a.push(e)) == ev_names(a) + ev_names1(e),
{
    reveal_with_fuel(ev_names, 2);
    assert(a.push(e) == a + seq![e]);
    lemma_ev_names_app(a, seq![e]);
    assert(seq![e].subrange(1, 1) =~= Seq::<Event>::empty());
    assert(ev_names(seq![e]) =~= ev_names1(e));
}

/// One more attribute.
proof fn lemma_spec_names_push(a: Seq<RawAttribute>, x: RawAttribute)
    ensures
        spec_names(a.push(x)) == spec_names(a) + (if x.specified {
            seq![x.name]
        } else {
            Seq::empty()
        }),
{
    reveal_with_fuel(spec_names, 2);
    assert(a.push(x) == a + seq![x]);
    lemma_spec_names_app(a, seq![x]);
    assert(seq![x].subrange(1, 1) =~= Seq::<RawAttribute>::empty());
    if x.specified {
        assert(spec_names(seq![x]) =~= seq![x.name]);
    } else {
        assert(spec_names(seq![x]) =~= Seq::<Seq<u32>>::empty());
    }
}

/// Executable: the names of a start tag's event, its element type, then the names of the
/// attributes it specifies.
fn start_names(n: &[u32], atts: &[crate::interp::attrs::AttX]) -> (r: Vec<Vec<u32>>)
    ensures
        vv(r@) == seq![n@] + spec_names(attxs(atts@)),
        r@.len() >= 1,
{
    let mut r: Vec<Vec<u32>> = Vec::new();
    r.push(slice_to_vec(n));
    let mut k: usize = 0;
    proof {
        assert(attxs(atts@).subrange(0, 0) =~= Seq::<RawAttribute>::empty());
        assert(vv(r@) =~= seq![n@] + spec_names(attxs(atts@).subrange(0, 0)));
    }
    while k < atts.len()
        invariant
            k <= atts@.len(),
            r@.len() >= 1,
            vv(r@) == seq![n@] + spec_names(attxs(atts@).subrange(0, k as int)),
        decreases atts@.len() - k,
    {
        let ghost r0 = r@;
        if atts[k].2 {
            r.push(slice_to_vec(atts[k].0.as_slice()));
        }
        proof {
            let a = attxs(atts@);
            assert(a.subrange(0, k + 1) == a.subrange(0, k as int).push(a[k as int]));
            lemma_spec_names_push(a.subrange(0, k as int), a[k as int]);
            if atts@[k as int].2 {
                assert(vv(r@) =~= vv(r0) + seq![atts@[k as int].0@]);
            } else {
                assert(vv(r@) =~= vv(r0));
            }
            assert(vv(r@) =~= seq![n@] + spec_names(a.subrange(0, k + 1)));
        }
        k += 1;
    }
    proof {
        assert(attxs(atts@).subrange(0, atts@.len() as int) =~= attxs(atts@));
    }
    r
}

/// Executable: the names of the start tags among `events` (`treetags::ev_names`).
pub fn ev_names_x(events: &[EventX]) -> (r: Vec<Vec<Vec<u32>>>)
    ensures
        vvv(r@) == ev_names(evs(events@)),
        forall|q: int| 0 <= q < r@.len() ==> (#[trigger] r@[q])@.len() >= 1,
{
    let mut r: Vec<Vec<Vec<u32>>> = Vec::new();
    let mut k: usize = 0;
    proof {
        assert(evs(events@).subrange(0, 0) =~= Seq::<Event>::empty());
        assert(vvv(r@) =~= ev_names(evs(events@).subrange(0, 0)));
    }
    while k < events.len()
        invariant
            k <= events@.len(),
            vvv(r@) == ev_names(evs(events@).subrange(0, k as int)),
            forall|q: int| 0 <= q < r@.len() ==> (#[trigger] r@[q])@.len() >= 1,
        decreases events@.len() - k,
    {
        let ghost r0 = r@;
        if let EventX::Start(n, atts) = &events[k] {
            let nm = start_names(n.as_slice(), atts.as_slice());
            r.push(nm);
        }
        proof {
            let e = evs(events@);
            assert(e.subrange(0, k + 1) == e.subrange(0, k as int).push(e[k as int]));
            lemma_ev_names_push(e.subrange(0, k as int), e[k as int]);
            match events@[k as int] {
                EventX::Start(n, atts) => {
                    assert(vvv(r@) =~= vvv(r0) + seq![vv(r@[r@.len() - 1]@)]);
                },
                _ => {
                    assert(vvv(r@) =~= vvv(r0));
                },
            }
            assert(vvv(r@) =~= ev_names(e.subrange(0, k + 1)));
        }
        k += 1;
    }
    proof {
        assert(evs(events@).subrange(0, events@.len() as int) =~= evs(events@));
    }
    r
}

// --- The defaults of one element, from its names ---------------------------------------------------

/// Parts with the names `ns` (`treemeasure::parts_summary`): the element type, then each
/// attribute's name with an empty value.
pub open spec fn parts_of_names(ns: Seq<Seq<u32>>) -> Seq<Seq<u32>> {
    Seq::new(
        (2 * ns.len() - 1) as nat,
        |i: int|
            if i == 0 {
                ns[0]
            } else if i % 2 == 1 {
                ns[(i + 1) / 2]
            } else {
                Seq::empty()
            },
    )
}

proof fn lemma_parts_of_names(ns: Seq<Seq<u32>>)
    requires
        ns.len() >= 1,
    ensures
        parts_of_names(ns).len() >= 1,
        parts_of_names(ns)[0] == ns[0],
        specified_names(parts_of_names(ns)) == ns.subrange(1, ns.len() as int),
{
    let p = parts_of_names(ns);
    assert(specified_names(p) =~= ns.subrange(1, ns.len() as int)) by {
        assert(((p.len() - 1) / 2) as nat == ns.len() - 1);
        assert forall|i: int| 0 <= i < ns.len() - 1 implies specified_names(p)[i] == ns.subrange(1, ns.len() as int)[i] by {
            assert((1 + 2 * i) % 2 == 1);
            assert((1 + 2 * i + 1) / 2 == i + 1);
        }
    }
}

/// The default measure of the names `ns` is the fold over the attributes they receive a default
/// for.
proof fn lemma_ndm_fold(sa: bool, x0: Seq<u32>, ns: Seq<Seq<u32>>, l: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        ns.len() >= 1,
        l_ok(sa, x0, parts_of_names(ns), l),
    ensures
        names_dm(sa, x0, ns, m) <==> fold_upto(pa(sa, x0, ns[0]), l, l.len() as int)(m),
{
    hide(att_default_measure);
    hide(has_default);
    lemma_parts_of_names(ns);
    let p = pa(sa, x0, ns[0]);
    let sp = ns.subrange(1, ns.len() as int);
    assert(l.subrange(0, l.len() as int) =~= l);
    if names_dm(sa, x0, ns, m) {
        let (as_, ms) = choose|as_: Seq<Seq<u32>>, ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms), as_.len()]
            ndm_body(sa, x0, ns, m, as_, ms);
        assert forall|i: int| 0 <= i < as_.len() implies p(as_[i])(#[trigger] ms[i]) by {
            assert(att_default_measure(sa, x0, ns[0], as_[i], ms[i]));
        }
        assert forall|a: Seq<u32>| #[trigger] as_.contains(a) <==> l.contains(a) by {}
        let ml = lemma_reorder(p, as_, ms, l);
        assert(fold_upto(p, l, l.len() as int)(combine_measures(ml)));
    }
    if fold_upto(p, l, l.len() as int)(m) {
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger combine_measures(ms)]
            crate::interp::treemeasure::ms_for(p, l.subrange(0, l.len() as int), ms) && m == combine_measures(ms);
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] att_default_measure(sa, x0, ns[0], l[i], ms[i]) by {
            assert(p(l[i])(ms[i]));
        }
        assert(ndm_body(sa, x0, ns, m, l, ms));
    }
}

/// Executable: the summary of the measures of the defaults applied to an element whose names are
/// `names` (`treetags::names_dm`), capped by `b`.
pub fn names_summary(sa: bool, x0: &[u32], names: &[Vec<u32>], b: Budget) -> (r: Sx)
    requires
        names@.len() >= 1,
    ensures
        summ_ok(|m: (nat, nat, nat)| names_dm(sa, x0@, vv(names@), m), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    let ghost ns = vv(names@);
    let mut parts: Vec<Vec<u32>> = Vec::new();
    parts.push(slice_to_vec(names[0].as_slice()));
    let mut k: usize = 1;
    while k < names.len()
        invariant
            ns == vv(names@),
            1 <= k <= names@.len(),
            parts@.len() == 2 * k - 1,
            forall|q: int| 0 <= q < parts@.len() ==> #[trigger] parts@[q]@ == parts_of_names(ns)[q],
        decreases names@.len() - k,
    {
        let ghost p0 = parts@;
        parts.push(slice_to_vec(names[k].as_slice()));
        parts.push(Vec::new());
        proof {
            assert forall|q: int| 0 <= q < parts@.len() implies #[trigger] parts@[q]@ == parts_of_names(ns)[q] by {
                if q == 2 * k - 1 {
                    assert(q % 2 == 1);
                    assert((q + 1) / 2 == k);
                } else if q == 2 * k {
                    assert(q % 2 == 0);
                    assert(parts@[q]@ =~= Seq::<u32>::empty());
                } else {
                    assert(parts@[q] == p0[q]);
                }
            }
        }
        k += 1;
    }
    proof {
        assert(vv(parts@) =~= parts_of_names(ns));
        lemma_parts_of_names(ns);
    }
    let (acc, Ghost(l)) = parts_summary(sa, x0, parts.as_slice(), b);
    proof {
        let pp = pa(sa, x0@, ns[0]);
        assert forall|m: (nat, nat, nat)| #[trigger] fold_upto(pp, l, l.len() as int)(m) <==> names_dm(sa, x0@, ns, m) by {
            lemma_ndm_fold(sa, x0@, ns, l, m);
        }
        lemma_summ_ext(fold_upto(pp, l, l.len() as int), |m: (nat, nat, nat)| names_dm(sa, x0@, ns, m), sv(acc), caps_of(b));
    }
    acc
}

// --- The defaults of the elements --------------------------------------------------------------------

/// The measures of the defaults applied to the first `k` elements named by `nss`.
pub open spec fn nm_upto(sa: bool, x0: Seq<u32>, nss: Seq<Seq<Seq<u32>>>, k: int) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| names_measure(sa, x0, nss.subrange(0, k), m)
}

proof fn lemma_nm_zero(sa: bool, x0: Seq<u32>, nss: Seq<Seq<Seq<u32>>>)
    ensures
        forall|m: (nat, nat, nat)| #[trigger] nm_upto(sa, x0, nss, 0)(m) <==> m == (0nat, 0nat, 0nat),
{
    let e = Seq::<(nat, nat, nat)>::empty();
    assert(combine_measures(e) == (0nat, 0nat, 0nat));
    assert forall|m: (nat, nat, nat)| #[trigger] nm_upto(sa, x0, nss, 0)(m) <==> m == (0nat, 0nat, 0nat) by {
        if nm_upto(sa, x0, nss, 0)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == nss.subrange(0, 0).len() && (forall|i: int|
                    0 <= i < nss.subrange(0, 0).len() ==> names_dm(sa, x0, nss.subrange(0, 0)[i], #[trigger] ms[i])) && m
                    == combine_measures(ms);
            assert(ms =~= e);
        }
        if m == (0nat, 0nat, 0nat) {
            assert(names_measure(sa, x0, nss.subrange(0, 0), combine_measures(e)));
        }
    }
}

proof fn lemma_nm_step(sa: bool, x0: Seq<u32>, nss: Seq<Seq<Seq<u32>>>, k: int)
    requires
        0 <= k < nss.len(),
    ensures
        forall|m: (nat, nat, nat)| #[trigger] nm_upto(sa, x0, nss, k + 1)(m) <==> comb(
            nm_upto(sa, x0, nss, k),
            |m2: (nat, nat, nat)| names_dm(sa, x0, nss[k], m2),
        )(m),
{
    hide(names_dm);
    let q = |m2: (nat, nat, nat)| names_dm(sa, x0, nss[k], m2);
    let a = nss.subrange(0, k);
    let a1 = nss.subrange(0, k + 1);
    assert forall|m: (nat, nat, nat)| #[trigger] nm_upto(sa, x0, nss, k + 1)(m) <==> comb(nm_upto(sa, x0, nss, k), q)(m) by {
        if nm_upto(sa, x0, nss, k + 1)(m) {
            let ms = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == a1.len() && (forall|i: int| 0 <= i < a1.len() ==> names_dm(sa, x0, a1[i], #[trigger] ms[i])) && m
                    == combine_measures(ms);
            let ms0 = ms.subrange(0, k);
            assert(ms =~= ms0.push(ms[k]));
            crate::interp::treemeasure::lemma_combine_push(ms0, ms[k]);
            assert forall|i: int| 0 <= i < a.len() implies names_dm(sa, x0, a[i], #[trigger] ms0[i]) by {
                assert(ms0[i] == ms[i] && a[i] == a1[i]);
            }
            assert(nm_upto(sa, x0, nss, k)(combine_measures(ms0)));
            assert(a1[k] == nss[k]);
            assert(q(ms[k]));
        }
        if comb(nm_upto(sa, x0, nss, k), q)(m) {
            let (m1, m2) = choose|m1: (nat, nat, nat), m2: (nat, nat, nat)|
                #[trigger] nm_upto(sa, x0, nss, k)(m1) && #[trigger] q(m2) && m == combine2(m1, m2);
            let ms0 = choose|ms: Seq<(nat, nat, nat)>|
                #![trigger combine_measures(ms)]
                ms.len() == a.len() && (forall|i: int| 0 <= i < a.len() ==> names_dm(sa, x0, a[i], #[trigger] ms[i])) && m1
                    == combine_measures(ms);
            let ms = ms0.push(m2);
            crate::interp::treemeasure::lemma_combine_push(ms0, m2);
            assert forall|i: int| 0 <= i < a1.len() implies names_dm(sa, x0, a1[i], #[trigger] ms[i]) by {
                if i < k {
                    assert(a1[i] == a[i]);
                } else {
                    assert(a1[i] == nss[k]);
                }
            }
            assert(names_measure(sa, x0, a1, combine_measures(ms)));
        }
    }
}

/// Executable: the summary of the measures of the defaults applied to the elements named by
/// `nss` (`treetags::names_measure`), capped by `b`.
pub fn names_list_summary(sa: bool, x0: &[u32], nss: &[Vec<Vec<u32>>], b: Budget) -> (r: Sx)
    requires
        forall|q: int| 0 <= q < nss@.len() ==> (#[trigger] nss@[q])@.len() >= 1,
    ensures
        summ_ok(|m: (nat, nat, nat)| names_measure(sa, x0@, vvv(nss@), m), sv(r), caps_of(b)),
        le_c(sv(r), caps_of(b)),
{
    let ghost cc = caps_of(b);
    let ghost ns = vvv(nss@);
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let mut acc: Sx = Some((0, 0, 0));
    proof {
        assert(cv(c) == cc);
        lemma_nm_zero(sa, x0@, ns);
        crate::interp::treemeasure::lemma_zero_summ(nm_upto(sa, x0@, ns, 0), cc);
    }
    let mut i: usize = 0;
    while i < nss.len()
        invariant
            ns == vvv(nss@),
            forall|q: int| 0 <= q < nss@.len() ==> (#[trigger] nss@[q])@.len() >= 1,
            i <= nss@.len(),
            cv(c) == cc,
            cc == caps_of(b),
            caps_ok(c),
            summ_ok(nm_upto(sa, x0@, ns, i as int), sv(acc), cc),
            le_c(sv(acc), cc),
        decreases nss@.len() - i,
    {
        let sk = names_summary(sa, x0, nss[i].as_slice(), b);
        let ghost a0 = acc;
        acc = join_sx(acc, sk, c);
        proof {
            let q = |m2: (nat, nat, nat)| names_dm(sa, x0@, ns[i as int], m2);
            assert(ns[i as int] == vv(nss@[i as int]@));
            lemma_summ_ext(|m: (nat, nat, nat)| names_dm(sa, x0@, vv(nss@[i as int]@), m), q, sv(sk), cc);
            lemma_comb_summ(nm_upto(sa, x0@, ns, i as int), q, sv(a0), sv(sk), cc);
            lemma_nm_step(sa, x0@, ns, i as int);
            lemma_summ_ext(comb(nm_upto(sa, x0@, ns, i as int), q), nm_upto(sa, x0@, ns, i as int + 1), sv(acc), cc);
        }
        i += 1;
    }
    proof {
        assert(ns.subrange(0, ns.len() as int) =~= ns);
        lemma_summ_ext(nm_upto(sa, x0@, ns, ns.len() as int), |m: (nat, nat, nat)| names_measure(sa, x0@, ns, m), sv(acc), cc);
    }
    acc
}

// --- The checker -------------------------------------------------------------------------------------

/// The three limits of `outcome::tree_exceeds` at once.
pub open spec fn tree_lims(t: Seq<u32>, b: Budget, r: (bool, bool, bool)) -> bool {
    &&& r.0 == tree_exceeds(t, b, Limit::EntityExpansionDepth)
    &&& r.1 == tree_exceeds(t, b, Limit::EntityExpansionCount)
    &&& r.2 == tree_exceeds(t, b, Limit::EntityExpansionSize)
}

/// The measures of the tree of `s` (`defaults::tree_measures`).
pub open spec fn tree_p(t: Seq<u32>) -> spec_fn((nat, nat, nat)) -> bool {
    |m: (nat, nat, nat)| tree_measures(t, m)
}

/// The summaries of the document's measures and of the defaults its tree's elements receive give
/// the summary of the tree's measures.
#[verifier::spinoff_prover]
proof fn lemma_tree_summ(
    s: Seq<u32>,
    t: Seq<u32>,
    x0: Seq<u32>,
    i: int,
    j: int,
    sa: bool,
    events: Seq<EventX>,
    nss: Seq<Seq<Seq<u32>>>,
    od: Option<(nat, nat, nat)>,
    on: Option<(nat, nat, nat)>,
    b: Budget,
)
    requires
        t == le_norm(s),
        sa == doc_standalone(t),
        doc_split_raw(t, x0, i, j),
        p_element()(t.subrange(i, j)),
        exists|e: RawElement| #[trigger] doc_tree(s, e) && evs(events) == ser_node(RawNode::Element(e)),
        nss == ev_names(evs(events)),
        summ_ok(|m: (nat, nat, nat)| doc_measures(t, m), od, caps_of(b)),
        summ_ok(|m: (nat, nat, nat)| names_measure(sa, x0, nss, m), on, caps_of(b)),
    ensures
        summ_ok(tree_p(t), crate::interp::measure::join_o(od, on, caps_of(b)), caps_of(b)),
{
    hide(doc_measures);
    hide(names_measure);
    hide(tree_measures);
    let cc = caps_of(b);
    let e = choose|e: RawElement| #[trigger] doc_tree(s, e) && evs(events) == ser_node(RawNode::Element(e));
    let o1 = seq![RawNode::Element(e)];
    lemma_ser_one(RawNode::Element(e));
    assert(nn(o1) == nss);
    let pd = |m: (nat, nat, nat)| doc_measures(t, m);
    let pn = |m: (nat, nat, nat)| names_measure(sa, x0, nss, m);
    lemma_comb_summ(pd, pn, od, on, cc);
    assert forall|m: (nat, nat, nat)| #[trigger] comb(pd, pn)(m) <==> #[trigger] tree_p(t)(m) by {
        lemma_tree_measures_names(s, e, x0, i, j, m);
        if comb(pd, pn)(m) {
            let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)| #[trigger] pd(md) && #[trigger] pn(mt) && m == combine2(md, mt);
            assert(combine_doc(md, mt) == combine2(md, mt));
        }
        if tree_p(t)(m) {
            let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)|
                #![trigger doc_measures(t, md), names_measure(sa, x0, nn(o1), mt)]
                doc_measures(t, md) && names_measure(sa, x0, nn(o1), mt) && m == combine_doc(md, mt);
            assert(combine_doc(md, mt) == combine2(md, mt));
            assert(pd(md) && pn(mt));
        }
    }
    lemma_summ_ext(comb(pd, pn), tree_p(t), crate::interp::measure::join_o(od, on, cc), cc);
}

/// Executable: whether the measures of the tree of the document `s` exceed each limit of the
/// budget `b` (`outcome::tree_exceeds`: depth, count, size), on `t = le_norm(s)`, given the split
/// of `t` (`x0`, `t[i..j]`), that its budgeted reading succeeds, and the events of its tree
/// (`treefuel::doc_tree_full`).
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub fn tree_limits(
    Ghost(s): Ghost<Seq<u32>>,
    t: &[u32],
    x0: &[u32],
    i: usize,
    j: usize,
    sa: bool,
    events: &[EventX],
    b: Budget,
) -> (r: (bool, bool, bool))
    requires
        t@ == le_norm(s),
        sa == doc_standalone(t@),
        i <= j <= t@.len(),
        doc_split_raw(t@, x0@, i as int, j as int),
        p_element()(t@.subrange(i as int, j as int)),
        dtd_read_b(doc_standalone(t@), budget_lim(b), x0@) is Ok,
        exists|e: RawElement| #[trigger] doc_tree(s, e) && evs(events@) == ser_node(RawNode::Element(e)),
    ensures
        tree_lims(t@, b, r),
{
    hide(doc_measures);
    hide(names_measure);
    hide(tree_measures);
    hide(doc_tree);
    hide(le_norm);
    hide(p_element);
    hide(doc_split_raw);
    hide(dtd_read_b);
    hide(ev_names);
    hide(doc_standalone);
    let ghost cc = caps_of(b);
    let c: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let sd = doc_summary(t, x0, i, j, sa, b);
    let nss = ev_names_x(events);
    let sn = names_list_summary(sa, x0, nss.as_slice(), b);
    proof {
        assert(cv(c) == cc);
    }
    let tot = join_sx(sd, sn, c);
    let r = match tot {
        None => (false, false, false),
        Some(v) => (v.0 > b.max_depth as u128, v.1 > b.max_count as u128, v.2 > b.max_size as u128),
    };
    proof {
        lemma_tree_summ(s, t@, x0@, i as int, j as int, sa, events@, vvv(nss@), sv(sd), sv(sn), b);
        let pt = tree_p(t@);
        lemma_summ_over(pt, sv(tot), b, Limit::EntityExpansionDepth);
        lemma_summ_over(pt, sv(tot), b, Limit::EntityExpansionCount);
        lemma_summ_over(pt, sv(tot), b, Limit::EntityExpansionSize);
        assert(limit_comp(Limit::EntityExpansionDepth) == 0);
        assert(limit_comp(Limit::EntityExpansionCount) == 1);
        assert(limit_comp(Limit::EntityExpansionSize) == 2);
        assert forall|l: Limit| #![auto] tree_exceeds(t@, b, l) <==> exists|m: (nat, nat, nat)| #[trigger] pt(m) && over(l, m, b) by {
            if tree_exceeds(t@, b, l) {
                let m = choose|m: (nat, nat, nat)| #[trigger] tree_measures(t@, m) && over(l, m, b);
                assert(pt(m));
            }
        }
        match tot {
            None => {},
            Some(v) => {
                assert(comp(sv(tot)->Some_0, 0) == v.0 as nat);
                assert(comp(sv(tot)->Some_0, 1) == v.1 as nat);
                assert(comp(sv(tot)->Some_0, 2) == v.2 as nat);
                assert(comp(caps_of(b), 0) - 1 == b.max_depth as nat);
                assert(comp(caps_of(b), 1) - 1 == b.max_count as nat);
                assert(comp(caps_of(b), 2) - 1 == b.max_size as nat);
            },
        }
    }
    r
}

/// The document `s` has a tree, and the budgeted reading of the internal subset at its split
/// succeeds: when `tree_limits_of` gives flags.
pub open spec fn tree_checkable(s: Seq<u32>, b: Budget) -> bool {
    let t = le_norm(s);
    &&& exists|e: RawElement| #[trigger] doc_tree(s, e)
    &&& forall|x0: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) ==> dtd_read_b(doc_standalone(t), budget_lim(b), x0) is Ok
}

/// Executable: whether the measures of the tree of the document `s` exceed each limit of the
/// budget `b` (`outcome::tree_exceeds`, on `le_norm(s)`). `None` exactly when `s` has no tree or
/// the budgeted reading of its internal subset fails (`tree_checkable`); then an earlier rule of
/// `outcome::spec_document_result` decides the outcome. The budgeted reading runs first, so the
/// tree builder's unbudgeted reading of the DTD runs only on a DTD within the budget.
pub fn tree_limits_of(s: &[u32], b: Budget) -> (r: Option<(bool, bool, bool)>)
    ensures
        r.is_some() <==> tree_checkable(s@, b),
        r.is_some() ==> tree_lims(le_norm(s@), b, r.unwrap()),
{
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            proof {
                assert forall|e: RawElement| !#[trigger] doc_tree(s@, e) by {
                    if doc_tree(s@, e) {
                        lemma_doc_tree_split(s@, e);
                    }
                }
            }
            return None;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let lim = (b.max_depth, b.max_count, b.max_size);
    proof {
        assert(crate::interp::params::mv(lim) == budget_lim(b));
    }
    match dtd_read_bx(sa, lim, x0.as_slice()) {
        ReadBX::Ok(_, _, _) => {},
        _ => {
            proof {
                assert(doc_split_raw(t@, x0@, i as int, j as int) && p_element()(t@.subrange(i as int, j as int)));
            }
            return None;
        },
    }
    let events = match doc_tree_full(s) {
        Some(ev) => ev,
        None => {
            return None;
        },
    };
    proof {
        assert forall|x1: Seq<u32>, i1: int, j1: int|
            #[trigger] doc_split_raw(t@, x1, i1, j1) && p_element()(t@.subrange(i1, j1)) implies dtd_read_b(
            doc_standalone(t@),
            budget_lim(b),
            x1,
        ) is Ok by {
            crate::interp::split::lemma_doc_split_unique(t@, x0@, i as int, j as int, x1, i1, j1);
        }
    }
    Some(tree_limits(Ghost(s@), t.as_slice(), x0.as_slice(), i, j, sa, events.as_slice(), b))
}

// --- The guard: the limits before the tree is built ----------------------------------------------------

/// The flag of the limit `l` among `r` (depth, count, size).
pub open spec fn flag_of(r: (bool, bool, bool), l: Limit) -> bool {
    match l {
        Limit::EntityExpansionDepth => r.0,
        Limit::EntityExpansionCount => r.1,
        Limit::EntityExpansionSize => r.2,
    }
}

/// The start tag `tag` has no names (`defaults::tag_names_t`).
pub open spec fn unnamed(tag: Seq<u32>) -> bool {
    forall|ns: Seq<Seq<u32>>| !#[trigger] tag_names_t()(tag, ns)
}

/// Executable: the names of the start tags `tags` (`treetags::tn`), if each has parts.
pub fn tag_names_x(tags: &[Vec<u32>]) -> (r: Option<Vec<Vec<Vec<u32>>>>)
    ensures
        r.is_some() ==> vvv(r.unwrap()@) == tn(vv(tags@)) && named(vv(tags@)),
        r.is_some() ==> forall|q: int| 0 <= q < r.unwrap()@.len() ==> (#[trigger] r.unwrap()@[q])@.len() >= 1,
        r.is_none() ==> exists|q: int| 0 <= q < tags@.len() && #[trigger] unnamed(tags@[q]@),
{
    let ghost ts = vv(tags@);
    let mut out: Vec<Vec<Vec<u32>>> = Vec::new();
    let mut k: usize = 0;
    while k < tags.len()
        invariant
            ts == vv(tags@),
            k <= tags@.len(),
            out@.len() == k,
            forall|q: int| 0 <= q < k ==> vv((#[trigger] out@[q])@) == tag_nm(ts[q]) && tag_names_t()(ts[q], tag_nm(ts[q])),
            forall|q: int| 0 <= q < k ==> (#[trigger] out@[q])@.len() >= 1,
        decreases tags@.len() - k,
    {
        let parts = match tag_parts_of(tags[k].as_slice()) {
            Some(p) => p,
            None => {
                proof {
                    assert forall|ns: Seq<Seq<u32>>| !#[trigger] tag_names_t()(tags@[k as int]@, ns) by {
                        if tag_names_t()(tags@[k as int]@, ns) {
                            let ps = crate::interp::treemeasure::lemma_tag_parts_of_names(tags@[k as int]@, ns);
                        }
                    }
                    assert(unnamed(tags@[k as int]@));
                }
                return None;
            },
        };
        let ghost ps = vv(parts@);
        proof {
            assert(ts[k as int] == tags@[k as int]@);
            assert(tag_parts_t()(ts[k as int], ps));
            lemma_tag_nm(ts[k as int], ps);
        }
        let mut nm: Vec<Vec<u32>> = Vec::new();
        nm.push(slice_to_vec(parts[0].as_slice()));
        let half = parts.len() / 2 + 1;
        let mut q: usize = 1;
        while q < half
            invariant
                ps == vv(parts@),
                ps.len() % 2 == 1,
                half == (parts@.len() + 1) / 2,
                1 <= q <= half,
                nm@.len() == q,
                forall|z: int| 0 <= z < q ==> #[trigger] nm@[z]@ == crate::interp::treemeasure::names_of(ps)[z],
            decreases half - q,
        {
            nm.push(slice_to_vec(parts[2 * q - 1].as_slice()));
            q += 1;
        }
        proof {
            assert(vv(nm@) =~= crate::interp::treemeasure::names_of(ps));
        }
        out.push(nm);
        k += 1;
    }
    proof {
        assert(vvv(out@) =~= tn(ts));
        assert forall|q: int| 0 <= q < ts.len() implies tag_names_t()(#[trigger] ts[q], tag_nm(ts[q])) by {
            assert(vv(out@[q]@) == tag_nm(ts[q]));
        }
    }
    Some(out)
}

/// The measures of the document's own and of the defaults applied to the elements its start tags
/// `ts` name.
pub open spec fn guard_p(t: Seq<u32>, sa: bool, x0: Seq<u32>, ts: Seq<Seq<u32>>) -> spec_fn((nat, nat, nat)) -> bool {
    comb(|m: (nat, nat, nat)| doc_measures(t, m), |m: (nat, nat, nat)| names_measure(sa, x0, tn(ts), m))
}

/// What the guard's start tags give is a measure of the tree; when the document has a tree, it is
/// exactly the tree's measures.
#[verifier::spinoff_prover]
proof fn lemma_guard_p(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), f)))(le_norm(s).subrange(i, j), ts),
        named(ts),
    ensures
        guard_p(le_norm(s), doc_standalone(le_norm(s)), x0, ts)(m) ==> tree_measures(le_norm(s), m),
        (exists|e: RawElement| #[trigger] doc_tree(s, e)) ==> (guard_p(le_norm(s), doc_standalone(le_norm(s)), x0, ts)(m) <==> tree_measures(
            le_norm(s),
            m,
        )),
{
    hide(doc_measures);
    hide(names_measure);
    let t = le_norm(s);
    let sa = doc_standalone(t);
    let pd = |m: (nat, nat, nat)| doc_measures(t, m);
    let pn = |m: (nat, nat, nat)| names_measure(sa, x0, tn(ts), m);
    if guard_p(t, sa, x0, ts)(m) {
        let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)| #[trigger] pd(md) && #[trigger] pn(mt) && m == combine2(md, mt);
        lemma_tags_names_measure(sa, x0, ts, mt);
        assert(combine_doc(md, mt) == combine2(md, mt));
        assert(ts.len() == ts.len());
        assert(tree_measures(t, m));
    }
    if exists|e: RawElement| #[trigger] doc_tree(s, e) {
        let e = choose|e: RawElement| #[trigger] doc_tree(s, e);
        let o1 = seq![RawNode::Element(e)];
        lemma_tree_tags(s, e);
        assert(ts.len() == ts.len());
        assert(nrel()(o1, ts));
        lemma_tree_measures_names(s, e, x0, i, j, m);
        if tree_measures(t, m) {
            let (md, mt) = choose|md: (nat, nat, nat), mt: (nat, nat, nat)|
                #![trigger doc_measures(t, md), names_measure(sa, x0, nn(o1), mt)]
                doc_measures(t, md) && names_measure(sa, x0, nn(o1), mt) && m == combine_doc(md, mt);
            assert(combine_doc(md, mt) == combine2(md, mt));
            assert(pd(md) && pn(mt));
        }
    }
}

/// The document `s` has a split whose middle is an element, and the budgeted reading of its
/// internal subset there succeeds: when `tree_guard` gives flags.
pub open spec fn tags_checkable(s: Seq<u32>, b: Budget) -> bool {
    let t = le_norm(s);
    &&& exists|x0: Seq<u32>, i: int, j: int| #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j))
    &&& forall|x0: Seq<u32>, i: int, j: int|
        #[trigger] doc_split_raw(t, x0, i, j) && p_element()(t.subrange(i, j)) ==> dtd_read_b(doc_standalone(t), budget_lim(b), x0) is Ok
}

/// The start tags of the document element of `le_norm(s)`, at its split `x0`, `i`, `j`, have the
/// one reading `ts` at every fuel that has one.
pub open spec fn tags_one(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, ts: Seq<Seq<u32>>) -> bool {
    forall|f: nat, ts2: Seq<Seq<u32>>|
        #[trigger] tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), f)))(le_norm(s).subrange(i, j), ts2) ==> ts2 == ts
}

/// A measure of the tree reads the start tags of the document's one split.
proof fn lemma_tree_measures_at(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, m: (nat, nat, nat)) -> (res: (
    nat,
    Seq<Seq<u32>>,
    (nat, nat, nat),
    (nat, nat, nat),
))
    requires
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        tree_measures(le_norm(s), m),
    ensures
        tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), res.0)))(le_norm(s).subrange(i, j), res.1),
        doc_measures(le_norm(s), res.2),
        tags_measure(doc_standalone(le_norm(s)), x0, res.1, res.3),
        m == combine_doc(res.2, res.3),
{
    hide(doc_measures);
    hide(tags_measure);
    let t = le_norm(s);
    let (x1, i1, j1, f, ts, md, mt) = choose|x1: Seq<u32>, i1: int, j1: int, f: nat, ts: Seq<Seq<u32>>, md: (nat, nat, nat), mt: (nat, nat, nat)|
        #![trigger doc_split_raw(t, x1, i1, j1), tags_at(crate::params::dtd_text(t, x1), f), tags_measure(doc_standalone(t), x1, ts, mt), doc_measures(t, md)]
        doc_split_raw(t, x1, i1, j1) && doc_measures(t, md) && tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t, x1), f)))(
            t.subrange(i1, j1),
            ts,
        ) && tags_measure(doc_standalone(t), x1, ts, mt) && m == combine_doc(md, mt);
    crate::interp::unread::lemma_tags_element(crate::params::dtd_text(t, x1), f, t.subrange(i1, j1), ts);
    crate::interp::split::lemma_doc_split_unique(t, x0, i, j, x1, i1, j1);
    (f, ts, md, mt)
}

/// With the one reading `ts` of the start tags, the guard's measures are exactly the tree's.
#[verifier::spinoff_prover]
proof fn lemma_guard_exact(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, f: nat, ts: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), f)))(le_norm(s).subrange(i, j), ts),
        tags_one(s, x0, i, j, ts),
        named(ts),
    ensures
        guard_p(le_norm(s), doc_standalone(le_norm(s)), x0, ts)(m) <==> tree_measures(le_norm(s), m),
{
    hide(doc_measures);
    hide(names_measure);
    hide(tags_measure);
    let t = le_norm(s);
    let sa = doc_standalone(t);
    lemma_guard_p(s, x0, i, j, f, ts, m);
    if tree_measures(t, m) {
        let (f1, ts1, md, mt) = lemma_tree_measures_at(s, x0, i, j, m);
        assert(ts1 == ts);
        lemma_tags_names_measure(sa, x0, ts, mt);
        assert(combine_doc(md, mt) == combine2(md, mt));
        let pd = |m: (nat, nat, nat)| doc_measures(t, m);
        let pn = |m: (nat, nat, nat)| names_measure(sa, x0, tn(ts), m);
        assert(pd(md) && pn(mt));
        assert(guard_p(t, sa, x0, ts) == comb(pd, pn));
    }
}

/// With no reading of the start tags, or one with a tag that has no names, the tree has no
/// measures.
proof fn lemma_no_measures(s: Seq<u32>, x0: Seq<u32>, i: int, j: int, ts: Seq<Seq<u32>>, m: (nat, nat, nat))
    requires
        doc_split_raw(le_norm(s), x0, i, j),
        p_element()(le_norm(s).subrange(i, j)),
        tags_one(s, x0, i, j, ts),
        (forall|f: nat| !#[trigger] tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), f)))(le_norm(s).subrange(i, j), ts))
            || exists|q: int| 0 <= q < ts.len() && #[trigger] unnamed(ts[q]),
    ensures
        !tree_measures(le_norm(s), m),
{
    hide(doc_measures);
    hide(tag_default_measure);
    if tree_measures(le_norm(s), m) {
        let (f1, ts1, md, mt) = lemma_tree_measures_at(s, x0, i, j, m);
        assert(ts1 == ts);
        assert(tag_element_t(ref_tags(tags_at(crate::params::dtd_text(le_norm(s), x0), f1)))(le_norm(s).subrange(i, j), ts));
        let q = choose|q: int| 0 <= q < ts.len() && #[trigger] unnamed(ts[q]);
        let ms = choose|ms: Seq<(nat, nat, nat)>|
            #![trigger crate::expansion::combine_measures(ms)]
            ms.len() == ts.len() && (forall|k: int| 0 <= k < ts.len() ==> tag_default_measure(doc_standalone(le_norm(s)), x0, ts[k], #[trigger] ms[k]))
                && mt == crate::expansion::combine_measures(ms);
        assert(tag_default_measure(doc_standalone(le_norm(s)), x0, ts[q], ms[q]));
        reveal(tag_default_measure);
    }
}

/// The tree has no measures, so it exceeds no limit.
proof fn lemma_no_limits(t: Seq<u32>, b: Budget)
    requires
        forall|m: (nat, nat, nat)| !#[trigger] tree_measures(t, m),
    ensures
        tree_lims(t, b, (false, false, false)),
{
    assert forall|l: Limit| !#[trigger] tree_exceeds(t, b, l) by {
        if tree_exceeds(t, b, l) {
            let m = choose|m: (nat, nat, nat)| #[trigger] tree_measures(t, m) && over(l, m, b);
        }
    }
}

/// Executable: the flags of `tree_guard`, from the names `nss` of the one reading `tsv` of the
/// start tags.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn guard_flags(
    Ghost(s): Ghost<Seq<u32>>,
    t: &[u32],
    x0: &[u32],
    i: usize,
    j: usize,
    sa: bool,
    Ghost(tsv): Ghost<Seq<Seq<u32>>>,
    Ghost(f): Ghost<nat>,
    nss: &[Vec<Vec<u32>>],
    b: Budget,
) -> (r: (bool, bool, bool))
    requires
        t@ == le_norm(s),
        i <= j <= t@.len(),
        sa == doc_standalone(t@),
        doc_split_raw(t@, x0@, i as int, j as int),
        p_element()(t@.subrange(i as int, j as int)),
        tag_element_t(ref_tags(tags_at(crate::params::dtd_text(t@, x0@), f)))(t@.subrange(i as int, j as int), tsv),
        tags_one(s, x0@, i as int, j as int, tsv),
        named(tsv),
        dtd_read_b(sa, budget_lim(b), x0@) is Ok,
        vvv(nss@) == tn(tsv),
        forall|q: int| 0 <= q < nss@.len() ==> (#[trigger] nss@[q])@.len() >= 1,
    ensures
        tree_lims(t@, b, r),
{
    hide(doc_measures);
    hide(names_measure);
    hide(tree_measures);
    hide(tags_one);
    hide(tag_element_t);
    hide(named);
    hide(tags_at);
    let ghost cc = caps_of(b);
    let c3: (u128, u128, u128) = (b.max_depth as u128 + 1, b.max_count as u128 + 1, b.max_size as u128 + 1);
    let sd = doc_summary(t, x0, i, j, sa, b);
    let sn = names_list_summary(sa, x0, nss, b);
    proof {
        assert(cv(c3) == cc);
    }
    let tot = join_sx(sd, sn, c3);
    let r = match tot {
        None => (false, false, false),
        Some(v) => (v.0 > b.max_depth as u128, v.1 > b.max_count as u128, v.2 > b.max_size as u128),
    };
    proof {
        let tt = t@;
        let gp = guard_p(tt, sa, x0@, tsv);
        let pd = |m: (nat, nat, nat)| doc_measures(tt, m);
        let pn = |m: (nat, nat, nat)| names_measure(sa, x0@, tn(tsv), m);
        lemma_summ_ext(|m: (nat, nat, nat)| names_measure(sa, x0@, vvv(nss@), m), pn, sv(sn), cc);
        lemma_comb_summ(pd, pn, sv(sd), sv(sn), cc);
        assert(gp == comb(pd, pn));
        assert(limit_comp(Limit::EntityExpansionDepth) == 0);
        assert(limit_comp(Limit::EntityExpansionCount) == 1);
        assert(limit_comp(Limit::EntityExpansionSize) == 2);
        match tot {
            None => {},
            Some(v) => {
                assert(comp(sv(tot)->Some_0, 0) == v.0 as nat);
                assert(comp(sv(tot)->Some_0, 1) == v.1 as nat);
                assert(comp(sv(tot)->Some_0, 2) == v.2 as nat);
                assert(comp(cc, 0) - 1 == b.max_depth as nat);
                assert(comp(cc, 1) - 1 == b.max_count as nat);
                assert(comp(cc, 2) - 1 == b.max_size as nat);
            },
        }
        assert forall|m: (nat, nat, nat)| #[trigger] gp(m) <==> #[trigger] tree_p(tt)(m) by {
            lemma_guard_exact(s, x0@, i as int, j as int, f, tsv, m);
        }
        lemma_summ_ext(gp, tree_p(tt), sv(tot), cc);
        lemma_summ_over(tree_p(tt), sv(tot), b, Limit::EntityExpansionDepth);
        lemma_summ_over(tree_p(tt), sv(tot), b, Limit::EntityExpansionCount);
        lemma_summ_over(tree_p(tt), sv(tot), b, Limit::EntityExpansionSize);
        assert forall|l: Limit| #![auto] tree_exceeds(tt, b, l) <==> exists|m: (nat, nat, nat)| #[trigger] tree_p(tt)(m) && over(l, m, b) by {
            if tree_exceeds(tt, b, l) {
                let m = choose|m: (nat, nat, nat)| #[trigger] tree_measures(tt, m) && over(l, m, b);
                assert(tree_p(tt)(m));
            }
        }
    }
    r
}

/// Executable: the limits of the budget `b` that the tree of the document `s` exceeds
/// (`outcome::tree_exceeds`), decided from the start tags of its document element
/// (`tagread::element_tags_full`) before any tree is built: the defaults its elements receive are
/// charged from their names, never copied. The flags are exactly `tree_exceeds`, whether or not
/// the document has a tree: the start tags have one reading at every fuel
/// (`tagsuniq::lemma_tags_unique`), and the reader finds it whenever there is one. With no reading,
/// the tree has no measures and exceeds nothing. `None` exactly when `tags_checkable` fails:
///
/// - `le_norm(s)` has no split whose middle is an element (`interp::split::document_split`): it
///   has no tree (`treetags::lemma_doc_tree_split`), and [1] `document` decides the outcome;
/// - the budgeted reading of its internal subset fails: an earlier rule of
///   `outcome::spec_document_result` decides the document.
#[verifier::spinoff_prover]
pub fn tree_guard(s: &[u32], b: Budget) -> (r: Option<(bool, bool, bool)>)
    ensures
        r.is_none() <==> !tags_checkable(s@, b),
        r.is_some() ==> tree_lims(le_norm(s@), b, r.unwrap()),
{
    hide(tree_measures);
    hide(p_element);
    hide(tag_element_t);
    hide(tags_at);
    hide(dtd_read_b);
    let t = le_norm_of(s);
    let (x0, i, j) = match document_split(t.as_slice()) {
        Some(p) => p,
        None => {
            return None;
        },
    };
    let sa = is_doc_standalone(t.as_slice());
    let lim = (b.max_depth, b.max_count, b.max_size);
    proof {
        assert(crate::interp::params::mv(lim) == budget_lim(b));
        assert(doc_split_raw(t@, x0@, i as int, j as int) && p_element()(t@.subrange(i as int, j as int)));
    }
    match dtd_read_bx(sa, lim, x0.as_slice()) {
        ReadBX::Ok(_, _, _) => {},
        _ => {
            return None;
        },
    }
    proof {
        assert forall|x1: Seq<u32>, i1: int, j1: int|
            #[trigger] doc_split_raw(t@, x1, i1, j1) && p_element()(t@.subrange(i1, j1)) implies dtd_read_b(
            doc_standalone(t@),
            budget_lim(b),
            x1,
        ) is Ok by {
            crate::interp::split::lemma_doc_split_unique(t@, x0@, i as int, j as int, x1, i1, j1);
        }
    }
    let x = dtd_text_of(sa, x0.as_slice(), Ghost(t@));
    let c = norm_ctx_of(x.as_slice());
    let w = slice_subrange(t.as_slice(), i, j);
    let ts = match element_tags_full(&c, x.as_slice(), w) {
        Some(v) => v,
        None => {
            proof {
                let e = Seq::<Seq<u32>>::empty();
                assert forall|m: (nat, nat, nat)| !#[trigger] tree_measures(t@, m) by {
                    lemma_no_measures(s@, x0@, i as int, j as int, e, m);
                }
                lemma_no_limits(t@, b);
            }
            return Some((false, false, false));
        },
    };
    let ghost tsv = vv(ts@);
    let ghost f = choose|f: nat| #[trigger] tag_element_t(ref_tags(tags_at(x@, f)))(w@, tsv);
    proof {
        assert(tags_one(s@, x0@, i as int, j as int, tsv));
    }
    let nss = match tag_names_x(ts.as_slice()) {
        Some(v) => v,
        None => {
            proof {
                let q = choose|q: int| 0 <= q < ts@.len() && #[trigger] unnamed(ts@[q]@);
                assert(tsv[q] == ts@[q]@);
                assert(unnamed(tsv[q]));
                assert forall|m: (nat, nat, nat)| !#[trigger] tree_measures(t@, m) by {
                    lemma_no_measures(s@, x0@, i as int, j as int, tsv, m);
                }
                lemma_no_limits(t@, b);
            }
            return Some((false, false, false));
        },
    };
    proof {
        assert(named(tsv)) by {
            assert(tsv == vv(ts@));
        }
    }
    let r = guard_flags(Ghost(s@), t.as_slice(), x0.as_slice(), i, j, sa, Ghost(tsv), Ghost(f), nss.as_slice(), b);
    Some(r)
}

} // verus!
