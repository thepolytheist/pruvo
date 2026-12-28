//! WFC Parsed Entity, No External Entity References and No `<` in Attribute Values on the
//! document (decision 0018, step 5c): the internal subset is read as the spec reads it (`bind`),
//! the names it binds in the kind each constraint forbids are gathered (`badnames`), and the
//! document element's references are looked up among them (`entwalk::names_walk`, with the names
//! not in the list allowed): in content and attribute values for Parsed Entity, in attribute
//! values only for the other two. Each result is proven equal to the spec's constraint
//! (`interp::entities::wfc_kind`).

use crate::badnames::{Names, bad_names};
use crate::bind::{RdX, bind_read};
#[cfg(verus_only)]
use crate::entdecl::{in_list, lk};
use crate::entexempt::xml_standalone;
#[cfg(verus_only)]
use crate::entexempt::{lemma_skel_parts, skel_pp, skel_sa};
use crate::entwalk::names_walk;
#[cfg(verus_only)]
use crate::entwalk::wrate;
#[cfg(verus_only)]
use crate::entwalk::{
    all_names, ein, lemma_ein_element_att_in, lemma_ein_element_in, lemma_ein_sub, lkc,
};
#[cfg(verus_only)]
use crate::gebinds::lemma_ge_bridge;
#[cfg(verus_only)]
use crate::seq::{lemma_cat_at, lemma_cat_sub, sub_lang};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::sortnames::{sort_bound, sorted_perm, spans_ok};
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use crate::uniqueatt::mulc;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    element_att_in, element_in, ge_binds, not_bound, prolog_with, sd_decl_yes, xml_decl_standalone,
};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::doc_split_raw;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{atoms, lemma_text_atoms};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::{
    doc_ok, kind_def, kind_elem, lemma_mid, lemma_wfc_kind, wfc_kind,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::{lemma_doc_split_unique, lemma_prolog_decl_at};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{Read, doc_standalone, dtd_read, dtd_read_at, dtd_text};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_sd_decl, p_xml_decl};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The document's standalone declaration ----------------------------------------------------------

/// An `XMLDecl` with `standalone='yes'` is an [23] `XMLDecl`.
proof fn lemma_sa_sub()
    ensures
        sub_lang(xml_decl_standalone(), p_xml_decl()),
{
    let q1 = lit(str("'"));
    let q2 = lit(str("\""));
    let yn = pruvo_xml_spec::prolog::yes_no();
    let y = lit(str("yes"));
    assert(sub_lang(y, yn));
    assert(sub_lang(q1, q1));
    assert(sub_lang(q2, q2));
    lemma_cat_sub(y, yn, q1, q1);
    lemma_cat_sub(q1, q1, cat(y, q1), cat(yn, q1));
    lemma_cat_sub(y, yn, q2, q2);
    lemma_cat_sub(q2, q2, cat(y, q2), cat(yn, q2));
    let a1 = alt(cat(q1, cat(y, q1)), cat(q2, cat(y, q2)));
    let a2 = alt(cat(q1, cat(yn, q1)), cat(q2, cat(yn, q2)));
    assert(sub_lang(a1, a2));
    let eq = pruvo_xml_spec::prolog::p_eq();
    assert(sub_lang(eq, eq));
    lemma_cat_sub(eq, eq, a1, a2);
    let sl = lit(str("standalone"));
    assert(sub_lang(sl, sl));
    lemma_cat_sub(sl, sl, cat(eq, a1), cat(eq, a2));
    assert(sub_lang(p_s(), p_s()));
    lemma_cat_sub(p_s(), p_s(), cat(sl, cat(eq, a1)), cat(sl, cat(eq, a2)));
    assert(sub_lang(sd_decl_yes(), p_sd_decl()));
    assert(sub_lang(sd_decl_yes(), opt(p_sd_decl())));
    let tail = cat(opt(p_s()), lit(str("?>")));
    assert(sub_lang(tail, tail));
    lemma_cat_sub(sd_decl_yes(), opt(p_sd_decl()), tail, tail);
    let enc = opt(pruvo_xml_spec::encoding::p_encoding_decl());
    assert(sub_lang(enc, enc));
    lemma_cat_sub(enc, enc, cat(sd_decl_yes(), tail), cat(opt(p_sd_decl()), tail));
    let ver = pruvo_xml_spec::prolog::p_version_info();
    assert(sub_lang(ver, ver));
    lemma_cat_sub(ver, ver, cat(enc, cat(sd_decl_yes(), tail)), cat(enc, cat(opt(p_sd_decl()), tail)));
    let op = lit(str("<?xml"));
    assert(sub_lang(op, op));
    lemma_cat_sub(op, op, cat(ver, cat(enc, cat(sd_decl_yes(), tail))), cat(ver, cat(enc, cat(opt(p_sd_decl()), tail))));
}

/// The document is standalone (`params::doc_standalone`) exactly when the skeleton's XML
/// declaration says `standalone='yes'`.
pub proof fn lemma_doc_sa(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        doc_standalone(t) == skel_sa(t, s),
        s.xml_end > 0 ==> p_xml_decl()(t.subrange(0, s.xml_end as int)),
{
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    lemma_skel_parts(t, s);
    let p = skel_pp(s);
    if s.xml_end > 0 {
        assert(opt(p_xml_decl())(t.subrange(0, p.0)));
    }
    if skel_sa(t, s) {
        assert(xml_decl_standalone()(t.subrange(0, s.xml_end as int)));
    }
    if doc_standalone(t) {
        let k = choose|k: int| 0 <= k <= t.len() && #[trigger] xml_decl_standalone()(t.subrange(0, k));
        lemma_sa_sub();
        assert(p_xml_decl()(t.subrange(0, k)));
        if k == 0 {
            reveal_strlit("<?xml");
            let w = t.subrange(0, k);
            let rest = cat(
                pruvo_xml_spec::prolog::p_version_info(),
                cat(opt(pruvo_xml_spec::encoding::p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))),
            );
            assert(w.subrange(0, 0) =~= w);
            let l = lemma_mid(lit(str("<?xml")), rest, w, 0, 0);
            assert(w.subrange(0, l).len() == 0);
        }
        lemma_prolog_decl_at(x, t, i, p, k);
    }
}

// --- The DTD as read -----------------------------------------------------------------------------------

/// The DTD as read, when the reading succeeds, splits into declarations and white space.
pub proof fn lemma_read_atoms(sa: bool, x: Seq<u32>)
    ensures
        dtd_read(sa, x) matches Read::Ok(o, _) ==> atoms(o),
{
    if exists|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) {
        let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
        lemma_text_atoms(f, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), x);
    }
}

/// An empty DTD binds nothing.
proof fn lemma_empty_binds(n: Seq<u32>, def: Lang)
    ensures
        !ge_binds(Seq::<u32>::empty(), n, def),
{
    let x = Seq::<u32>::empty();
    let is = pruvo_xml_spec::dtd::p_int_subset();
    let isw = pruvo_xml_spec::entities::int_subset_without_ge(n);
    let gd = pruvo_xml_spec::entities::ge_decl_def(n, def);
    if ge_binds(x, n, def) {
        let a = lemma_mid(isw, cat(gd, is), x, 0, 0);
        let b = lemma_mid(gd, is, x, a, 0);
        crate::gebinds::lemma_gdd(n, def, x.subrange(a, b));
        crate::entnames::lemma_ge_named_markup(n, x.subrange(a, b));
        let r = crate::entnames::lemma_ge_shape(x.subrange(a, b));
    }
}

/// A list of names right for the DTD as read `o`: its names are those `o` binds in `def`.
pub open spec fn list_ok(nl: &Names, o: Seq<u32>, def: Lang) -> bool {
    &&& sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int)
    &&& spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int)
    &&& forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_binds(o, n, def)
}

/// An empty list.
fn empty_list() -> (r: Names)
    ensures
        r.u@.len() == 0,
        r.v@.len() == 0,
        r.s@.len() == 0,
{
    Names { u: Vec::new(), v: Vec::new(), s: Vec::new(), h: Vec::new() }
}

// --- The constraints over the skeleton -----------------------------------------------------------------

/// The document element each constraint allows is an element.
proof fn lemma_kind_elem_sub(kind: u8, o: Seq<u32>)
    ensures
        sub_lang(kind_elem(kind, o), p_element()),
{
    let nb = not_bound(o, kind_def(kind));
    if kind == 0 {
        lemma_ein_element_in(nb);
        lemma_ein_sub(nb, nb);
    } else {
        lemma_ein_element_att_in(nb);
        lemma_ein_sub(all_names(), nb);
    }
}

/// Each constraint holds of the document exactly when its document element, from the skeleton,
/// is one the constraint allows with the DTD as read from the skeleton's internal subset.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_wfc_k(t: Seq<u32>, s: Skeleton, kind: u8)
    requires
        skeleton_ok(t, s),
        kind <= 2,
    ensures
        wfc_kind(kind)(t) == kind_elem(kind, dtd_text(t, sub_x(t, skel_subset(s))))(
            t.subrange(s.body.el_start as int, s.body.el_end as int),
        ),
{
    let n = t.len() as int;
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    lemma_skel_parts(t, s);
    lemma_wfc_kind(kind, t);
    assert(t.subrange(0, n) =~= t);
    assert(doc_split_raw(t, x, i, j));
    let el = kind_elem(kind, dtd_text(t, x));
    if el(t.subrange(i, j)) {
        lemma_cat_at(el, m, t, i, j, n);
        lemma_cat_at(prolog_with(x), cat(el, m), t, 0, i, n);
        reveal(doc_ok);
        assert(doc_ok(kind, t, x));
    }
    if wfc_kind(kind)(t) {
        let x2 = choose|x2: Seq<u32>| doc_ok(kind, t, x2);
        reveal(doc_ok);
        let el2 = kind_elem(kind, dtd_text(t, x2));
        let q = lemma_mid(prolog_with(x2), cat(el2, m), t, 0, n);
        let r = lemma_mid(el2, m, t, q, n);
        lemma_kind_elem_sub(kind, dtd_text(t, x2));
        assert(p_element()(t.subrange(q, r)));
        assert(doc_split_raw(t, x2, q, r));
        lemma_doc_split_unique(t, x, i, j, x2, q, r);
    }
}

/// The walk with the list `nl` of the names bound in `kind_def(kind)` is the constraint's element.
proof fn lemma_walk_is(kind: u8, nl: &Names, o: Seq<u32>)
    requires
        kind <= 2,
        forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_binds(o, n, kind_def(kind)),
    ensures
        ein(lkc(nl.u@, nl.v@, true, kind != 0), lk(nl.u@, nl.v@, true)) == kind_elem(kind, o),
{
    let nb = not_bound(o, kind_def(kind));
    assert(lk(nl.u@, nl.v@, true) =~= nb);
    if kind == 0 {
        assert(lkc(nl.u@, nl.v@, true, false) =~= nb);
        lemma_ein_element_in(nb);
    } else {
        assert(lkc(nl.u@, nl.v@, true, true) =~= all_names());
        lemma_ein_element_att_in(nb);
    }
}

// --- The three results -------------------------------------------------------------------------------

/// The cost of `kind_results` on the document `t` with the skeleton `s`: reading the standalone
/// declaration, reading the internal subset, gathering and sorting the three lists, and the three
/// walks over the document element.
pub open spec fn kind_cost(t: Seq<u32>, s: Skeleton) -> int {
    let x = sub_x(t, skel_subset(s));
    let l = tree_sum(x, true);
    20 * t.len() + 120 + crate::bind::bind_bound(doc_standalone(t), x) + 61 * l + 3 * sort_bound(3 * l, l) + tree_sum(x, false) + 4 + 3 * (
    mulc(wrate(l), s.body.el_end - s.body.el_start) + 21) + 4
}

/// A walk's rate on a list no longer than `l`.
proof fn lemma_walk_rate(m: nat, l: nat, d: int)
    requires
        m <= l,
        d >= 0,
    ensures
        mulc(wrate(m), d) <= mulc(wrate(l), d),
{
    crate::sortnames::lemma_clog_mono(m, l);
    assert(wrate(m) * d <= wrate(l) * d) by (nonlinear_arith)
        requires
            wrate(m) <= wrate(l),
            d >= 0,
    ;
}

/// The three lists, from Bind's table when the reading succeeds (`ok`), empty otherwise, are right
/// for the DTD as read.
proof fn lemma_lists(ok: bool, sa: bool, xs: Seq<u32>, t: Seq<u32>, o: Seq<u32>, l0: &Names, l1: &Names, l2: &Names)
    requires
        wfc_pes_in_internal_subset()(xs),
        sa == doc_standalone(t),
        ok ==> (dtd_read(sa, xs) matches Read::Ok(o2, _) && o2 == o),
        ok ==> crate::badnames::names_ok(l0, o, pruvo_xml_spec::entities::unparsed_def()) && crate::badnames::names_ok(
            l1,
            o,
            pruvo_xml_spec::entities::external_def(),
        ) && crate::badnames::names_ok(l2, o, pruvo_xml_spec::entities::entity_value_lt()),
        !ok ==> !(dtd_read(sa, xs) is Ok),
        !ok ==> l0.v@.len() == 0 && l0.s@.len() == 0 && l1.v@.len() == 0 && l1.s@.len() == 0 && l2.v@.len() == 0
            && l2.s@.len() == 0,
    ensures
        list_ok(l0, dtd_text(t, xs), kind_def(0)),
        list_ok(l1, dtd_text(t, xs), kind_def(1)),
        list_ok(l2, dtd_text(t, xs), kind_def(2)),
{
    hide(ge_binds);
    hide(crate::badnames::names_ok);
    let o2 = dtd_text(t, xs);
    assert(kind_def(0) == pruvo_xml_spec::entities::unparsed_def());
    assert(kind_def(1) == pruvo_xml_spec::entities::external_def());
    assert(kind_def(2) == pruvo_xml_spec::entities::entity_value_lt());
    if ok {
        lemma_read_atoms(sa, xs);
        assert(o2 == o);
    } else {
        assert(o2 == Seq::<u32>::empty());
    }
    lemma_list_one(ok, o, o2, l0, kind_def(0));
    lemma_list_one(ok, o, o2, l1, kind_def(1));
    lemma_list_one(ok, o, o2, l2, kind_def(2));
}

/// One list, as in `lemma_lists`.
proof fn lemma_list_one(ok: bool, o: Seq<u32>, o2: Seq<u32>, nl: &Names, def: Lang)
    requires
        ok ==> o2 == o && atoms(o) && crate::badnames::names_ok(nl, o, def),
        !ok ==> o2 == Seq::<u32>::empty() && nl.v@.len() == 0 && nl.s@.len() == 0,
    ensures
        list_ok(nl, o2, def),
{
    if ok {
        let b = choose|b: Seq<int>| #[trigger] pruvo_xml_spec::interp::unique::atoms_ok(o, b);
        assert forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_binds(o2, n, def) by {
            lemma_ge_bridge(o, b, n, def);
        }
    } else {
        assert forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_binds(o2, n, def) by {
            lemma_empty_binds(n, def);
        }
        assert(sorted_perm(nl.u@, nl.v@, nl.s@, 0, 0));
    }
}

/// The steps add up to `kind_cost`.
proof fn lemma_cost(t: Seq<u32>, s: Skeleton, c0: nat, c1: nat, c2: nat, c3: nat, c4: nat, c5: nat, m0: nat, m1: nat, m2: nat)
    requires
        c0 <= 20 * t.len() + 120,
        c1 <= crate::bind::bind_bound(doc_standalone(t), sub_x(t, skel_subset(s))),
        ({
            let l = tree_sum(sub_x(t, skel_subset(s)), true);
            &&& c2 <= 61 * l + 3 * sort_bound(3 * l, l) + tree_sum(sub_x(t, skel_subset(s)), false) + 4
            &&& m0 <= l && m1 <= l && m2 <= l
        }),
        s.body.el_start <= s.body.el_end,
        c3 <= mulc(wrate(m0), s.body.el_end - s.body.el_start) + 21,
        c4 <= mulc(wrate(m1), s.body.el_end - s.body.el_start) + 21,
        c5 <= mulc(wrate(m2), s.body.el_end - s.body.el_start) + 21,
    ensures
        c0 + c1 + c2 + c3 + c4 + c5 + 4 <= kind_cost(t, s),
{
    let l = tree_sum(sub_x(t, skel_subset(s)), true);
    let d = s.body.el_end - s.body.el_start;
    lemma_walk_rate(m0, l, d);
    lemma_walk_rate(m1, l, d);
    lemma_walk_rate(m2, l, d);
}

/// WFC Parsed Entity (`r.0`), No External Entity References (`r.1`) and No `<` in Attribute Values
/// (`r.2`) on the document `t` with the skeleton `s`, when its internal subset meets WFC PEs in
/// Internal Subset (the spec rejects the document before these constraints otherwise). The subset is
/// read as the spec reads it, standalone as the document says (`bind::bind_read`); when the reading
/// fails, the DTD as read is empty and binds nothing. What the reading leaves is handed on (`r.4`), for
/// expansion's budgeted reading of the same subset (`dtdb::dtd_b_state`).
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub fn kind_results(t: &[u32], s: &Skeleton) -> (r: (bool, bool, bool, Ghost<nat>, crate::bind::BindOut))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
    ensures
        r.0 == wfc_kind(0)(t@),
        r.1 == wfc_kind(1)(t@),
        r.2 == wfc_kind(2)(t@),
        r.3@ <= kind_cost(t@, *s),
        crate::bind::bout_ok(&r.4, doc_standalone(t@), sub_x(t@, skel_subset(*s))),
{
    hide(wfc_kind);
    hide(kind_elem);
    hide(dtd_read);
    hide(ge_binds);
    hide(mulc);
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost o2 = dtd_text(t@, xs);
    proof {
        lemma_doc_sa(t@, *s);
        lemma_wfc_k(t@, *s, 0);
        lemma_wfc_k(t@, *s, 1);
        lemma_wfc_k(t@, *s, 2);
    }
    let (sa, Ghost(c0)) = if s.xml_end > 0 {
        xml_standalone(t, s.xml_end)
    } else {
        (false, Ghost(0nat))
    };
    let x: &[u32] = match &s.doctype {
        Some(d) => match &d.subset {
            Some(sub) => {
                proof {
                    assert(crate::skeleton::subset_ok(t@, d.subset, d.name_end as int, d.end as int));
                }
                slice_subrange(t, sub.start, sub.end)
            },
            None => slice_subrange(t, 0, 0),
        },
        None => slice_subrange(t, 0, 0),
    };
    proof {
        assert(x@ =~= xs);
        assert(sa == doc_standalone(t@));
    }
    let (rd, Ghost(o), _cut, Ghost(c1), out) = bind_read(x, sa);
    let (l0, l1, l2, Ghost(c2)) = if let RdX::Ok = rd {
        bad_names(&out.tr, &out.ge, Ghost(o), out.tv)
    } else {
        (empty_list(), empty_list(), empty_list(), Ghost(0nat))
    };
    proof {
        lemma_lists(rd is Ok, sa, xs, t@, o, &l0, &l1, &l2);
        let l = tree_sum(xs, true);
        lemma_walk_is(0, &l0, o2);
        lemma_walk_is(1, &l1, o2);
        lemma_walk_is(2, &l2, o2);
    }
    let (r0, Ghost(c3)) = names_walk(t, &s.body, l0.u.as_slice(), l0.v.as_slice(), l0.s.as_slice(), true, false);
    let (r1, Ghost(c4)) = names_walk(t, &s.body, l1.u.as_slice(), l1.v.as_slice(), l1.s.as_slice(), true, true);
    let (r2, Ghost(c5)) = names_walk(t, &s.body, l2.u.as_slice(), l2.v.as_slice(), l2.s.as_slice(), true, true);
    proof {
        lemma_cost(t@, *s, c0, c1, c2, c3, c4, c5, l0.v@.len() as nat, l1.v@.len() as nat, l2.v@.len() as nat);
    }
    proof {
        assert(crate::bind::bout_ok(&out, sa, xs)) by {
            reveal(crate::bind::bout_ok);
        }
    }
    (r0, r1, r2, Ghost(c0 + c1 + c2 + c3 + c4 + c5 + 4), out)
}

} // verus!
