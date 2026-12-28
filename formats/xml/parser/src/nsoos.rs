//! The namespace name rules and `OUT-OF-SCOPE-UNREAD-ENTITY` of a document within budget (decision
//! 0018, step 6c): `outcome::ns_qnames`, `outcome::ns_ncnames` and `tree::out_of_scope_unread`. The
//! DTD side of the name rules (`nsstage`), the rule (`oosb::oos_x`), and, when the document has a
//! tree, which is when it does not break the rule, the tree side (`nstree`) and the PI targets of
//! the `Misc` around the document element (`nsmisc`).

use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
#[cfg(verus_only)]
use crate::nametrace::ev_seg;
use crate::nsmisc::misc_pis;
#[cfg(verus_only)]
use crate::nsmisc::misc1_end;
#[cfg(verus_only)]
use crate::nstree::own_at;
#[cfg(verus_only)]
use crate::ownitems::{pi_ok_f, tag_qn_f};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
use crate::xresult::XGraph;
#[cfg(verus_only)]
use crate::xresult::xgraph_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::{doc_model, quoted_value, xml_decl_of};
#[cfg(verus_only)]
use pruvo_xml_spec::docmodel::{misc_t, miscs_of};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{doc_split_raw, element_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::itemreach::content_reach;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::t4a::p_doc_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::treeitems::own_all;
#[cfg(verus_only)]
use pruvo_xml_spec::model::{Document, XmlDeclaration};
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::misc_pi_targets;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{tree_pi_targets, tree_qnames};
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
#[cfg(verus_only)]
use pruvo_xml_spec::nsnames::{dtd_ncnames, dtd_qnames};
#[cfg(verus_only)]
use pruvo_xml_spec::outcome::{ns_ncnames, ns_qnames, split_at};
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_text;
#[cfg(verus_only)]
use pruvo_xml_spec::traced::in_t_star;
use pruvo_xml_spec::tree::RawNode;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{RawElement, doc_tree, out_of_scope_unread};
use vstd::prelude::*;

verus! {

/// What `misc_all` returns: whether the PI targets are `NCName`s, the three runs as nodes, and the
/// cost.
pub type MiscRuns = (bool, Ghost<Seq<RawNode>>, Ghost<Seq<RawNode>>, Ghost<Seq<RawNode>>, Ghost<nat>);

/// **The PI targets of the `Misc` around the document element**: before it (after the XML
/// declaration, and after the document type declaration if any) and after it. `r.1` to `r.3` are the
/// three runs read as nodes. At most `6 * t.len() + 3` steps.
#[verifier::spinoff_prover]
// `m1e` and `d` are read only by ghost arguments, which normal builds erase.
#[allow(unused_variables)]
pub fn misc_all(t: &[u32], s: &Skeleton) -> (r: MiscRuns)
    requires
        skeleton_ok(t@, *s),
    ensures
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t@.subrange(s.xml_end as int, misc1_end(*s)), o) ==> o == r.1@,
        in_t_star(misc_t(), t@.subrange(s.xml_end as int, misc1_end(*s)), r.1@),
        match s.doctype {
            Some(d) => (forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t@.subrange(d.end as int, s.body.el_start as int), o) ==> o == r.2@)
                && in_t_star(misc_t(), t@.subrange(d.end as int, s.body.el_start as int), r.2@),
            None => r.2@ == Seq::<RawNode>::empty(),
        },
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), t@.subrange(s.body.el_end as int, t@.len() as int), o) ==> o == r.3@,
        in_t_star(misc_t(), t@.subrange(s.body.el_end as int, t@.len() as int), r.3@),
        r.0 == (misc_pi_targets(miscs_of(r.1@ + r.2@)) && misc_pi_targets(miscs_of(r.3@))),
        r.4@ <= 6 * t@.len() + 3,
{
    let ghost e1 = misc1_end(*s);
    let m1e = match &s.doctype {
        Some(d) => d.start,
        None => s.body.el_start,
    };
    let (a, Ghost(o1), Ghost(c1)) = misc_pis(t, s.misc1.as_slice(), Ghost(s.xml_end as int), Ghost(m1e as int));
    let (b, Ghost(o2), Ghost(c2)) = match &s.doctype {
        Some(d) => misc_pis(t, s.misc2.as_slice(), Ghost(d.end as int), Ghost(s.body.el_start as int)),
        None => (true, Ghost(Seq::<RawNode>::empty()), Ghost(0nat)),
    };
    let (c, Ghost(oa), Ghost(c3)) = misc_pis(t, s.body.misc.as_slice(), Ghost(s.body.el_end as int), Ghost(t.len() as int));
    proof {
        assert(m1e == e1);
        crate::nsmisc::lemma_mpt_cat(o1, o2);
        if s.doctype is None {
            assert(o2 == Seq::<RawNode>::empty());
            assert(miscs_of(o2) =~= Seq::empty()) by {
                reveal_with_fuel(miscs_of, 1);
            }
        }
    }
    (a && b && c, Ghost(o1), Ghost(o2), Ghost(oa), Ghost(c1 + c2 + c3))
}

/// A split of a concatenation.
proof fn lemma_cat_at(a: pruvo_xml_spec::grammar::Lang, b: pruvo_xml_spec::grammar::Lang, s: Seq<u32>) -> (i: int)
    requires
        pruvo_xml_spec::grammar::cat(a, b)(s),
    ensures
        0 <= i <= s.len(),
        a(s.subrange(0, i)),
        b(s.subrange(i, s.len() as int)),
{
    choose|i: int| 0 <= i <= s.len() && a(s.subrange(0, i)) && b(s.subrange(i, s.len() as int))
}

/// An [23] `XMLDecl` has values (`docmodel::xml_decl_of`).
#[verifier::spinoff_prover]
pub proof fn lemma_xml_decl_exists(s: Seq<u32>) -> (d: XmlDeclaration)
    requires
        pruvo_xml_spec::prolog::p_xml_decl()(s),
    ensures
        xml_decl_of(s, d),
{
    use pruvo_xml_spec::grammar::{cat, lit, opt, str};
    use pruvo_xml_spec::prolog::{p_version_info, p_sd_decl};
    use pruvo_xml_spec::encoding::p_encoding_decl;
    use pruvo_xml_spec::common::p_s;
    hide(p_version_info);
    hide(p_encoding_decl);
    hide(p_sd_decl);
    hide(p_s);
    hide(quoted_value);
    hide(cat);
    hide(opt);
    reveal_strlit("<?xml");
    reveal_strlit("?>");
    let i0 = lemma_cat_at(
        lit(str("<?xml")),
        cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>")))))),
        s,
    );
    let s1 = s.subrange(i0, s.len() as int);
    let i1 = lemma_cat_at(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))), s1);
    let a = s1.subrange(0, i1);
    let s2 = s1.subrange(i1, s1.len() as int);
    let i2 = lemma_cat_at(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>")))), s2);
    let b = s2.subrange(0, i2);
    let s3 = s2.subrange(i2, s2.len() as int);
    let i3 = lemma_cat_at(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))), s3);
    let c = s3.subrange(0, i3);
    let s4 = s3.subrange(i3, s3.len() as int);
    let i4 = lemma_cat_at(opt(p_s()), lit(str("?>")), s4);
    let e = s4.subrange(0, i4);
    assert(s.subrange(0, i0) == str("<?xml"));
    assert(s4.subrange(i4, s4.len() as int) == str("?>"));
    assert(s =~= s.subrange(0, i0) + a + b + c + e + s4.subrange(i4, s4.len() as int));
    let d = XmlDeclaration {
        version: quoted_value(a),
        encoding: if b.len() == 0 {
            None
        } else {
            Some(quoted_value(b))
        },
        standalone: if c.len() == 0 {
            None
        } else {
            Some(quoted_value(c) == str("yes"))
        },
    };
    assert(xml_decl_of(s, d));
    d
}

/// **A document with a tree has a `model::Document`**, from the skeleton and the runs of `Misc`.
pub proof fn lemma_model_exists(src: Seq<u32>, sk: Skeleton, e: RawElement, o1: Seq<RawNode>, o2: Seq<RawNode>, oa: Seq<RawNode>)
    requires
        skeleton_ok(le_norm(src), sk),
        doc_tree(src, e),
        in_t_star(misc_t(), le_norm(src).subrange(sk.xml_end as int, misc1_end(sk)), o1),
        match sk.doctype {
            Some(d) => in_t_star(misc_t(), le_norm(src).subrange(d.end as int, sk.body.el_start as int), o2),
            None => o2 == Seq::<RawNode>::empty(),
        },
        in_t_star(misc_t(), le_norm(src).subrange(sk.body.el_end as int, le_norm(src).len() as int), oa),
    ensures
        exists|d: Document| #[trigger] doc_model(src, d),
{
    let t = le_norm(src);
    crate::entexempt::lemma_skel_parts(t, sk);
    let (a, b, c) = crate::entexempt::skel_pp(sk);
    let xd = if a > 0 {
        Some(lemma_xml_decl_exists(t.subrange(0, a)))
    } else {
        None
    };
    assert(pruvo_xml_spec::interp::docmodel::doc_found(src, sub_x(t, skel_subset(sk)), sk.body.el_start as int, sk.body.el_end as int, a, b, c, xd, o1, o2, oa));
    pruvo_xml_spec::interp::docmodel::lemma_doc_exists(src, sub_x(t, skel_subset(sk)), sk.body.el_start as int, sk.body.el_end as int, a, b, c, xd, o1, o2, oa, e);
}

/// The tree side's preconditions: the replacement texts the document element reaches in content
/// have names traces (`nstree::has_nt`).
pub open spec fn tree_ctx(src: Seq<u32>, xs: Seq<u32>, i: int, j: int, evs: Seq<crate::element::Event>, atts: Seq<crate::atts::Att>, ns: Seq<RefT>) -> bool {
    let t = le_norm(src);
    &&& doc_split_raw(t, xs, i, j)
    &&& p_element()(t.subrange(i, j))
    &&& 0 <= i <= j <= t.len()
    &&& crate::element::tiles(t, evs, i, j)
    &&& crate::element::tags_atts(t, evs, atts)
    &&& element_refs()(t.subrange(i, j), ns)
    &&& wfc_pes_in_internal_subset()(xs)
    &&& forall|n: Seq<u32>| #[trigger] content_reach(dtd_text(t, xs), ns, n) ==> crate::nstree::has_nt(dtd_text(t, xs), n)
}

/// **`NS-P-7-QNAME` on the document**, from the DTD side, the rule, and the tree side.
#[verifier::spinoff_prover]
pub proof fn lemma_qn(
    src: Seq<u32>,
    xs: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    atts: Seq<crate::atts::Att>,
    ns: Seq<RefT>,
    dq: bool,
    tq: bool,
    oos: bool,
)
    requires
        tree_ctx(src, xs, i, j, evs, atts, ns),
        p_doc_ok(le_norm(src)),
        dq == forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(le_norm(src), x, i2, j2) ==> dtd_qnames(le_norm(src), x, i2),
        oos == out_of_scope_unread(src),
        tq == (own_all(true, tag_qn_f(), ev_seg(le_norm(src), evs, 0, evs.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(dtd_text(le_norm(src), xs), ns, n) ==> own_at(true, tag_qn_f(), dtd_text(le_norm(src), xs), n)),
    ensures
        ns_qnames(src) == (dq && (oos || tq)),
{
    let t = le_norm(src);
    assert(split_at(t, xs, i, j));
    assert(dq == dtd_qnames(t, xs, i)) by {
        assert forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t, x, i2, j2) implies x == xs && i2 == i && j2 == j by {
            pruvo_xml_spec::interp::split::lemma_doc_split_unique(t, xs, i, j, x, i2, j2);
        }
    }
    if oos {
        assert forall|e: RawElement| !#[trigger] doc_tree(src, e) by {
            if doc_tree(src, e) {
                pruvo_xml_spec::interp::notree::lemma_tree_not_out_of_scope(src, e);
            }
        }
    } else if dq {
        assert forall|e: RawElement| #[trigger] doc_tree(src, e) implies tree_qnames(e) == tq by {
            crate::nstree::lemma_tree_qnames_own(src, e, xs, i, j, evs, atts, ns);
        }
        pruvo_xml_spec::interp::treeexists::lemma_tree_exists(src);
    }
}

/// The trees' PI targets, when the document has a tree.
#[verifier::spinoff_prover]
proof fn lemma_nc_tree(src: Seq<u32>, xs: Seq<u32>, i: int, j: int, evs: Seq<crate::element::Event>, atts: Seq<crate::atts::Att>, ns: Seq<RefT>, tp: bool)
    requires
        tree_ctx(src, xs, i, j, evs, atts, ns),
        exists|e: RawElement| #[trigger] doc_tree(src, e),
        tp == (own_all(false, pi_ok_f(), ev_seg(le_norm(src), evs, 0, evs.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(dtd_text(le_norm(src), xs), ns, n) ==> own_at(false, pi_ok_f(), dtd_text(le_norm(src), xs), n)),
    ensures
        (forall|e: RawElement| #[trigger] doc_tree(src, e) ==> tree_pi_targets(e)) == tp,
{
    hide(tree_pi_targets);
    let e = choose|e: RawElement| #[trigger] doc_tree(src, e);
    crate::nstree::lemma_tree_pis_own(src, e, xs, i, j, evs, ns);
    assert forall|e2: RawElement| #[trigger] doc_tree(src, e2) implies tree_pi_targets(e2) == tp by {
        crate::nstree::lemma_tree_pis_own(src, e2, xs, i, j, evs, ns);
    }
}

/// The models' `Misc` PI targets, when the document has a tree.
#[verifier::spinoff_prover]
proof fn lemma_nc_model(src: Seq<u32>, sk: Skeleton, o1: Seq<RawNode>, o2: Seq<RawNode>, oa: Seq<RawNode>, m: bool)
    requires
        skeleton_ok(le_norm(src), sk),
        exists|e: RawElement| #[trigger] doc_tree(src, e),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(sk.xml_end as int, misc1_end(sk)), o) ==> o == o1,
        in_t_star(misc_t(), le_norm(src).subrange(sk.xml_end as int, misc1_end(sk)), o1),
        match sk.doctype {
            Some(d) => (forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(d.end as int, sk.body.el_start as int), o) ==> o == o2)
                && in_t_star(misc_t(), le_norm(src).subrange(d.end as int, sk.body.el_start as int), o2),
            None => o2 == Seq::<RawNode>::empty(),
        },
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(sk.body.el_end as int, le_norm(src).len() as int), o) ==> o == oa,
        in_t_star(misc_t(), le_norm(src).subrange(sk.body.el_end as int, le_norm(src).len() as int), oa),
        m == (misc_pi_targets(miscs_of(o1 + o2)) && misc_pi_targets(miscs_of(oa))),
    ensures
        (forall|d: Document| #[trigger] doc_model(src, d) ==> misc_pi_targets(d.misc_before_root) && misc_pi_targets(d.misc_after_root)) == m,
{
    hide(doc_model);
    hide(misc_pi_targets);
    let e = choose|e: RawElement| #[trigger] doc_tree(src, e);
    lemma_model_exists(src, sk, e, o1, o2, oa);
    assert forall|d: Document| #[trigger] doc_model(src, d) implies (misc_pi_targets(d.misc_before_root) && misc_pi_targets(d.misc_after_root)) == m by {
        crate::nsmisc::lemma_doc_miscs(src, sk, d, o1, o2, oa);
    }
}

/// **`NS-P-4-NCNAME` on the document**, from the DTD side, the rule, the tree side and the `Misc`.
#[verifier::spinoff_prover]
pub proof fn lemma_nc(
    src: Seq<u32>,
    sk: Skeleton,
    xs: Seq<u32>,
    i: int,
    j: int,
    evs: Seq<crate::element::Event>,
    atts: Seq<crate::atts::Att>,
    ns: Seq<RefT>,
    dn: bool,
    tp: bool,
    m: bool,
    o1: Seq<RawNode>,
    o2: Seq<RawNode>,
    oa: Seq<RawNode>,
    oos: bool,
)
    requires
        tree_ctx(src, xs, i, j, evs, atts, ns),
        skeleton_ok(le_norm(src), sk),
        p_doc_ok(le_norm(src)),
        dn == forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(le_norm(src), x, i2, j2) ==> dtd_ncnames(le_norm(src), x, i2, j2),
        oos == out_of_scope_unread(src),
        tp == (own_all(false, pi_ok_f(), ev_seg(le_norm(src), evs, 0, evs.len() as int)) && forall|n: Seq<u32>|
            #[trigger] content_reach(dtd_text(le_norm(src), xs), ns, n) ==> own_at(false, pi_ok_f(), dtd_text(le_norm(src), xs), n)),
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(sk.xml_end as int, misc1_end(sk)), o) ==> o == o1,
        in_t_star(misc_t(), le_norm(src).subrange(sk.xml_end as int, misc1_end(sk)), o1),
        match sk.doctype {
            Some(d) => (forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(d.end as int, sk.body.el_start as int), o) ==> o == o2)
                && in_t_star(misc_t(), le_norm(src).subrange(d.end as int, sk.body.el_start as int), o2),
            None => o2 == Seq::<RawNode>::empty(),
        },
        forall|o: Seq<RawNode>| #[trigger] in_t_star(misc_t(), le_norm(src).subrange(sk.body.el_end as int, le_norm(src).len() as int), o) ==> o == oa,
        in_t_star(misc_t(), le_norm(src).subrange(sk.body.el_end as int, le_norm(src).len() as int), oa),
        m == (misc_pi_targets(miscs_of(o1 + o2)) && misc_pi_targets(miscs_of(oa))),
    ensures
        ns_ncnames(src) == (dn && (oos || (tp && m))),
{
    hide(skeleton_ok);
    hide(doc_model);
    hide(doc_tree);
    hide(out_of_scope_unread);
    hide(tree_pi_targets);
    hide(misc_pi_targets);
    hide(in_t_star);
    hide(own_all);
    hide(own_at);
    hide(p_doc_ok);
    if oos {
        assert forall|e: RawElement| !#[trigger] doc_tree(src, e) by {
            if doc_tree(src, e) {
                pruvo_xml_spec::interp::notree::lemma_tree_not_out_of_scope(src, e);
            }
        }
        assert forall|d: Document| !#[trigger] doc_model(src, d) by {
            reveal(doc_model);
        }
    } else {
        pruvo_xml_spec::interp::treeexists::lemma_tree_exists(src);
        lemma_nc_tree(src, xs, i, j, evs, atts, ns, tp);
        lemma_nc_model(src, sk, o1, o2, oa, m);
    }
}

/// The cost of `ns_oos`.
pub open spec fn ns_oos_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph) -> int {
    let el = s.body.el_end - s.body.el_start;
    let lg = crate::sortnames::clog(xg.gn.names.v@.len() as nat) as int;
    let w = crate::rgraph::rw(xg.rts@, xg.rts@.len() as int);
    let n = xg.rts@.len() as int;
    crate::nsstage::ns_dtd_cost(t.len() as int, o.len() as int) + crate::oosa::unread_a_cost(el, n, w, lg) + crate::oosb::unread_b_cost(t, s, o, d, xg)
        + crate::nstree::tree_names_cost(el, lg, w, n) + 6 * t.len() + 6
}

/// Without a document type declaration, once expansion is within budget no reference is unread
/// (`nodtd::lemma_oos_nodtd`), and the costs of the check left out are not negative.
#[verifier::spinoff_prover]
proof fn lemma_nd_oos(src: Seq<u32>, t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, xg: &XGraph, ns: Seq<RefT>)
    requires
        t == le_norm(src),
        skeleton_ok(t, s),
        s.doctype is None,
        pruvo_xml_spec::expansion::spec_expansion_result(t, b) is WithinBudget,
        element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
    ensures
        !out_of_scope_unread(src),
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_qnames(t, x, i),
        forall|x: Seq<u32>, i: int, j: int| #[trigger] split_at(t, x, i, j) ==> dtd_ncnames(t, x, i, j),
        crate::oosb::unread_b_cost(t, s, o, d, xg) >= 0,
        crate::oosa::unread_a_cost(
            s.body.el_end - s.body.el_start,
            xg.rts@.len() as int,
            crate::rgraph::rw(xg.rts@, xg.rts@.len() as int),
            crate::sortnames::clog(xg.gn.names.v@.len() as nat) as int,
        ) >= 0,
{
    hide(out_of_scope_unread);
    crate::nodtd::lemma_expansion_nodtd(t, s, b, ns);
    crate::nodtd::lemma_oos_nodtd(src, s, ns);
    reveal(crate::nodtd::nd_ok);
    reveal(out_of_scope_unread);
    crate::nodtd::lemma_ns_dtd_nodtd(t, s);
    let ncn = pruvo_xml_spec::nsnames::names_of(pruvo_xml_spec::namespaces::ns_p_nc_name());
    crate::refsin::lemma_element_in_refs(ncn, t.subrange(s.body.el_start as int, s.body.el_end as int), ns);
    assert forall|k: int| 0 <= k < ns.len() implies #[trigger] ncn(ns[k].1) by {
        assert(pruvo_xml_spec::entities::predefined_entity(ns[k].1));
        crate::refsin::lemma_predefined_nc_name(ns[k].1);
    }
    assert(crate::refsin::pok(ncn, ns));
    let el = s.body.el_end - s.body.el_start;
    assert(el >= 0) by {
        reveal(skeleton_ok);
    }
    let n = xg.rts@.len() as int;
    let r = crate::rgraph::rw(xg.rts@, n);
    crate::dfltall::lemma_rw_nonneg(xg.rts@, n);
    let lg = crate::sortnames::clog(xg.gn.names.v@.len() as nat) as int;
    assert((lg + 1) * (10 * el) >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            el >= 0,
    ;
    assert((10 * lg + 810) * r >= 0) by (nonlinear_arith)
        requires
            lg >= 0,
            r >= 0,
    ;
    assert(crate::oosa::unread_a_cost(el, n, r, lg) >= 0);
    let rs = pruvo_xml_spec::params::dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    let lt = crate::dtree::lens(d.tv@);
    let nn = d.ge.gnm@.len() as nat;
    let ol = o.len() as int;
    let cl = crate::sortnames::clog(lt) as int;
    assert((10 * cl + 2004) * r >= 0 && (cl + 1) * (5 * ol + 12 * lt) >= 0) by (nonlinear_arith)
        requires
            cl >= 0,
            r >= 0,
            ol >= 0,
    ;
    assert(crate::sortnames::sort_bound(3 * lt, lt) >= 0);
    assert((10 * cl + 811) * r >= 0 && (cl + 1) * (10 * ol) >= 0) by (nonlinear_arith)
        requires
            cl >= 0,
            r >= 0,
            ol >= 0,
    ;
    let ub = crate::dfltall::root_bound(nn, lt, d.tv@.len(), r, ol) + crate::oosbroot::mark_extra(lt, r, nn, ol);
    assert(ub >= 0);
    let dn = crate::theorems::roots_with_refs(rs, rs.len() as int);
    assert(dn * ub >= 0) by (nonlinear_arith)
        requires
            dn >= 0,
            ub >= 0,
    ;
    let k = crate::oosb::grp_cap(t, s, o, d);
    let l = crate::oosb::len_cap(t, d);
    let cr = crate::oosbwalk::cb_rate(l, k);
    assert(cr * r >= 0 && (6 * cr + 58) * n >= 0) by (nonlinear_arith)
        requires
            r >= 0,
            n >= 0,
    ;
    let bw = crate::oosbwalk::bw_rate(l, k);
    assert(bw * el >= 0 && (lg + 1) * (5 * el) >= 0) by (nonlinear_arith)
        requires
            el >= 0,
            lg >= 0,
    ;
    assert(crate::oosb::unread_b_cost(t, s, o, d, xg) >= 0);
}

/// `ns_oos` without a document type declaration, once expansion is within budget: every
/// reference names a predefined entity (`lemma_nd_oos`), so neither the DTD side of the name
/// rules nor the unread-entity check needs a walk.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
#[allow(clippy::too_many_arguments, unused_variables)]
fn ns_oos_nd(
    t: &[u32],
    s: &Skeleton,
    Ghost(b): Ghost<Budget>,
    o: &[u32],
    d: &DtdRest,
    xg: &XGraph,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(src): Ghost<Seq<u32>>,
) -> (r: (bool, bool, bool, Ghost<nat>))
    requires
        t@ == le_norm(src),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        p_doc_ok(t@),
        s.doctype is None,
        pruvo_xml_spec::expansion::spec_expansion_result(t@, b) is WithinBudget,
    ensures
        r.0 == ns_qnames(src),
        r.1 == ns_ncnames(src),
        r.2 == out_of_scope_unread(src),
        r.3@ <= ns_oos_cost(t@, *s, o@, d, xg),
{
    hide(skeleton_ok);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(crate::rgraph::path_ctx);
    hide(p_doc_ok);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(own_all);
    hide(own_at);
    hide(content_reach);
    hide(misc_pi_targets);
    hide(in_t_star);
    hide(dtd_qnames);
    hide(dtd_ncnames);
    hide(tree_ctx);
    hide(crate::oosb::unread_b_cost);
    hide(crate::oosa::unread_a_cost);
    hide(crate::nstree::tree_names_cost);
    hide(crate::nsstage::ns_dtd_cost);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost i = s.body.el_start;
    let ghost j = s.body.el_end;
    proof {
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        crate::oosa::lemma_unread_ctx(t@, *s, b, o@, d, xg, bs);
        crate::oosb::lemma_body(t@, *s);
        assert(crate::skeleton::body_ok(t@, s.body)) by {
            reveal(skeleton_ok);
        }
        assert(crate::rgraph::path_ctx(&xg.gr, xg.rts@, &d.ge, o@, bs));
    }
    // Without a document type declaration, once expansion is within budget every reference
    // names a predefined entity: the DTD side of the name rules holds, since those names are
    // NCNames, and no reference is unread (decision 0027).
    let (dq, dn, oos) = (true, true, false);
    proof {
        assert forall|ns: Seq<RefT>, n: Seq<u32>|
            #[trigger] element_refs()(t@.subrange(i as int, j as int), ns) && #[trigger] content_reach(o@, ns, n) implies crate::nstree::rt_content(o@)(n) by {
            crate::oosb::lemma_rt_content(t@, xs, i as int, j as int, ns, n);
        }
    }
    let (tq, tp, Ghost(ns), Ghost(c2)) = crate::nstree::tree_names_x(
        t,
        &s.body,
        xg.roots.as_slice(),
        Ghost(xg.rns@),
        &xg.gr,
        xg.rts.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        Ghost(o@),
        Ghost(bs),
    );
    let (m, Ghost(o1), Ghost(o2), Ghost(oa), Ghost(c3)) = misc_all(t, s);
    proof {
        assert(tree_ctx(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns)) by {
            reveal(tree_ctx);
        }
        {
            lemma_nd_oos(src, t@, *s, b, o@, d, xg, ns);
            assert(dq == forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t@, x, i2, j2) ==> dtd_qnames(t@, x, i2));
            assert(dn == forall|x: Seq<u32>, i2: int, j2: int| #[trigger] split_at(t@, x, i2, j2) ==> dtd_ncnames(t@, x, i2, j2));
        }
        assert(tree_ctx(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns)) by {
            reveal(tree_ctx);
        }
        lemma_qn(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns, dq, tq, oos);
        lemma_nc(src, *s, xs, i as int, j as int, s.body.events@, s.body.atts@, ns, dn, tp, m, o1, o2, oa, oos);
        reveal(ns_oos_cost);
    }
    proof {
        assert(crate::nsstage::ns_dtd_cost(t@.len() as int, o@.len() as int) >= 0) by {
            reveal(crate::nsstage::ns_dtd_cost);
        }
    }
    (dq && (oos || tq), dn && (oos || (tp && m)), oos, Ghost(c2 + c3 + 1))
}


/// **The two namespace name rules and `OUT-OF-SCOPE-UNREAD-ENTITY`** of the document `src`, whose
/// normalized text `t` is within budget: `r.0` is `outcome::ns_qnames`, `r.1` `outcome::ns_ncnames`
/// and `r.2` `tree::out_of_scope_unread`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn ns_oos(
    t: &[u32],
    s: &Skeleton,
    Ghost(b): Ghost<Budget>,
    o: &[u32],
    d: &DtdRest,
    xg: &XGraph,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(src): Ghost<Seq<u32>>,
) -> (r: (bool, bool, bool, Ghost<nat>))
    requires
        t@ == le_norm(src),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o@, d),
        xgraph_ok(d, o@, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
        p_doc_ok(t@),
        s.doctype is None ==> pruvo_xml_spec::expansion::spec_expansion_result(t@, b) is WithinBudget,
    ensures
        r.0 == ns_qnames(src),
        r.1 == ns_ncnames(src),
        r.2 == out_of_scope_unread(src),
        r.3@ <= ns_oos_cost(t@, *s, o@, d, xg),
{
    hide(skeleton_ok);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(crate::rgraph::path_ctx);
    hide(p_doc_ok);
    hide(ns_qnames);
    hide(ns_ncnames);
    hide(out_of_scope_unread);
    hide(own_all);
    hide(own_at);
    hide(content_reach);
    hide(misc_pi_targets);
    hide(in_t_star);
    hide(dtd_qnames);
    hide(dtd_ncnames);
    hide(tree_ctx);
    hide(crate::oosb::unread_b_cost);
    hide(crate::oosa::unread_a_cost);
    hide(crate::nstree::tree_names_cost);
    hide(crate::nsstage::ns_dtd_cost);
    // Without a document type declaration, see `ns_oos_nd` (decision 0027).
    if s.doctype.is_none() {
        let (q, n, u, Ghost(c)) = ns_oos_nd(t, s, Ghost(b), o, d, xg, Ghost(bs), Ghost(src));
        return (q, n, u, Ghost(c));
    }
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost i = s.body.el_start;
    let ghost j = s.body.el_end;
    proof {
        crate::xresult::lemma_split_ctx(t@, *s, b, o@, d);
        crate::oosa::lemma_unread_ctx(t@, *s, b, o@, d, xg, bs);
        crate::oosb::lemma_body(t@, *s);
        assert(crate::skeleton::body_ok(t@, s.body)) by {
            reveal(skeleton_ok);
        }
        assert(crate::rgraph::path_ctx(&xg.gr, xg.rts@, &d.ge, o@, bs));
    }
    let (dq, dn, Ghost(c0)) = crate::nsstage::ns_dtd_stage(t, s, Ghost(b), o, d);
    let (oos, Ghost(c1)) = crate::oosb::oos_x(t, s, Ghost(b), o, d, xg, Ghost(bs), Ghost(src));
    proof {
        assert forall|ns: Seq<RefT>, n: Seq<u32>|
            #[trigger] element_refs()(t@.subrange(i as int, j as int), ns) && #[trigger] content_reach(o@, ns, n) implies crate::nstree::rt_content(o@)(n) by {
            crate::oosb::lemma_rt_content(t@, xs, i as int, j as int, ns, n);
        }
    }
    let (tq, tp, Ghost(ns), Ghost(c2)) = crate::nstree::tree_names_x(
        t,
        &s.body,
        xg.roots.as_slice(),
        Ghost(xg.rns@),
        &xg.gr,
        xg.rts.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        Ghost(o@),
        Ghost(bs),
    );
    let (m, Ghost(o1), Ghost(o2), Ghost(oa), Ghost(c3)) = misc_all(t, s);
    proof {
        assert(tree_ctx(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns)) by {
            reveal(tree_ctx);
        }
        assert(tree_ctx(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns)) by {
            reveal(tree_ctx);
        }
        lemma_qn(src, xs, i as int, j as int, s.body.events@, s.body.atts@, ns, dq, tq, oos);
        lemma_nc(src, *s, xs, i as int, j as int, s.body.events@, s.body.atts@, ns, dn, tp, m, o1, o2, oa, oos);
        reveal(ns_oos_cost);
    }
    (dq && (oos || tq), dn && (oos || (tp && m)), oos, Ghost(c0 + c1 + c2 + c3 + 1))
}

} // verus!
