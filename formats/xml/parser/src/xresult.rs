//! The eight constraints of expansion in order (decision 0018, step 5): after the budgeted reading
//! of the internal subset succeeds, the first of `expansion::constraint(0)` to `constraint(7)` that
//! the document breaks, read off the checks of the earlier stages at the document's one split
//! (`splitok::lemma_parts_ok`).

use crate::atroots::dtd_roots_of;
use crate::badnames::{Names, bad_names};
use crate::declchecks::{RawGraph, doc_declared};
#[cfg(verus_only)]
use crate::declchecks::{declared_all, raw_cost, raw_graph_ok};
use crate::dfltall::dflt_all;
#[cfg(verus_only)]
use crate::dfltall::{root_bound, roots_ok};
#[cfg(verus_only)]
use crate::dfltdecl::atts_ok;
use crate::dfltdecl::dflt_declared;
#[cfg(verus_only)]
use crate::docroots::lemma_element_refs_unique;
use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens};
use crate::entexempt::prolog_exempt_skel;
#[cfg(verus_only)]
use crate::entexempt::{
    dt_g, lemma_dt_g, lemma_dti_dtw, lemma_prolog_decide, lemma_skel_parts, lemma_xs_xd, skel_dg,
    skel_pp, skel_sa,
};
#[cfg(verus_only)]
use crate::entnames::{isw_piece, lemma_isw_iff};
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::gerts::{GeNames, ge_names, ge_rts};
#[cfg(verus_only)]
use crate::getab::names_within;
use crate::legal::elem_legal;
#[cfg(verus_only)]
use crate::namechecks::none_bound;
#[cfg(verus_only)]
use crate::norec::{norec_all, rt_switch_count};
use crate::rgraph::{RGraph, build_graph};
#[cfg(verus_only)]
use crate::rgraph::{esum, path_ctx, rw};
#[cfg(verus_only)]
use crate::rtchecks::all_ok;
use crate::rtchecks::doc_checks;
use crate::rtitems::text_legal;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::sortnames::{clog, sort_bound, wrange};
#[cfg(verus_only)]
use crate::splitok::lemma_parts_ok;
#[cfg(verus_only)]
use crate::theorems::roots_with_refs;
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use crate::toproots::lemma_tops_dtd;
#[cfg(verus_only)]
use pruvo_xml_spec::common::p_s;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::p_encoding_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{
    doctypedecl_internal, doctypedecl_with, empty_when_empty, exactly, int_subset_without_pe,
    prolog_declaring, subset_part, xml_decl_standalone,
};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{external_def, unparsed_def};
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{
    budget_lim, doc_split_raw, element_char_refs, element_refs, int_subset_legal_chars,
};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::constraint;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::cs_legal;
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::split::{lemma_dt_parts, lemma_prolog_parts_unique, prolog_parts};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{doc_standalone, dtd_read, dtd_roots, dtd_text};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{p_misc, p_sd_decl, p_version_info, p_xml_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::references::wfc_legal_character;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Where Entity Declared applies ---------------------------------------------------------------

/// An XML declaration is not empty.
proof fn lemma_xd_nonempty(w: Seq<u32>)
    requires
        p_xml_decl()(w),
    ensures
        w.len() > 0,
{
    hide(p_version_info);
    reveal_strlit("<?xml");
    let n = w.len() as int;
    let rest = cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>"))))));
    assert(w.subrange(0, n) =~= w);
    let k = lemma_mid(lit(str("<?xml")), rest, w, 0, n);
    assert(w.subrange(0, k) == str("<?xml"));
}

/// A `doctypedecl_internal` is in the form `dt_g`.
proof fn lemma_dti_dtg(x: Seq<u32>)
    ensures
        crate::seq::sub_lang(doctypedecl_internal(x), dt_g()),
{
    hide(int_subset_without_pe);
    let kw = lit(str("<!DOCTYPE"));
    let lb = lit(str("["));
    let gt = lit(str(">"));
    let isw = int_subset_without_pe();
    let cl = cat(lit(str("]")), opt(p_s()));
    let spi = subset_part(x, isw);
    let og = opt(cat(lb, cat(isw, cl)));
    assert(crate::seq::sub_lang(exactly(x, isw), isw));
    assert(crate::seq::sub_lang(cl, cl));
    assert(crate::seq::sub_lang(lb, lb));
    crate::seq::lemma_cat_sub(exactly(x, isw), isw, cl, cl);
    crate::seq::lemma_cat_sub(lb, lb, cat(exactly(x, isw), cl), cat(isw, cl));
    assert forall|w: Seq<u32>| #[trigger] spi(w) implies og(w) by {
        if !empty_when_empty(x)(w) {
            assert(cat(lb, cat(exactly(x, isw), cl))(w));
        }
    }
    assert(crate::seq::sub_lang(gt, gt));
    crate::seq::lemma_cat_sub(spi, og, gt, gt);
    assert(crate::seq::sub_lang(opt(p_s()), opt(p_s())));
    crate::seq::lemma_cat_sub(opt(p_s()), opt(p_s()), cat(spi, gt), cat(og, gt));
    assert(crate::seq::sub_lang(p_name_grammar(), p_name_grammar()));
    crate::seq::lemma_cat_sub(p_name_grammar(), p_name_grammar(), cat(opt(p_s()), cat(spi, gt)), cat(opt(p_s()), cat(og, gt)));
    assert(crate::seq::sub_lang(p_s(), p_s()));
    crate::seq::lemma_cat_sub(
        p_s(),
        p_s(),
        cat(p_name_grammar(), cat(opt(p_s()), cat(spi, gt))),
        cat(p_name_grammar(), cat(opt(p_s()), cat(og, gt))),
    );
    assert(crate::seq::sub_lang(kw, kw));
    crate::seq::lemma_cat_sub(
        kw,
        kw,
        cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(spi, gt)))),
        cat(p_s(), cat(p_name_grammar(), cat(opt(p_s()), cat(og, gt)))),
    );
}

/// A prolog in the first form of `prolog_declaring` (no `standalone='yes'` needed) has, as the
/// skeleton reads it, no document type declaration or one in the form `dt_g`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_declaring_a(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
        cat(
            opt(p_xml_decl()),
            cat(
                star(p_misc()),
                alt(cat(doctypedecl_internal(sub_x(t, skel_subset(s))), star(p_misc())), empty_when_empty(sub_x(t, skel_subset(s)))),
            ),
        )(t.subrange(0, s.body.el_start as int)),
    ensures
        skel_dg(t, s),
{
    hide(doctypedecl_internal);
    hide(doctypedecl_with);
    let i = s.body.el_start as int;
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    let ox = opt(p_xml_decl());
    let ti = alt(cat(doctypedecl_internal(x), m), empty_when_empty(x));
    lemma_skel_parts(t, s);
    let pp = skel_pp(s);
    let a = lemma_mid(ox, cat(m, ti), t, 0, i);
    let b = lemma_mid(m, ti, t, a, i);
    if cat(doctypedecl_internal(x), m)(t.subrange(b, i)) {
        let c = lemma_mid(doctypedecl_internal(x), m, t, b, i);
        lemma_dti_dtw(x, t.subrange(b, c));
        let pd = lemma_dt_parts(x, t, b, c);
        assert(prolog_parts(x, t, i, (a, b, c)));
        lemma_prolog_parts_unique(x, t, i, (a, b, c), pp);
        lemma_dti_dtg(x);
        assert(dt_g()(t.subrange(b, c)));
    } else {
        assert(prolog_parts(x, t, i, (a, b, b)));
        lemma_prolog_parts_unique(x, t, i, (a, b, b), pp);
        if s.doctype is Some {
            assert(s.doctype->Some_0.start + 9 < s.doctype->Some_0.end);
        }
    }
}

/// A prolog in the second form of `prolog_declaring` says `standalone='yes'` as the skeleton
/// reads it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_declaring_b(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
        cat(
            xml_decl_standalone(),
            cat(
                star(p_misc()),
                alt(cat(doctypedecl_with(sub_x(t, skel_subset(s))), star(p_misc())), empty_when_empty(sub_x(t, skel_subset(s)))),
            ),
        )(t.subrange(0, s.body.el_start as int)),
    ensures
        skel_sa(t, s),
{
    hide(doctypedecl_with);
    hide(xml_decl_standalone);
    let i = s.body.el_start as int;
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    let xs = xml_decl_standalone();
    let tw = alt(cat(doctypedecl_with(x), m), empty_when_empty(x));
    lemma_skel_parts(t, s);
    let pp = skel_pp(s);
    let a = lemma_mid(xs, cat(m, tw), t, 0, i);
    let b = lemma_mid(m, tw, t, a, i);
    lemma_xs_xd(t.subrange(0, a));
    if cat(doctypedecl_with(x), m)(t.subrange(b, i)) {
        let c = lemma_mid(doctypedecl_with(x), m, t, b, i);
        let pd = lemma_dt_parts(x, t, b, c);
        assert(prolog_parts(x, t, i, (a, b, c)));
        lemma_prolog_parts_unique(x, t, i, (a, b, c), pp);
    } else {
        assert(prolog_parts(x, t, i, (a, b, b)));
        lemma_prolog_parts_unique(x, t, i, (a, b, b), pp);
    }
    lemma_xd_nonempty(t.subrange(0, a));
    assert(a == s.xml_end);
}

/// **WFC Entity Declared applies exactly where the skeleton's prolog is not exempt**: the prolog
/// is in `prolog_declaring` with the skeleton's internal subset when, and only when, it says
/// `standalone='yes'` or has no document type declaration or one in the form `dt_g`.
#[verifier::spinoff_prover]
pub proof fn lemma_declaring_skel(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
    ensures
        prolog_declaring(sub_x(t, skel_subset(s)))(t.subrange(0, s.body.el_start as int)) == (skel_sa(t, s) || skel_dg(t, s)),
{
    hide(doctypedecl_internal);
    hide(doctypedecl_with);
    hide(xml_decl_standalone);
    hide(skel_sa);
    hide(skel_dg);
    lemma_prolog_decide(t, s);
    let x = sub_x(t, skel_subset(s));
    let m = star(p_misc());
    let pt = t.subrange(0, s.body.el_start as int);
    if prolog_declaring(x)(pt) {
        if cat(opt(p_xml_decl()), cat(m, alt(cat(doctypedecl_internal(x), m), empty_when_empty(x))))(pt) {
            lemma_declaring_a(t, s);
        } else {
            lemma_declaring_b(t, s);
        }
    }
}

/// Where the skeleton's prolog says `standalone='yes'` or has a document type declaration in the
/// form `dt_g`, the reading of its internal subset is never cut: it says `standalone='yes'`, or the
/// subset has no parameter-entity reference.
pub proof fn lemma_declaring_uncut(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
        skel_sa(t, s) || skel_dg(t, s),
    ensures
        skel_sa(t, s) || int_subset_without_pe()(sub_x(t, skel_subset(s))),
{
    if !skel_sa(t, s) {
        match s.doctype {
            Some(d) => {
                let x = sub_x(t, d.subset);
                let p = lemma_dt_parts(x, t, d.start as int, d.end as int);
                lemma_dt_g(t, d.start as int, d.end as int, x, p);
            },
            None => {
                assert(star(alt(pruvo_xml_spec::dtd::p_markupdecl(), p_s()))(Seq::<u32>::empty()));
            },
        }
    }
}

// --- The graph over the DTD as read ----------------------------------------------------------------

/// The reference graph over the DTD as read, and the names bound in it: its replacement texts
/// (`gerts::ge_rts`), its sorted names (`ge_names`), the graph (`rgraph::build_graph`), and the
/// names bound to unparsed and to external entities (`badnames::bad_names`).
pub struct XGraph {
    pub rts: Vec<Option<Vec<u32>>>,
    pub gn: GeNames,
    pub gr: RGraph,
    pub unp: Names,
    pub ext: Names,
    /// The document element's roots in `gr` (`docroots::doc_roots`), with its references `rns`:
    /// found once by `ref_checks` (`xroots_ok`) and read by every later stage, which would
    /// otherwise scan the element again. Empty until then.
    pub roots: Vec<usize>,
    pub rns: Ghost<Seq<RefT>>,
    /// The spans of those references in the element (`rtrefs::el_spans`), likewise found once.
    pub spans: Vec<(bool, usize, usize)>,
    /// Each of those references looked up in `gn.names` (`rgraph::rs_ok`), once, by
    /// `docroots::doc_roots`: the stages after expansion read it instead of searching again.
    pub rs: Vec<Option<usize>>,
    /// Where the default values' roots start and end in the DTD as read
    /// (`atroots::dtd_roots_of`), likewise found once by `ref_checks`.
    pub dss: Vec<usize>,
    pub des: Vec<usize>,
}

/// What `ref_checks` ensures of `xg`'s roots: the references of the document element of `t` (with
/// the skeleton `s`), and their nodes in the graph; and the default values' roots.
// Opaque: unfolding it brings `element_refs` into every proof that sees `xstate_ok`; the stages that
// read the roots reveal it.
#[verifier::opaque]
pub open spec fn xroots_ok(t: Seq<u32>, s: Skeleton, d: &DtdRest, xg: &XGraph) -> bool {
    &&& element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), xg.rns@)
    &&& crate::rgraph::edges_ok(xg.roots@, xg.rns@, &d.ge)
    &&& xg.roots@.len() <= s.body.el_end - s.body.el_start
    &&& crate::rtrefs::el_spans(t.subrange(s.body.el_start as int, s.body.el_end as int), xg.spans@)
    &&& xg.rns@ == crate::rtrefs::spans_view(t.subrange(s.body.el_start as int, s.body.el_end as int), xg.spans@)
    &&& xg.roots@.len() <= xg.spans@.len()
    &&& crate::rgraph::rs_ok(&xg.gn.names, t.subrange(s.body.el_start as int, s.body.el_end as int), xg.spans@, xg.rs@)
    &&& crate::atroots::droots_ok(xg.dss@, xg.des@, d.sa, sub_x(t, skel_subset(s)))
}

/// What `doc_graph` ensures of `xg` over the DTD as read `o`, with `bs` its split into
/// declarations and white space.
pub open spec fn xgraph_ok(d: &DtdRest, o: Seq<u32>, xg: &XGraph, bs: Seq<int>) -> bool {
    &&& path_ctx(&xg.gr, xg.rts@, &d.ge, o, bs)
    &&& esum(xg.gr.adj@, xg.gr.adj@.len() as int) <= 2 * rw(xg.rts@, xg.rts@.len() as int)
    &&& crate::rgraph::miss_ok(xg.gr.miss@, xg.rts@, &xg.gn.names, xg.rts@.len() as int)
    &&& crate::rgraph::names_ok(&xg.gn.names, xg.gn.ids@, &d.ge, o)
    &&& crate::badnames::names_ok(&xg.unp, o, unparsed_def())
    &&& crate::badnames::names_ok(&xg.ext, o, external_def())
    &&& xg.gn.names.v@.len() <= lens(d.tv@)
    &&& rw(xg.rts@, xg.rts@.len() as int) <= lens(d.tv@)
    &&& xg.rts@.len() == d.ge.gnm@.len()
    &&& xg.unp.v@.len() <= lens(d.tv@) && xg.ext.v@.len() <= lens(d.tv@)
    &&& wrange(xg.unp.v@, 0, xg.unp.v@.len() as int) <= 3 * lens(d.tv@)
    &&& wrange(xg.ext.v@, 0, xg.ext.v@.len() as int) <= 3 * lens(d.tv@)
}

/// The cost of `doc_graph`.
pub open spec fn graph_cost(d: &DtdRest, xg: &XGraph) -> int {
    let tv = d.tv@;
    let l = lens(tv);
    let w = rw(xg.rts@, xg.rts@.len() as int);
    250 * l + 3 * tv.len() + 2 * d.ge.gnm@.len() + 4 * sort_bound(3 * l, l) + (10 * clog(xg.gn.names.v@.len() as nat) + 1000) * w
        + 6 * xg.rts@.len() + 13
}

/// The reference graph over the DTD as read `o` (`XGraph`), from the tables of the budgeted
/// reading that found it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn doc_graph(d: &DtdRest, Ghost(t): Ghost<Seq<u32>>, Ghost(s): Ghost<Skeleton>, Ghost(b): Ghost<Budget>, Ghost(o): Ghost<Seq<u32>>) -> (r: (
    XGraph,
    Ghost<Seq<int>>,
    Ghost<nat>,
))
    requires
        rest_ok(t, s, b, o, d),
        crate::dtree::size_ok(tree_sum(sub_x(t, skel_subset(s)), true), tree_sum(sub_x(t, skel_subset(s)), false)),
    ensures
        xgraph_ok(d, o, &r.0, r.1@),
        r.2@ <= graph_cost(d, &r.0),
        r.0.dss@.len() == 0 && r.0.des@.len() == 0,
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::gepos::gpos_ok);
    hide(sort_bound);
    hide(path_ctx);
    let ghost tv = d.tv@;
    proof {
        reveal(names_within);
        crate::kindwalk::lemma_read_atoms(d.sa, sub_x(t, skel_subset(s)));
        crate::rgraph::lemma_tab_ok(&d.tr, &d.ge, o, tv);
    }
    let (rts, Ghost(c0)) = ge_rts(&d.tr, &d.ge, Ghost(o), Ghost(tv));
    let (mut gn, Ghost(c1)) = ge_names(&d.tr, &d.ge, Ghost(o), Ghost(tv));
    // The document's references look their names up here, some of them many times.
    let (h, Ghost(c4)) = crate::nameidx::index_of(&gn.names);
    gn.names.h = h;
    let (gr, Ghost(c2)) = build_graph(rts.as_slice(), &gn.names, gn.ids.as_slice(), &d.ge, Ghost(o));
    let (unp, ext, _lt, Ghost(c3)) = bad_names(&d.tr, &d.ge, Ghost(o), Ghost(tv));
    let ghost bs = choose|b: Seq<int>| #[trigger] atoms_ok(o, b);
    proof {
        reveal(rt_ok);
        reveal(path_ctx);
        assert(path_ctx(&gr, rts@, &d.ge, o, bs));
    }
    (XGraph { rts, gn, gr, unp, ext, roots: Vec::new(), rns: Ghost(Seq::empty()), spans: Vec::new(), rs: Vec::new(), dss: Vec::new(), des: Vec::new() }, Ghost(bs), Ghost((c0 + c1 + c2 + c3 + c4 + 2) as nat))
}

// --- The checks ------------------------------------------------------------------------------------

/// The flags of the document element's references (`ok`, `pe`, `ne`, `nr`, as
/// `rtchecks::doc_checks` finds them) and of the default values' roots (`dok`, as
/// `dfltall::dflt_all` finds them), over the DTD as read `o`.
pub open spec fn ref_flags_ok(
    t: Seq<u32>,
    s: Skeleton,
    o: Seq<u32>,
    sa: bool,
    ns: Seq<RefT>,
    ok: Seq<bool>,
    pe: bool,
    ne: bool,
    nr: bool,
    dok: Seq<bool>,
) -> bool {
    let rs = dtd_roots(sa, sub_x(t, skel_subset(s)));
    &&& element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns)
    &&& ok.len() == 4
    &&& forall|c: int| 0 <= c < 4 ==> #[trigger] ok[c] == all_ok(c, o, ns)
    &&& pe == none_bound(o, ns, unparsed_def(), false)
    &&& ne == none_bound(o, ns, external_def(), true)
    &&& nr == norec_all(o, ns)
    &&& dok.len() == 7
    &&& forall|c: int| 0 <= c < 7 ==> #[trigger] dok[c] == roots_ok(c, rs, rs.len() as int)
}

/// The scan for character references finds none in the document element.
pub open spec fn no_char_refs(t: Seq<u32>, s: Skeleton) -> bool {
    pruvo_xml_spec::interp::refscan::scan(
        true,
        pruvo_xml_spec::interp::refscan::Sc::Content,
        t.subrange(s.body.el_start as int, s.body.el_end as int),
    ).1 == Seq::<RefT>::empty()
}

/// The cost of `ref_checks`: the graph, the checks of the document element's references, and the
/// default values' roots and their checks.
pub open spec fn ref_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph) -> int {
    let tv = d.tv@;
    let l = lens(tv);
    let n = d.ge.gnm@.len();
    let el = s.body.el_end - s.body.el_start;
    let rts = xg.rts@;
    let w = rw(rts, rts.len() as int);
    let lg = clog(xg.gn.names.v@.len() as nat);
    let wu = wrange(xg.unp.v@, 0, xg.unp.v@.len() as int);
    let wx = wrange(xg.ext.v@, 0, xg.ext.v@.len() as int);
    let rs = dtd_roots(d.sa, sub_x(t, skel_subset(s)));
    graph_cost(d, xg) + (lg + 1) * (5 * el + 2 * wu + 2 * wx) + 15 * el + 1008 * w + 32 * rts.len() + 2 * xg.unp.v@.len() + 2
        * xg.ext.v@.len() + 23 + rt_switch_count(rts, rts.len() as int) * (20 * rts.len() + 10 * w + 5) + 405 * o.len() + 20
        * rs.len() + roots_with_refs(rs, rs.len() as int) * root_bound(n as nat, l, tv.len(), w, o.len() as int) + 18
}

/// The checks of the document element's references and of the default values' roots over the DTD
/// as read `o` (`ref_flags_ok`), with the graph they search (`r.5`, `r.6`) and the element's
/// references (`r.7`), and whether it may have character references (`r.9`).
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
#[allow(clippy::type_complexity)]
pub fn ref_checks(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, o: &[u32], d: &DtdRest) -> (r: (
    Vec<bool>,
    bool,
    bool,
    bool,
    Vec<bool>,
    XGraph,
    Ghost<Seq<int>>,
    Ghost<Seq<RefT>>,
    Ghost<nat>,
    bool,
))
    requires
        skeleton_ok(t@, *s),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        rest_ok(t@, *s, b, o@, d),
    ensures
        ref_flags_ok(t@, *s, o@, d.sa, r.7@, r.0@, r.1, r.2, r.3, r.4@),
        xgraph_ok(d, o@, &r.5, r.6@),
        xroots_ok(t@, *s, d, &r.5),
        r.8@ <= ref_cost(t@, *s, o@, d, &r.5),
        !r.9 ==> no_char_refs(t@, *s),
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(path_ctx);
    hide(roots_with_refs);
    hide(root_bound);
    hide(rt_switch_count);
    hide(graph_cost);
    hide(all_ok);
    hide(none_bound);
    hide(norec_all);
    hide(roots_ok);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let ghost xs = sub_x(t@, skel_subset(*s));
    let ghost tv = d.tv@;
    let ghost lim = budget_lim(b);
    let i = s.body.el_start;
    let j = s.body.el_end;
    proof {
        lemma_skel_parts(t@, *s);
        reveal(names_within);
    }
    let (xg, Ghost(bs), Ghost(c0)) = doc_graph(d, Ghost(t@), Ghost(*s), Ghost(b), Ghost(o@));
    proof {
        reveal(path_ctx);
    }
    let (ok, pe, ne, nr, Ghost(ns), Ghost(c1), roots, spans, rs, chr) = doc_checks(
        t,
        i,
        j,
        s.body.events.as_slice(),
        &xg.gr,
        xg.rts.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        &xg.unp,
        &xg.ext,
        Ghost(o@),
        Ghost(bs),
    );
    // The element's roots, found once by `doc_checks` and kept in `xg` for the stages after
    // expansion, which would otherwise scan the element again.
    let xg = with_roots(xg, roots, spans, rs, Ghost(ns), Ghost(t@), Ghost(*s), Ghost(d.ge));
    let (ss, es, Ghost(c2)) = dtd_roots_of(o, Ghost(d.sa), Ghost(lim), Ghost(xs));
    let (dok, Ghost(c3)) = dflt_all(
        o,
        ss.as_slice(),
        es.as_slice(),
        &d.tr,
        &d.ge,
        d.tr.gids.as_slice(),
        d.gend.as_slice(),
        Ghost(d.sa),
        Ghost(lim),
        Ghost(xs),
        Ghost(d.ge.gk@),
        Ghost(d.ge.gq@),
        d.ge.gnm,
        d.gs,
        Ghost(xg.rts@),
        Ghost(tv),
    );
    proof {
        reveal(graph_cost);
        reveal(roots_with_refs);
        reveal(root_bound);
        reveal(rt_switch_count);
    }
    // The default values' roots, kept as well for the stages that read them.
    let mut xg = xg;
    xg.dss = ss;
    xg.des = es;
    (ok, pe, ne, nr, dok, xg, Ghost(bs), Ghost(ns), Ghost((c0 + c1 + c2 + c3 + 1) as nat), chr)
}

/// `xg` with the document element's roots `roots`, references `ns` and their spans `spans` put
/// in (`xroots_ok`).
#[allow(clippy::too_many_arguments)]
pub fn with_roots(
    xg: XGraph,
    roots: Vec<usize>,
    spans: Vec<(bool, usize, usize)>,
    rs: Vec<Option<usize>>,
    Ghost(ns): Ghost<Seq<RefT>>,
    Ghost(t): Ghost<Seq<u32>>,
    Ghost(s): Ghost<Skeleton>,
    Ghost(g): Ghost<crate::getab::GeTab>,
) -> (r: XGraph)
    requires
        element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
        crate::rgraph::edges_ok(roots@, ns, &g),
        roots@.len() <= s.body.el_end - s.body.el_start,
        crate::rtrefs::el_spans(t.subrange(s.body.el_start as int, s.body.el_end as int), spans@),
        ns == crate::rtrefs::spans_view(t.subrange(s.body.el_start as int, s.body.el_end as int), spans@),
        roots@.len() <= spans@.len(),
        crate::rgraph::rs_ok(&xg.gn.names, t.subrange(s.body.el_start as int, s.body.el_end as int), spans@, rs@),
    ensures
        r.rts == xg.rts,
        r.gn == xg.gn,
        r.gr == xg.gr,
        r.unp == xg.unp,
        r.ext == xg.ext,
        r.roots@ == roots@,
        r.rns@ == ns,
        r.spans@ == spans@,
        r.rs@ == rs@,
        r.dss == xg.dss,
        r.des == xg.des,
{
    let mut xg = xg;
    xg.roots = roots;
    xg.rns = Ghost(ns);
    xg.spans = spans;
    xg.rs = rs;
    xg
}

/// The cost of `decl_checks`: where Entity Declared applies, and Entity Declared over the subset's
/// own declarations, from the document element and from the default values.
pub open spec fn decl_cost(t: Seq<u32>, s: Skeleton, d: &DtdRest, rg: &RawGraph) -> int {
    let tv = d.tv@;
    let l = lens(tv);
    let n = d.ge.gnm@.len();
    let el = s.body.el_end - s.body.el_start;
    let rlg = clog(rg.gn.names.v@.len() as nat);
    let rr = rw(rg.rts@, rg.rts@.len() as int);
    let af = crate::toproots::att_from(tv[0], d.tr.infos@[0].items@, 0);
    30 * t.len() + 130 + raw_cost(&d.tr, n as nat, tv, rg) + (rlg + 1) * (10 * el) + 15 * el + (10 * rlg + 807) * rr + 11 * n + 10
        + dflt_decl_cost(t, s, d, rr) + 1
}

/// The cost of Entity Declared on the subset's own default values in `decl_checks`: none where the
/// constraint does not apply, since `decl_checks` skips it there.
pub open spec fn dflt_decl_cost(t: Seq<u32>, s: Skeleton, d: &DtdRest, rr: int) -> int {
    if !skel_sa(t, s) && !skel_dg(t, s) {
        0
    } else {
        crate::dfltdecl::dflt_declared_bound(&d.tr, d.ge.gnm@.len(), d.tv@, rr)
    }
}

/// The parts of `decl_checks`' cost add up to `decl_cost`: a step it skips costs no less than none.
#[verifier::spinoff_prover]
proof fn lemma_decl_cost(t: Seq<u32>, s: Skeleton, d: &DtdRest, rg: &RawGraph, c0: nat, c1: nat, c2: nat)
    requires
        d.tv@.len() > 0,
        c0 <= 30 * t.len() + 130,
        c1 <= raw_cost(&d.tr, d.ge.gnm@.len(), d.tv@, rg) + (clog(rg.gn.names.v@.len() as nat) + 1) * (10 * (s.body.el_end - s.body.el_start))
            + 15 * (s.body.el_end - s.body.el_start) + (10 * clog(rg.gn.names.v@.len() as nat) + 807) * rw(rg.rts@, rg.rts@.len() as int) + 11
            * d.ge.gnm@.len() + 10,
        c2 <= dflt_decl_cost(t, s, d, rw(rg.rts@, rg.rts@.len() as int)),
    ensures
        c0 + c1 + c2 + 1 <= decl_cost(t, s, d, rg),
{
    hide(raw_cost);
    hide(dflt_decl_cost);
}

/// The tree of the DTD as read is one `doc_declared` and `dflt_declared` take.
#[verifier::spinoff_prover]
proof fn lemma_rest_tree_in(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        crate::dtree::size_ok(tree_sum(sub_x(t, skel_subset(s)), true), tree_sum(sub_x(t, skel_subset(s)), false)),
        rest_ok(t, s, b, o, d),
    ensures
        crate::declchecks::tree_in(&d.tr, d.ge.gnm@, d.tv@),
        d.ge.gk@.len() == d.ge.gnm@.len(),
        d.tv@.len() > 0,
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::gepos::gpos_ok);
    reveal(names_within);
    assert(crate::rawtab::root_ok(&d.tr, d.ge.gnm@, d.tv@));
}

/// The graph over the DTD as read is one `doc_declared` takes.
#[verifier::spinoff_prover]
proof fn lemma_gref(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, xg: &XGraph, bs: Seq<int>)
    requires
        rest_ok(t, s, b, o, d),
        xgraph_ok(d, o, xg, bs),
    ensures
        crate::declchecks::gref_ok(
            &d.tr,
            crate::declchecks::GraphRef { g: &d.ge, gn: &xg.gn, rts: &xg.rts, gr: &xg.gr },
            o,
            bs,
            d.ge.gnm@,
            d.tv@,
        ),
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(pruvo_xml_spec::params::dtd_read);
    hide(crate::gepos::gpos_ok);
    hide(path_ctx);
    hide(crate::dtree::info_ok);
}

/// Where WFC Entity Declared applies (`r.0` says it does not), and Entity Declared over the
/// subset's own declarations, on the document element's references `r.4` (`r.1`) and on the
/// subset's own default values (`r.2`), with the graph over the subset's own declarations (`r.3`).
/// `xg` is the graph over the DTD as read, and `look` the element's references looked up in its names.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn decl_checks(
    t: &[u32],
    s: &Skeleton,
    Ghost(b): Ghost<Budget>,
    Ghost(o): Ghost<Seq<u32>>,
    d: &DtdRest,
    sp: &crate::rtrefs::Spans,
    xg: &XGraph,
    look: &[Option<usize>],
    Ghost(bs): Ghost<Seq<int>>,
) -> (r: (
    bool,
    bool,
    bool,
    Ghost<RawGraph>,
    Ghost<Seq<RefT>>,
    Ghost<nat>,
))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        rest_ok(t@, *s, b, o, d),
        crate::rtrefs::el_spans(t@.subrange(s.body.el_start as int, s.body.el_end as int), sp@),
        xgraph_ok(d, o, xg, bs),
        crate::rgraph::rs_ok(&xg.gn.names, t@.subrange(s.body.el_start as int, s.body.el_end as int), sp@, look@),
    ensures
        r.0 == (!skel_sa(t@, *s) && !skel_dg(t@, *s)),
        element_refs()(t@.subrange(s.body.el_start as int, s.body.el_end as int), r.4@),
        r.1 == declared_all(d.tv@[0], r.4@),
        !r.0 ==> r.2 == atts_ok(crate::toproots::att_from(d.tv@[0], d.tr.infos@[0].items@, 0)),
        r.5@ <= decl_cost(t@, *s, d, &r.3@),
        exists|x1: Seq<u32>, bs1: Seq<int>| #[trigger] raw_graph_ok(&d.tr, &r.3@, x1, bs1, d.ge.gnm@, d.tv@),
{
    hide(rest_ok);
    hide(xgraph_ok);
    hide(crate::declchecks::gref_ok);
    hide(crate::declchecks::tree_in);
    hide(raw_graph_ok);
    hide(raw_cost);
    hide(decl_cost);
    hide(crate::dfltdecl::dflt_declared_bound);
    hide(declared_all);
    hide(atts_ok);
    hide(crate::rgraph::rs_ok);
    hide(crate::rtrefs::el_spans);
    hide(element_refs);
    let ghost tv = d.tv@;
    let i = s.body.el_start;
    let j = s.body.el_end;
    proof {
        lemma_skel_parts(t@, *s);
        lemma_rest_tree_in(t@, *s, b, o, d);
    }
    let pg = crate::declchecks::GraphRef { g: &d.ge, gn: &xg.gn, rts: &xg.rts, gr: &xg.gr };
    proof {
        lemma_gref(t@, *s, b, o, d, xg, bs);
    }
    let (pex, Ghost(c0)) = prolog_exempt_skel(t, s);
    let n = d.ge.gk.len();
    let (decl, Ghost(ns2), Ghost(c1), Ghost(rg)) = doc_declared(t, i, j, sp, pg, look, Ghost((o, bs)), &d.tr, n, d.ge.gnm, d.tv);
    // Where the constraint does not apply, its default-value part decides nothing: skip it.
    let (dd, Ghost(c2)) = if pex {
        (true, Ghost(0nat))
    } else {
        let ghost (x1, bs1) = choose|x1: Seq<u32>, bs1: Seq<int>| #[trigger] raw_graph_ok(&d.tr, &rg, x1, bs1, d.ge.gnm@, tv);
        dflt_declared(&d.tr, n, Ghost(&rg), Ghost(x1), Ghost(bs1), d.ge.gnm, d.tv)
    };
    proof {
        lemma_decl_cost(t@, *s, d, &rg, c0, c1, c2);
    }
    (pex, decl, dd, Ghost(rg), Ghost(ns2), Ghost((c0 + c1 + c2 + 1) as nat))
}

/// The internal subset as written, or no text when there is none.
pub fn subset_text<'a>(t: &'a [u32], s: &Skeleton) -> (r: &'a [u32])
    requires
        skeleton_ok(t@, *s),
    ensures
        r@ == sub_x(t@, skel_subset(*s)),
{
    proof {
        lemma_skel_parts(t@, *s);
    }
    let x: &[u32] = match &s.doctype {
        Some(dt) => match &dt.subset {
            Some(sub) => {
                proof {
                    assert(crate::skeleton::subset_ok(t@, dt.subset, dt.name_end as int, dt.end as int));
                }
                slice_subrange(t, sub.start, sub.end)
            },
            None => slice_subrange(t, 0, 0),
        },
        None => slice_subrange(t, 0, 0),
    };
    proof {
        assert(x@ =~= sub_x(t@, skel_subset(*s)));
    }
    x
}

/// The cost of `legal_checks`.
pub open spec fn legal_cost(t: Seq<u32>, s: Skeleton) -> int {
    419 * sub_x(t, skel_subset(s)).len() + 12 * (s.body.el_end - s.body.el_start) + 906
}

/// Legal Character on the internal subset (`r.0`) and on the document element's character
/// references (`r.1`). The DTD as read `o` is checked where it is held (`rtitems::text_legal_vec`),
/// which gave `lo`: the subset is not read again when it is the same text, as it is when no
/// parameter entity is read.
#[verifier::spinoff_prover]
pub fn legal_checks(t: &[u32], s: &Skeleton, o: &[u32], lo: bool, chr: bool) -> (r: (bool, bool, Ghost<nat>))
    requires
        skeleton_ok(t@, *s),
        lo == int_subset_legal_chars()(o@),
        !chr ==> no_char_refs(t@, *s),
    ensures
        r.0 == int_subset_legal_chars()(sub_x(t@, skel_subset(*s))),
        r.1 == forall|cs: Seq<RefT>, k: int|
            #[trigger] element_char_refs()(t@.subrange(s.body.el_start as int, s.body.el_end as int), cs) && 0 <= k < cs.len()
                ==> wfc_legal_character(#[trigger] cs[k].1),
        r.2@ <= legal_cost(t@, *s),
{
    proof {
        lemma_skel_parts(t@, *s);
    }
    let x = subset_text(t, s);
    let (same, Ghost(cs)) = crate::bulk::same_chars(x, o);
    let (lx, Ghost(c0)) = if same {
        (lo, Ghost(0nat))
    } else {
        text_legal(x)
    };
    let (le, Ghost(c2)) = elem_legal(t, s.body.el_start, s.body.el_end, s.body.events.as_slice(), chr);
    (lx, le, Ghost((cs + c0 + c2 + 1) as nat))
}

/// **A document that meets Entity Declared in expansion meets WFC Entity Declared**: the
/// document element's own references are among those expansion reaches (`declared_all`).
#[verifier::spinoff_prover]
pub proof fn lemma_declared_by_expansion(t: Seq<u32>, s: Skeleton)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        constraint(5)(t),
    ensures
        pruvo_xml_spec::entities::wfc_entity_declared()(t),
{
    hide(declared_all);
    hide(skel_sa);
    hide(skel_dg);
    hide(pruvo_xml_spec::entities::wfc_entity_declared);
    hide(pruvo_xml_spec::entities::element_in);
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    lemma_skel_parts(t, s);
    assert(doc_split_raw(t, x, i, j));
    crate::entexempt::lemma_wfc_ed(t, s);
    lemma_declaring_skel(t, s);
    pruvo_xml_spec::interp::refscan::lemma_refs_scan();
    let ns = pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, t.subrange(i, j)).1;
    assert(element_refs()(t.subrange(i, j), ns));
    lemma_parts_ok(5, t, x, i, j, ns);
    if skel_sa(t, s) || skel_dg(t, s) {
        let dn = pruvo_xml_spec::entities::declared_names(x);
        assert forall|k: int| 0 <= k < ns.len() implies dn(#[trigger] ns[k].1) by {
            reveal(declared_all);
            assert(crate::docroots::root_reach(x, ns, ns[k].0, ns[k].1));
        }
        crate::refsin::lemma_element_in_refs(dn, t.subrange(i, j), ns);
    }
}

// --- The eight constraints -------------------------------------------------------------------------

/// The constraint `w` holds of the document `t` exactly when its flag `f` says so.
pub open spec fn flag_is(t: Seq<u32>, w: int, f: bool) -> bool {
    f == constraint(w)(t)
}

/// At the document's one split, the spec's constraints read the DTD as read `o`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_split_ctx(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
    ensures
        doc_split_raw(t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int),
        dtd_text(t, sub_x(t, skel_subset(s))) == o,
        d.sa == doc_standalone(t),
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::gepos::gpos_ok);
    lemma_skel_parts(t, s);
    assert(doc_split_raw(t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int));
}

/// The constraints other than Legal Character and Entity Declared are the flags of the references'
/// and the default values' checks.
#[verifier::spinoff_prover]
proof fn lemma_flag_refs(w: int, t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, ns: Seq<RefT>, ok: Seq<bool>, pe: bool, ne: bool, nr: bool, dok: Seq<bool>)
    requires
        w == 0 || w == 2 || w == 3 || w == 4 || w == 6 || w == 7,
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
        ref_flags_ok(t, s, o, d.sa, ns, ok, pe, ne, nr, dok),
    ensures
        w == 0 ==> flag_is(t, 0, nr && dok[6]),
        2 <= w <= 4 ==> flag_is(t, w, ok[w - 1] && dok[w - 1]),
        w == 6 ==> flag_is(t, 6, pe && dok[4]),
        w == 7 ==> flag_is(t, 7, ne && dok[5]),
{
    hide(all_ok);
    hide(none_bound);
    hide(norec_all);
    hide(roots_ok);
    hide(rest_ok);
    lemma_split_ctx(t, s, b, o, d);
    lemma_parts_ok(w, t, sub_x(t, skel_subset(s)), s.body.el_start as int, s.body.el_end as int, ns);
}

/// Legal Character is its flag.
#[verifier::spinoff_prover]
proof fn lemma_flag_legal(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, ns: Seq<RefT>, ok: Seq<bool>, pe: bool, ne: bool, nr: bool, dok: Seq<bool>, lx: bool, lo: bool, le: bool)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
        ref_flags_ok(t, s, o, d.sa, ns, ok, pe, ne, nr, dok),
        lx == int_subset_legal_chars()(sub_x(t, skel_subset(s))),
        lo == int_subset_legal_chars()(o),
        le == forall|cs: Seq<RefT>, k: int|
            #[trigger] element_char_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), cs) && 0 <= k < cs.len()
                ==> wfc_legal_character(#[trigger] cs[k].1),
    ensures
        flag_is(t, 1, lx && lo && le && ok[0] && dok[0]),
{
    hide(all_ok);
    hide(none_bound);
    hide(norec_all);
    hide(roots_ok);
    hide(rest_ok);
    hide(int_subset_legal_chars);
    lemma_split_ctx(t, s, b, o, d);
    let i = s.body.el_start as int;
    let j = s.body.el_end as int;
    lemma_parts_ok(1, t, sub_x(t, skel_subset(s)), i, j, ns);
    assert(le == forall|cs: Seq<RefT>| #[trigger] element_char_refs()(t.subrange(i, j), cs) ==> cs_legal(cs));
}

/// The facts about the subset's root node of Bind's tree that Entity Declared needs.
pub proof fn lemma_rest_root(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest)
    requires
        rest_ok(t, s, b, o, d),
    ensures
        d.tv@[0] == sub_x(t, skel_subset(s)),
        info_ok(d.tv@[0], d.tr.infos@[0], d.tv@),
        dtd_read(d.sa, sub_x(t, skel_subset(s))) is Ok,
{
    hide(pruvo_xml_spec::params::dtd_read_b);
    hide(crate::gepos::gpos_ok);
}

/// Entity Declared is its flag: exempt, or both checks over the subset's own declarations, with the
/// subset's own default values the roots of the DTD as read that are in the subset itself where the
/// constraint applies.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_flag_declared(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, ns: Seq<RefT>, pex: bool, decl: bool, dd: bool)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
        element_refs()(t.subrange(s.body.el_start as int, s.body.el_end as int), ns),
        pex == (!skel_sa(t, s) && !skel_dg(t, s)),
        decl == declared_all(d.tv@[0], ns),
        !pex ==> dd == atts_ok(crate::toproots::att_from(d.tv@[0], d.tr.infos@[0].items@, 0)),
    ensures
        flag_is(t, 5, pex || (decl && dd)),
{
    hide(declared_all);
    hide(atts_ok);
    hide(rest_ok);
    hide(skel_sa);
    hide(skel_dg);
    let x = sub_x(t, skel_subset(s));
    let i = s.body.el_start as int;
    lemma_split_ctx(t, s, b, o, d);
    lemma_rest_root(t, s, b, o, d);
    lemma_parts_ok(5, t, x, i, s.body.el_end as int, ns);
    lemma_declaring_skel(t, s);
    if !pex {
        let v = d.tr.infos@[0].items@;
        lemma_declaring_uncut(t, s);
        crate::kindwalk::lemma_doc_sa(t, s);
        assert(x.subrange(0, x.len() as int) =~= x);
        assert(int_subset_without_pe() == star(isw_piece()));
        lemma_isw_iff(x, v, 0, x.len() as int);
        lemma_tops_dtd(d.sa, x, v);
    }
}

/// The cost of `first_broken`.
pub open spec fn broken_cost(t: Seq<u32>, s: Skeleton, o: Seq<u32>, d: &DtdRest, xg: &XGraph, rg: &RawGraph) -> int {
    ref_cost(t, s, o, d, xg) + decl_cost(t, s, d, rg) + legal_cost(t, s) + 1
}

/// **The first of the eight constraints of expansion that the document `t` with the skeleton `s`
/// breaks** (`r.0`, 8 when it breaks none), once the budgeted reading of its internal subset has
/// succeeded with the DTD as read `o` and the tables `d`, and when the subset meets WFC PEs in
/// Internal Subset (the spec rejects the document before expansion otherwise). Each constraint is
/// read at the document's one split as `splitok::parts_ok` states it: the checks of the document
/// element's references and of the default values' roots over the DTD as read (`ref_checks`),
/// Entity Declared over the subset's own declarations where it applies (`decl_checks`), and Legal
/// Character on the texts (`legal_checks`, with `lo` for the DTD as read). Also returned: the graph over the DTD as read (`r.1`,
/// with `r.2`), the graph over the subset's own declarations (`r.3`) and the document element's
/// references (`r.4`).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(clippy::type_complexity)]
pub fn first_broken(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, o: &[u32], d: &DtdRest, lo: bool) -> (r: (
    u8,
    XGraph,
    Ghost<Seq<int>>,
    Ghost<RawGraph>,
    Ghost<Seq<RefT>>,
    Ghost<nat>,
    Ghost<(Seq<u32>, Seq<int>)>,
))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        crate::dtree::size_ok(tree_sum(sub_x(t@, skel_subset(*s)), true), tree_sum(sub_x(t@, skel_subset(*s)), false)),
        rest_ok(t@, *s, b, o@, d),
        lo == int_subset_legal_chars()(o@),
    ensures
        r.0 <= 8,
        forall|w: int| 0 <= w < r.0 ==> #[trigger] constraint(w)(t@),
        r.0 < 8 ==> !constraint(r.0 as int)(t@),
        xgraph_ok(d, o@, &r.1, r.2@),
        xroots_ok(t@, *s, d, &r.1),
        element_refs()(t@.subrange(s.body.el_start as int, s.body.el_end as int), r.4@),
        r.5@ <= broken_cost(t@, *s, o@, d, &r.1, &r.3@),
        raw_graph_ok(&d.tr, &r.3@, r.6@.0, r.6@.1, d.ge.gnm@, d.tv@),
{
    hide(rest_ok);
    hide(ref_flags_ok);
    hide(xgraph_ok);
    hide(raw_graph_ok);
    hide(ref_cost);
    hide(decl_cost);
    hide(legal_cost);
    hide(declared_all);
    hide(atts_ok);
    hide(int_subset_legal_chars);
    let (ok, pe, ne, nr, dok, xg, Ghost(bs), Ghost(ns), Ghost(c0), chr) = ref_checks(t, s, Ghost(b), o, d);
    proof {
        reveal(xroots_ok);
    }
    let (pex, decl, dd, Ghost(rg), Ghost(ns2), Ghost(c1)) = decl_checks(t, s, Ghost(b), Ghost(o@), d, &xg.spans, &xg, xg.rs.as_slice(), Ghost(bs));
    let ghost (x1, bs1) = choose|x1: Seq<u32>, bs1: Seq<int>| #[trigger] raw_graph_ok(&d.tr, &rg, x1, bs1, d.ge.gnm@, d.tv@);
    let (lx, le, Ghost(c2)) = legal_checks(t, s, o, lo, chr);
    proof {
        reveal(ref_flags_ok);
    }
    let f0 = nr && dok[6];
    let f1 = lx && lo && le && ok[0] && dok[0];
    let f2 = ok[1] && dok[1];
    let f3 = ok[2] && dok[2];
    let f4 = ok[3] && dok[3];
    let f5 = pex || (decl && dd);
    let f6 = pe && dok[4];
    let f7 = ne && dok[5];
    proof {
        lemma_element_refs_unique(t@.subrange(s.body.el_start as int, s.body.el_end as int), ns, ns2);
        lemma_flag_refs(0, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
        lemma_flag_legal(t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@, lx, lo, le);
        lemma_flag_refs(2, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
        lemma_flag_refs(3, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
        lemma_flag_refs(4, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
        lemma_flag_declared(t@, *s, b, o@, d, ns, pex, decl, dd);
        lemma_flag_refs(6, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
        lemma_flag_refs(7, t@, *s, b, o@, d, ns, ok@, pe, ne, nr, dok@);
    }
    let w: u8 = if !f0 {
        0
    } else if !f1 {
        1
    } else if !f2 {
        2
    } else if !f3 {
        3
    } else if !f4 {
        4
    } else if !f5 {
        5
    } else if !f6 {
        6
    } else if !f7 {
        7
    } else {
        8
    };
    proof {
        assert forall|v: int| 0 <= v < w implies #[trigger] constraint(v)(t@) by {
            if v == 0 {
                assert(flag_is(t@, 0, f0));
            } else if v == 1 {
                assert(flag_is(t@, 1, f1));
            } else if v == 2 {
                assert(flag_is(t@, 2, f2));
            } else if v == 3 {
                assert(flag_is(t@, 3, f3));
            } else if v == 4 {
                assert(flag_is(t@, 4, f4));
            } else if v == 5 {
                assert(flag_is(t@, 5, f5));
            } else if v == 6 {
                assert(flag_is(t@, 6, f6));
            } else {
                assert(flag_is(t@, 7, f7));
            }
        }
        assert(raw_graph_ok(&d.tr, &rg, x1, bs1, d.ge.gnm@, d.tv@));
    }
    (w, xg, Ghost(bs), Ghost(rg), Ghost(ns), Ghost((c0 + c1 + c2 + 1) as nat), Ghost((x1, bs1)))
}

} // verus!
