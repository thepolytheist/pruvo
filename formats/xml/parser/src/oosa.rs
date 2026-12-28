//! Part (A) of `OUT-OF-SCOPE-UNREAD-ENTITY` (`tree::out_of_scope_unread`, decision 0012, point 5;
//! decision 0018, step 6c): a reference the document element reads, directly or through replacement
//! texts over the DTD as read, that has no replacement text and is not a predefined entity the DTD
//! does not declare (`tree::unread_ref`). Over the graph of the DTD as read (`xresult::XGraph`), that
//! is the negation of two checks already made for WFC Entity Declared, every reference reached names
//! a declared or predefined entity (`declchecks::all_declared`), and of one more: every bound
//! entity reached has a replacement text.

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::declchecks::{all_declared, dn};
use crate::declchecks::{nodes_declared_x, refs_declared_rs};
#[cfg(verus_only)]
use crate::docroots::{lemma_bound_entry, lemma_doc_reach, root_reach};
use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::entexempt::lemma_skel_parts;
#[cfg(verus_only)]
use crate::gebinds::{al, ge_decl_at, ge_declares, lemma_gdd, lemma_star_one};
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
use crate::reach::reach_marks;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::rw;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, lemma_rt_of, node, path_ctx, tab_ok};
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
use crate::xresult::XGraph;
#[cfg(verus_only)]
use crate::xresult::xgraph_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_decl_sep, p_int_subset, p_markupdecl};
#[cfg(verus_only)]
use pruvo_xml_spec::element::p_element;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::predefined_entity;
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{ge_decl_def, ge_decl_named, ge_declared_in};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::p_entity_def;
use pruvo_xml_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{element_refs, ref_path, rt_of};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::reach_from;
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::lemma_refs_scan;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::unread_a;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::params::any_text;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_text;
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::{reaches, unread_ref};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- What the DTD as read declares ------------------------------------------------------------------

/// Pieces of an `intSubset` from an aligned place `i` after whole declarations and white space: they
/// are whole declarations and white space too (no `PEReference` starts at an aligned place), and
/// they end at an aligned place.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_walk_pieces(x: Seq<u32>, b: Seq<int>, k: int, i: int, p: int) -> (k2: int)
    requires
        atoms_ok(x, b),
        al(x, b, k, i),
        i <= p <= x.len(),
        star(alt(p_markupdecl(), p_s()))(x.subrange(0, i)),
        in_star(alt(p_markupdecl(), p_decl_sep()), x.subrange(i, p)),
    ensures
        al(x, b, k2, p),
        star(alt(p_markupdecl(), p_s()))(x.subrange(0, p)),
    decreases p - i,
{
    hide(p_markupdecl);
    hide(p_s);
    if i == p {
        k
    } else {
        let pc = alt(p_markupdecl(), p_decl_sep());
        let ms = alt(p_markupdecl(), p_s());
        let u = x.subrange(i, p);
        pruvo_xml_spec::interp::unique::lemma_atom_bounds(x, b, k);
        let m = choose|m: int| 1 <= m <= u.len() && #[trigger] pc(u.subrange(0, m)) && in_star(pc, u.subrange(m, u.len() as int));
        let e = i + m;
        let w = x.subrange(i, e);
        assert(u.subrange(0, m) =~= w);
        assert(u.subrange(m, u.len() as int) =~= x.subrange(e, p));
        if p_pe_reference()(w) {
            crate::gebinds::lemma_no_peref(x, b, k, i, e);
        }
        assert(ms(w));
        lemma_star_one(ms, w);
        let k1 = pruvo_xml_spec::interp::unique::lemma_walk_to(x, b, k, i, e);
        assert(x.subrange(0, i) + w =~= x.subrange(0, e));
        pruvo_xml_spec::interp::ends::lemma_star_append(ms, x.subrange(0, i), w);
        lemma_walk_pieces(x, b, k1, e, p)
    }
}

/// **In whole declarations and white space, the spec's `ge_declared_in` is the parser's
/// `ge_declares`**: a `GEDecl` named `n` anywhere among the pieces of the text, read as an
/// `intSubset`, is one at an aligned place, and back.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_declared_in(x: Seq<u32>, b: Seq<int>, n: Seq<u32>)
    requires
        atoms_ok(x, b),
    ensures
        ge_declared_in(x, n) == ge_declares(x, n),
{
    hide(p_markupdecl);
    hide(ge_decl_named);
    let is = p_int_subset();
    let len = x.len() as int;
    assert(x.subrange(0, len) =~= x);
    assert(crate::seq::sub_lang(alt(p_markupdecl(), p_s()), alt(p_markupdecl(), p_decl_sep())));
    if ge_declared_in(x, n) {
        let a = lemma_mid(is, cat(ge_decl_named(n), is), x, 0, len);
        let e = lemma_mid(ge_decl_named(n), is, x, a, len);
        pruvo_xml_spec::interp::unique::lemma_atom(x, b, 0);
        assert(x.subrange(0, 0).len() == 0);
        assert(star(alt(p_markupdecl(), p_s()))(x.subrange(0, 0)));
        assert(is == star(alt(p_markupdecl(), p_decl_sep())));
        let k = lemma_walk_pieces(x, b, 0, 0, a);
        lemma_gdd(n, p_entity_def(), x.subrange(a, e));
        assert(any_text()(x.subrange(e, len)));
        crate::seq::lemma_cat_at(ge_decl_def(n, p_entity_def()), any_text(), x, a, e, len);
        assert(ge_decl_at(x, n, a, p_entity_def()));
    }
    if ge_declares(x, n) {
        let i = choose|i: int| #[trigger] ge_decl_at(x, n, i, p_entity_def());
        crate::gebinds::lemma_at_lt(x, n, i);
        let e = choose|e: int| i < e <= x.len() && p_markupdecl()(x.subrange(i, e)) && #[trigger] ge_decl_named(n)(x.subrange(i, e));
        pruvo_xml_spec::interp::unique::lemma_aligned(x, b, i, e);
        let k = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == i && #[trigger] b[k + 1] == e;
        crate::atroots::lemma_atoms_decls_from(x, b, k + 1);
        reveal(pruvo_xml_spec::interp::dfltlegal::decls);
        crate::seq::lemma_star_sub(alt(p_markupdecl(), p_s()), alt(p_markupdecl(), p_decl_sep()), x.subrange(e, len));
        crate::seq::lemma_star_sub(alt(p_markupdecl(), p_s()), alt(p_markupdecl(), p_decl_sep()), x.subrange(0, i));
        crate::seq::lemma_cat_at(ge_decl_named(n), is, x, i, e, len);
        crate::seq::lemma_cat_at(is, cat(ge_decl_named(n), is), x, 0, i, len);
    }
}

// --- Part (A) over the graph ------------------------------------------------------------------------

/// Every bound entity the search marks has a replacement text.
pub open spec fn all_rt(rts: Seq<Option<Vec<u32>>>, marks: Seq<bool>) -> bool {
    forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] ==> rts[j] is Some
}

/// Part (A) is about the references the element's references reach (`root_reach`).
proof fn lemma_unread_a_reach(t: Seq<u32>, x0: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        0 <= i <= j <= t.len(),
        element_refs()(t.subrange(i, j), ns),
    ensures
        unread_a(t, x0, i, j) == exists|a: bool, n: Seq<u32>| #[trigger] root_reach(dtd_text(t, x0), ns, a, n) && unread_ref(
            dtd_text(t, x0),
            n,
        ),
{
    let x = dtd_text(t, x0);
    if unread_a(t, x0, i, j) {
        let (ns1, k, a, n) = choose|ns1: Seq<(bool, Seq<u32>)>, k: int, a: bool, n: Seq<u32>|
            #![trigger element_refs()(t.subrange(i, j), ns1), ns1[k], reaches(x, ns1[k].0, ns1[k].1, a, n)]
            element_refs()(t.subrange(i, j), ns1) && 0 <= k < ns1.len() && reaches(x, ns1[k].0, ns1[k].1, a, n) && unread_ref(x, n);
        crate::docroots::lemma_element_refs_unique(t.subrange(i, j), ns, ns1);
        assert(root_reach(x, ns, a, n));
    }
    if exists|a: bool, n: Seq<u32>| #[trigger] root_reach(x, ns, a, n) && unread_ref(x, n) {
        let (a, n) = choose|a: bool, n: Seq<u32>| #[trigger] root_reach(x, ns, a, n) && unread_ref(x, n);
        let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (a, n) || exists|kk: nat| ref_path(x, ns[k].0, ns[k].1, a, n, kk));
        assert(reaches(x, ns[k].0, ns[k].1, a, n));
    }
}

/// **The checks decide part (A)**: no reference the element reaches is unread exactly when every
/// one names a declared or predefined entity and every bound one reached has a replacement text.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_unread_a_checks(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    nl: &Names,
    ids: Seq<usize>,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        crate::rgraph::names_ok(nl, ids, g, o),
        edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v)),
    ensures
        (exists|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) && unread_ref(o, n)) == !(all_declared(o, ns, nl) && all_rt(
            rts,
            marks,
        )),
{
    hide(path_ctx);
    assert(atoms_ok(o, bs) && tab_ok(g, o) && rts.len() == g.gnm@.len()) by {
        reveal(path_ctx);
    }
    assert forall|n: Seq<u32>| #[trigger] ge_declared_in(o, n) == ge_declares(o, n) by {
        lemma_declared_in(o, bs, n);
    }
    if all_declared(o, ns, nl) && all_rt(rts, marks) {
        assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) implies !unread_ref(o, n) by {
            assert(dn(nl, n));
            if ge_declares(o, n) {
                let jj = lemma_bound_entry(g, o, n);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, jj, a);
                assert(marks[node(jj, a)]);
                assert(rts[jj] is Some);
                assert(rt_ok(rts, g, o, jj)) by {
                    reveal(path_ctx);
                }
                lemma_rt_of(rts, g, o, bs, jj, rts[jj]->Some_0@);
                assert(rt_of(o, n, rts[jj]->Some_0@));
            } else {
                assert(!in_list(nl.u@, nl.v@, n));
                assert(predefined_entity(n));
                assert(!ge_declared_in(o, n));
            }
        }
    }
    if !exists|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) && unread_ref(o, n) {
        assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) implies dn(nl, n) by {
            assert(!unread_ref(o, n));
            if !ge_declares(o, n) {
                assert forall|r: Seq<u32>| !rt_of(o, n, r) by {
                    if rt_of(o, n, r) {
                        crate::rtchecks::lemma_rt_declared(o, bs, n, r);
                    }
                }
                assert(predefined_entity(n));
            }
        }
        assert forall|jj: int, b: bool| 0 <= jj < rts.len() && #[trigger] marks[node(jj, b)] implies rts[jj] is Some by {
            assert(0 <= node(jj, b) < 2 * rts.len());
            assert(reach_from(gr.adj@, roots, node(jj, b)));
            // A marked node is bound.
            assert(g.gk@[jj] != NONE) by {
                reveal(path_ctx);
                crate::norec::lemma_marked_bound(gr, rts, g, roots, ns, node(jj, b));
                assert(node(jj, b) / 2 == jj);
            }
            lemma_doc_reach(gr, rts, g, o, bs, ns, roots, jj, b);
            let n = g.gnm@[jj];
            assert(root_reach(o, ns, b, n));
            assert(!unread_ref(o, n));
            assert(ge_declares(o, n));
            assert(rt_ok(rts, g, o, jj)) by {
                reveal(path_ctx);
            }
            if rts[jj] is None {
                assert forall|r: Seq<u32>| !rt_of(o, n, r) by {
                    lemma_rt_of(rts, g, o, bs, jj, r);
                }
                assert(ge_declared_in(o, n));
            }
        }
    }
}

/// Whether `all_rt`: one iteration per entry.
pub fn all_rt_x(rts: &[Option<Vec<u32>>], marks: &[bool]) -> (res: (bool, Ghost<nat>))
    requires
        marks@.len() == 2 * rts@.len(),
    ensures
        res.0 == all_rt(rts@, marks@),
        res.1@ <= rts@.len() + 1,
{
    let n = rts.len();
    let _m = marks.len();
    let mut j: usize = 0;
    while j < n
        invariant
            n == rts@.len(),
            _m == marks@.len(),
            marks@.len() == 2 * n,
            j <= n,
            forall|j2: int, b: bool| 0 <= j2 < j && #[trigger] marks@[node(j2, b)] ==> rts@[j2] is Some,
        decreases n - j,
    {
        proof {
            assert(node(j as int, false) == 2 * j && node(j as int, true) == 2 * j + 1);
            assert(2 * j + 1 < _m);
        }
        if rts[j].is_none() && (marks[2 * j] || marks[2 * j + 1]) {
            proof {
                if marks@[2 * j as int] {
                    assert(marks@[node(j as int, false)]);
                } else {
                    assert(marks@[node(j as int, true)]);
                }
            }
            return (false, Ghost((j + 1) as nat));
        }
        proof {
            assert forall|j2: int, b: bool| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, b)] implies rts@[j2] is Some by {
                if j2 == j {
                    assert(node(j2, b) == if b { 2 * j + 1 } else { 2 * j });
                }
            }
        }
        j += 1;
    }
    (true, Ghost((n + 1) as nat))
}

/// What `unread_a_x` reads off its context.
pub proof fn lemma_unread_ctx(t: Seq<u32>, s: Skeleton, b: Budget, o: Seq<u32>, d: &DtdRest, xg: &XGraph, bs: Seq<int>)
    requires
        skeleton_ok(t, s),
        wfc_pes_in_internal_subset()(sub_x(t, skel_subset(s))),
        rest_ok(t, s, b, o, d),
        xgraph_ok(d, o, xg, bs),
    ensures
        p_element()(t.subrange(s.body.el_start as int, s.body.el_end as int)),
        s.body.el_start <= s.body.el_end <= t.len(),
        o == dtd_text(t, sub_x(t, skel_subset(s))),
        path_ctx(&xg.gr, xg.rts@, &d.ge, o, bs),
        crate::rgraph::miss_ok(xg.gr.miss@, xg.rts@, &xg.gn.names, xg.rts@.len() as int),
        tab_ok(&d.ge, o),
        d.ge.gnm@.len() < usize::MAX / 2,
        crate::rgraph::names_ok(&xg.gn.names, xg.gn.ids@, &d.ge, o),
        xg.gr.adj@.len() == 2 * xg.rts@.len(),
        xg.rts@.len() == d.ge.gnm@.len(),
        pruvo_xml_spec::interp::refgraph::graph_ok(xg.gr.adj@),
        crate::rgraph::esum(xg.gr.adj@, xg.gr.adj@.len() as int) <= 2 * rw(xg.rts@, xg.rts@.len() as int),
        sorted_perm(xg.gn.names.u@, xg.gn.names.v@, xg.gn.names.s@, 0, xg.gn.names.v@.len() as int),
        spans_ok(xg.gn.names.u@, xg.gn.names.v@, 0, xg.gn.names.v@.len() as int),
{
    lemma_skel_parts(t, s);
    crate::xresult::lemma_split_ctx(t, s, b, o, d);
    reveal(path_ctx);
    crate::docroots::lemma_graph_ok(&xg.gr, xg.rts@, &d.ge);
    reveal(crate::rgraph::graph_at);
}

/// The steps of `unread_a_x` add up to `unread_a_cost`.
proof fn lemma_unread_cost(l: int, n: int, w: int, lg: int, sp: Seq<(bool, usize, usize)>, nr: int, c1: int, c2: int, c3: int, c4: int, c5: int, c6: int, es: int)
    requires
        l >= 0,
        n >= 0,
        w >= 0,
        lg >= 0,
        ssum(sp) <= l,
        sp.len() <= l,
        nr <= sp.len(),
        es <= 2 * w,
        c1 <= 3 * l + 1,
        c2 <= (lg + 1) * (ssum(sp) + 4 * sp.len()) + 3 * sp.len() + 1,
        c3 <= 4 * (2 * n) + nr + es + 1,
        c4 <= (lg + 1) * (ssum(sp) + 4 * sp.len()) + 3 * sp.len() + 1,
        c5 <= 2 * w + 1,
        c6 <= n + 1,
    ensures
        c1 + c2 + c3 + c4 + c5 + c6 + 1 <= unread_a_cost(l, n, w, lg),
{
    assert((lg + 1) * (ssum(sp) + 4 * sp.len()) <= (lg + 1) * (5 * l)) by (nonlinear_arith)
        requires
            ssum(sp) <= l,
            sp.len() <= l,
            lg >= 0,
    ;
    assert((lg + 1) * (5 * l) + (lg + 1) * (5 * l) == (lg + 1) * (10 * l)) by (nonlinear_arith);
    assert(4 * w <= (10 * lg + 810) * w) by (nonlinear_arith)
        requires
            lg >= 0,
            w >= 0,
    ;
}

/// The cost of `unread_a_x` on an element of `l` characters, with the graph's `n` entries, its
/// replacement texts' total length `w`, and `lg` the logarithm of its names.
pub open spec fn unread_a_cost(l: int, n: int, w: int, lg: int) -> int {
    (lg + 1) * (10 * l) + 10 * l + (10 * lg + 810) * w + 12 * n + 10
}

/// The references the element `el` reaches over the graph of `o`, and whether one of them is unread
/// (`tree::unread_ref`): the element's references, the search from them, and the three checks
/// (`lemma_unread_a_checks`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
#[allow(unused_variables)] // `ids` and `g` are read by the contract and the proofs only
pub fn unread_reach(
    el: &[u32],
    sp: &crate::rtrefs::Spans,
    rs: &[Option<usize>],
    roots: &[usize],
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (r: (bool, Ghost<Seq<RefT>>, Ghost<nat>))
    requires
        p_element()(el@),
        crate::rtrefs::el_spans(el@, sp@),
        crate::rgraph::rs_ok(nl, el@, sp@, rs@),
        edges_ok(roots@, spans_view(el@, sp@), g),
        roots@.len() <= sp@.len(),
        path_ctx(gr, rts@, g, o, bs),
        crate::rgraph::miss_ok(gr.miss@, rts@, nl, rts@.len() as int),
        crate::rgraph::names_ok(nl, ids@, g, o),
        crate::rgraph::esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
    ensures
        element_refs()(el@, r.1@),
        r.0 == exists|a: bool, n: Seq<u32>| #[trigger] root_reach(o, r.1@, a, n) && unread_ref(o, n),
        r.2@ <= unread_a_cost(el@.len() as int, rts@.len() as int, rw(rts@, rts@.len() as int), clog(nl.v@.len() as nat) as int),
{
    hide(all_declared);
    hide(crate::declchecks::nodes_declared);
    hide(all_rt);
    proof {
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len() && tab_ok(g, o) && g.gnm@.len() < usize::MAX / 2) by {
            reveal(path_ctx);
            reveal(crate::rgraph::graph_at);
        }
    }
    // The element's spans, as `docroots::doc_roots` found them.
    let ghost c1: nat = 0;
    let ghost ns = spans_view(el@, sp@);
    proof {
        lemma_refs_scan();
        assert(element_refs()(el@, ns));
    }
    // The element's roots, as `docroots::doc_roots` found them.
    let ghost c2: nat = 0;
    proof {
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < gr.adj@.len() by {}
    }
    let (marks, Ghost(c3)) = reach_marks(gr.adj.as_slice(), roots);
    // The element's references were looked up once, by `docroots::doc_roots` (`xg.rs`).
    let (r0, Ghost(c4)) = refs_declared_rs(el, sp, nl, rs);
    let (r1, Ghost(c5)) = nodes_declared_x(gr.miss.as_slice(), rts, marks.as_slice(), nl);
    let (r2, Ghost(c6)) = all_rt_x(rts, marks.as_slice());
    proof {
        reveal(all_declared);
        reveal(crate::declchecks::nodes_declared);
        reveal(all_rt);
        crate::declchecks::lemma_all_declared(gr, rts@, g, o, bs, ns, roots@, marks@, nl);
        lemma_unread_a_checks(gr, rts@, g, o, bs, ns, roots@, marks@, nl, ids@);
        assert(ns.len() == sp@.len());
        assert(r0 == forall|k: int| 0 <= k < ns.len() ==> crate::declchecks::dn(nl, #[trigger] ns[k].1));
        crate::declchecks::lemma_rw_mono(rts@, 0, rts@.len() as int);
        lemma_unread_cost(
            el@.len() as int,
            rts@.len() as int,
            rw(rts@, rts@.len() as int),
            clog(nl.v@.len() as nat) as int,
            sp@,
            roots@.len() as int,
            c1 as int,
            c2 as int,
            c3 as int,
            c4 as int,
            c5 as int,
            c6 as int,
            crate::rgraph::esum(gr.adj@, gr.adj@.len() as int),
        );
    }
    // The postcondition, stated of the tuple returned: the solver does not find it on its own.
    let out = (!(r0 && r1 && r2), Ghost(ns), Ghost(c1 + c2 + c3 + c4 + c5 + c6 + 1));
    proof {
        assert(out.1@ == ns);
        assert(out.0 == exists|a: bool, n: Seq<u32>| #[trigger] root_reach(o, out.1@, a, n) && unread_ref(o, n));
        assert(element_refs()(el@, out.1@));
    }
    out
}

/// **Part (A) of `OUT-OF-SCOPE-UNREAD-ENTITY`** (`interp::unread::unread_a`) at the document's split,
/// over the graph of the DTD as read (`unread_reach`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn unread_a_x(t: &[u32], s: &Skeleton, Ghost(b): Ghost<Budget>, Ghost(o): Ghost<Seq<u32>>, d: &DtdRest, xg: &XGraph, Ghost(bs): Ghost<Seq<int>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o, d),
        xgraph_ok(d, o, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
    ensures
        r.0 == unread_a(t@, sub_x(t@, skel_subset(*s)), s.body.el_start as int, s.body.el_end as int),
        r.1@ <= unread_a_cost(
            s.body.el_end - s.body.el_start,
            xg.rts@.len() as int,
            rw(xg.rts@, xg.rts@.len() as int),
            clog(xg.gn.names.v@.len() as nat) as int,
        ),
{
    hide(path_ctx);
    hide(rest_ok);
    hide(xgraph_ok);
    hide(unread_a);
    proof {
        lemma_unread_ctx(t@, *s, b, o, d, xg, bs);
    }
    let el = slice_subrange(t, s.body.el_start, s.body.el_end);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let (r, Ghost(ns), Ghost(c)) = unread_reach(el, &xg.spans, xg.rs.as_slice(), xg.roots.as_slice(), &xg.gr, xg.rts.as_slice(), &xg.gn.names, xg.gn.ids.as_slice(), &d.ge, Ghost(o), Ghost(bs));
    proof {
        reveal(unread_a);
        lemma_unread_a_reach(t@, sub_x(t@, skel_subset(*s)), s.body.el_start as int, s.body.el_end as int, ns);
    }
    (r, Ghost(c))
}

} // verus!
