//! Four constraints on the replacement texts the document element reaches (decision 0018, step
//! 5d; decision 0020): WFC Legal Character on their character references, `content` for those
//! reached in content, and No `<` in Attribute Values and the [10] `AttValue` text for those
//! reached in an attribute value (`expansion::entities_legal_characters`, `entities_content`,
//! `entities_att_no_lt`, `entities_att_text`). The search (`reach::reach_marks`) marks the nodes
//! reached; each marked node's replacement text is read once more, for its character references
//! and its `<`s. Each result is proven equal to its constraint over the references the document
//! element reaches (`docroots::root_reach`).

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::charref::char_ref;
#[cfg(verus_only)]
use crate::docroots::{lemma_doc_reach, root_reach};
#[cfg(verus_only)]
use crate::gebinds::ge_declares;
#[cfg(verus_only)]
use crate::gerts::{rt_def, rt_ok};
use crate::getab::GeTab;
use crate::kindflags::kind_flags;
use crate::namechecks::none_flagged_x;
#[cfg(verus_only)]
use crate::namechecks::{lemma_none_bound, none_bound};
use crate::norec::nr_check;
#[cfg(verus_only)]
use crate::norec::{norec_all, rt_switch_count};
use crate::pframe::RtW;
#[cfg(verus_only)]
use crate::pframe::rtw_at;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::esum;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, graph_at, lemma_rt_of, node, node_ok, path_ctx, rw, tab_ok};
use crate::rtrefs::refs_of;
#[cfg(verus_only)]
use crate::rtrefs::{spans_view, ssum};
#[cfg(verus_only)]
use crate::sortnames::clog;
#[cfg(verus_only)]
use crate::sortnames::wrange;
#[cfg(verus_only)]
use pruvo_xml_spec::element::{p_content, p_element};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::{external_def, unparsed_def};
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::element_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{replacement_text, rt_char_refs, rt_of, rt_refs};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refgraph::reach_from;
use pruvo_xml_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::refscan::{lemma_char_refs_are_char_refs, lemma_refs_scan};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_xml_spec::references::{p_char_ref, wfc_legal_character};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The constraints at one reference -------------------------------------------------------------

/// WFC Legal Character on the character references of `n`'s replacement text, read in context
/// `a` (`expansion::entities_legal_characters`, its third part).
pub open spec fn legal_at(o: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>, cs: Seq<RefT>, k: int|
        #[trigger] rt_of(o, n, r) && #[trigger] rt_char_refs(a, r, cs) && 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1)
}

/// `n`'s replacement text is `content` (`expansion::entities_content`).
pub open spec fn content_at(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> p_content()(r)
}

/// `n`'s replacement text has no `<` (`expansion::entities_att_no_lt`).
pub open spec fn no_lt_at(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>, k: int| #[trigger] rt_of(o, n, r) && 0 <= k < r.len() ==> #[trigger] r[k] != 0x3C
}

/// `n`'s replacement text is text an attribute value allows (`expansion::entities_att_text`).
pub open spec fn att_text_at(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> exists|ns: Seq<RefT>| rt_refs(true, r, ns)
}

/// Constraint `c` at the reference `(a, n)`: Legal Character (0), `content` in content (1), No `<`
/// (2) and the `AttValue` text (3) in an attribute value.
pub open spec fn text_ok(c: int, o: Seq<u32>, a: bool, n: Seq<u32>) -> bool {
    if c == 0 {
        legal_at(o, a, n)
    } else if c == 1 {
        !a ==> content_at(o, n)
    } else if c == 2 {
        a ==> no_lt_at(o, n)
    } else {
        a ==> att_text_at(o, n)
    }
}

/// Constraint `c` holds at every reference the document element reaches.
pub open spec fn all_ok(c: int, o: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) ==> text_ok(c, o, a, n)
}

// --- One replacement text ---------------------------------------------------------------------------

/// Every character reference of `r`, read in context `a`, is to a legal character: its references
/// (`refs_of`, of the text wrapped, `x`), then each one's value (`charref::char_ref`). At most `53 * r.len() + 402` steps.
#[verifier::spinoff_prover]
pub fn legal_refs(r: &[u32], a: bool, x: &RtW) -> (res: (bool, Ghost<nat>))
    requires
        rtw_at(*x, r@),
    ensures
        res.0 == forall|cs: Seq<RefT>, k: int|
            #[trigger] rt_char_refs(a, r@, cs) && 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1),
        res.1@ <= 53 * r@.len() + 402,
{
    let (sp, Ghost(c0)) = refs_of(a, true, r, x);
    let sp = match sp {
        None => {
            return (true, Ghost(c0 + 1));
        },
        Some(sp) => sp,
    };
    let ghost cs = spans_view(r@, sp@);
    proof {
        assert(rt_char_refs(a, r@, cs));
        lemma_char_refs_are_char_refs();
    }
    let mut k: usize = 0;
    let ghost mut cost: int = 0;
    while k < sp.len()
        invariant
            cs == spans_view(r@, sp@),
            rt_char_refs(a, r@, cs),
            forall|q: int| 0 <= q < cs.len() ==> p_char_ref()(#[trigger] cs[q].1),
            forall|q: int| 0 <= q < sp@.len() ==> (#[trigger] sp@[q]).1 <= sp@[q].2 <= r@.len(),
            sp@.len() <= r@.len(),
            ssum(sp@) <= r@.len(),
            k <= sp@.len(),
            forall|q: int| 0 <= q < k ==> wfc_legal_character(#[trigger] cs[q].1),
            0 <= cost <= 2 * ssum(sp@.subrange(0, k as int)) + 3 * k,
            c0 <= 48 * r@.len() + 400,
        decreases sp@.len() - k,
    {
        let (_, s, e) = sp[k];
        let p = slice_subrange(r, s, e);
        let (_, v, Ghost(c1)) = char_ref(p);
        proof {
            assert(cs[k as int].1 == p@);
            let p0 = sp@.subrange(0, k as int);
            let p1 = sp@.subrange(0, k + 1);
            assert(p1.drop_last() =~= p0);
            assert(p1.last() == sp@[k as int]);
            assert(ssum(p1) == ssum(p0) + (e - s));
            cost = cost + c1 + 1;
        }
        if v.is_none() {
            proof {
                assert(!wfc_legal_character(cs[k as int].1));
                lemma_ssum_prefix(sp@, k + 1);
                assert(p@.len() == e - s);
                assert(c1 <= 2 * (e - s) + 2);
                assert(cost <= 2 * ssum(sp@.subrange(0, k + 1)) + 3 * (k + 1));
                assert(k + 1 <= r@.len());
                assert(cost <= 5 * r@.len());
            }
            return (false, Ghost((c0 + cost + 1) as nat));
        }
        k += 1;
    }
    proof {
        assert(sp@.subrange(0, sp@.len() as int) =~= sp@);
        assert forall|cs2: Seq<RefT>, q: int| #[trigger] rt_char_refs(a, r@, cs2) && 0 <= q < cs2.len() implies wfc_legal_character(
            #[trigger] cs2[q].1,
        ) by {
            assert(cs2 == cs);
        }
    }
    (true, Ghost((c0 + cost + 1) as nat))
}

/// The spans of a prefix are no longer than all of them.
pub proof fn lemma_ssum_prefix(v: Seq<(bool, usize, usize)>, k: int)
    requires
        0 <= k <= v.len(),
        forall|q: int| 0 <= q < v.len() ==> (#[trigger] v[q]).1 <= v[q].2,
    ensures
        ssum(v.subrange(0, k)) <= ssum(v),
    decreases v.len(),
{
    if k < v.len() {
        assert(v.drop_last().subrange(0, k) =~= v.subrange(0, k));
        lemma_ssum_prefix(v.drop_last(), k);
    } else {
        assert(v.subrange(0, k) =~= v);
    }
}

/// `r` has no `<`: one step per character, and one.
pub fn no_lt(r: &[u32]) -> (res: (bool, Ghost<nat>))
    ensures
        res.0 == forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] != 0x3C,
        res.1@ <= r@.len() + 1,
{
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            forall|q: int| 0 <= q < k ==> #[trigger] r@[q] != 0x3C,
        decreases r@.len() - k,
    {
        if r[k] == 0x3C {
            return (false, Ghost((k + 1) as nat));
        }
        k += 1;
    }
    (true, Ghost((r.len() + 1) as nat))
}

// --- The marked nodes -------------------------------------------------------------------------------

/// A replacement text is a declared entity's.
pub proof fn lemma_rt_declared(o: Seq<u32>, bs: Seq<int>, n: Seq<u32>, r: Seq<u32>)
    requires
        atoms_ok(o, bs),
        rt_of(o, n, r),
    ensures
        ge_declares(o, n),
{
    crate::gebinds::lemma_ge_bridge(o, bs, n, rt_def(r));
    assert(rt_def(r) == (|t: Seq<u32>| replacement_text(t, r)));
}

/// The four constraints at entry `j` in context `b`, from its replacement text `r`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_text_at(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, j: int, b: bool, r: Seq<u32>, lg: bool, nl: bool)
    requires
        path_ctx(gr, rts, g, o, bs),
        0 <= j < rts.len(),
        rts[j] is Some,
        rts[j]->Some_0@ == r,
        lg == forall|cs: Seq<RefT>, k: int|
            #[trigger] rt_char_refs(b, r, cs) && 0 <= k < cs.len() ==> wfc_legal_character(#[trigger] cs[k].1),
        b ==> nl == forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] != 0x3C,
    ensures
        text_ok(0, o, b, g.gnm@[j]) == lg,
        text_ok(1, o, b, g.gnm@[j]) == (b || gr.ok@[node(j, b)]),
        text_ok(2, o, b, g.gnm@[j]) == (!b || nl),
        text_ok(3, o, b, g.gnm@[j]) == (!b || gr.ok@[node(j, b)]),
{
    hide(graph_at);
    let n = g.gnm@[j];
    assert(rt_ok(rts, g, o, j));
    lemma_rt_of(rts, g, o, bs, j, r);
    assert forall|r2: Seq<u32>| #[trigger] rt_of(o, n, r2) implies r2 == r by {
        lemma_rt_of(rts, g, o, bs, j, r2);
    }
    assert(node_ok(gr, rts, g, j, b)) by {
        reveal(graph_at);
    }
    lemma_refs_scan();
    if !lg {
        let (cs, k) = choose|cs: Seq<RefT>, k: int| #[trigger] rt_char_refs(b, r, cs) && 0 <= k < cs.len() && !wfc_legal_character(#[trigger] cs[k].1);
        assert(!legal_at(o, b, n));
    }
    if !b {
        if gr.ok@[node(j, b)] {
            let ns = choose|ns: Seq<RefT>| #[trigger] rt_refs(b, r, ns) && edges_ok(gr.adj@[node(j, b)]@, ns, g);
            assert(p_content()(r));
        } else {
            let ns = pruvo_xml_spec::interp::refscan::scan(false, pruvo_xml_spec::interp::refscan::Sc::Content, r).1;
            assert(!rt_refs(false, r, ns));
            assert(!p_content()(r));
        }
    } else {
        if !nl {
            let k = choose|k: int| 0 <= k < r.len() && #[trigger] r[k] == 0x3C;
            assert(!no_lt_at(o, n));
        }
        if !gr.ok@[node(j, b)] {
            assert(!att_text_at(o, n));
        }
    }
}

/// A node not marked, or with no replacement text, breaks none of the four.
proof fn lemma_text_none(gr: &RGraph, rts: Seq<Option<Vec<u32>>>, g: &GeTab, o: Seq<u32>, bs: Seq<int>, j: int, b: bool, c: int)
    requires
        path_ctx(gr, rts, g, o, bs),
        0 <= j < rts.len(),
        rts[j] is None,
    ensures
        text_ok(c, o, b, g.gnm@[j]),
{
    let n = g.gnm@[j];
    assert(rt_ok(rts, g, o, j));
    assert forall|r2: Seq<u32>| !#[trigger] rt_of(o, n, r2) by {
        lemma_rt_of(rts, g, o, bs, j, r2);
    }
}

/// The weight of the table up to `j` covers the reading of entry `j`.
pub proof fn lemma_rw_step(rts: Seq<Option<Vec<u32>>>, j: int)
    requires
        0 <= j < rts.len(),
    ensures
        rw(rts, j + 1) == rw(rts, j) + match rts[j] {
            Some(r) => r@.len() + 1,
            None => 0,
        },
{
}

/// The four constraints at the marked nodes `marks` (the search from the document element's
/// references): `res.0[c]` is whether constraint `c` holds at every marked node. Per entry, its two
/// nodes; per marked node with a replacement text, its character references and, in an attribute
/// value, its `<`s. At most `1000 * rw(rts) + 3 * |rts| + 5` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables, clippy::vec_init_then_push)]
pub fn text_checks(gr: &RGraph, rts: &[Option<Vec<u32>>], marks: &[bool], g: &GeTab, Ghost(o): Ghost<Seq<u32>>, Ghost(bs): Ghost<Seq<int>>) -> (res: (
    Vec<bool>,
    Ghost<nat>,
))
    requires
        path_ctx(gr, rts@, g, o, bs),
        marks@.len() == 2 * rts@.len(),
    ensures
        res.0@.len() == 4,
        forall|c: int| 0 <= c < 4 ==> #[trigger] res.0@[c] == forall|j: int, b: bool|
            0 <= j < rts@.len() && #[trigger] marks@[node(j, b)] ==> text_ok(c, o, b, g.gnm@[j]),
        res.1@ <= 1000 * rw(rts@, rts@.len() as int) + 3 * rts@.len() + 5,
{
    let n = rts.len();
    let mut ok: Vec<bool> = Vec::new();
    ok.push(true);
    ok.push(true);
    ok.push(true);
    ok.push(true);
    let mut j: usize = 0;
    // The four pushes of the flags.
    let ghost mut cost: int = 4;
    while j < n
        invariant
            path_ctx(gr, rts@, g, o, bs),
            n == rts@.len(),
            marks@.len() == 2 * n,
            j <= n,
            ok@.len() == 4,
            forall|c: int| 0 <= c < 4 ==> #[trigger] ok@[c] == forall|j2: int, b: bool|
                0 <= j2 < j && #[trigger] marks@[node(j2, b)] ==> text_ok(c, o, b, g.gnm@[j2]),
            0 <= cost <= 1000 * rw(rts@, j as int) + 3 * j + 4,
        decreases n - j,
    {
        let ghost ok0 = ok@;
        let ghost bj: Seq<bool> = Seq::new(4, |c: int| true);
        proof {
            lemma_rw_step(rts@, j as int);
            assert(gr.ok@.len() == 2 * n) by {
                reveal(graph_at);
            }
        }
        match &rts[j] {
            None => {
                proof {
                    assert forall|c: int, b: bool| 0 <= c < 4 implies text_ok(c, o, b, g.gnm@[j as int]) by {
                        lemma_text_none(gr, rts@, g, o, bs, j as int, b, c);
                    }
                    cost = cost + 1;
                }
            },
            Some(r) => {
                let mut b2: usize = 0;
                let ghost cj: int = 0;
                while b2 < 2
                    invariant
                        path_ctx(gr, rts@, g, o, bs),
                        n == rts@.len(),
                        marks@.len() == 2 * n,
                        gr.ok@.len() == 2 * n,
                        j < n,
                        rts@[j as int] == Some(*r),
                        b2 <= 2,
                        ok@.len() == 4,
                        forall|c: int| 0 <= c < 4 ==> #[trigger] ok@[c] == (ok0[c] && forall|b: bool|
                            #![trigger node(j as int, b)]
                            (if b { 1int } else { 0int }) < b2 && marks@[node(j as int, b)] ==> text_ok(c, o, b, g.gnm@[j as int])),
                        0 <= cj <= b2 * (55 * r@.len() + 405),
                    decreases 2 - b2,
                {
                    let b = b2 == 1;
                    let v = 2 * j + b2;
                    proof {
                        assert(v == node(j as int, b));
                    }
                    if marks[v] {
                        proof {
                            crate::pframe::lemma_rtx(gr.rw@, rts@, j as int);
                        }
                        let (lg, Ghost(c0)) = legal_refs(r.as_slice(), b, &gr.rw[j]);
                        let (nl, Ghost(c1)) = if b {
                            no_lt(r.as_slice())
                        } else {
                            (true, Ghost(0))
                        };
                        proof {
                            lemma_text_at(gr, rts@, g, o, bs, j as int, b, r@, lg, if b { nl } else { true });
                        }
                        let okv = gr.ok[v];
                        let ghost okp = ok@;
                        let ghost f: Seq<bool> = seq![lg, b || okv, !b || nl, !b || okv];
                        let o0 = ok[0] && lg;
                        ok.set(0, o0);
                        let o1 = ok[1] && (b || okv);
                        ok.set(1, o1);
                        let o2 = ok[2] && (!b || nl);
                        ok.set(2, o2);
                        let o3 = ok[3] && (!b || okv);
                        ok.set(3, o3);
                        proof {
                            assert forall|c: int| 0 <= c < 4 implies #[trigger] f[c] == text_ok(c, o, b, g.gnm@[j as int]) by {}
                            assert forall|c: int| 0 <= c < 4 implies #[trigger] ok@[c] == (okp[c] && f[c]) by {}
                            cj = cj + c0 + c1 + 2;
                        }
                    } else {
                        proof {
                            cj = cj + 1;
                        }
                    }
                    b2 += 1;
                }
                proof {
                    let l = r@.len();
                    assert(2 * (55 * l + 405) + 1 <= 1000 * (l + 1)) by (nonlinear_arith)
                        requires
                            l >= 0,
                    ;
                    cost = cost + cj + 1;
                }
            },
        }
        proof {
            assert forall|c: int| 0 <= c < 4 implies #[trigger] ok@[c] == forall|j2: int, b: bool|
                0 <= j2 < j + 1 && #[trigger] marks@[node(j2, b)] ==> text_ok(c, o, b, g.gnm@[j2]) by {
                if ok@[c] {
                    assert forall|j2: int, b: bool| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, b)] implies text_ok(c, o, b, g.gnm@[j2]) by {
                        if j2 < j {
                            assert(ok0[c]);
                        } else if rts@[j as int] is Some {
                            assert(node(j as int, b) == node(j2, b));
                        }
                    }
                } else {
                    if !ok0[c] {
                        let (j2, b) = choose|j2: int, b: bool| 0 <= j2 < j && #[trigger] marks@[node(j2, b)] && !text_ok(c, o, b, g.gnm@[j2]);
                        assert(0 <= j2 < j + 1 && marks@[node(j2, b)] && !text_ok(c, o, b, g.gnm@[j2]));
                    } else {
                        let b = choose|b: bool| marks@[node(j as int, b)] && !text_ok(c, o, b, g.gnm@[j as int]);
                        assert(0 <= j < j + 1 && marks@[node(j as int, b)] && !text_ok(c, o, b, g.gnm@[j as int]));
                    }
                }
            }
        }
        j += 1;
    }
    (ok, Ghost((cost + 1) as nat))
}

// --- From the document element --------------------------------------------------------------------

/// A constraint broken at a reference is broken by a replacement text of it.
proof fn lemma_text_rt(c: int, o: Seq<u32>, a: bool, n: Seq<u32>) -> (r: Seq<u32>)
    requires
        !text_ok(c, o, a, n),
    ensures
        rt_of(o, n, r),
{
    if c == 0 {
        let (r, cs, k) = choose|r: Seq<u32>, cs: Seq<RefT>, k: int|
            #[trigger] rt_of(o, n, r) && #[trigger] rt_char_refs(a, r, cs) && 0 <= k < cs.len() && !wfc_legal_character(#[trigger] cs[k].1);
        r
    } else if c == 1 {
        choose|r: Seq<u32>| #[trigger] rt_of(o, n, r) && !p_content()(r)
    } else if c == 2 {
        let (r, k) = choose|r: Seq<u32>, k: int| #[trigger] rt_of(o, n, r) && 0 <= k < r.len() && #[trigger] r[k] == 0x3C;
        r
    } else {
        choose|r: Seq<u32>| #[trigger] rt_of(o, n, r) && !exists|ns: Seq<RefT>| rt_refs(true, r, ns)
    }
}

/// **Constraint `c` holds at every marked node exactly when it holds at every reference the
/// document element reaches** (`all_ok`), when the marks are the search's from the element's
/// references.
#[verifier::spinoff_prover]
pub proof fn lemma_all_ok(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
    c: int,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v)),
    ensures
        (forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] ==> text_ok(c, o, b, g.gnm@[j])) == all_ok(c, o, ns),
{
    if forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] ==> text_ok(c, o, b, g.gnm@[j]) {
        assert forall|a: bool, n: Seq<u32>| #[trigger] root_reach(o, ns, a, n) implies text_ok(c, o, a, n) by {
            if !text_ok(c, o, a, n) {
                let r = lemma_text_rt(c, o, a, n);
                lemma_rt_declared(o, bs, n, r);
                let j = crate::docroots::lemma_bound_entry(g, o, n);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, a);
                assert(marks[node(j, a)]);
            }
        }
    }
    if all_ok(c, o, ns) {
        assert forall|j: int, b: bool| 0 <= j < rts.len() && #[trigger] marks[node(j, b)] implies text_ok(c, o, b, g.gnm@[j]) by {
            if !text_ok(c, o, b, g.gnm@[j]) {
                let r = lemma_text_rt(c, o, b, g.gnm@[j]);
                lemma_rt_declared(o, bs, g.gnm@[j], r);
                assert(g.gk@[j] != NONE);
                lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, b);
            }
        }
    }
}

/// The six constraints over the references the document element `t[i..j]` reaches: `res.0[c]` is
/// `all_ok(c, o, ns)` (Legal Character, `content`, No `<`, the `AttValue` text), `res.1` is Parsed
/// Entity and `res.2` No External Entity References (`namechecks::none_bound`), with `res.3` the
/// element's references `ns`. Its roots (`doc_roots`), the search from them (`reach_marks`), the
/// checks at the marked nodes (`text_checks`), and the kind flags of the entries (`kind_flags`) read
/// at the marked nodes (`none_flagged_x`). `unp` and `ext` list the names the DTD as read binds to
/// unparsed and to external entities (`badnames::bad_names`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn doc_checks(
    t: &[u32],
    i: usize,
    j: usize,
    evs: &[crate::element::Event],
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    unp: &Names,
    ext: &Names,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (Vec<bool>, bool, bool, bool, Ghost<Seq<RefT>>, Ghost<nat>, Vec<usize>, Vec<(bool, usize, usize)>, Vec<Option<usize>>, bool))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        crate::element::tiles(t@, evs@, i as int, j as int),
        path_ctx(gr, rts@, g, o, bs),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        crate::rgraph::names_ok(nl, ids@, g, o),
        crate::badnames::names_ok(unp, o, unparsed_def()),
        crate::badnames::names_ok(ext, o, external_def()),
    ensures
        element_refs()(t@.subrange(i as int, j as int), res.4@),
        // The element's roots (`docroots::doc_roots`), handed back for the stages after expansion.
        crate::rgraph::edges_ok(res.6@, res.4@, g),
        res.6@.len() <= j - i,
        // And its spans, which the stages after it read in place of scanning the element again.
        crate::rtrefs::el_spans(t@.subrange(i as int, j as int), res.7@),
        res.4@ == crate::rtrefs::spans_view(t@.subrange(i as int, j as int), res.7@),
        res.6@.len() <= res.7@.len(),
        crate::rgraph::rs_ok(nl, t@.subrange(i as int, j as int), res.7@, res.8@),
        // And whether it may have a character reference.
        !res.9 ==> pruvo_xml_spec::interp::refscan::scan(true, pruvo_xml_spec::interp::refscan::Sc::Content, t@.subrange(i as int, j as int)).1
            == Seq::<RefT>::empty(),
        res.0@.len() == 4,
        forall|c: int| 0 <= c < 4 ==> #[trigger] res.0@[c] == all_ok(c, o, res.4@),
        res.1 == none_bound(o, res.4@, unparsed_def(), false),
        res.2 == none_bound(o, res.4@, external_def(), true),
        res.3 == norec_all(o, res.4@),
        res.5@ <= (clog(nl.v@.len() as nat) + 1) * (5 * (j - i) + 2 * wrange(unp.v@, 0, unp.v@.len() as int) + 2 * wrange(
            ext.v@,
            0,
            ext.v@.len() as int,
        )) + 15 * (j - i) + 1008 * rw(rts@, rts@.len() as int) + 32 * rts@.len() + 2 * unp.v@.len() + 2 * ext.v@.len() + 23 + rt_switch_count(
            rts@,
            rts@.len() as int,
        ) * (20 * rts@.len() + 10 * rw(rts@, rts@.len() as int) + 5),
{
    let (roots, Ghost(ns), Ghost(c0), sp, rs, chr) = crate::docroots::doc_roots(t, i, j, evs, nl, ids, g, Ghost(o));
    proof {
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert forall|q: int| 0 <= q < roots@.len() implies (#[trigger] roots@[q] as int) < gr.adj@.len() by {
            assert(gr.adj@.len() == 2 * rts@.len()) by {
                reveal(graph_at);
            }
        }
    }
    let (marks, Ghost(c1)) = crate::reach::reach_marks(gr.adj.as_slice(), roots.as_slice());
    proof {
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
    }
    let (ok, Ghost(c2)) = text_checks(gr, rts, marks.as_slice(), g, Ghost(o), Ghost(bs));
    proof {
        assert forall|c: int| 0 <= c < 4 implies #[trigger] ok@[c] == all_ok(c, o, ns) by {
            lemma_all_ok(gr, rts@, g, o, bs, ns, roots@, marks@, c);
        }
    }
    let (fu, Ghost(c3)) = kind_flags(unp, nl, ids, g, Ghost(o), Ghost(unparsed_def()));
    let (fx, Ghost(c4)) = kind_flags(ext, nl, ids, g, Ghost(o), Ghost(external_def()));
    let (pe, Ghost(c5)) = none_flagged_x(marks.as_slice(), fu.as_slice(), false);
    let (ne, Ghost(c6)) = none_flagged_x(marks.as_slice(), fx.as_slice(), true);
    proof {
        lemma_none_bound(gr, rts@, g, o, bs, ns, roots@, marks@, fu@, unparsed_def(), false);
        lemma_none_bound(gr, rts@, g, o, bs, ns, roots@, marks@, fx@, external_def(), true);
        let lg = clog(nl.v@.len() as nat);
        let wu = wrange(unp.v@, 0, unp.v@.len() as int);
        let wx = wrange(ext.v@, 0, ext.v@.len() as int);
        assert((lg + 1) * (5 * (j - i)) + 2 * (lg + 1) * wu + 2 * (lg + 1) * wx == (lg + 1) * (5 * (j - i) + 2 * wu + 2 * wx))
            by (nonlinear_arith);
    }
    let (nr, Ghost(c7)) = nr_check(gr, rts, marks.as_slice(), g, Ghost(o), Ghost(bs), Ghost(ns), Ghost(roots@));
    (ok, pe, ne, nr, Ghost(ns), Ghost((c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 + 1) as nat), roots, sp, rs, chr)
}

} // verus!
