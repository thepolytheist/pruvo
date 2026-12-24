//! WFC Element Type Match in the replacement texts read in content (`tree::entities_element_type_match`,
//! ledger 0042): one replacement text is `content` whose elements match the constraint
//! (`typematch::cm`) exactly when it, wrapped in `<a>` and `</a>`, is an element of the constraint,
//! which `typematch::type_match` reads off the wrapped text's events.

use crate::badnames::Names;
#[cfg(verus_only)]
use crate::bind::NONE;
#[cfg(verus_only)]
use crate::docroots::root_reach;
use crate::dtdb::DtdRest;
#[cfg(verus_only)]
use crate::dtdb::rest_ok;
#[cfg(verus_only)]
use crate::element::Event;
#[cfg(verus_only)]
use crate::element::event_ok;
use crate::element::rec_element;
#[cfg(verus_only)]
use crate::gerts::rt_ok;
use crate::getab::GeTab;
use crate::rgraph::RGraph;
#[cfg(verus_only)]
use crate::rgraph::{edges_ok, esum, graph_at, lemma_rt_of, node, path_ctx, rw};
use crate::rtrefs::wrap_x;
#[cfg(verus_only)]
use crate::rtrefs::{close_a, open_a, wrap};
use crate::skeleton::Body;
use crate::skeleton::Skeleton;
#[cfg(verus_only)]
use crate::skeleton::{skel_subset, skeleton_ok, sub_x};
#[cfg(verus_only)]
use crate::sortnames::clog;
use crate::typematch::type_match;
#[cfg(verus_only)]
use crate::typematch::{cm, etm, remm};
use crate::xresult::XGraph;
#[cfg(verus_only)]
use crate::xresult::xgraph_ok;
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_spec::element::{content_with, etag_named, p_element, wfc_element_type_match};
use pruvo_spec::expansion::Budget;
#[cfg(verus_only)]
use pruvo_spec::expansion::{doc_split_raw, element_refs, ref_path, rt_of};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::entities::lemma_mid;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_spec::interp::refgraph::reach_from;
use pruvo_spec::interp::refscan::RefT;
#[cfg(verus_only)]
use pruvo_spec::interp::unique::atoms_ok;
#[cfg(verus_only)]
use pruvo_spec::params::dtd_text;
#[cfg(verus_only)]
use pruvo_spec::tree::{entities_element_type_match, reaches};
use vstd::prelude::*;

verus! {

// --- The end tag `</a>` ------------------------------------------------------------------------------

/// The name `a`.
pub open spec fn name_a() -> Seq<u32> {
    seq![0x61u32]
}

/// An end tag named `a` is `</a`, white space, then `>`.
pub proof fn lemma_et_a(s: Seq<u32>)
    requires
        etag_named(name_a())(s),
    ensures
        s.len() >= 4,
        s[0] == 0x3C && s[1] == 0x2F && s[2] == 0x61,
        s[s.len() - 1] == 0x3E,
        forall|k: int| 3 <= k < s.len() - 1 ==> space()(#[trigger] s[k]),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let n = s.len() as int;
    let rest2 = cat(opt(p_s()), lit(str(">")));
    let rest1 = cat(lit(name_a()), rest2);
    assert(s.subrange(0, n) =~= s);
    crate::seq::lemma_cat_lit(str("</"), rest1, s, 0, n);
    assert(s.subrange(0, 2)[0] == s[0] && s.subrange(0, 2)[1] == s[1]);
    crate::seq::lemma_cat_lit(name_a(), rest2, s, 2, n);
    assert(s.subrange(2, 3)[0] == s[2]);
    let q = lemma_mid(opt(p_s()), lit(str(">")), s, 3, n);
    assert(s.subrange(q, n) == str(">"));
    assert(q == n - 1);
    assert(s.subrange(q, n)[0] == s[n - 1]);
    let x = s.subrange(3, q);
    if x.len() > 0 {
        lemma_plus_class(space(), x);
        assert forall|k: int| 3 <= k < n - 1 implies space()(#[trigger] s[k]) by {
            assert(x[k - 3] == s[k]);
        }
    }
}

/// `</a>` is an end tag named `a`.
pub proof fn lemma_close_named()
    ensures
        etag_named(name_a())(close_a()),
{
    reveal_strlit("</");
    reveal_strlit(">");
    assert(str("</") =~= seq![0x3Cu32, 0x2F]);
    assert(str(">") =~= seq![0x3Eu32]);
    let c = close_a();
    let e = Seq::<u32>::empty();
    let rest2 = cat(opt(p_s()), lit(str(">")));
    let rest1 = cat(lit(name_a()), rest2);
    assert(rest2(c.subrange(3, 4))) by {
        assert(c.subrange(3, 4).subrange(0, 0) =~= e);
        assert(c.subrange(3, 4).subrange(0, 1) =~= str(">"));
    }
    crate::seq::lemma_cat_lit(name_a(), rest2, c, 2, 4);
    assert(c.subrange(2, 3) =~= name_a());
    crate::seq::lemma_cat_lit(str("</"), rest1, c, 0, 4);
    assert(c.subrange(0, 2) =~= str("</"));
    assert(c.subrange(0, 4) =~= c);
}

/// What is left inside `<a>`, read on `r` and `</a>`: exactly `r` in `cm`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cm_close(r: Seq<u32>)
    ensures
        remm(seq![name_a()])(r + close_a()) == cm()(r),
{
    let a = name_a();
    let et = etag_named(a);
    let r0 = remm(Seq::<Seq<u32>>::empty());
    crate::typematch::lemma_remm_push(Seq::<Seq<u32>>::empty(), a);
    assert(Seq::<Seq<u32>>::empty().push(a) =~= seq![a]);
    let u = r + close_a();
    let m = r.len() as int;
    let l = u.len() as int;
    assert(u.subrange(0, m) =~= r);
    assert(u.subrange(m, l) =~= close_a());
    assert(u.subrange(0, l) =~= u);
    if cm()(r) {
        lemma_close_named();
        let c = close_a();
        assert(r0(c.subrange(4, 4)));
        assert(c.subrange(0, 4) =~= c);
        assert(cat(et, r0)(c));
        assert(cat(cm(), cat(et, r0))(u));
    }
    if remm(seq![a])(u) {
        let q = lemma_mid(cm(), cat(et, r0), u, 0, l);
        let q2 = lemma_mid(et, r0, u, q, l);
        assert(q2 == l);
        let s = u.subrange(q, l);
        lemma_et_a(s);
        if q < m {
            let p = m - q;
            assert(s[p] == u[m]);
            assert(u[m] == 0x3C);
            if p >= 3 {
                assert(space()(s[p]));
            } else if p == 1 {
                assert(s[1] == 0x2F);
            } else {
                assert(s[2] == 0x61);
            }
            assert(false);
        }
        assert(q == m);
    }
}

/// **A text is `content` of the constraint exactly when it wrapped in `<a>` and `</a>` is an
/// element of the constraint**, read from the wrapped text's first event.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_wrap_etm(r: Seq<u32>, ev: Event)
    requires
        event_ok(wrap(r), ev),
        ev.start == 0,
        p_element()(wrap(r)),
    ensures
        etm()(wrap(r)) == cm()(r),
{
    let w = wrap(r);
    let l = w.len() as int;
    let m = r.len() as int;
    assert(w.subrange(0, l) =~= w);
    crate::typematch::lemma_first_tag(w, ev, l);
    crate::typematch::lemma_event_tag(w, ev);
    crate::rtrefs::lemma_open_a();
    assert(w.subrange(0, 3) =~= open_a());
    let empty = ev.kind == crate::element::Kind::EmptyTag;
    let j = ev.end as int;
    let ne = ev.name_end as int;
    assert(!empty);
    assert(j == 3);
    assert(w[2] == 0x3E);
    assert(!pruvo_spec::names::name_char()(0x3E)) by {
        reveal(pruvo_spec::names::p_name_char);
    }
    assert(ne == 2);
    assert(w.subrange(1, 2) =~= name_a());
    crate::typematch::lemma_m_root(w, 0, 3, 2, false);
    assert(w.subrange(0, l) =~= w);
    assert(w.subrange(3, l) =~= r + close_a());
    lemma_cm_close(r);
}

// --- One replacement text ------------------------------------------------------------------------------

/// **WFC Element Type Match on a replacement text read in content**: whether `r` is `content` whose
/// elements match the constraint (`cm`). The text wrapped in `<a>` and `</a>` (`rtrefs::wrap_x`),
/// its events (`element::rec_element`), and the walk of `typematch::type_match`. At most
/// `51 * r.len() + 450` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn content_etm(r: &[u32]) -> (res: (bool, Ghost<nat>))
    ensures
        res.0 == cm()(r@),
        res.1@ <= 51 * r@.len() + 450,
{
    let (w, Ghost(c0)) = wrap_x(r);
    let (e, evs, atts, Ghost(c1)) = rec_element(w.as_slice(), 0);
    let len = w.len();
    let ok = match e {
        Some(j) => j == len,
        None => false,
    };
    proof {
        crate::rtrefs::lemma_wrap(r@);
        assert(w@.subrange(0, w@.len() as int) =~= w@);
        assert(ok == p_element()(w@));
    }
    if !ok {
        proof {
            crate::typematch::lemma_etm_sub();
            crate::seq::lemma_content_with_sub(etm(), p_element());
            assert(pruvo_spec::element::p_content() == pruvo_spec::element::content_with(p_element()));
        }
        return (false, Ghost(c0 + c1 + 1));
    }
    let b = Body { el_start: 0, el_end: len, events: evs, atts, misc: Vec::new() };
    proof {
        assert(w@.subrange(len as int, len as int) =~= Seq::<u32>::empty());
        assert(star(pruvo_spec::prolog::p_misc())(w@.subrange(len as int, len as int)));
        assert(crate::skeleton::body_ok(w@, b));
    }
    let (tm, Ghost(c2)) = type_match(w.as_slice(), &b);
    proof {
        crate::typematch::lemma_tiles_nonempty(w@, b.events@, 0, len as int);
        lemma_wrap_etm(r@, b.events@[0]);
    }
    (tm, Ghost(c0 + c1 + c2 + 1))
}

// --- Every replacement text reached in content -------------------------------------------------------

/// WFC Element Type Match at a reference to `n` read in content: every replacement text of `n` is
/// `content` whose elements match the constraint.
pub open spec fn etm_at(o: Seq<u32>, n: Seq<u32>) -> bool {
    forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) ==> cm()(r)
}

/// The constraint at every reference the document element's references `ns` reach in content, over
/// the DTD as read `o`.
pub open spec fn etm_all(o: Seq<u32>, ns: Seq<RefT>) -> bool {
    forall|n: Seq<u32>| #[trigger] root_reach(o, ns, false, n) ==> etm_at(o, n)
}

/// The constraint at the entries marked in content (`marks`): `res.0` says it holds at every one.
/// Per entry, its mark and, when marked with a replacement text, that text's check (`content_etm`).
/// At most `500 * rw(rts) + 3 * |rts| + 2` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
// `g`, `o` and `bs` are read only by the proof, and the `None` arm holds only proof; normal builds
// erase both.
#[allow(unused_variables, clippy::single_match)]
pub fn etm_checks(rts: &[Option<Vec<u32>>], marks: &[bool], g: &GeTab, Ghost(o): Ghost<Seq<u32>>, Ghost(bs): Ghost<Seq<int>>) -> (res: (
    bool,
    Ghost<nat>,
))
    requires
        atoms_ok(o, bs),
        rts@.len() == g.gnm@.len(),
        forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
        marks@.len() == 2 * rts@.len(),
    ensures
        res.0 == forall|j: int| 0 <= j < rts@.len() && #[trigger] marks@[node(j, false)] ==> etm_at(o, g.gnm@[j]),
        res.1@ <= 500 * rw(rts@, rts@.len() as int) + 3 * rts@.len() + 2,
{
    let n = rts.len();
    let ml = marks.len();
    let mut ok = true;
    let mut j: usize = 0;
    let ghost mut cost: int = 0;
    while j < n
        invariant
            ml == marks@.len(),
            atoms_ok(o, bs),
            n == rts@.len() == g.gnm@.len(),
            forall|i: int| 0 <= i < rts@.len() ==> #[trigger] rt_ok(rts@, g, o, i),
            marks@.len() == 2 * n,
            j <= n,
            ok == forall|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] ==> etm_at(o, g.gnm@[j2]),
            0 <= cost <= 500 * rw(rts@, j as int) + 3 * j,
        decreases n - j,
    {
        proof {
            crate::rtchecks::lemma_rw_step(rts@, j as int);
            crate::dfltall::lemma_rw_nonneg(rts@, j as int);
            assert(node(j as int, false) == 2 * j);
        }
        let ghost ok0 = ok;
        if marks[j + j] {
            match &rts[j] {
                Some(r) => {
                    let (e, Ghost(c)) = content_etm(r.as_slice());
                    proof {
                        assert(rts@[j as int] is Some && rts@[j as int]->Some_0@ == r@);
                        assert(rt_of(o, g.gnm@[j as int], r@)) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r@);
                        }
                        assert forall|r2: Seq<u32>| #[trigger] rt_of(o, g.gnm@[j as int], r2) == (r2 == r@) by {
                            lemma_rt_of(rts@, g, o, bs, j as int, r2);
                        }
                        assert(e == etm_at(o, g.gnm@[j as int]));
                        cost = cost + c + 3;
                    }
                    ok = ok && e;
                },
                None => {
                    proof {
                        assert forall|r2: Seq<u32>| !#[trigger] rt_of(o, g.gnm@[j as int], r2) by {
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
            assert(ok == forall|j2: int| 0 <= j2 < j + 1 && #[trigger] marks@[node(j2, false)] ==> etm_at(o, g.gnm@[j2])) by {
                if ok0 && !ok {
                    assert(marks@[node(j as int, false)]);
                }
                if !ok0 {
                    let j2 = choose|j2: int| 0 <= j2 < j && #[trigger] marks@[node(j2, false)] && !etm_at(o, g.gnm@[j2]);
                }
            }
        }
        j += 1;
    }
    (ok, Ghost((cost + 2) as nat))
}

/// A reference that breaks the constraint has a replacement text that breaks it.
proof fn lemma_etm_rt(o: Seq<u32>, n: Seq<u32>) -> (r: Seq<u32>)
    requires
        !etm_at(o, n),
    ensures
        rt_of(o, n, r),
{
    choose|r: Seq<u32>| #[trigger] rt_of(o, n, r) && !cm()(r)
}

/// **The constraint holds at every entry marked in content exactly when it holds at every reference
/// the document element reaches in content** (`etm_all`), when the marks are the search's from the
/// element's references.
#[verifier::spinoff_prover]
pub proof fn lemma_etm_all(
    gr: &RGraph,
    rts: Seq<Option<Vec<u32>>>,
    g: &GeTab,
    o: Seq<u32>,
    bs: Seq<int>,
    ns: Seq<RefT>,
    roots: Seq<usize>,
    marks: Seq<bool>,
)
    requires
        path_ctx(gr, rts, g, o, bs),
        edges_ok(roots, ns, g),
        marks.len() == 2 * rts.len(),
        forall|v: int| 0 <= v < 2 * rts.len() ==> (#[trigger] marks[v] <==> reach_from(gr.adj@, roots, v)),
    ensures
        (forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> etm_at(o, g.gnm@[j])) == etm_all(o, ns),
{
    if forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] ==> etm_at(o, g.gnm@[j]) {
        assert forall|n: Seq<u32>| #[trigger] root_reach(o, ns, false, n) implies etm_at(o, n) by {
            if !etm_at(o, n) {
                let r = lemma_etm_rt(o, n);
                crate::rtchecks::lemma_rt_declared(o, bs, n, r);
                let j = crate::docroots::lemma_bound_entry(g, o, n);
                crate::docroots::lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, false);
                assert(marks[node(j, false)]);
            }
        }
    }
    if etm_all(o, ns) {
        assert forall|j: int| 0 <= j < rts.len() && #[trigger] marks[node(j, false)] implies etm_at(o, g.gnm@[j]) by {
            if !etm_at(o, g.gnm@[j]) {
                let r = lemma_etm_rt(o, g.gnm@[j]);
                crate::rtchecks::lemma_rt_declared(o, bs, g.gnm@[j], r);
                assert(g.gk@[j] != NONE);
                crate::docroots::lemma_doc_reach(gr, rts, g, o, bs, ns, roots, j, false);
            }
        }
    }
}

/// **WFC Element Type Match on the replacement texts the document element `t[i..j]` reaches in
/// content** (`etm_all`), with `res.1` the element's references: its roots (`docroots::doc_roots`),
/// the search from them (`reach::reach_marks`), and the check at each entry marked in content
/// (`etm_checks`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
// Some parameters are read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn doc_etm(
    t: &[u32],
    i: usize,
    j: usize,
    roots: &[usize],
    Ghost(ns): Ghost<Seq<RefT>>,
    gr: &RGraph,
    rts: &[Option<Vec<u32>>],
    nl: &Names,
    ids: &[usize],
    g: &GeTab,
    Ghost(o): Ghost<Seq<u32>>,
    Ghost(bs): Ghost<Seq<int>>,
) -> (res: (bool, Ghost<Seq<RefT>>, Ghost<nat>))
    requires
        i <= j <= t@.len(),
        p_element()(t@.subrange(i as int, j as int)),
        path_ctx(gr, rts@, g, o, bs),
        esum(gr.adj@, gr.adj@.len() as int) <= 2 * rw(rts@, rts@.len() as int),
        crate::rgraph::names_ok(nl, ids@, g, o),
        // The element's roots, found once by `xresult::ref_checks`.
        element_refs()(t@.subrange(i as int, j as int), ns),
        crate::rgraph::edges_ok(roots@, ns, g),
        roots@.len() <= j - i,
    ensures
        element_refs()(t@.subrange(i as int, j as int), res.1@),
        res.0 == etm_all(o, res.1@),
        res.2@ <= etm_cost(j - i, clog(nl.v@.len() as nat) as int, rw(rts@, rts@.len() as int), rts@.len() as int),
{
    let ghost c0: nat = 0;
    proof {
        crate::docroots::lemma_graph_ok(gr, rts@, g);
        assert(gr.adj@.len() == 2 * rts@.len()) by {
            reveal(graph_at);
        }
    }
    let (marks, Ghost(c1)) = crate::reach::reach_marks(gr.adj.as_slice(), roots);
    let (ok, Ghost(c2)) = etm_checks(rts, marks.as_slice(), g, Ghost(o), Ghost(bs));
    proof {
        lemma_etm_all(gr, rts@, g, o, bs, ns, roots@, marks@);
        let lg = clog(nl.v@.len() as nat) as int;
        let el = j - i;
        let w = rw(rts@, rts@.len() as int);
        crate::dfltall::lemma_rw_nonneg(rts@, rts@.len() as int);
        assert(c0 <= (lg + 1) * (5 * el) + 6 * el + 3);
        assert(c1 <= 8 * rts@.len() + el + 2 * w + 1);
        assert(c2 <= 500 * w + 3 * rts@.len() + 2);
    }
    (ok, Ghost(ns), Ghost((c0 + c1 + c2 + 1) as nat))
}

/// The cost of `doc_etm` on an element of length `el`, with `lg` the log of the names, `w` the
/// replacement texts' total and `n` the entries.
pub open spec fn etm_cost(el: int, lg: int, w: int, n: int) -> int {
    (lg + 1) * (5 * el) + 7 * el + 510 * w + 11 * n + 10
}

// --- At the document's one split ------------------------------------------------------------------------

/// **WFC Element Type Match in the replacement texts read in content, at the document's one split**:
/// for the document `s` whose text is `t`, split as `x`, `t[i..j]` with the element's references
/// `ns`, it is `etm_all` over the DTD as read.
#[verifier::spinoff_prover]
pub proof fn lemma_etm_split(s: Seq<u32>, t: Seq<u32>, x: Seq<u32>, i: int, j: int, ns: Seq<RefT>)
    requires
        t == pruvo_spec::normalize::le_norm(s),
        doc_split_raw(t, x, i, j),
        p_element()(t.subrange(i, j)),
        element_refs()(t.subrange(i, j), ns),
    ensures
        entities_element_type_match(s) == etm_all(dtd_text(t, x), ns),
{
    let o = dtd_text(t, x);
    assert(cm() == content_with(wfc_element_type_match()));
    if entities_element_type_match(s) {
        assert forall|n: Seq<u32>| #[trigger] root_reach(o, ns, false, n) implies etm_at(o, n) by {
            assert forall|r: Seq<u32>| #[trigger] rt_of(o, n, r) implies cm()(r) by {
                let k = choose|k: int| 0 <= k < ns.len() && (#[trigger] ns[k] == (false, n) || exists|kk: nat| ref_path(o, ns[k].0, ns[k].1, false, n, kk));
                assert(reaches(o, ns[k].0, ns[k].1, false, n));
            }
        }
    }
    if etm_all(o, ns) {
        assert forall|x0: Seq<u32>, i2: int, j2: int, ns2: Seq<(bool, Seq<u32>)>, k: int, n: Seq<u32>, r: Seq<u32>|
            doc_split_raw(t, x0, i2, j2) && p_element()(t.subrange(i2, j2)) && element_refs()(t.subrange(i2, j2), ns2) && 0
                <= k < ns2.len() && reaches(dtd_text(t, x0), ns2[k].0, ns2[k].1, false, n) && rt_of(dtd_text(t, x0), n, r) implies content_with(
            wfc_element_type_match(),
        )(r) by {
            pruvo_spec::interp::split::lemma_doc_split_unique(t, x, i, j, x0, i2, j2);
            assert(x0 == x && i2 == i && j2 == j);
            crate::docroots::lemma_element_refs_unique(t.subrange(i, j), ns, ns2);
            assert(ns2 == ns);
            assert(dtd_text(t, x0) == o);
            assert(root_reach(o, ns, false, n)) by {
                assert(ns[k] == (false, n) || exists|kk: nat| ref_path(o, ns[k].0, ns[k].1, false, n, kk));
            }
            assert(etm_at(o, n));
            assert(cm()(r));
        }
    }
}

// --- The stage ------------------------------------------------------------------------------------------

/// **WFC Element Type Match in the replacement texts read in content, for the document `s0`**
/// (`tree::entities_element_type_match`), once the budgeted reading of its internal subset has
/// succeeded with the DTD as read `o` and the tables `d`, and the graph `xg` over it is built: the
/// check from the document element's references over that graph (`doc_etm`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
#[allow(clippy::too_many_arguments)]
pub fn etm_stage(
    t: &[u32],
    s: &Skeleton,
    Ghost(b): Ghost<Budget>,
    Ghost(o): Ghost<Seq<u32>>,
    d: &DtdRest,
    xg: &XGraph,
    Ghost(bs): Ghost<Seq<int>>,
    Ghost(s0): Ghost<Seq<u32>>,
) -> (r: (bool, Ghost<nat>))
    requires
        t@ == pruvo_spec::normalize::le_norm(s0),
        skeleton_ok(t@, *s),
        wfc_pes_in_internal_subset()(sub_x(t@, skel_subset(*s))),
        rest_ok(t@, *s, b, o, d),
        xgraph_ok(d, o, xg, bs),
        crate::xresult::xroots_ok(t@, *s, d, xg),
    ensures
        r.0 == entities_element_type_match(s0),
        r.1@ <= etm_cost(
            s.body.el_end - s.body.el_start,
            clog(xg.gn.names.v@.len() as nat) as int,
            rw(xg.rts@, xg.rts@.len() as int),
            xg.rts@.len() as int,
        ),
{
    hide(rest_ok);
    proof {
        reveal(crate::xresult::xroots_ok);
    }
    let i = s.body.el_start;
    let j = s.body.el_end;
    proof {
        crate::entexempt::lemma_skel_parts(t@, *s);
        crate::xresult::lemma_split_ctx(t@, *s, b, o, d);
    }
    let (ok, Ghost(ns), Ghost(c)) = doc_etm(
        t,
        i,
        j,
        xg.roots.as_slice(),
        Ghost(xg.rns@),
        &xg.gr,
        xg.rts.as_slice(),
        &xg.gn.names,
        xg.gn.ids.as_slice(),
        &d.ge,
        Ghost(o),
        Ghost(bs),
    );
    proof {
        let x = sub_x(t@, skel_subset(*s));
        lemma_etm_split(s0, t@, x, i as int, j as int, ns);
    }
    (ok, Ghost(c))
}

} // verus!
