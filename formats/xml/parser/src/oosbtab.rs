//! The marked first bindings of the DTD as read, for part (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`
//! (decision 0018, step 6c): for each element type, the attributes whose default value
//! (`defaults::att_default_of`) reads an unread reference (`interp::unread::bad_default`). Each
//! default-value root's declaration is walked (`attdefs::att_defs`) and its definitions marked
//! (`oosbroot::root_marks`); the first definition of each element type and attribute name is found
//! by sorting (`firstdef::bad_groups`).

use crate::attdefs::ADef;
#[cfg(verus_only)]
use crate::attdefs::{decl_ok, def_ok, defs_ok, dname, first_named, val_at};
use crate::atts::Att;
#[cfg(verus_only)]
use crate::firstdef::{dnm, firstkq, key, mfirst, vd};
#[cfg(verus_only)]
use crate::oosbroot::vbad;
#[cfg(verus_only)]
use crate::sortnames::spans_ok;
#[cfg(verus_only)]
use crate::theorems::root_has_refs;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unread::bad_default;
use pruvo_xml_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_roots;
use vstd::prelude::*;

verus! {

/// The walk of root `k`'s declaration: where its element type's name starts and ends, where its
/// definitions end, and its definitions.
pub type RootWalk = (int, int, int, Seq<ADef>);

/// The tables `en`, `defs`, `mk` hold, for each root, its element type, its definitions' names,
/// and whether each gives a default value that reads an unread reference (`vbad`), when its
/// declaration holds a reference.
pub open spec fn tab_ok(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
) -> bool {
    &&& tab_shape(o, ss, es, rs, ws, en, defs)
    &&& mk.len() == ws.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let v = ws[k].3;
            &&& mk[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mk[k]@[q] == (root_has_refs(rs[k]) && vbad(o, v[q], rs[k].0))
        }
}

/// The tables `en` and `defs` hold, for each root, its element type and its definitions' names.
pub open spec fn tab_shape(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
) -> bool {
    &&& ss.len() == es.len() == rs.len() == ws.len() == en.len() == defs.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let (en0, en1, c, v) = ws[k];
            &&& decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, v)
            &&& rs[k].0 == o.subrange(0, ss[k] as int)
            &&& rs[k].3 == o.subrange(ss[k] as int, es[k] as int)
            &&& en[k].start == en0 && en[k].name_end == en1
            &&& defs[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> (#[trigger] defs[k]@[q]).start == v[q].ns && defs[k]@[q].name_end == v[q].ne
        }
}

/// The tables' names are the walks'.
pub proof fn lemma_tab_names(o: Seq<u32>, ss: Seq<usize>, es: Seq<usize>, rs: Seq<DefaultRoot>, ws: Seq<RootWalk>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, k: int)
    requires
        tab_shape(o, ss, es, rs, ws, en, defs),
        0 <= k < ws.len(),
    ensures
        key(o, en, k) == o.subrange(ws[k].0, ws[k].1),
        forall|q: int| 0 <= q < ws[k].3.len() ==> #[trigger] dnm(o, defs, k, q) == dname(o, ws[k].3, q),
        forall|q: int| 0 <= q < ws[k].3.len() ==> p_name_grammar_of(o, ws[k].3, q),
        defs[k]@.len() == ws[k].3.len(),
{
    let (en0, en1, c, v) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, v));
    assert forall|q: int| 0 <= q < v.len() implies #[trigger] dnm(o, defs, k, q) == dname(o, v, q) by {
        assert(defs[k]@[q].start == v[q].ns && defs[k]@[q].name_end == v[q].ne);
    }
    assert forall|q: int| 0 <= q < v.len() implies p_name_grammar_of(o, v, q) by {
        assert(defs_ok(o, en1, c, v));
        assert(def_ok(o, v[q]));
    }
}

/// The name of the walk's definition `q` is a `Name`.
pub open spec fn p_name_grammar_of(o: Seq<u32>, v: Seq<ADef>, q: int) -> bool {
    pruvo_xml_spec::names::p_name_grammar()(dname(o, v, q))
}

/// **A first binding of the tables** is the first definition of its name in its declaration,
/// with no earlier declaration declaring the attribute for its element type.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_firstkq_decl(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    k: int,
    q: int,
)
    requires
        tab_shape(o, ss, es, rs, ws, en, defs),
        0 <= k < ws.len(),
        0 <= q < ws[k].3.len(),
    ensures
        firstkq(o, en, defs, k, q) == (first_named(o, ws[k].3, dnm(o, defs, k, q), q) && forall|k2: int|
            0 <= k2 < k ==> !#[trigger] pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q))),
{
    hide(decl_ok);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    let a = dnm(o, defs, k, q);
    let e = key(o, en, k);
    let v = ws[k].3;
    assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
        assert(p_name_grammar_of(o, v, q));
    }
    if firstkq(o, en, defs, k, q) {
        assert forall|q2: int| 0 <= q2 < q implies dname(o, v, q2) != a by {
            assert(defs[k]@[q2] == defs[k]@[q2]);
            assert(vd(defs, k, q2));
            assert(dnm(o, defs, k, q2) == dname(o, v, q2));
        }
        assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, e, a) by {
            let (en0, en1, c, v2) = ws[k2];
            assert(decl_ok(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2) && rs[k2].3 == o.subrange(ss[k2] as int, es[k2] as int));
            crate::attdefs::lemma_declares(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2, e, a);
            if pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, e, a) {
                let q2 = choose|q2: int| 0 <= q2 < v2.len() && #[trigger] dname(o, v2, q2) == a;
                lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k2);
                assert(dnm(o, defs, k2, q2) == a);
                assert(key(o, en, k2) == e);
                assert(defs[k2]@[q2] == defs[k2]@[q2]);
            }
        }
    }
    if first_named(o, v, a, q) && forall|k2: int|
        0 <= k2 < k ==> !#[trigger] pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, e, a) {
        assert forall|k2: int, q2: int|
            #![trigger defs[k2]@[q2]]
            vd(defs, k2, q2) && (k2 < k || (k2 == k && q2 < q)) && key(o, en, k2) == e implies dnm(o, defs, k2, q2) != a by {
            lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k2);
            if k2 == k {
                assert(dname(o, v, q2) != a);
            } else {
                let (en0, en1, c, v2) = ws[k2];
                assert(decl_ok(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2) && rs[k2].3 == o.subrange(ss[k2] as int, es[k2] as int));
                crate::attdefs::lemma_declares(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2, e, a);
                if dnm(o, defs, k2, q2) == a {
                    assert(dname(o, v2, q2) == a);
                    assert(!pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, e, a));
                }
            }
        }
    }
}

/// **A default value that reads an unread reference is a marked first binding of the tables.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_dflt_mfirst(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    n: Seq<u32>,
    a: Seq<u32>,
    k: int,
    v: Seq<u32>,
) -> (q: int)
    requires
        tab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(sa, x0),
        forall|k2: int| 0 <= k2 < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k2].3),
        pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k, v),
        bad_default(rs[k].0, v),
    ensures
        mfirst(o, en, defs, mk, k, q),
        key(o, en, k) == n,
        dnm(o, defs, k, q) == a,
{
    hide(decl_ok);
    hide(bad_default);
    let (en0, en1, c, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    assert(pruvo_xml_spec::defaults::attlist_default(rs[k].3, n, a, v));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, c, w, n, a, v);
    let (q, vs) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v == o.subrange(vs, w[q].end as int);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    assert(dnm(o, defs, k, q) == a);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_xml_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q)) by {}
    assert(firstkq(o, en, defs, k, q));
    // The value reads a reference, so its declaration holds one.
    assert(root_has_refs(rs[k])) by {
        reveal(bad_default);
        let (vs2, kv, a2, n2) = choose|vs2: Seq<(bool, Seq<u32>)>, kv: int, a2: bool, n2: Seq<u32>|
            #![trigger pruvo_xml_spec::expansion::att_value_t(pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::name_leaf(true))(v, vs2), vs2[kv], pruvo_xml_spec::tree::reaches(rs[k].0, vs2[kv].0, vs2[kv].1, a2, n2)]
            pruvo_xml_spec::expansion::att_value_t(pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::nothing(), pruvo_xml_spec::expansion::name_leaf(true))(v, vs2) && 0 <= kv < vs2.len()
                && pruvo_xml_spec::tree::reaches(rs[k].0, vs2[kv].0, vs2[kv].1, a2, n2) && pruvo_xml_spec::tree::unread_ref(rs[k].0, n2);
        pruvo_xml_spec::interp::dfltlegal::lemma_default_refs_in(rs[k].3, n, a, v, vs2, kv);
        let (ns, kk) = choose|ns: Seq<(bool, Seq<u32>)>, kk: int|
            #![trigger pruvo_xml_spec::expansion::attlist_default_refs()(rs[k].3, ns), ns[kk]]
            pruvo_xml_spec::expansion::attlist_default_refs()(rs[k].3, ns) && 0 <= kk < ns.len() && ns[kk] == vs2[kv];
        assert(pruvo_xml_spec::expansion::attlist_default_refs()(rs[k].3, ns) && ns.len() > 0);
    }
    assert(vbad(o, w[q], rs[k].0));
    assert(mk[k]@[q]);
    q
}

/// **A marked first binding of the tables is a default value that reads an unread reference.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mfirst_dflt(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    k: int,
    q: int,
) -> (v: Seq<u32>)
    requires
        tab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(sa, x0),
        mfirst(o, en, defs, mk, k, q),
    ensures
        pruvo_xml_spec::defaults::att_default_of(sa, x0, key(o, en, k), dnm(o, defs, k, q), k, v),
        bad_default(rs[k].0, v),
{
    hide(decl_ok);
    hide(bad_default);
    let (en0, en1, c, w) = ws[k];
    assert(decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, w) && rs[k].3 == o.subrange(ss[k] as int, es[k] as int));
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    let a = dnm(o, defs, k, q);
    let e = key(o, en, k);
    assert(vd(defs, k, q));
    assert(mk[k]@[q] == (root_has_refs(rs[k]) && vbad(o, w[q], rs[k].0)));
    let vs = choose|vs: int| #[trigger] val_at(o, w[q], vs) && bad_default(rs[k].0, o.subrange(vs, w[q].end as int));
    let v = o.subrange(vs, w[q].end as int);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert(pruvo_xml_spec::names::p_name_grammar()(a)) by {
        assert(p_name_grammar_of(o, w, q));
    }
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, c, w, e, a, v);
    assert(first_named(o, w, a, q) && val_at(o, w[q], vs));
    assert(pruvo_xml_spec::defaults::attlist_default(rs[k].3, e, a, v));
    v
}

// --- Building the tables -------------------------------------------------------------------------

/// The definitions' names, as `Att`s.
pub open spec fn names_of(v: Seq<ADef>) -> Seq<Att> {
    Seq::new(v.len(), |q: int| Att { start: v[q].ns, name_end: v[q].ne, end: v[q].ne })
}

/// The definitions before the last follow each other from `b` to where it starts.
proof fn lemma_defs_front(t: Seq<u32>, b: int, c: int, v: Seq<ADef>)
    requires
        defs_ok(t, b, c, v),
        v.len() > 0,
    ensures
        defs_ok(t, b, v.last().start as int, v.drop_last()),
        def_ok(t, v.last()),
        v.last().end == c,
{
    hide(def_ok);
    let v2 = v.drop_last();
    let l = v.len() - 1;
    let b2 = v.last().start as int;
    assert forall|q: int| 0 <= q < v2.len() implies def_ok(t, #[trigger] v2[q]) by {
        assert(v2[q] == v[q]);
    }
    assert forall|q: int| 0 <= q < v2.len() - 1 implies #[trigger] v2[q].end == v2[q + 1].start by {
        assert(v2[q] == v[q] && v2[q + 1] == v[q + 1]);
    }
    if v2.len() > 0 {
        assert(v2[0] == v[0]);
        assert(v2.last() == v[l - 1]);
        assert(v[l - 1].end == v[l].start);
    } else {
        assert(v[0].start == b);
    }
    assert forall|q: int| 0 <= q < v2.len() implies b <= (#[trigger] v2[q]).start && v2[q].end <= b2 by {
        assert(v2[q] == v[q]);
        crate::attdefs::lemma_chain_end(t, b, c, v, q, l);
    }
    assert(b <= b2) by {
        assert(b <= v[l].start);
    }
    assert(b2 <= c) by {
        assert(v[l].end <= c);
        reveal(def_ok);
    }
}

/// The definitions from `b` cover their names, and each is at least two characters long.
#[verifier::spinoff_prover]
pub proof fn lemma_defs_weight(t: Seq<u32>, b: int, c: int, v: Seq<ADef>)
    requires
        defs_ok(t, b, c, v),
    ensures
        crate::sortnames::wrange(names_of(v), 0, v.len() as int) + v.len() <= 4 * (c - b),
        spans_ok_names(t, v),
    decreases v.len(),
{
    hide(defs_ok);
    let w = names_of(v);
    if v.len() == 0 {
        assert(b == c) by {
            reveal(defs_ok);
        }
    } else {
        let v2 = v.drop_last();
        let x = v.last();
        let l = v.len() - 1;
        lemma_defs_front(t, b, c, v);
        let b2 = x.start as int;
        lemma_defs_weight(t, b, b2, v2);
        assert(names_of(v2) =~= w.drop_last());
        crate::firstdef::lemma_wrange_push(w.drop_last(), w.last());
        assert(w.drop_last().push(w.last()) =~= w);
        assert(x.start < x.ns < x.ne <= x.end <= t.len());
        assert(crate::sortnames::w1(w, l) == x.ne - x.ns + 2);
        assert(spans_ok_names(t, v)) by {
            assert forall|q: int| 0 <= q < v.len() implies (#[trigger] names_of(v)[q]).start <= names_of(v)[q].name_end <= t.len() by {
                if q < l {
                    assert(names_of(v)[q] == names_of(v2)[q]);
                }
            }
        }
    }
}

/// The definitions' names lie within the text.
pub open spec fn spans_ok_names(t: Seq<u32>, v: Seq<ADef>) -> bool {
    forall|q: int| 0 <= q < v.len() ==> (#[trigger] names_of(v)[q]).start <= names_of(v)[q].name_end <= t.len()
}

/// The cost of one row: the walk, the marks, and the names.
pub open spec fn row_cost(n: nat, l: nat, t: nat, r: int, d: int, has: bool) -> int {
    185 * d + 210 + if has {
        crate::dfltall::root_bound(n, l, t, r, d) + crate::oosbroot::mark_extra(l, r, n, d)
    } else {
        0
    }
}

/// **One root's row of the tables**: its declaration's walk (`attdefs::att_defs`), its marks
/// (`oosbroot::root_marks`), and its definitions' names.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
// `c` is read only by the proof, which normal builds erase.
#[allow(clippy::too_many_arguments, clippy::type_complexity, unused_variables)]
pub fn root_row(
    o: &[u32],
    s: usize,
    e: usize,
    tr: &crate::bind::Tree,
    gb: &crate::getab::GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    Ghost(r): Ghost<DefaultRoot>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Att, Vec<Att>, Vec<bool>, bool, Ghost<RootWalk>, Ghost<nat>))
    requires
        s <= e <= o@.len(),
        r.0 == o@.subrange(0, s as int),
        r.3 == o@.subrange(s as int, e as int),
        pruvo_xml_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_xml_spec::interp::dfltlegal::decls(o@),
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
    ensures
        ({
            let (en0, en1, c, v) = res.4@;
            &&& decl_ok(o@, s as int, e as int, en0, en1, c, v)
            &&& res.0.start == en0 && res.0.name_end == en1
            &&& res.1@ == names_of(v)
            &&& res.2@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] res.2@[q] == (res.3 && vbad(o@, v[q], r.0))
            &&& crate::sortnames::wrange(names_of(v), 0, v.len() as int) + v.len() <= 4 * (e - s)
            &&& spans_ok_names(o@, v)
            &&& en1 - en0 <= e - s
        }),
        res.3 == root_has_refs(r),
        res.5@ <= row_cost(gb.gnm@.len() as nat, crate::dtree::lens(tv), tv.len(), crate::rgraph::rw(ro, ro.len() as int), e - s, res.3),
{
    proof {
        assert(o@.subrange(s as int, e as int) == r.3);
    }
    let (en0, en1, v, c, Ghost(ca)) = crate::attdefs::att_defs(o, s, e);
    proof {
        assert(defs_ok(o@, en1 as int, c as int, v@));
    }
    let (marks, has, Ghost(cm)) = crate::oosbroot::root_marks(
        o,
        s,
        e,
        v.as_slice(),
        tr,
        gb,
        g2,
        gend,
        Ghost(r),
        Ghost(en1 as int),
        Ghost(c as int),
        Ghost(gk2),
        Ghost(gq2),
        Ghost(gnm2),
        Ghost(gs),
        Ghost(ro),
        Ghost(tv),
    );
    let mut names: Vec<Att> = Vec::new();
    let mut q: usize = 0;
    while q < v.len()
        invariant
            q <= v@.len(),
            names@ == names_of(v@).subrange(0, q as int),
        decreases v@.len() - q,
    {
        let x = v[q];
        names.push(Att { start: x.ns, name_end: x.ne, end: x.ne });
        proof {
            assert(names@ =~= names_of(v@).subrange(0, q + 1));
        }
        q += 1;
    }
    proof {
        assert(names@ =~= names_of(v@));
        lemma_defs_weight(o@, en1 as int, c as int, v@);
        reveal(crate::dfltall::root_bound);
    }
    let ghost w: RootWalk = (en0 as int, en1 as int, c as int, v@);
    (Att { start: en0, name_end: en1, end: en1 }, names, marks, has, Ghost(w), Ghost((ca + cm + 2 * v.len() + 2) as nat))
}

// --- The table of all roots ------------------------------------------------------------------------

/// The attribute `a` of the element type `n` has a default value that reads an unread reference.
pub open spec fn bad_pair(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> bool {
    exists|k: int, v: Seq<u32>|
        #[trigger] pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k, v) && bad_default(dtd_roots(sa, x0)[k].0, v)
}

/// The groups come strictly in order of element type, and each group's names too: what a lookup
/// needs.
pub open spec fn groups_sorted(t: Seq<u32>, gs: Seq<crate::firstdef::BGroup>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < gs.len() ==> crate::sortnames::lex_le(
            crate::firstdef::gname(t, #[trigger] gs[i]),
            crate::firstdef::gname(t, #[trigger] gs[j]),
        ) && crate::firstdef::gname(t, gs[i]) != crate::firstdef::gname(t, gs[j])
    &&& forall|i: int|
        0 <= i < gs.len() ==> crate::firstdef::strict(t, (#[trigger] gs[i]).atts@) && crate::sortnames::spans_ok(
            t,
            gs[i].atts@,
            0,
            gs[i].atts@.len() as int,
        ) && gs[i].e.start <= gs[i].e.name_end <= t.len()
}

/// The sum of `f` over `0..n` depends only on `f`'s first `n` entries.
pub proof fn lemma_frange_same(f1: Seq<nat>, f2: Seq<nat>, n: int)
    requires
        n <= f1.len(),
        n <= f2.len(),
        forall|i: int| 0 <= i < n ==> f1[i] == f2[i],
    ensures
        crate::firstdef::frange(f1, n) == crate::firstdef::frange(f2, n),
    decreases n,
{
    if n > 0 {
        lemma_frange_same(f1, f2, n - 1);
    }
}

/// **The groups of the DTD's defaults that read an unread reference**, by element type:
/// `in_groups` is `bad_pair`.
pub proof fn lemma_groups_bad(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    sa: bool,
    x0: Seq<u32>,
    gs: Seq<crate::firstdef::BGroup>,
)
    requires
        tab_ok(o, ss, es, rs, ws, en, defs, mk),
        rs == dtd_roots(sa, x0),
        forall|k2: int| 0 <= k2 < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k2].3),
        crate::firstdef::groups_ok(o, en, defs, mk, gs),
    ensures
        forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == bad_pair(sa, x0, n, a),
{
    assert forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o, gs, n, a) == bad_pair(sa, x0, n, a) by {
        if crate::firstdef::in_groups(o, gs, n, a) {
            let (i, x) = choose|i: int, x: int|
                0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && crate::firstdef::gname(o, gs[i]) == n && crate::sortnames::nm(o, gs[i].atts@, x) == a
                    && att_name_eq(o, gs[i].atts@[x], a);
            assert(crate::firstdef::has_src(o, en, defs, mk, n, a));
            let (k, q) = choose|k: int, q: int| #[trigger] mfirst(o, en, defs, mk, k, q) && key(o, en, k) == n && dnm(o, defs, k, q) == a;
            let v = lemma_mfirst_dflt(o, ss, es, rs, ws, en, defs, mk, sa, x0, k, q);
        }
        if bad_pair(sa, x0, n, a) {
            let (k, v) = choose|k: int, v: Seq<u32>|
                #[trigger] pruvo_xml_spec::defaults::att_default_of(sa, x0, n, a, k, v) && bad_default(dtd_roots(sa, x0)[k].0, v);
            let q = lemma_dflt_mfirst(o, ss, es, rs, ws, en, defs, mk, sa, x0, n, a, k, v);
        }
    }
}

/// The name of `x` is `a`.
pub open spec fn att_name_eq(t: Seq<u32>, x: Att, a: Seq<u32>) -> bool {
    crate::atts::att_name(t, x) == a
}

/// `bg_cost` grows with its sizes.
pub proof fn lemma_bg_mono(we: nat, n: nat, w: nat, we2: nat, w2: nat)
    requires
        we <= we2,
        w <= w2,
    ensures
        crate::firstdef::bg_cost(we, n, w) <= crate::firstdef::bg_cost(we2, n, w2),
{
    crate::sortnames::lemma_clog_mono(w, w2);
    let c1 = crate::sortnames::clog(w);
    let c2 = crate::sortnames::clog(w2);
    let lm = crate::sortnames::clog(n);
    assert(20 * w * (c1 + 1) <= 20 * w2 * (c2 + 1)) by (nonlinear_arith)
        requires
            w <= w2,
            c1 <= c2,
    ;
    assert(20 * (we + n) * (lm + 1) <= 20 * (we2 + n) * (lm + 1)) by (nonlinear_arith)
        requires
            we <= we2,
    ;
}

/// The cost of `oosb_table`, with `d` the DTD as read's length, `rn` its roots, `dn` those with a
/// reference in their default values, and `ub` one root's bound (`root_bound` and `mark_extra`).
pub open spec fn oosb_cost(d: nat, rn: nat, dn: nat, ub: int) -> int {
    185 * d + 214 * rn + 20 + dn * ub + if dn > 0 {
        crate::firstdef::bg_cost(d + 2 * rn, rn, 4 * d) as int
    } else {
        0
    }
}

/// One more row's weights: the element type's name and the definitions' names.
#[verifier::spinoff_prover]
pub proof fn lemma_row_weights(o: Seq<u32>, s: int, e: int, w: RootWalk, en0: Seq<Att>, ea: Att, defs0: Seq<Vec<Att>>, nv: Vec<Att>, j: int)
    requires
        ({
            let (a0, a1, ac, av) = w;
            &&& decl_ok(o, s, e, a0, a1, ac, av)
            &&& ea.start == a0 && ea.name_end == a1
            &&& nv@ == names_of(av)
            &&& crate::sortnames::wrange(names_of(av), 0, av.len() as int) + av.len() <= 4 * (e - s)
            &&& spans_ok_names(o, av)
            &&& a1 - a0 <= e - s
        }),
        en0.len() == j,
        defs0.len() == j,
        spans_ok(o, en0, 0, j),
    ensures
        crate::sortnames::wrange(en0.push(ea), 0, j + 1) == crate::sortnames::wrange(en0, 0, j) + crate::sortnames::w1(en0.push(ea), j),
        crate::sortnames::w1(en0.push(ea), j) <= (e - s) + 2,
        crate::firstdef::frange(crate::firstdef::dweights(defs0.push(nv)), j + 1) <= crate::firstdef::frange(crate::firstdef::dweights(defs0), j) + 4
            * (e - s),
        spans_ok(o, en0.push(ea), 0, j + 1),
        spans_ok(o, nv@, 0, nv@.len() as int),
{
    let (a0, a1, ac, av) = w;
    assert(a0 <= a1 <= o.len()) by {
        reveal(decl_ok);
    }
    crate::firstdef::lemma_wrange_push(en0, ea);
    let dw0 = crate::firstdef::dweights(defs0);
    let dw = crate::firstdef::dweights(defs0.push(nv));
    lemma_frange_same(dw0, dw, j);
    assert(dw[j] == crate::sortnames::wrange(names_of(av), 0, av.len() as int) + av.len());
    assert forall|x: int| 0 <= x < j + 1 implies (#[trigger] en0.push(ea)[x]).start <= en0.push(ea)[x].name_end <= o.len() by {
        if x < j {
            assert(en0.push(ea)[x] == en0[x]);
        }
    }
    assert forall|x: int| 0 <= x < nv@.len() implies (#[trigger] nv@[x]).start <= nv@[x].name_end <= o.len() by {
        assert(nv@[x] == names_of(av)[x]);
    }
}

/// One more row's cost fits the loop's bound.
proof fn lemma_row_cost(nn: nat, lt: nat, tl: nat, rr: int, d: int, od: int, has: bool, c: nat, ub: int)
    requires
        0 <= d <= od,
        rr >= 0,
        c <= row_cost(nn, lt, tl, rr, d, has),
        ub == crate::dfltall::root_bound(nn, lt, tl, rr, od) + crate::oosbroot::mark_extra(lt, rr, nn, od),
    ensures
        c + 4 <= 185 * d + 214 + if has { ub } else { 0 },
{
    reveal(crate::dfltall::root_bound);
    reveal(crate::oosbroot::mark_extra);
    let cl = crate::sortnames::clog(lt);
    assert((cl + 1) * (5 * d + 12 * lt) <= (cl + 1) * (5 * od + 12 * lt)) by (nonlinear_arith)
        requires
            cl >= 0,
            d <= od,
    ;
    assert((cl + 1) * (10 * d) <= (cl + 1) * (10 * od)) by (nonlinear_arith)
        requires
            cl >= 0,
            d <= od,
    ;
}

/// One more root's row extends the tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_tab_push(
    o: Seq<u32>,
    ss: Seq<usize>,
    es: Seq<usize>,
    rs: Seq<DefaultRoot>,
    ws: Seq<RootWalk>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    j: int,
    w: RootWalk,
    ea: Att,
    names: Seq<Att>,
    marks: Seq<bool>,
    has: bool,
)
    requires
        0 <= j < ss.len() == es.len() == rs.len(),
        ws.len() == j,
        tab_ok(o, ss.subrange(0, j), es.subrange(0, j), rs.subrange(0, j), ws, en, defs, mk),
        rs[j].0 == o.subrange(0, ss[j] as int),
        rs[j].3 == o.subrange(ss[j] as int, es[j] as int),
        ({
            let (en0, en1, c, v) = w;
            &&& decl_ok(o, ss[j] as int, es[j] as int, en0, en1, c, v)
            &&& ea.start == en0 && ea.name_end == en1
            &&& names == names_of(v)
            &&& marks.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] marks[q] == (has && vbad(o, v[q], rs[j].0))
        }),
        has == root_has_refs(rs[j]),
    ensures
        forall|nv: Vec<Att>, mv: Vec<bool>|
            nv@ == names && mv@ == marks ==> tab_ok(
                o,
                ss.subrange(0, j + 1),
                es.subrange(0, j + 1),
                rs.subrange(0, j + 1),
                ws.push(w),
                en.push(ea),
                defs.push(nv),
                mk.push(mv),
            ),
{
    hide(decl_ok);
    assert forall|nv: Vec<Att>, mv: Vec<bool>|
        nv@ == names && mv@ == marks implies tab_ok(
            o,
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
        ) by {
        reveal(tab_ok);
        let (ss1, es1, rs1, ws1, en1s, defs1, mk1) = (
            ss.subrange(0, j + 1),
            es.subrange(0, j + 1),
            rs.subrange(0, j + 1),
            ws.push(w),
            en.push(ea),
            defs.push(nv),
            mk.push(mv),
        );
        assert forall|k: int| #![trigger ws1[k]] 0 <= k < ws1.len() implies {
            let (a0, a1, ac, av) = ws1[k];
            &&& decl_ok(o, ss1[k] as int, es1[k] as int, a0, a1, ac, av)
            &&& rs1[k].0 == o.subrange(0, ss1[k] as int)
            &&& rs1[k].3 == o.subrange(ss1[k] as int, es1[k] as int)
            &&& en1s[k].start == a0 && en1s[k].name_end == a1
            &&& defs1[k]@.len() == av.len()
            &&& mk1[k]@.len() == av.len()
            &&& forall|q: int| 0 <= q < av.len() ==> (#[trigger] defs1[k]@[q]).start == av[q].ns && defs1[k]@[q].name_end == av[q].ne
            &&& forall|q: int| 0 <= q < av.len() ==> #[trigger] mk1[k]@[q] == (root_has_refs(rs1[k]) && vbad(o, av[q], rs1[k].0))
        } by {
            if k < j {
                assert(ws1[k] == ws[k] && en1s[k] == en[k] && defs1[k] == defs[k] && mk1[k] == mk[k]);
                assert(ss1[k] == ss.subrange(0, j)[k]);
                assert(es1[k] == es.subrange(0, j)[k]);
                assert(rs1[k] == rs.subrange(0, j)[k]);
            } else {
                let (a0, a1, ac, av) = w;
                assert(ss1[k] == ss[j] && es1[k] == es[j] && rs1[k] == rs[j]);
                assert(defs1[k]@ == names_of(av));
                assert forall|q: int| 0 <= q < av.len() implies (#[trigger] defs1[k]@[q]).start == av[q].ns && defs1[k]@[q].name_end == av[q].ne by {
                    assert(defs1[k]@[q] == names_of(av)[q]);
                }
            }
        }
    }
}

/// **The table of the DTD's defaults that read an unread reference**, grouped by element type:
/// a row per default-value root (`root_row`), then, when some root's declaration holds a reference,
/// the groups of its marked first bindings (`firstdef::bad_groups`).
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
#[allow(clippy::too_many_arguments)]
pub fn oosb_table(
    o: &[u32],
    ss: &[usize],
    es: &[usize],
    tr: &crate::bind::Tree,
    gb: &crate::getab::GeTab,
    g2: &[Vec<Option<usize>>],
    gend: &[usize],
    Ghost(sa): Ghost<bool>,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(x0): Ghost<Seq<u32>>,
    Ghost(gk2): Ghost<Seq<usize>>,
    Ghost(gq2): Ghost<Seq<usize>>,
    Ghost(gnm2): Ghost<Seq<Seq<u32>>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(ro): Ghost<Seq<Option<Vec<u32>>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (res: (Vec<crate::firstdef::BGroup>, Ghost<nat>))
    requires
        pruvo_xml_spec::params::dtd_read_b(sa, lim, x0) matches pruvo_xml_spec::params::ReadB::Ok(o2, _, _) && o2 == o@,
        ss@.len() == es@.len(),
        ss@.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(0, ss@[j] as int)
                && dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
        crate::dfltchecks::tree_at(tr, tv),
        crate::getab::ge_ok(tr, gb, o@, tv),
        crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
        crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
        gb.gnm@.len() < usize::MAX / 2,
        ro.len() == gb.gnm@.len(),
        forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
    ensures
        groups_sorted(o@, res.0@),
        forall|n: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o@, res.0@, n, a) == bad_pair(sa, x0, n, a),
        res.0@.len() <= ss@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> (#[trigger] res.0@[i]).atts@.len() <= 4 * o@.len(),
        res.1@ <= oosb_cost(
            o@.len(),
            ss@.len(),
            crate::theorems::roots_with_refs(dtd_roots(sa, x0), ss@.len() as int),
            crate::dfltall::root_bound(gb.gnm@.len() as nat, crate::dtree::lens(tv), tv.len(), crate::rgraph::rw(ro, ro.len() as int), o@.len() as int)
                + crate::oosbroot::mark_extra(crate::dtree::lens(tv), crate::rgraph::rw(ro, ro.len() as int), gb.gnm@.len() as nat, o@.len() as int),
        ),
{
    hide(crate::dtag::gsize);
    hide(crate::dfltall::root_bound);
    hide(crate::getab::ge_ok_s);
    hide(crate::gepos::gpos_ok);
    hide(crate::dfltchecks::tree_at);
    hide(crate::gerts::rt_ok);
    hide(pruvo_xml_spec::interp::dfltlegal::decls);
    hide(crate::atroots::roots_list);
    hide(crate::getab::ge_ok);
    hide(tab_ok);
    hide(tab_shape);
    hide(crate::oosbroot::mark_extra);
    let ghost rs = dtd_roots(sa, x0);
    let ghost lt = crate::dtree::lens(tv);
    let ghost rr = crate::rgraph::rw(ro, ro.len() as int);
    let ghost nn = gb.gnm@.len() as nat;
    let ghost ub = crate::dfltall::root_bound(nn, lt, tv.len(), rr, o@.len() as int) + crate::oosbroot::mark_extra(lt, rr, nn, o@.len() as int);
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        crate::atroots::lemma_dtd_roots_list(sa, x0);
        pruvo_xml_spec::interp::params::lemma_dtd_roots_attlist(sa, x0);
        crate::dfltall::lemma_rw_nonneg(ro, ro.len() as int);
        assert forall|j2: int| 0 <= j2 < ss@.len() implies (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(
            0,
            ss@[j2] as int,
        ) && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int) by {
            assert(ss@[j2] <= es@[j2] <= o@.len() && dtd_roots(sa, x0)[j2].0 == o@.subrange(0, ss@[j2] as int));
        }
        assert(ss@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(es@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(rs.subrange(0, 0) =~= Seq::<DefaultRoot>::empty());
        assert(tab_ok(o@, ss@.subrange(0, 0), es@.subrange(0, 0), rs.subrange(0, 0), Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty())) by {
            reveal(tab_ok);
            reveal(tab_shape);
        }
    }
    let n = ss.len();
    let mut en: Vec<Att> = Vec::new();
    let mut defs: Vec<Vec<Att>> = Vec::new();
    let mut mk: Vec<Vec<bool>> = Vec::new();
    let mut any = false;
    let ghost mut ws: Seq<RootWalk> = Seq::empty();
    let mut j: usize = 0;
    let ghost mut cost: int = 15;
    let ghost mut sumd: int = 0;
    let ghost mut dn: nat = 0;
    while j < n
        invariant
            n == ss@.len() == es@.len() == rs.len(),
            j <= n,
            rs == dtd_roots(sa, x0),
            pruvo_xml_spec::params::dtd_read(sa, x0) is Ok && pruvo_xml_spec::params::dtd_read(sa, x0)->Ok_0 == o@,
            crate::atroots::roots_list(rs, o@, 0),
            pruvo_xml_spec::interp::dfltlegal::decls(o@),
            forall|k: int| 0 <= k < rs.len() ==> pruvo_xml_spec::attlist::p_attlist_decl()(#[trigger] rs[k].3),
            forall|j2: int|
                0 <= j2 < ss@.len() ==> (#[trigger] ss@[j2]) <= es@[j2] <= o@.len() && rs[j2].0 == o@.subrange(0, ss@[j2] as int)
                    && rs[j2].3 == o@.subrange(ss@[j2] as int, es@[j2] as int),
            forall|j2: int, k: int| 0 <= j2 < k < ss@.len() ==> #[trigger] es@[j2] <= #[trigger] ss@[k],
            crate::dfltchecks::tree_at(tr, tv),
            crate::getab::ge_ok(tr, gb, o@, tv),
            crate::getab::ge_ok_s(g2@, tr.infos@, gk2, gq2, gnm2, o@, tv),
            crate::gepos::gpos_ok(gk2, gnm2, gs, gend@, o@),
            gb.gnm@.len() < usize::MAX / 2,
            ro.len() == gb.gnm@.len(),
            forall|i: int| 0 <= i < ro.len() ==> #[trigger] crate::gerts::rt_ok(ro, gb, o@, i),
            lt == crate::dtree::lens(tv),
            rr == crate::rgraph::rw(ro, ro.len() as int),
            nn == gb.gnm@.len(),
            rr >= 0,
            ub == crate::dfltall::root_bound(nn, lt, tv.len(), rr, o@.len() as int) + crate::oosbroot::mark_extra(lt, rr, nn, o@.len() as int),
            ws.len() == j,
            en@.len() == j && defs@.len() == j && mk@.len() == j,
            tab_ok(o@, ss@.subrange(0, j as int), es@.subrange(0, j as int), rs.subrange(0, j as int), ws, en@, defs@, mk@),
            spans_ok(o@, en@, 0, j as int),
            forall|k: int| 0 <= k < j ==> spans_ok(o@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            any == exists|k: int| 0 <= k < j && root_has_refs(#[trigger] rs[k]),
            dn == crate::theorems::roots_with_refs(rs, j as int),
            dn <= j,
            (dn > 0) == any,
            0 <= sumd <= if j > 0 { es@[j - 1] as int } else { 0 },
            crate::sortnames::wrange(en@, 0, j as int) <= sumd + 2 * j,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), j as int) <= 4 * sumd,
            0 <= cost <= 15 + 185 * sumd + 214 * j + dn * ub,
        decreases n - j,
    {
        let s = ss[j];
        let e = es[j];
        proof {
            assert(s <= e <= o@.len() && rs[j as int].0 == o@.subrange(0, s as int) && rs[j as int].3 == o@.subrange(s as int, e as int));
            if j > 0 {
                assert(es@[j - 1] <= ss@[j as int]);
            }
            assert(crate::atroots::att_at(o@, s as int, e as int)) by {
                reveal(crate::atroots::roots_list);
                assert(rs[j as int].0.len() == s);
                assert(rs[j as int].3.len() == e - s);
            }
        }
        let (ea, names, marks, has, Ghost(w), Ghost(c)) = root_row(
            o,
            s,
            e,
            tr,
            gb,
            g2,
            gend,
            Ghost(rs[j as int]),
            Ghost(gk2),
            Ghost(gq2),
            Ghost(gnm2),
            Ghost(gs),
            Ghost(ro),
            Ghost(tv),
        );
        let ghost en0 = en@;
        let ghost defs0 = defs@;
        let ghost mk0 = mk@;
        let ghost ws0 = ws;
        let ghost names_v = names@;
        let ghost marks_v = marks@;
        proof {
            lemma_tab_push(o@, ss@, es@, rs, ws0, en0, defs0, mk0, j as int, w, ea, names_v, marks_v, has);
        }
        en.push(ea);
        defs.push(names);
        mk.push(marks);
        any = any || has;
        proof {
            ws = ws.push(w);
            assert(defs@ == defs0.push(defs@[j as int]) && mk@ == mk0.push(mk@[j as int]));
            assert(defs@[j as int]@ == names_v && mk@[j as int]@ == marks_v);
            lemma_row_weights(o@, ss@[j as int] as int, es@[j as int] as int, w, en0, ea, defs0, defs@[j as int], j as int);
            assert(en0.push(ea) == en@);
            assert(any == exists|k: int| 0 <= k < j + 1 && root_has_refs(#[trigger] rs[k])) by {
                if has {
                    assert(root_has_refs(rs[j as int]));
                }
                if exists|k: int| 0 <= k < j + 1 && root_has_refs(#[trigger] rs[k]) {
                    let k = choose|k: int| 0 <= k < j + 1 && root_has_refs(#[trigger] rs[k]);
                    if k < j {
                    }
                }
            }
            assert(crate::theorems::roots_with_refs(rs, j + 1) == crate::theorems::roots_with_refs(rs, j as int) + if root_has_refs(rs[j as int]) {
                1nat
            } else {
                0nat
            });
            lemma_row_cost(nn, lt, tv.len(), rr, e - s, o@.len() as int, has, c, ub);
            if has {
                dn = dn + 1;
                assert(dn * ub == (dn - 1) * ub + ub) by (nonlinear_arith);
            }
            // The row, the iteration and the three pushes.
            cost = cost + c + 4;
            sumd = sumd + (e - s);
            assert(sumd <= es@[j as int]);
        }
        j += 1;
    }
    proof {
        assert(ss@.subrange(0, n as int) =~= ss@);
        assert(es@.subrange(0, n as int) =~= es@);
        assert(rs.subrange(0, n as int) =~= rs);
        assert(sumd <= o@.len()) by {
            if n > 0 {
                assert(ss@[n - 1] <= es@[n - 1] <= o@.len());
            }
        }
        assert forall|k2: int| 0 <= k2 < en@.len() implies (#[trigger] mk@[k2])@.len() == defs@[k2]@.len() by {
            reveal(tab_ok);
            reveal(tab_shape);
            assert(ws[k2] == ws[k2]);
        }
    }
    if !any {
        let gs0: Vec<crate::firstdef::BGroup> = Vec::new();
        proof {
            assert forall|nm: Seq<u32>, a: Seq<u32>| #[trigger] crate::firstdef::in_groups(o@, gs0@, nm, a) == bad_pair(sa, x0, nm, a) by {
                if bad_pair(sa, x0, nm, a) {
                    let (k, v) = choose|k: int, v: Seq<u32>|
                        #[trigger] pruvo_xml_spec::defaults::att_default_of(sa, x0, nm, a, k, v) && bad_default(dtd_roots(sa, x0)[k].0, v);
                    let q = lemma_dflt_mfirst(o@, ss@, es@, rs, ws, en@, defs@, mk@, sa, x0, nm, a, k, v);
                    assert(mk@[k]@[q]);
                    assert(tab_ok(o@, ss@, es@, rs, ws, en@, defs@, mk@));
                    reveal(tab_ok);
                    reveal(tab_shape);
                    assert(ws[k] == ws[k]);
                    assert(root_has_refs(rs[k]));
                }
            }
            assert(dn == 0);
        }
        return (gs0, Ghost((cost + 1) as nat));
    }
    let (groups, Ghost(cg)) = crate::firstdef::bad_groups(o, en.as_slice(), defs.as_slice(), mk.as_slice());
    proof {
        lemma_groups_bad(o@, ss@, es@, rs, ws, en@, defs@, mk@, sa, x0, groups@);
        lemma_bg_mono(
            crate::sortnames::wrange(en@, 0, n as int),
            n as nat,
            crate::firstdef::frange(crate::firstdef::dweights(defs@), n as int),
            (o@.len() + 2 * n) as nat,
            (4 * o@.len()) as nat,
        );
        assert(dn > 0);
        assert forall|i: int| 0 <= i < groups@.len() implies (#[trigger] groups@[i]).atts@.len() <= 4 * o@.len() by {
            assert(groups@[i].atts@.len() <= crate::firstdef::frange(crate::firstdef::dweights(defs@), n as int));
        }
    }
    (groups, Ghost((cost + cg + 1) as nat))
}

} // verus!
