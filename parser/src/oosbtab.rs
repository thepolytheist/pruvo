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
use crate::theorems::root_has_refs;
#[cfg(verus_only)]
use pruvo_spec::interp::unread::bad_default;
use pruvo_spec::params::DefaultRoot;
#[cfg(verus_only)]
use pruvo_spec::params::dtd_roots;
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
    &&& ss.len() == es.len() == rs.len() == ws.len() == en.len() == defs.len() == mk.len()
    &&& forall|k: int|
        #![trigger ws[k]]
        0 <= k < ws.len() ==> {
            let (en0, en1, c, v) = ws[k];
            &&& decl_ok(o, ss[k] as int, es[k] as int, en0, en1, c, v)
            &&& rs[k].0 == o.subrange(0, ss[k] as int)
            &&& rs[k].3 == o.subrange(ss[k] as int, es[k] as int)
            &&& en[k].start == en0 && en[k].name_end == en1
            &&& defs[k]@.len() == v.len()
            &&& mk[k]@.len() == v.len()
            &&& forall|q: int| 0 <= q < v.len() ==> (#[trigger] defs[k]@[q]).start == v[q].ns && defs[k]@[q].name_end == v[q].ne
            &&& forall|q: int| 0 <= q < v.len() ==> #[trigger] mk[k]@[q] == (root_has_refs(rs[k]) && vbad(o, v[q], rs[k].0))
        }
}

/// The tables' names are the walks'.
proof fn lemma_tab_names(o: Seq<u32>, ss: Seq<usize>, es: Seq<usize>, rs: Seq<DefaultRoot>, ws: Seq<RootWalk>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, k: int)
    requires
        tab_ok(o, ss, es, rs, ws, en, defs, mk),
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
    pruvo_spec::names::p_name_grammar()(dname(o, v, q))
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
        tab_ok(o, ss, es, rs, ws, en, defs, mk),
        0 <= k < ws.len(),
        0 <= q < ws[k].3.len(),
    ensures
        firstkq(o, en, defs, k, q) == (first_named(o, ws[k].3, dnm(o, defs, k, q), q) && forall|k2: int|
            0 <= k2 < k ==> !#[trigger] pruvo_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q))),
{
    hide(decl_ok);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    let a = dnm(o, defs, k, q);
    let e = key(o, en, k);
    let v = ws[k].3;
    assert(pruvo_spec::names::p_name_grammar()(a)) by {
        assert(p_name_grammar_of(o, v, q));
    }
    if firstkq(o, en, defs, k, q) {
        assert forall|q2: int| 0 <= q2 < q implies dname(o, v, q2) != a by {
            assert(defs[k]@[q2] == defs[k]@[q2]);
            assert(vd(defs, k, q2));
            assert(dnm(o, defs, k, q2) == dname(o, v, q2));
        }
        assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_spec::normalize::attlist_declares(rs[k2].3, e, a) by {
            let (en0, en1, c, v2) = ws[k2];
            assert(decl_ok(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2) && rs[k2].3 == o.subrange(ss[k2] as int, es[k2] as int));
            crate::attdefs::lemma_declares(o, ss[k2] as int, es[k2] as int, en0, en1, c, v2, e, a);
            if pruvo_spec::normalize::attlist_declares(rs[k2].3, e, a) {
                let q2 = choose|q2: int| 0 <= q2 < v2.len() && #[trigger] dname(o, v2, q2) == a;
                lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k2);
                assert(dnm(o, defs, k2, q2) == a);
                assert(key(o, en, k2) == e);
                assert(defs[k2]@[q2] == defs[k2]@[q2]);
            }
        }
    }
    if first_named(o, v, a, q) && forall|k2: int|
        0 <= k2 < k ==> !#[trigger] pruvo_spec::normalize::attlist_declares(rs[k2].3, e, a) {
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
                    assert(!pruvo_spec::normalize::attlist_declares(rs[k2].3, e, a));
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
        forall|k2: int| 0 <= k2 < rs.len() ==> pruvo_spec::attlist::p_attlist_decl()(#[trigger] rs[k2].3),
        pruvo_spec::defaults::att_default_of(sa, x0, n, a, k, v),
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
    assert(pruvo_spec::defaults::attlist_default(rs[k].3, n, a, v));
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, c, w, n, a, v);
    let (q, vs) = choose|q: int, vs: int| #[trigger] first_named(o, w, a, q) && #[trigger] val_at(o, w[q], vs) && v == o.subrange(vs, w[q].end as int);
    lemma_tab_names(o, ss, es, rs, ws, en, defs, mk, k);
    assert(dnm(o, defs, k, q) == a);
    lemma_firstkq_decl(o, ss, es, rs, ws, en, defs, mk, k, q);
    assert forall|k2: int| 0 <= k2 < k implies !#[trigger] pruvo_spec::normalize::attlist_declares(rs[k2].3, key(o, en, k), dnm(o, defs, k, q)) by {}
    assert(firstkq(o, en, defs, k, q));
    // The value reads a reference, so its declaration holds one.
    assert(root_has_refs(rs[k])) by {
        reveal(bad_default);
        let (vs2, kv, a2, n2) = choose|vs2: Seq<(bool, Seq<u32>)>, kv: int, a2: bool, n2: Seq<u32>|
            #![trigger pruvo_spec::expansion::att_value_t(pruvo_spec::expansion::nothing(), pruvo_spec::expansion::nothing(), pruvo_spec::expansion::name_leaf(true))(v, vs2), vs2[kv], pruvo_spec::tree::reaches(rs[k].0, vs2[kv].0, vs2[kv].1, a2, n2)]
            pruvo_spec::expansion::att_value_t(pruvo_spec::expansion::nothing(), pruvo_spec::expansion::nothing(), pruvo_spec::expansion::name_leaf(true))(v, vs2) && 0 <= kv < vs2.len()
                && pruvo_spec::tree::reaches(rs[k].0, vs2[kv].0, vs2[kv].1, a2, n2) && pruvo_spec::tree::unread_ref(rs[k].0, n2);
        pruvo_spec::interp::dfltlegal::lemma_default_refs_in(rs[k].3, n, a, v, vs2, kv);
        let (ns, kk) = choose|ns: Seq<(bool, Seq<u32>)>, kk: int|
            #![trigger pruvo_spec::expansion::attlist_default_refs()(rs[k].3, ns), ns[kk]]
            pruvo_spec::expansion::attlist_default_refs()(rs[k].3, ns) && 0 <= kk < ns.len() && ns[kk] == vs2[kv];
        assert(pruvo_spec::expansion::attlist_default_refs()(rs[k].3, ns) && ns.len() > 0);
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
        pruvo_spec::defaults::att_default_of(sa, x0, key(o, en, k), dnm(o, defs, k, q), k, v),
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
    assert(pruvo_spec::names::p_name_grammar()(a)) by {
        assert(p_name_grammar_of(o, w, q));
    }
    crate::attdefs::lemma_default(o, ss[k] as int, es[k] as int, en0, en1, c, w, e, a, v);
    assert(first_named(o, w, a, q) && val_at(o, w[q], vs));
    assert(pruvo_spec::defaults::attlist_default(rs[k].3, e, a, v));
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
proof fn lemma_defs_weight(t: Seq<u32>, b: int, c: int, v: Seq<ADef>)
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
        pruvo_spec::attlist::p_attlist_decl()(r.3),
        crate::atroots::att_at(o@, s as int, e as int),
        pruvo_spec::interp::dfltlegal::decls(o@),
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
    (Att { start: en0, name_end: en1, end: en1 }, names, marks, has, Ghost(w), Ghost((ca + cm + v.len() + 2) as nat))
}

// --- The table of all roots ------------------------------------------------------------------------

/// The attribute `a` of the element type `n` has a default value that reads an unread reference.
pub open spec fn bad_pair(sa: bool, x0: Seq<u32>, n: Seq<u32>, a: Seq<u32>) -> bool {
    exists|k: int, v: Seq<u32>|
        #[trigger] pruvo_spec::defaults::att_default_of(sa, x0, n, a, k, v) && bad_default(dtd_roots(sa, x0)[k].0, v)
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
proof fn lemma_frange_same(f1: Seq<nat>, f2: Seq<nat>, n: int)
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
        forall|k2: int| 0 <= k2 < rs.len() ==> pruvo_spec::attlist::p_attlist_decl()(#[trigger] rs[k2].3),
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
                #[trigger] pruvo_spec::defaults::att_default_of(sa, x0, n, a, k, v) && bad_default(dtd_roots(sa, x0)[k].0, v);
            let q = lemma_dflt_mfirst(o, ss, es, rs, ws, en, defs, mk, sa, x0, n, a, k, v);
        }
    }
}

/// The name of `x` is `a`.
pub open spec fn att_name_eq(t: Seq<u32>, x: Att, a: Seq<u32>) -> bool {
    crate::atts::att_name(t, x) == a
}

} // verus!
