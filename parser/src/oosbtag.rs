//! Whether a start tag receives a default value that reads an unread reference (part (B) of
//! `OUT-OF-SCOPE-UNREAD-ENTITY`, `interp::unread::tag_bad`; decision 0018, step 6c): the group of
//! its element type (`oosbtab::oosb_table`), found by a binary search, holds a name the tag does
//! not specify. The tag's attribute names are distinct (Unique Att Spec), so that is when fewer of
//! them are in the group than the group holds.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::firstdef::strict;
use crate::sortnames::cmp2;
#[cfg(verus_only)]
use crate::sortnames::{
    clog, lemma_clog_mono, lemma_lex_antisym, lemma_lex_total, lemma_lex_trans, lex_le, spans_ok,
};
use vstd::prelude::*;

verus! {

/// `a` comes strictly before `b`.
pub open spec fn lex_lt(a: Seq<u32>, b: Seq<u32>) -> bool {
    lex_le(a, b) && a != b
}

/// Halving a range of at least two takes a step off `clog`.
proof fn lemma_clog_half(m: nat)
    requires
        m >= 2,
    ensures
        clog(m / 2) + 1 <= clog(m),
{
    assert(clog(m) == 1 + clog(((m + 1) / 2) as nat));
    lemma_clog_mono(m / 2, ((m + 1) / 2) as nat);
}

/// **Where the name `t[a..b]` is among the strictly ordered names of `v`** (spans in `o`), if it is
/// there: a binary search. At most `(clog(|v|) + 1) * (b - a + 3) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn find_att(o: &[u32], v: &[Att], t: &[u32], a: usize, b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        strict(o@, v@),
        spans_ok(o@, v@, 0, v@.len() as int),
        a <= b <= t@.len(),
    ensures
        match r.0 {
            Some(i) => i < v@.len() && att_name(o@, v@[i as int]) == t@.subrange(a as int, b as int),
            None => forall|i: int| 0 <= i < v@.len() ==> att_name(o@, #[trigger] v@[i]) != t@.subrange(a as int, b as int),
        },
        r.1@ <= (clog(v@.len() as nat) + 1) * (b - a + 3) + 1,
{
    let ghost key = t@.subrange(a as int, b as int);
    let n = v.len();
    let mut lo: usize = 0;
    let mut hi: usize = n;
    let ghost mut it: nat = 0;
    let ghost mut cost: nat = 0;
    let ghost lg = clog(n as nat);
    while lo < hi
        invariant
            n == v@.len(),
            strict(o@, v@),
            spans_ok(o@, v@, 0, n as int),
            a <= b <= t@.len(),
            key == t@.subrange(a as int, b as int),
            lg == clog(n as nat),
            lo <= hi <= n,
            forall|x: int| 0 <= x < lo ==> lex_lt(att_name(o@, #[trigger] v@[x]), key),
            forall|x: int| hi <= x < n ==> lex_lt(key, att_name(o@, #[trigger] v@[x])),
            hi > lo ==> it + clog((hi - lo) as nat) <= lg,
            hi == lo ==> it <= lg + 1,
            cost <= it * (b - a + 3),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        proof {
            assert(v@[mid as int].start <= v@[mid as int].name_end <= o@.len());
        }
        let (le, eq, Ghost(cc)) = cmp2(o, v[mid].start, v[mid].name_end, t, a, b);
        let ghost m0 = (hi - lo) as nat;
        proof {
            assert(cc <= b - a + 2);
            assert(it * (b - a + 3) + (b - a + 3) == (it + 1) * (b - a + 3)) by (nonlinear_arith);
        }
        if eq {
            proof {
                assert(it + 1 <= lg + 1);
                assert((it + 1) * (b - a + 3) <= (lg + 1) * (b - a + 3)) by (nonlinear_arith)
                    requires
                        it + 1 <= lg + 1,
                        b - a + 3 >= 0,
                ;
            }
            return (Some(mid), Ghost(cost + cc + 2));
        }
        let ghost nm_mid = att_name(o@, v@[mid as int]);
        if le {
            proof {
                assert forall|x: int| 0 <= x < mid + 1 implies lex_lt(att_name(o@, #[trigger] v@[x]), key) by {
                    if x < lo {
                    } else if x < mid {
                        assert(lex_le(att_name(o@, v@[x]), nm_mid) && att_name(o@, v@[x]) != nm_mid);
                        lemma_lex_trans(att_name(o@, v@[x]), nm_mid, key);
                        if att_name(o@, v@[x]) == key {
                            lemma_lex_antisym(nm_mid, key);
                        }
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                lemma_lex_total(nm_mid, key);
                assert forall|x: int| mid <= x < n implies lex_lt(key, att_name(o@, #[trigger] v@[x])) by {
                    if x >= hi {
                    } else if x > mid {
                        assert(lex_le(nm_mid, att_name(o@, v@[x])) && nm_mid != att_name(o@, v@[x]));
                        lemma_lex_trans(key, nm_mid, att_name(o@, v@[x]));
                        if att_name(o@, v@[x]) == key {
                            lemma_lex_antisym(nm_mid, key);
                        }
                    }
                }
            }
            hi = mid;
        }
        proof {
            let m1 = (hi - lo) as nat;
            assert(m1 <= m0 / 2);
            if m0 >= 2 {
                lemma_clog_half(m0);
                lemma_clog_mono(m1, m0 / 2);
            }
            it = it + 1;
            cost = cost + cc + 1;
        }
    }
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies att_name(o@, #[trigger] v@[i]) != key by {}
        assert(it * (b - a + 3) <= (lg + 1) * (b - a + 3)) by (nonlinear_arith)
            requires
                it <= lg + 1,
                b - a + 3 >= 0,
        ;
    }
    (None, Ghost(cost + 1))
}

// --- Counting the names a tag specifies ------------------------------------------------------------

/// How many of the names `tn` are in `g`.
pub open spec fn cnt(tn: Seq<Seq<u32>>, g: Seq<Seq<u32>>) -> nat
    decreases tn.len(),
{
    if tn.len() == 0 {
        0
    } else {
        cnt(tn.drop_last(), g) + if g.contains(tn.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// The count of distinct names is the size of the intersection of their sets.
proof fn lemma_cnt_set(tn: Seq<Seq<u32>>, g: Seq<Seq<u32>>)
    requires
        tn.no_duplicates(),
    ensures
        cnt(tn, g) == tn.to_set().intersect(g.to_set()).len(),
    decreases tn.len(),
{
    broadcast use vstd::set::group_set_lemmas;
    broadcast use vstd::seq_lib::group_seq_properties;

    if tn.len() == 0 {
        assert(tn.to_set() =~= Set::<Seq<u32>>::empty());
        assert(tn.to_set().intersect(g.to_set()) =~= Set::<Seq<u32>>::empty());
    } else {
        let r = tn.drop_last();
        let x = tn.last();
        assert(r.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies r[i] != r[j] by {
                assert(r[i] == tn[i] && r[j] == tn[j]);
            }
        }
        lemma_cnt_set(r, g);
        assert(tn.to_set() =~= r.to_set().insert(x)) by {
            assert forall|a: Seq<u32>| tn.to_set().contains(a) <==> r.to_set().insert(x).contains(a) by {
                if tn.contains(a) {
                    let i = choose|i: int| 0 <= i < tn.len() && tn[i] == a;
                    if i < r.len() {
                        assert(r[i] == a);
                    }
                }
                if r.contains(a) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == a;
                    assert(tn[i] == a);
                }
            }
        }
        assert(!r.to_set().contains(x)) by {
            if r.contains(x) {
                let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
                assert(tn[i] == tn[tn.len() - 1]);
            }
        }
        let s0 = r.to_set().intersect(g.to_set());
        if g.contains(x) {
            assert(tn.to_set().intersect(g.to_set()) =~= s0.insert(x));
            assert(!s0.contains(x));
        } else {
            assert(tn.to_set().intersect(g.to_set()) =~= s0);
        }
    }
}

/// **Fewer of the distinct names `tn` are in the distinct names `g` than `g` holds exactly when
/// `g` holds a name `tn` does not.**
pub proof fn lemma_cnt(tn: Seq<Seq<u32>>, g: Seq<Seq<u32>>)
    requires
        tn.no_duplicates(),
        g.no_duplicates(),
    ensures
        (cnt(tn, g) < g.len()) == exists|a: Seq<u32>| #[trigger] g.contains(a) && !tn.contains(a),
{
    broadcast use vstd::set::group_set_lemmas;

    lemma_cnt_set(tn, g);
    g.unique_seq_to_set();
    let s = tn.to_set().intersect(g.to_set());
    let gs = g.to_set();
    assert(s.subset_of(gs));
    if exists|a: Seq<u32>| #[trigger] g.contains(a) && !tn.contains(a) {
        let a = choose|a: Seq<u32>| #[trigger] g.contains(a) && !tn.contains(a);
        assert(s.subset_of(gs.remove(a)));
        vstd::set_lib::lemma_len_subset(s, gs.remove(a));
    } else {
        assert(gs.subset_of(s));
        vstd::set_lib::lemma_len_subset(gs, s);
        vstd::set_lib::lemma_len_subset(s, gs);
    }
}

// --- One tag ---------------------------------------------------------------------------------------

/// The names of the attributes `v[lo..hi]` of `t`.
pub open spec fn tnames(t: Seq<u32>, v: Seq<Att>, lo: int, hi: int) -> Seq<Seq<u32>> {
    Seq::new((hi - lo) as nat, |y: int| att_name(t, v[lo + y]))
}

/// The names group `g` holds.
pub open spec fn gnames(o: Seq<u32>, g: crate::firstdef::BGroup) -> Seq<Seq<u32>> {
    Seq::new(g.atts@.len(), |x: int| att_name(o, g.atts@[x]))
}

/// The group of the element type `e` holds a name that `tn` does not.
pub open spec fn tag_bad_g(o: Seq<u32>, gs: Seq<crate::firstdef::BGroup>, e: Seq<u32>, tn: Seq<Seq<u32>>) -> bool {
    exists|i: int|
        0 <= i < gs.len() && crate::firstdef::gname(o, #[trigger] gs[i]) == e && exists|a: Seq<u32>| #[trigger] gnames(o, gs[i]).contains(a) && !tn.contains(a)
}

/// The cost of `tag_bad_x` on a tag whose element type's name has `l` characters and whose
/// attributes' comparison costs are `w`, `m` of them, with at most `k` groups or names in a group.
pub open spec fn tb_cost(k: nat, l: int, w: int, m: int) -> int {
    (clog(k) + 1) * (l + 3 + w + m) + 2 * m + 3
}

/// **Whether the tag with element type `t[ns..ne]` and attributes `atts[lo..hi]` receives a default
/// that reads an unread reference**: the group of its element type, then a lookup of each of its
/// attributes' names in the group, counted.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::too_many_arguments)]
pub fn tag_bad_x(
    o: &[u32],
    gs: &[crate::firstdef::BGroup],
    ge: &[Att],
    t: &[u32],
    atts: &[Att],
    lo: usize,
    hi: usize,
    ns: usize,
    ne: usize,
    Ghost(k): Ghost<nat>,
) -> (r: (bool, Ghost<nat>))
    requires
        crate::oosbtab::groups_sorted(o@, gs@),
        ge@.len() == gs@.len(),
        forall|i: int| 0 <= i < gs@.len() ==> #[trigger] ge@[i] == gs@[i].e,
        gs@.len() <= k,
        forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() <= k,
        lo <= hi <= atts@.len(),
        spans_ok(t@, atts@, lo as int, hi as int),
        crate::atts::names_distinct(t@, atts@, lo as int, hi as int),
        ns <= ne <= t@.len(),
    ensures
        r.0 == tag_bad_g(o@, gs@, t@.subrange(ns as int, ne as int), tnames(t@, atts@, lo as int, hi as int)),
        r.1@ <= tb_cost(k, ne - ns, crate::sortnames::wrange(atts@, lo as int, hi as int) as int, hi - lo),
{
    let ghost e = t@.subrange(ns as int, ne as int);
    let ghost tn = tnames(t@, atts@, lo as int, hi as int);
    proof {
        assert(strict(o@, ge@)) by {
            assert forall|x: int, y: int| 0 <= x < y < ge@.len() implies lex_le(att_name(o@, #[trigger] ge@[x]), att_name(o@, #[trigger] ge@[y]))
                && att_name(o@, ge@[x]) != att_name(o@, ge@[y]) by {
                assert(ge@[x] == gs@[x].e && ge@[y] == gs@[y].e);
            }
        }
        assert(spans_ok(o@, ge@, 0, ge@.len() as int)) by {
            assert forall|x: int| 0 <= x < ge@.len() implies (#[trigger] ge@[x]).start <= ge@[x].name_end <= o@.len() by {
                assert(ge@[x] == gs@[x].e);
            }
        }
        assert(tn.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < tn.len() && 0 <= y < tn.len() && x != y implies tn[x] != tn[y] by {
                if x < y {
                    assert(att_name(t@, atts@[lo + x]) != att_name(t@, atts@[lo + y]));
                } else {
                    assert(att_name(t@, atts@[lo + y]) != att_name(t@, atts@[lo + x]));
                }
            }
        }
        lemma_clog_mono(ge@.len() as nat, k);
    }
    let (gi, Ghost(c0)) = find_att(o, ge, t, ns, ne);
    let gi = match gi {
        Some(gi) => gi,
        None => {
            proof {
                if tag_bad_g(o@, gs@, e, tn) {
                    let i = choose|i: int|
                        0 <= i < gs@.len() && crate::firstdef::gname(o@, #[trigger] gs@[i]) == e && exists|a: Seq<u32>|
                            #[trigger] gnames(o@, gs@[i]).contains(a) && !tn.contains(a);
                    assert(ge@[i] == gs@[i].e);
                }
                assert((clog(ge@.len() as nat) + 1) * (ne - ns + 3) <= (clog(k) + 1) * (ne - ns + 3)) by (nonlinear_arith)
                    requires
                        clog(ge@.len() as nat) <= clog(k),
                        ne - ns + 3 >= 0,
                ;
                lemma_tb_cost(k, ne - ns, crate::sortnames::wrange(atts@, lo as int, hi as int) as int, hi - lo);
            }
            return (false, Ghost(c0 + 1));
        },
    };
    let g = &gs[gi];
    let ghost gn = gnames(o@, *g);
    proof {
        assert(ge@[gi as int] == gs@[gi as int].e);
        assert(strict(o@, g.atts@) && spans_ok(o@, g.atts@, 0, g.atts@.len() as int));
        assert(gn.no_duplicates()) by {
            assert forall|x: int, y: int| 0 <= x < gn.len() && 0 <= y < gn.len() && x != y implies gn[x] != gn[y] by {
                if x < y {
                    assert(att_name(o@, g.atts@[x]) != att_name(o@, g.atts@[y]));
                } else {
                    assert(att_name(o@, g.atts@[y]) != att_name(o@, g.atts@[x]));
                }
            }
        }
        lemma_clog_mono(g.atts@.len() as nat, k);
    }
    let mut h: usize = 0;
    let mut y: usize = lo;
    let ghost lg = clog(k);
    let ghost mut cost: int = (c0 + 1) as int;
    while y < hi
        invariant
            lo <= y <= hi <= atts@.len(),
            spans_ok(t@, atts@, lo as int, hi as int),
            strict(o@, g.atts@),
            spans_ok(o@, g.atts@, 0, g.atts@.len() as int),
            gn == gnames(o@, *g),
            tn == tnames(t@, atts@, lo as int, hi as int),
            h == cnt(tn.subrange(0, y - lo), gn),
            h <= y - lo,
            lg == clog(k),
            clog(g.atts@.len() as nat) <= lg,
            0 <= cost <= c0 + 1 + (lg + 1) * (crate::sortnames::wrange(atts@, lo as int, y as int) + (y - lo)) + 2 * (y - lo),
        decreases hi - y,
    {
        proof {
            assert(atts@[y as int].start <= atts@[y as int].name_end <= t@.len());
        }
        let (fy, Ghost(c1)) = find_att(o, g.atts.as_slice(), t, atts[y].start, atts[y].name_end);
        let ghost prev = tn.subrange(0, y - lo);
        proof {
            assert(tn.subrange(0, y + 1 - lo) =~= prev.push(tn[y - lo]));
            assert(tn.subrange(0, y + 1 - lo).drop_last() =~= prev);
            assert(tn[y - lo] == att_name(t@, atts@[y as int]));
        }
        if fy.is_some() {
            proof {
                let x = fy.unwrap() as int;
                assert(gn[x] == att_name(o@, g.atts@[x]));
                assert(gn.contains(tn[y - lo]));
            }
            h += 1;
        } else {
            proof {
                assert(!gn.contains(tn[y - lo])) by {
                    if gn.contains(tn[y - lo]) {
                        let x = choose|x: int| 0 <= x < gn.len() && gn[x] == tn[y - lo];
                        assert(att_name(o@, g.atts@[x]) == att_name(t@, atts@[y as int]));
                    }
                }
            }
        }
        proof {
            let ly = atts@[y as int].name_end - atts@[y as int].start;
            assert(crate::sortnames::wrange(atts@, lo as int, y + 1) == crate::sortnames::wrange(atts@, lo as int, y as int) + crate::sortnames::w1(atts@, y as int));
            assert(crate::sortnames::w1(atts@, y as int) == ly + 2);
            assert((clog(g.atts@.len() as nat) + 1) * (ly + 3) <= (lg + 1) * (ly + 3)) by (nonlinear_arith)
                requires
                    clog(g.atts@.len() as nat) <= lg,
                    ly + 3 >= 0,
            ;
            assert((lg + 1) * (crate::sortnames::wrange(atts@, lo as int, y as int) + (y - lo)) + (lg + 1) * (ly + 3) == (lg + 1) * (
            crate::sortnames::wrange(atts@, lo as int, y + 1) + (y + 1 - lo))) by (nonlinear_arith)
                requires
                    crate::sortnames::wrange(atts@, lo as int, y + 1) == crate::sortnames::wrange(atts@, lo as int, y as int) + ly + 2,
            ;
            cost = cost + c1 + 1;
        }
        y += 1;
    }
    proof {
        assert(tn.subrange(0, hi - lo) =~= tn);
        lemma_cnt(tn, gn);
        assert(tag_bad_g(o@, gs@, e, tn) == (exists|a: Seq<u32>| #[trigger] gn.contains(a) && !tn.contains(a))) by {
            if tag_bad_g(o@, gs@, e, tn) {
                let i = choose|i: int|
                    0 <= i < gs@.len() && crate::firstdef::gname(o@, #[trigger] gs@[i]) == e && exists|a: Seq<u32>|
                        #[trigger] gnames(o@, gs@[i]).contains(a) && !tn.contains(a);
                if i != gi {
                    assert(ge@[i] == gs@[i].e);
                    if i < gi {
                        assert(crate::firstdef::gname(o@, gs@[i]) != crate::firstdef::gname(o@, gs@[gi as int]));
                    } else {
                        assert(crate::firstdef::gname(o@, gs@[gi as int]) != crate::firstdef::gname(o@, gs@[i]));
                    }
                }
            }
            if exists|a: Seq<u32>| #[trigger] gn.contains(a) && !tn.contains(a) {
                assert(crate::firstdef::gname(o@, gs@[gi as int]) == e);
            }
        }
        assert(g.atts@.len() == gn.len());
        assert((clog(ge@.len() as nat) + 1) * (ne - ns + 3) <= (lg + 1) * (ne - ns + 3)) by (nonlinear_arith)
            requires
                clog(ge@.len() as nat) <= lg,
                ne - ns + 3 >= 0,
        ;
        lemma_tb_cost(k, ne - ns, crate::sortnames::wrange(atts@, lo as int, hi as int) as int, hi - lo);
        assert((lg + 1) * (ne - ns + 3) + (lg + 1) * (crate::sortnames::wrange(atts@, lo as int, hi as int) + (hi - lo)) == (lg + 1) * (ne - ns + 3
            + crate::sortnames::wrange(atts@, lo as int, hi as int) + (hi - lo))) by (nonlinear_arith);
        let w = crate::sortnames::wrange(atts@, lo as int, hi as int) as int;
        let m = hi - lo;
        assert(c0 <= (lg + 1) * (ne - ns + 3) + 1);
        assert(cost <= c0 + 1 + (lg + 1) * (w + m) + 2 * m);
        assert(tb_cost(k, ne - ns, w, m) == (lg + 1) * (ne - ns + 3 + w + m) + 2 * m + 3);
    }
    (h < g.atts.len(), Ghost((cost + 1) as nat))
}

/// `tb_cost` is at least the lookup of the element type.
proof fn lemma_tb_cost(k: nat, l: int, w: int, m: int)
    requires
        l >= 0,
        w >= 0,
        m >= 0,
    ensures
        (clog(k) + 1) * (l + 3) + 2 <= tb_cost(k, l, w, m),
{
    assert((clog(k) + 1) * (l + 3) <= (clog(k) + 1) * (l + 3 + w + m)) by (nonlinear_arith)
        requires
            w >= 0,
            m >= 0,
    ;
}

} // verus!
