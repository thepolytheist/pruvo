//! Names as numbers (decision 0018, step 5, for Bind): the names of parameter entities that the
//! declaration tree's items declare or reference, numbered so that two items have the same number
//! exactly when they have the same name. Bind's tables are then arrays indexed by these numbers.
//! The names are sorted once (`sortnames::sort_atts`): for `m` names of total length `w`, about
//! `(w + m) log m` steps (`sort_bound`). Over a tree whose texts have `l` characters in all, both
//! are at most a few times `l`, so numbering costs `ids_bound(l, nodes)`.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
use crate::dtree::Info;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens, sub};
#[cfg(verus_only)]
use crate::pedecl::pdecl;
use crate::pedecl::pe_decl_name;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, subset_kind};
#[cfg(verus_only)]
use crate::sortnames::{
    clog, lemma_lex_antisym, lex_le, nm, sort_bound, sorted_perm, spans_ok, wrange,
};
use crate::sortnames::{cmp_text, sort_atts};
#[cfg(verus_only)]
use pruvo_xml_spec::entities::ge_decl_named;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::lemma_pe_reference_shape;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
use vstd::prelude::*;

verus! {

/// The spans `v` of `t` have numbers `ids` below `count`, equal exactly when their names are.
pub open spec fn numbered(t: Seq<u32>, v: Seq<Att>, ids: Seq<usize>, count: nat) -> bool {
    &&& ids.len() == v.len()
    &&& forall|j: int| 0 <= j < ids.len() ==> #[trigger] ids[j] < count
    &&& forall|i: int, j: int|
        0 <= i < ids.len() && 0 <= j < ids.len() ==> (#[trigger] ids[i] == #[trigger] ids[j]) == (att_name(t, v[i])
            == att_name(t, v[j]))
}

/// Numbers the names of the spans `v` of `t`: sorts them, then counts the changes of name along
/// the sorted order.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn number_names(t: &[u32], v: &[Att]) -> (res: (Vec<usize>, usize, Ghost<nat>))
    requires
        spans_ok(t@, v@, 0, v@.len() as int),
        v@.len() < usize::MAX,
    ensures
        numbered(t@, v@, res.0@, res.1 as nat),
        res.1 <= v@.len(),
        res.2@ <= sort_bound(wrange(v@, 0, v@.len() as int), v@.len() as nat) + 2 * wrange(v@, 0, v@.len() as int) + 12
            * v@.len() + 40,
{
    let n = v.len();
    let mut ids: Vec<usize> = Vec::new();
    let mut z: usize = 0;
    while z < n
        invariant
            z <= n == v@.len(),
            ids@.len() == z,
        decreases n - z,
    {
        ids.push(0);
        z += 1;
    }
    if n == 0 {
        return (ids, 0, Ghost(4 * n as nat + 18));
    }
    let (s, Ghost(c0)) = sort_atts(t, v, 0, n);
    // `b[p]` is the number of changes of name along `s` up to position `p`.
    let ghost mut b: Seq<nat> = seq![0nat];
    let ghost mut cost: nat = 4 * n as nat + 18 + c0 + 16;
    let mut cur: usize = 0;
    ids.set(s[0], 0);
    let mut j: usize = 1;
    while j < n
        invariant
            n == v@.len(),
            1 <= j <= n,
            sorted_perm(t@, v@, s@, 0, n as int),
            spans_ok(t@, v@, 0, n as int),
            b.len() == j,
            cur == b[j - 1],
            cur < j,
            forall|p: int, r: int| 0 <= p <= r < j ==> #[trigger] b[p] <= #[trigger] b[r],
            forall|p: int, r: int|
                0 <= p < j && 0 <= r < j ==> (#[trigger] b[p] == #[trigger] b[r]) == (nm(t@, v@, s@[p] as int) == nm(
                    t@,
                    v@,
                    s@[r] as int,
                )),
            ids@.len() == n,
            forall|p: int| 0 <= p < j ==> #[trigger] ids@[s@[p] as int] == b[p],
            cost <= 4 * n + 34 + c0 + 3 * j + 2 * crate::sortnames::wsum(v@, s@.subrange(0, j as int)),
        decreases n - j,
    {
        let x = s[j - 1];
        let y = s[j];
        let (_le, same, Ghost(c1)) = cmp_text(t, v[x].start, v[x].name_end, v[y].start, v[y].name_end);
        proof {
            assert(s@[j - 1] != s@[j as int]);
            let nx = nm(t@, v@, x as int);
            let ny = nm(t@, v@, y as int);
            if same {
                b = b.push(b[j - 1]);
            } else {
                b = b.push(b[j - 1] + 1);
                assert forall|p: int| 0 <= p < j implies nm(t@, v@, s@[p] as int) != ny by {
                    let np = nm(t@, v@, s@[p] as int);
                    if np == ny && p < j - 1 {
                        assert(lex_le(np, nx));
                        assert(lex_le(nx, ny));
                        lemma_lex_antisym(np, nx);
                    }
                }
            }
        }
        if !same {
            cur += 1;
        }
        ids.set(y, cur);
        proof {
            assert forall|p: int| 0 <= p < j + 1 implies #[trigger] ids@[s@[p] as int] == b[p] by {
                if p < j {
                    assert(s@[p] != s@[j as int]);
                }
            }
            crate::sortnames::lemma_wsum_prefix(v@, s@, j as int);
            cost = cost + c1 + 3;
        }
        j += 1;
    }
    proof {
        let w = wrange(v@, 0, n as int);
        assert(s@.subrange(0, n as int) =~= s@);
        crate::sortnames::lemma_wsum_le(v@, s@, 0, n as int);
        assert forall|i: int, k: int|
            0 <= i < ids@.len() && 0 <= k < ids@.len() implies (#[trigger] ids@[i] == #[trigger] ids@[k]) == (att_name(
            t@,
            v@[i],
        ) == att_name(t@, v@[k])) by {
            let iu = i as usize;
            let ku = k as usize;
            assert(s@.contains(iu));
            assert(s@.contains(ku));
            let pi = choose|p: int| 0 <= p < s@.len() && s@[p] == iu;
            let pk = choose|p: int| 0 <= p < s@.len() && s@[p] == ku;
            assert(ids@[i] == b[pi]);
            assert(ids@[k] == b[pk]);
        }
        assert forall|i: int| 0 <= i < ids@.len() implies #[trigger] ids@[i] < cur + 1 by {
            let iu = i as usize;
            assert(s@.contains(iu));
            let pi = choose|p: int| 0 <= p < s@.len() && s@[p] == iu;
            assert(b[pi] <= b[n - 1]);
        }
    }
    (ids, cur + 1, Ghost(cost))
}

// --- The names of the declaration tree -------------------------------------------------------------

/// The name of the parameter entity that the item `it` of `t` references ([69] `PEReference`) or
/// declares ([72] `PEDecl`), if any.
pub open spec fn pe_name_of(t: Seq<u32>, it: Item) -> Option<Seq<u32>> {
    let d = sub(t, it);
    if it.kind == Part::PERef && d.len() >= 2 {
        Some(d.subrange(1, d.len() - 1))
    } else if it.kind == Part::Decl && exists|n: Seq<u32>| #[trigger] pdecl(d, n) {
        Some(choose|n: Seq<u32>| #[trigger] pdecl(d, n))
    } else {
        None
    }
}

/// The name of the general entity that the item `it` of `t` declares ([71] `GEDecl`), if any.
pub open spec fn ge_name_of(t: Seq<u32>, it: Item) -> Option<Seq<u32>> {
    let d = sub(t, it);
    if it.kind == Part::Decl && exists|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(d) {
        Some(choose|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(d))
    } else {
        None
    }
}

/// The name of item `it`: of a general entity when `ge`, of a parameter entity otherwise.
pub open spec fn name_of(ge: bool, t: Seq<u32>, it: Item) -> Option<Seq<u32>> {
    if ge {
        ge_name_of(t, it)
    } else {
        pe_name_of(t, it)
    }
}

/// `pool` holds each text of `tv[..k]` at its offset.
pub open spec fn pooled(pool: Seq<u32>, offs: Seq<usize>, tv: Seq<Seq<u32>>, k: int) -> bool {
    &&& offs.len() >= k
    &&& forall|i: int|
        0 <= i < k ==> #[trigger] offs[i] + tv[i].len() <= pool.len() && pool.subrange(
            offs[i] as int,
            offs[i] + tv[i].len(),
        ) == tv[i]
}

/// The bound on numbering the names of a tree whose texts have `l` characters in all.
pub open spec fn ids_bound(l: nat, m: nat) -> nat {
    sort_bound(3 * l, l) + 160 * l + 80 * m + 120
}

/// Sorting more costs more.
pub proof fn lemma_sort_bound_mono(w1: nat, n1: nat, w2: nat, n2: nat)
    requires
        w1 <= w2,
        n1 <= n2,
    ensures
        sort_bound(w1, n1) <= sort_bound(w2, n2),
{
    crate::sortnames::lemma_clog_mono(n1, n2);
    let c1 = clog(n1) + 1;
    let c2 = clog(n2) + 1;
    assert(20 * (w1 + n1) * c1 <= 20 * (w2 + n2) * c2) by (nonlinear_arith)
        requires
            w1 + n1 <= w2 + n2,
            c1 <= c2,
    ;
}


/// Where item `q` starts, or the end of the text after the last one.
pub open spec fn pos_of(t: Seq<u32>, v: Seq<Item>, q: int) -> int {
    if 0 <= q < v.len() {
        v[q].start as int
    } else {
        t.len() as int
    }
}

/// The lengths of a prefix of the texts are at most all of them.
proof fn lemma_lens_sub_le(tv: Seq<Seq<u32>>, k: int)
    requires
        0 <= k <= tv.len(),
    ensures
        lens(tv.subrange(0, k)) <= lens(tv),
    decreases tv.len() - k,
{
    if k < tv.len() {
        lemma_lens_sub_le(tv, k + 1);
        crate::dtree::lemma_lens_push(tv.subrange(0, k), tv[k]);
        assert(tv.subrange(0, k + 1) =~= tv.subrange(0, k).push(tv[k]));
    } else {
        assert(tv.subrange(0, k) =~= tv);
    }
}

/// An extra span after them leaves the cost of the first spans alone.
pub proof fn lemma_wrange_push(v: Seq<Att>, x: Att, b: int)
    requires
        0 <= b <= v.len(),
    ensures
        wrange(v.push(x), 0, b) == wrange(v, 0, b),
    decreases b,
{
    if b > 0 {
        lemma_wrange_push(v, x, b - 1);
        assert(v.push(x)[b - 1] == v[b - 1]);
    }
}

/// One step along the tiling: item `q` ends where the next position is.
proof fn lemma_pos_next(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q < v.len(),
    ensures
        pos_of(t, v, q) == v[q].start,
        pos_of(t, v, q + 1) == v[q].end,
        v[q].start < v[q].end <= t.len(),
{
    assert(item_ok(t, v[q]));
    if q + 1 < v.len() {
        assert(v[q].end == v[q + 1].start);
    } else {
        assert(v.last() == v[q]);
    }
}

/// A text has no more items than characters.
proof fn lemma_items_le(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q <= v.len(),
    ensures
        q <= pos_of(t, v, q),
    decreases q,
{
    if q > 0 {
        lemma_items_le(t, v, q - 1);
        lemma_pos_next(t, v, q - 1);
    }
}

/// The name of item `it` (a reference or a declaration) at `[a, b)` of `t`, as `pe_name_of` gives it.
#[verifier::spinoff_prover]
fn item_name(t: &[u32], it: Item, ge: bool) -> (res: (Option<(usize, usize)>, Ghost<nat>))
    requires
        item_ok(t@, it),
    ensures
        res.0 is Some == name_of(ge, t@, it) is Some,
        res.0 matches Some((a, b)) ==> it.start <= a <= b <= it.end && name_of(ge, t@, it) == Some(t@.subrange(a as int, b as int)),
        res.1@ <= 30 * (it.end - it.start) + 60,
{
    let ghost d = sub(t@, it);
    if ge {
        if let Part::Decl = it.kind {
            let (r, Ghost(c)) = crate::entnames::ge_item_name(t, it.start, it.end);
            proof {
                if let Some((a, b)) = r {
                    let n = choose|n: Seq<u32>| p_name_grammar()(n) && #[trigger] ge_decl_named(n)(d);
                    assert(n == t@.subrange(a as int, b as int));
                }
            }
            return (r, Ghost(c));
        }
        return (None, Ghost(1));
    }
    match it.kind {
        Part::PERef => {
            proof {
                lemma_pe_reference_shape(d);
                assert(d.subrange(1, d.len() - 1) =~= t@.subrange(it.start + 1, it.end - 1));
            }
            (Some((it.start + 1, it.end - 1)), Ghost(1))
        },
        Part::Decl => {
            let (r, Ghost(c)) = pe_decl_name(t, it.start, it.end);
            proof {
                if let Some((a, b)) = r {
                    let n = choose|n: Seq<u32>| #[trigger] pdecl(d, n);
                    assert(pdecl(d, n));
                }
            }
            (r, Ghost(c))
        },
        _ => (None, Ghost(1)),
    }
}

/// The numbers of the names of the tree's items, of general entities when `ge` and of parameter
/// entities otherwise: `ids[k][q]` for item `q` of node `k`, there exactly when the item has a
/// name (`name_of`), below `count`, and equal exactly when the names are.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn item_ids(texts: &[Vec<u32>], infos: &[Info], ge: bool, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (
    Vec<Vec<Option<usize>>>,
    usize,
    Ghost<nat>,
))
    requires
        tv.len() == texts@.len() == infos@.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tv[k] == texts@[k]@,
        forall|k: int| 0 <= k < tv.len() ==> info_ok(#[trigger] tv[k], infos@[k], tv),
        crate::dtree::size_ok(lens(tv), tv.len() as nat),
    ensures
        ({
            let (ids, count, c) = res;
            &&& ids@.len() == tv.len()
            &&& forall|k: int| 0 <= k < tv.len() ==> (#[trigger] ids@[k])@.len() == infos@[k].items@.len()
            &&& forall|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < ids@[k]@.len() ==> (#[trigger] ids@[k]@[q] is Some) == (name_of(ge,
                    tv[k],
                    infos@[k].items@[q],
                ) is Some)
            &&& forall|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < ids@[k]@.len() && #[trigger] ids@[k]@[q] is Some ==> ids@[k]@[q]->Some_0
                    < count
            &&& forall|k1: int, q1: int, k2: int, q2: int|
                0 <= k1 < tv.len() && 0 <= q1 < ids@[k1]@.len() && 0 <= k2 < tv.len() && 0 <= q2 < ids@[k2]@.len()
                    && #[trigger] ids@[k1]@[q1] is Some && #[trigger] ids@[k2]@[q2] is Some ==> (ids@[k1]@[q1]
                    == ids@[k2]@[q2]) == (name_of(ge, tv[k1], infos@[k1].items@[q1]) == name_of(ge,
                    tv[k2],
                    infos@[k2].items@[q2],
                ))
            &&& count <= lens(tv)
            &&& c@ <= ids_bound(lens(tv), tv.len())
        }),
{
    let nk = texts.len();
    let ghost l = lens(tv);
    // The pool: every text, one after the other.
    let mut pool: Vec<u32> = Vec::new();
    let mut offs: Vec<usize> = Vec::new();
    let ghost mut cost: nat = 32;
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == tv.len() == texts@.len(),
            forall|i: int| 0 <= i < tv.len() ==> #[trigger] tv[i] == texts@[i]@,
            l == lens(tv),
            l + tv.len() < usize::MAX / 8,
            k <= nk,
            offs@.len() == k,
            pool@.len() == lens(tv.subrange(0, k as int)),
            pooled(pool@, offs@, tv, k as int),
            cost <= 32 + 4 * pool@.len() + 6 * k,
        decreases nk - k,
    {
        proof {
            crate::dtree::lemma_lens_push(tv.subrange(0, k as int), tv[k as int]);
            assert(tv.subrange(0, k + 1) =~= tv.subrange(0, k as int).push(tv[k as int]));
            lemma_lens_sub_le(tv, k + 1);
        }
        let ghost before = pool@;
        let ghost offs0 = offs@;
        offs.push(pool.len());
        let t = &texts[k];
        let mut i: usize = 0;
        while i < t.len()
            invariant
                i <= t@.len(),
                pool@ == before + t@.subrange(0, i as int),
                before.len() + t@.len() < usize::MAX / 8,
                cost <= 32 + 4 * pool@.len() + 6 * k,
            decreases t@.len() - i,
        {
            pool.push(t[i]);
            i += 1;
            proof {
                assert(pool@ =~= before + t@.subrange(0, i as int));
                cost = cost + 4;
            }
        }
        proof {
            assert(t@.subrange(0, t@.len() as int) =~= t@);
            assert forall|z: int| 0 <= z < k + 1 implies #[trigger] offs@[z] + tv[z].len() <= pool@.len() && pool@.subrange(
                offs@[z] as int,
                offs@[z] + tv[z].len(),
            ) == tv[z] by {
                if z < k {
                    assert(offs@[z] == offs0[z]);
                    assert(pool@.subrange(offs@[z] as int, offs@[z] + tv[z].len()) =~= before.subrange(
                        offs@[z] as int,
                        offs@[z] + tv[z].len(),
                    ));
                } else {
                    assert(pool@.subrange(offs@[z] as int, offs@[z] + tv[z].len()) =~= t@);
                }
            }
            cost = cost + 6;
        }
        k += 1;
    }
    proof {
        assert(tv.subrange(0, nk as int) =~= tv);
    }
    let ghost cost1 = cost;
    // The names, as spans of the pool, and for each item the entry of its name.
    let mut ents: Vec<Att> = Vec::new();
    let ghost mut owner: Seq<(int, int)> = Seq::empty();
    let mut slot: Vec<Vec<Option<usize>>> = Vec::new();
    let ghost mut done: nat = 0;
    proof {
        assert(tv.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
        cost = cost + 32;
    }
    k = 0;
    while k < nk
        invariant
            nk == tv.len() == texts@.len() == infos@.len(),
            forall|i: int| 0 <= i < tv.len() ==> #[trigger] tv[i] == texts@[i]@,
            forall|i: int| 0 <= i < tv.len() ==> info_ok(#[trigger] tv[i], infos@[i], tv),
            l == lens(tv),
            l + tv.len() < usize::MAX / 8,
            pool@.len() == l,
            pooled(pool@, offs@, tv, nk as int),
            k <= nk,
            slot@.len() == k,
            done == lens(tv.subrange(0, k as int)),
            done <= l,
            owner.len() == ents@.len() <= done,
            wrange(ents@, 0, ents@.len() as int) <= done + 2 * ents@.len(),
            spans_ok(pool@, ents@, 0, ents@.len() as int),
            forall|i: int| 0 <= i < k ==> (#[trigger] slot@[i])@.len() == infos@[i].items@.len(),
            forall|i: int, q: int|
                0 <= i < k && 0 <= q < slot@[i]@.len() ==> (#[trigger] slot@[i]@[q] is Some) == (name_of(ge,
                    tv[i],
                    infos@[i].items@[q],
                ) is Some),
            forall|i: int, q: int|
                0 <= i < k && 0 <= q < slot@[i]@.len() && #[trigger] slot@[i]@[q] is Some ==> slot@[i]@[q]->Some_0
                    < ents@.len() && owner[slot@[i]@[q]->Some_0 as int] == (i, q),
            forall|j: int|
                0 <= j < ents@.len() ==> 0 <= (#[trigger] owner[j]).0 < k && 0 <= owner[j].1 < infos@[owner[j].0].items@.len()
                    && name_of(ge, tv[owner[j].0], infos@[owner[j].0].items@[owner[j].1]) == Some(att_name(pool@, ents@[j])),
            cost <= cost1 + 32 + 100 * done + 40 * k,
        decreases nk - k,
    {
        let inf = &infos[k];
        let t = &texts[k];
        let off = offs[k];
        let ghost tk = tv[k as int];
        let ghost items = inf.items@;
        let ghost ents0 = ents@;
        let ghost owner0 = owner;
        proof {
            assert(info_ok(tk, *inf, tv));
            crate::dtree::lemma_lens_push(tv.subrange(0, k as int), tk);
            assert(tv.subrange(0, k + 1) =~= tv.subrange(0, k as int).push(tk));
            lemma_lens_sub_le(tv, k + 1);
            assert(off + tk.len() <= pool@.len());
            if inf.ok && items.len() > 0 {
                assert(items[0].start == 0);
            }
        }
        let mut row: Vec<Option<usize>> = Vec::new();
        let mut q: usize = 0;
        while q < inf.items.len()
            invariant
                tk == t@,
                tk == tv[k as int],
                k < nk == tv.len() == infos@.len(),
                info_ok(tk, *inf, tv),
                items == inf.items@,
                inf == &infos@[k as int],
                off + tk.len() <= pool@.len(),
                pool@.len() == l,
                pool@.subrange(off as int, off + tk.len()) == tk,
                l + tv.len() < usize::MAX / 8,
                done + tk.len() <= l,
                q <= items.len(),
                row@.len() == q,
                0 <= pos_of(tk, items, q as int) <= tk.len(),
                owner.len() == ents@.len() <= done + pos_of(tk, items, q as int),
                ents0.len() <= ents@.len(),
                forall|j: int| 0 <= j < ents0.len() ==> ents@[j] == ents0[j] && owner[j] == owner0[j],
                wrange(ents@, 0, ents@.len() as int) <= done + pos_of(tk, items, q as int) + 2 * ents@.len(),
                spans_ok(pool@, ents@, 0, ents@.len() as int),
                forall|z: int| 0 <= z < q ==> (#[trigger] row@[z] is Some) == (name_of(ge, tk, items[z]) is Some),
                forall|z: int|
                    0 <= z < q && #[trigger] row@[z] is Some ==> ents0.len() <= row@[z]->Some_0 < ents@.len() && owner[row@[z]->Some_0 as int]
                        == (k as int, z),
                forall|j: int|
                    ents0.len() <= j < ents@.len() ==> (#[trigger] owner[j]).0 == k && 0 <= owner[j].1 < q && name_of(ge,
                        tk,
                        items[owner[j].1],
                    ) == Some(att_name(pool@, ents@[j])),
                cost <= cost1 + 32 + 100 * done + 40 * k + 16 + 100 * pos_of(tk, items, q as int),
            decreases items.len() - q,
        {
            let it = inf.items[q];
            proof {
                assert(inf.ok);
                lemma_pos_next(tk, items, q as int);
                assert(item_ok(tk, it));
            }
            let (nm0, Ghost(c1)) = item_name(t, it, ge);
            let ghost ents1 = ents@;
            match nm0 {
                Some((a, b)) => {
                    let e = Att { start: off + a, name_end: off + b, end: off + b };
                    proof {
                        assert(pool@.subrange(off + a, off + b) =~= tk.subrange(a as int, b as int)) by {
                            assert(pool@.subrange(off + a, off + b) =~= pool@.subrange(off as int, off + tk.len()).subrange(a as int, b as int));
                        }
                        lemma_wrange_push(ents@, e, ents@.len() as int);
                        owner = owner.push((k as int, q as int));
                    }
                    row.push(Some(ents.len()));
                    ents.push(e);
                },
                None => {
                    row.push(None);
                },
            }
            proof {
                cost = cost + c1 + 9;
                assert forall|j: int| 0 <= j < ents0.len() implies ents@[j] == ents0[j] && owner[j] == owner0[j] by {
                    assert(ents@[j] == ents1[j]);
                }
            }
            q += 1;
        }
        proof {
            assert(pos_of(tk, items, q as int) == tk.len());
        }
        slot.push(row);
        proof {
            cost = cost + 20;
            done = done + tk.len();
        }
        k += 1;
    }
    let ghost cost2 = cost;
    let ghost n_e = ents@.len();
    proof {
        assert(tv.subrange(0, nk as int) =~= tv);
        assert(done == l);
    }
    let (eid, count, Ghost(c2)) = number_names(&pool, &ents);
    proof {
        lemma_sort_bound_mono(wrange(ents@, 0, n_e as int), n_e, 3 * l, l);
        cost = cost + c2;
    }
    // Each item's number: its entry's.
    let mut ids: Vec<Vec<Option<usize>>> = Vec::new();
    let ghost cost3 = cost;
    let ghost mut done2: nat = 0;
    proof {
        cost = cost + 16;
    }
    k = 0;
    while k < nk
        invariant
            nk == tv.len() == infos@.len() == slot@.len(),
            forall|i: int| 0 <= i < tv.len() ==> info_ok(#[trigger] tv[i], infos@[i], tv),
            l == lens(tv),
            done2 == lens(tv.subrange(0, k as int)),
            cost <= cost3 + 16 + 6 * done2 + 21 * k,
            k <= nk,
            ids@.len() == k,
            n_e == ents@.len() == owner.len() == eid@.len(),
            numbered(pool@, ents@, eid@, count as nat),
            forall|i: int| 0 <= i < nk ==> (#[trigger] slot@[i])@.len() == infos@[i].items@.len(),
            forall|i: int, q: int|
                0 <= i < nk && 0 <= q < slot@[i]@.len() ==> (#[trigger] slot@[i]@[q] is Some) == (name_of(ge,
                    tv[i],
                    infos@[i].items@[q],
                ) is Some),
            forall|i: int, q: int|
                0 <= i < nk && 0 <= q < slot@[i]@.len() && #[trigger] slot@[i]@[q] is Some ==> slot@[i]@[q]->Some_0
                    < ents@.len() && owner[slot@[i]@[q]->Some_0 as int] == (i, q),
            forall|j: int|
                0 <= j < ents@.len() ==> 0 <= (#[trigger] owner[j]).0 < nk && 0 <= owner[j].1 < infos@[owner[j].0].items@.len()
                    && name_of(ge, tv[owner[j].0], infos@[owner[j].0].items@[owner[j].1]) == Some(att_name(pool@, ents@[j])),
            forall|i: int| 0 <= i < k ==> (#[trigger] ids@[i])@.len() == slot@[i]@.len(),
            forall|i: int, q: int|
                0 <= i < k && 0 <= q < ids@[i]@.len() ==> (#[trigger] ids@[i]@[q] is Some) == (slot@[i]@[q] is Some),
            forall|i: int, q: int|
                0 <= i < k && 0 <= q < ids@[i]@.len() && #[trigger] ids@[i]@[q] is Some ==> ids@[i]@[q]->Some_0
                    == eid@[slot@[i]@[q]->Some_0 as int],
        decreases nk - k,
    {
        let srow = &slot[k];
        let ghost tk = tv[k as int];
        let ghost items = infos@[k as int].items@;
        proof {
            assert(info_ok(tk, infos@[k as int], tv));
            if items.len() > 0 {
                lemma_items_le(tk, items, items.len() as int);
            }
            crate::dtree::lemma_lens_push(tv.subrange(0, k as int), tk);
            assert(tv.subrange(0, k + 1) =~= tv.subrange(0, k as int).push(tk));
        }
        let ghost cost4 = cost;
        let mut row: Vec<Option<usize>> = Vec::new();
        let mut q: usize = 0;
        while q < srow.len()
            invariant
                srow@.len() <= tk.len(),
                cost == cost4 + 5 * q,
                srow == &slot@[k as int],
                n_e == eid@.len(),
                forall|z: int| 0 <= z < srow@.len() && #[trigger] srow@[z] is Some ==> srow@[z]->Some_0 < n_e,
                q <= srow@.len(),
                row@.len() == q,
                forall|z: int| 0 <= z < q ==> (#[trigger] row@[z] is Some) == (srow@[z] is Some),
                forall|z: int| 0 <= z < q && #[trigger] row@[z] is Some ==> row@[z]->Some_0 == eid@[srow@[z]->Some_0 as int],
            decreases srow@.len() - q,
        {
            match srow[q] {
                Some(j) => row.push(Some(eid[j])),
                None => row.push(None),
            }
            proof {
                cost = cost + 5;
            }
            q += 1;
        }
        ids.push(row);
        proof {
            cost = cost + 21;
            done2 = done2 + tk.len();
        }
        k += 1;
    }
    proof {
        assert(tv.subrange(0, nk as int) =~= tv);
        assert forall|k1: int, q1: int, k2: int, q2: int|
            0 <= k1 < tv.len() && 0 <= q1 < ids@[k1]@.len() && 0 <= k2 < tv.len() && 0 <= q2 < ids@[k2]@.len()
                && #[trigger] ids@[k1]@[q1] is Some && #[trigger] ids@[k2]@[q2] is Some implies (ids@[k1]@[q1] == ids@[k2]@[q2])
            == (name_of(ge, tv[k1], infos@[k1].items@[q1]) == name_of(ge, tv[k2], infos@[k2].items@[q2])) by {
            let j1 = slot@[k1]@[q1]->Some_0 as int;
            let j2 = slot@[k2]@[q2]->Some_0 as int;
            assert(owner[j1] == (k1, q1));
            assert(owner[j2] == (k2, q2));
            assert(eid@[j1] == eid@[j2] <==> att_name(pool@, ents@[j1]) == att_name(pool@, ents@[j2]));
        }
        assert forall|k1: int, q1: int|
            0 <= k1 < tv.len() && 0 <= q1 < ids@[k1]@.len() && #[trigger] ids@[k1]@[q1] is Some implies ids@[k1]@[q1]->Some_0 < count by {
            let j1 = slot@[k1]@[q1]->Some_0 as int;
            assert(eid@[j1] < count);
        }
    }
    (ids, count, Ghost(cost))
}


/// The numbers of the parameter-entity names of the tree (`item_ids` for parameter entities).
pub fn pe_ids(texts: &[Vec<u32>], infos: &[Info], Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (res: (
    Vec<Vec<Option<usize>>>,
    usize,
    Ghost<nat>,
))
    requires
        tv.len() == texts@.len() == infos@.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tv[k] == texts@[k]@,
        forall|k: int| 0 <= k < tv.len() ==> info_ok(#[trigger] tv[k], infos@[k], tv),
        crate::dtree::size_ok(lens(tv), tv.len() as nat),
    ensures
        ({
            let (ids, count, c) = res;
            &&& ids@.len() == tv.len()
            &&& forall|k: int| 0 <= k < tv.len() ==> (#[trigger] ids@[k])@.len() == infos@[k].items@.len()
            &&& forall|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < ids@[k]@.len() ==> (#[trigger] ids@[k]@[q] is Some) == (pe_name_of(
                    tv[k],
                    infos@[k].items@[q],
                ) is Some)
            &&& forall|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < ids@[k]@.len() && #[trigger] ids@[k]@[q] is Some ==> ids@[k]@[q]->Some_0
                    < count
            &&& forall|k1: int, q1: int, k2: int, q2: int|
                0 <= k1 < tv.len() && 0 <= q1 < ids@[k1]@.len() && 0 <= k2 < tv.len() && 0 <= q2 < ids@[k2]@.len()
                    && #[trigger] ids@[k1]@[q1] is Some && #[trigger] ids@[k2]@[q2] is Some ==> (ids@[k1]@[q1]
                    == ids@[k2]@[q2]) == (pe_name_of(tv[k1], infos@[k1].items@[q1]) == pe_name_of(
                    tv[k2],
                    infos@[k2].items@[q2],
                ))
            &&& count <= lens(tv)
            &&& c@ <= ids_bound(lens(tv), tv.len())
        }),
{
    item_ids(texts, infos, false, Ghost(tv))
}

} // verus!
