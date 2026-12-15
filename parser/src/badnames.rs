//! The names the DTD as read binds to unparsed entities, to external entities, and to entity
//! values with a `<` (WFC Parsed Entity, No External Entity References, No `<` in Attribute Values):
//! for each kind, the names of the general entities whose binding declaration (`getab`) has its
//! `EntityDef` of that kind (`entkind::def_kinds`), gathered into a buffer and sorted, so that a
//! reference's name is looked up as in WFC Entity Declared (`entdecl::find_name`).

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::bind::NONE;
use crate::bind::Tree;
#[cfg(verus_only)]
use crate::dtree::{info_ok, lens};
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::entkind::def_kinds;
#[cfg(verus_only)]
use crate::gebinds::{ge_bound, ge_declares};
use crate::getab::GeTab;
#[cfg(verus_only)]
use crate::getab::{ge_ok, item_text};
use crate::sortnames::sort_atts;
#[cfg(verus_only)]
use crate::sortnames::{sort_bound, sorted_perm, spans_ok, wrange};
#[cfg(verus_only)]
use pruvo_spec::entities::{entity_value_lt, external_def, ge_decl_def, unparsed_def};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
use vstd::prelude::*;

verus! {

/// A sorted list of names: the spans `v` of the buffer `u`, in the order `s` of their names.
pub struct Names {
    pub u: Vec<u32>,
    pub v: Vec<Att>,
    pub s: Vec<usize>,
}

/// The list holds the names that `pre` binds in a declaration of kind `def`.
pub open spec fn names_ok(nl: &Names, pre: Seq<u32>, def: Lang) -> bool {
    &&& sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int)
    &&& spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int)
    &&& forall|n: Seq<u32>| #[trigger] in_list(nl.u@, nl.v@, n) == ge_bound(pre, n, def)
}

/// Entry `i` of the table comes before item `q` of node `k`.
pub open spec fn before(g: &GeTab, i: int, k: int, q: int) -> bool {
    g.gk@[i] < k || (g.gk@[i] == k && g.gq@[i] < q)
}

/// The names bound in `def` by the declarations before item `q` of node `k`.
pub open spec fn seen(g: &GeTab, pre: Seq<u32>, def: Lang, k: int, q: int, n: Seq<u32>) -> bool {
    exists|i: int| 0 <= i < g.gnm@.len() && #[trigger] g.gk@[i] != NONE && before(g, i, k, q) && g.gnm@[i] == n && ge_bound(pre, n, def)
}

/// A list being gathered: its names are those seen so far.
pub open spec fn part_ok(u: Seq<u32>, v: Seq<Att>, g: &GeTab, pre: Seq<u32>, def: Lang, k: int, q: int) -> bool {
    &&& spans_ok(u, v, 0, v.len() as int)
    &&& forall|n: Seq<u32>| #[trigger] in_list(u, v, n) == seen(g, pre, def, k, q, n)
}

/// Appends the name `t[a..b]` to the list: a step and a pushed character per character, and the
/// pushed span.
pub fn push_name(u: &mut Vec<u32>, v: &mut Vec<Att>, t: &[u32], a: usize, b: usize) -> (c: Ghost<nat>)
    requires
        a <= b <= t@.len(),
        spans_ok(old(u)@, old(v)@, 0, old(v)@.len() as int),
    ensures
        final(u)@ == old(u)@ + t@.subrange(a as int, b as int),
        final(v)@ == old(v)@.push(Att { start: old(u)@.len() as usize, name_end: final(u)@.len() as usize, end: final(u)@.len() as usize }),
        spans_ok(final(u)@, final(v)@, 0, final(v)@.len() as int),
        final(u)@.len() <= usize::MAX,
        c@ <= 2 * (b - a) + 2,
{
    let start = u.len();
    let mut j = a;
    let ghost u0 = u@;
    while j < b
        invariant
            a <= j <= b <= t@.len(),
            start == u0.len(),
            u@ == u0 + t@.subrange(a as int, j as int),
        decreases b - j,
    {
        u.push(t[j]);
        proof {
            assert(t@.subrange(a as int, j + 1) =~= t@.subrange(a as int, j as int).push(t@[j as int]));
        }
        j += 1;
    }
    let e = u.len();
    v.push(Att { start, name_end: e, end: e });
    Ghost((2 * (b - a) + 2) as nat)
}

/// A name appended to a list joins the names it holds.
proof fn lemma_push_in_list(u: Seq<u32>, v: Seq<Att>, u2: Seq<u32>, v2: Seq<Att>, nn: Seq<u32>)
    requires
        spans_ok(u, v, 0, v.len() as int),
        u2 == u + nn,
        v2.len() == v.len() + 1,
        forall|x: int| 0 <= x < v.len() ==> v2[x] == v[x],
        v2.last().start as int == u.len(),
        v2.last().name_end as int == u2.len(),
    ensures
        forall|n: Seq<u32>| #[trigger] in_list(u2, v2, n) == (in_list(u, v, n) || n == nn),
{
    assert forall|n: Seq<u32>| #[trigger] in_list(u2, v2, n) == (in_list(u, v, n) || n == nn) by {
        assert forall|x: int| 0 <= x < v.len() implies #[trigger] att_name(u2, v2[x]) == att_name(u, v[x]) by {
            assert(u2.subrange(v[x].start as int, v[x].name_end as int) =~= u.subrange(v[x].start as int, v[x].name_end as int));
        }
        assert(att_name(u2, v2[v.len() as int]) =~= nn);
        if in_list(u2, v2, n) {
            let x = choose|x: int| 0 <= x < v2.len() && #[trigger] att_name(u2, v2[x]) == n;
            if x < v.len() {
                assert(att_name(u, v[x]) == n);
            }
        }
        if in_list(u, v, n) {
            let x = choose|x: int| 0 <= x < v.len() && #[trigger] att_name(u, v[x]) == n;
            assert(att_name(u2, v2[x]) == n);
        }
        if n == nn {
            assert(att_name(u2, v2[v.len() as int]) == n);
        }
    }
}

/// One name appended to a list of kind `def`, as `push_name` does: the list gains it, and its cost
/// grows by the name's length and two.
pub proof fn lemma_pushed(u: Seq<u32>, v: Seq<Att>, u2: Seq<u32>, v2: Seq<Att>, nn: Seq<u32>)
    requires
        spans_ok(u, v, 0, v.len() as int),
        u2 == u + nn,
        u2.len() <= usize::MAX,
        v2 == v.push(Att { start: u.len() as usize, name_end: u2.len() as usize, end: u2.len() as usize }),
    ensures
        forall|n: Seq<u32>| #[trigger] in_list(u2, v2, n) == (in_list(u, v, n) || n == nn),
        wrange(v2, 0, v2.len() as int) == wrange(v, 0, v.len() as int) + nn.len() + 2,
{
    let x = v2.last();
    assert(x.start as int == u.len() && x.name_end as int == u2.len());
    assert forall|y: int| 0 <= y < v.len() implies v2[y] == v[y] by {}
    lemma_push_in_list(u, v, u2, v2, nn);
    crate::peids::lemma_wrange_push(v, x, v.len() as int);
    assert(wrange(v2, 0, v2.len() as int) == wrange(v2, 0, v.len() as int) + crate::sortnames::w1(v2, v.len() as int));
}

/// The id of item `q` of node `k`, when it has one, is an entry of the table.
proof fn lemma_gid(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>, k: int, q: int)
    requires
        ge_ok(tr, g, pre, tv),
        0 <= k < tv.len(),
        0 <= q < tr.gids@[k]@.len(),
    ensures
        g.gk@.len() == g.gnm@.len(),
        g.gq@.len() == g.gnm@.len(),
        tr.gids@[k]@[q] is Some ==> tr.gids@[k]@[q]->Some_0 < g.gnm@.len(),
{
}

/// Passing item `q` of node `k` keeps a list right: it gains the item's name exactly when the item
/// binds it (`hit`) in `def` (`add`).
proof fn lemma_part_next(
    tr: &Tree,
    g: &GeTab,
    pre: Seq<u32>,
    tv: Seq<Seq<u32>>,
    def: Lang,
    k: int,
    q: int,
    hit: bool,
    i: int,
    uo: Seq<u32>,
    vo: Seq<Att>,
    u: Seq<u32>,
    v: Seq<Att>,
    add: bool,
)
    requires
        ge_ok(tr, g, pre, tv),
        tr.gids@.len() == tv.len() <= usize::MAX,
        g.gnm@.len() <= usize::MAX,
        0 <= k < tv.len(),
        0 <= q < tr.gids@[k]@.len(),
        hit ==> 0 <= i < g.gnm@.len() && tr.gids@[k]@[q] == Some(i as usize) && g.gk@[i] == k && g.gq@[i] == q,
        !hit ==> forall|i2: int| 0 <= i2 < g.gnm@.len() ==> !(tr.gids@[k]@[q] == Some(i2 as usize) && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q),
        part_ok(uo, vo, g, pre, def, k, q),
        add == (hit && ge_bound(pre, g.gnm@[i], def)),
        add ==> forall|n: Seq<u32>| #[trigger] in_list(u, v, n) == (in_list(uo, vo, n) || n == g.gnm@[i]),
        !add ==> u == uo && v == vo,
        spans_ok(u, v, 0, v.len() as int),
    ensures
        part_ok(u, v, g, pre, def, k, q + 1),
{
    lemma_seen_step(tr, g, pre, tv, def, k, q, hit, i);
}

/// The table's entries: an entry with a binding names an item of a node.
proof fn lemma_entry(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>, i: int)
    requires
        ge_ok(tr, g, pre, tv),
        0 <= i < g.gnm@.len(),
        g.gk@[i] != NONE,
    ensures
        g.gk@[i] < tv.len(),
        g.gq@[i] < tr.gids@[g.gk@[i] as int]@.len(),
        tr.gids@[g.gk@[i] as int]@[g.gq@[i] as int] == Some(i as usize),
        ge_declares(pre, g.gnm@[i]),
{
}

/// Passing item `q` of node `k`: the names seen gain its name when it is the binding declaration
/// of entry `i` (`hit`), nothing otherwise.
proof fn lemma_seen_step(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>, def: Lang, k: int, q: int, hit: bool, i: int)
    requires
        ge_ok(tr, g, pre, tv),
        tr.gids@.len() == tv.len() <= usize::MAX,
        g.gnm@.len() <= usize::MAX,
        0 <= k < tv.len(),
        0 <= q < tr.gids@[k]@.len(),
        hit ==> 0 <= i < g.gnm@.len() && tr.gids@[k]@[q] == Some(i as usize) && g.gk@[i] == k && g.gq@[i] == q,
        !hit ==> forall|i2: int| 0 <= i2 < g.gnm@.len() ==> !(tr.gids@[k]@[q] == Some(i2 as usize) && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q),
    ensures
        forall|n: Seq<u32>| #[trigger] seen(g, pre, def, k, q + 1, n) == (seen(g, pre, def, k, q, n) || (hit && n == g.gnm@[i]
            && ge_bound(pre, n, def))),
{
    hide(ge_ok);
    hide(ge_bound);
    assert forall|n: Seq<u32>| #[trigger] seen(g, pre, def, k, q + 1, n) == (seen(g, pre, def, k, q, n) || (hit && n == g.gnm@[i]
        && ge_bound(pre, n, def))) by {
        if seen(g, pre, def, k, q + 1, n) {
            let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k, q + 1) && g.gnm@[i2] == n && ge_bound(pre, n, def);
            if !before(g, i2, k, q) {
                lemma_entry(tr, g, pre, tv, i2);
                assert(g.gk@[i2] == k && g.gq@[i2] == q);
                assert(tr.gids@[k]@[q] == Some(i2 as usize));
                if hit {
                    assert(i2 as usize == i as usize);
                    assert(i2 == i);
                } else {
                    assert(!(tr.gids@[k]@[q] == Some(i2 as usize) && g.gk@[i2] == k && g.gq@[i2] == q));
                }
            } else {
                assert(seen(g, pre, def, k, q, n));
            }
        }
        if seen(g, pre, def, k, q, n) {
            let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k, q) && g.gnm@[i2] == n && ge_bound(pre, n, def);
            assert(before(g, i2, k, q + 1));
        }
        if hit && n == g.gnm@[i] && ge_bound(pre, n, def) {
            assert(k < NONE);
            assert(g.gk@[i] != NONE);
            assert(before(g, i, k, q + 1));
        }
    }
}

/// The names seen at the end of node `k` are those seen at the start of the next.
proof fn lemma_seen_next(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>, def: Lang, k: int)
    requires
        ge_ok(tr, g, pre, tv),
        tr.gids@.len() == tv.len(),
        0 <= k < tv.len(),
    ensures
        forall|n: Seq<u32>| #[trigger] seen(g, pre, def, k + 1, 0, n) == seen(g, pre, def, k, tr.gids@[k]@.len() as int, n),
{
    hide(ge_ok);
    hide(ge_bound);
    assert forall|n: Seq<u32>| #[trigger] seen(g, pre, def, k + 1, 0, n) == seen(g, pre, def, k, tr.gids@[k]@.len() as int, n) by {
        if seen(g, pre, def, k + 1, 0, n) {
            let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k + 1, 0) && g.gnm@[i2] == n && ge_bound(pre, n, def);
            lemma_entry(tr, g, pre, tv, i2);
            assert(before(g, i2, k, tr.gids@[k]@.len() as int));
        }
        if seen(g, pre, def, k, tr.gids@[k]@.len() as int, n) {
            let i2 = choose|i2: int| 0 <= i2 < g.gnm@.len() && #[trigger] g.gk@[i2] != NONE && before(g, i2, k, tr.gids@[k]@.len() as int) && g.gnm@[i2] == n && ge_bound(pre, n, def);
            assert(before(g, i2, k + 1, 0));
        }
    }
}

/// Past the last node, the names seen are all those bound in `def`.
proof fn lemma_seen_all(tr: &Tree, g: &GeTab, pre: Seq<u32>, tv: Seq<Seq<u32>>, def: Lang)
    requires
        ge_ok(tr, g, pre, tv),
    ensures
        forall|n: Seq<u32>| #[trigger] seen(g, pre, def, tv.len() as int, 0, n) == ge_bound(pre, n, def),
{
    assert forall|n: Seq<u32>| #[trigger] seen(g, pre, def, tv.len() as int, 0, n) == ge_bound(pre, n, def) by {
        if ge_bound(pre, n, def) {
            assert(ge_declares(pre, n));
            let i = choose|i: int| 0 <= i < g.gnm@.len() && g.gnm@[i] == n;
            assert(g.gk@[i] != NONE);
            lemma_entry(tr, g, pre, tv, i);
            assert(before(g, i, tv.len() as int, 0));
        }
    }
}

/// Sorts a gathered list.
#[allow(clippy::len_zero)]
pub fn sort_list(u: Vec<u32>, v: Vec<Att>) -> (r: (Names, Ghost<nat>))
    requires
        spans_ok(u@, v@, 0, v@.len() as int),
    ensures
        r.0.u@ == u@,
        r.0.v@ == v@,
        sorted_perm(u@, v@, r.0.s@, 0, v@.len() as int),
        r.1@ <= sort_bound(wrange(v@, 0, v@.len() as int), v@.len() as nat),
{
    if v.len() > 0 {
        let (s, Ghost(c)) = sort_atts(u.as_slice(), v.as_slice(), 0, v.len());
        (Names { u, v, s }, Ghost(c))
    } else {
        let s: Vec<usize> = Vec::new();
        proof {
            assert(sorted_perm(u@, v@, s@, 0, 0));
            crate::peids::lemma_sort_bound_mono(0, 0, wrange(v@, 0, 0), 0);
        }
        (Names { u, v, s }, Ghost(sort_bound(0, 0)))
    }
}

/// The three lists of WFC Parsed Entity (`r.0`, unparsed), No External Entity References (`r.1`,
/// external) and No `<` in Attribute Values (`r.2`, an entity value with a `<`), from the binding
/// declarations of the table `g`: one pass over the items of the tree, which classifies the items
/// the table names.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[allow(unused_variables, unused_assignments)]
pub fn bad_names(tr: &Tree, g: &GeTab, Ghost(pre): Ghost<Seq<u32>>, Ghost(tv): Ghost<Seq<Seq<u32>>>) -> (r: (Names, Names, Names, Ghost<nat>))
    requires
        ge_ok(tr, g, pre, tv),
        tr.texts@.len() == tv.len(),
        forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
        forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
    ensures
        names_ok(&r.0, pre, unparsed_def()),
        names_ok(&r.1, pre, external_def()),
        names_ok(&r.2, pre, entity_value_lt()),
        r.0.v@.len() <= lens(tv) && r.1.v@.len() <= lens(tv) && r.2.v@.len() <= lens(tv),
        wrange(r.0.v@, 0, r.0.v@.len() as int) <= 3 * lens(tv) && wrange(r.1.v@, 0, r.1.v@.len() as int) <= 3 * lens(tv),
        r.3@ <= 61 * lens(tv) + 3 * sort_bound(3 * lens(tv), lens(tv)) + tv.len() + 4,
{
    hide(ge_ok);
    hide(part_ok);
    hide(ge_bound);
    hide(wrange);
    proof {
        reveal(ge_ok);
        assert(tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len());
        assert(forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len());
    }
    let mut u0: Vec<u32> = Vec::new();
    let mut v0: Vec<Att> = Vec::new();
    let mut u1: Vec<u32> = Vec::new();
    let mut v1: Vec<Att> = Vec::new();
    let mut u2: Vec<u32> = Vec::new();
    let mut v2: Vec<Att> = Vec::new();
    let ghost d0 = unparsed_def();
    let ghost d1 = external_def();
    let ghost d2 = entity_value_lt();
    let ghost mut cost: nat = 0;
    let nk = tr.texts.len();
    let glen = g.gk.len();
    proof {
        reveal(ge_ok);
    }
    let mut k: usize = 0;
    proof {
        assert(tv.subrange(0, 0).len() == 0);
        reveal(part_ok);
        reveal(wrange);
        assert forall|n: Seq<u32>| !seen(g, pre, d0, 0, 0, n) && !seen(g, pre, d1, 0, 0, n) && !seen(g, pre, d2, 0, 0, n) by {}
    }
    while k < nk
        invariant
            ge_ok(tr, g, pre, tv),
            nk == tv.len() == tr.texts@.len(),
            forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
            forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
            tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
            forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
            d0 == unparsed_def(),
            d1 == external_def(),
            d2 == entity_value_lt(),
            glen == g.gk@.len() == g.gnm@.len(),
            k <= nk,
            part_ok(u0@, v0@, g, pre, d0, k as int, 0),
            spans_ok(u0@, v0@, 0, v0@.len() as int),
            part_ok(u1@, v1@, g, pre, d1, k as int, 0),
            spans_ok(u1@, v1@, 0, v1@.len() as int),
            part_ok(u2@, v2@, g, pre, d2, k as int, 0),
            spans_ok(u2@, v2@, 0, v2@.len() as int),
            wrange(v0@, 0, v0@.len() as int) <= 3 * lens(tv.subrange(0, k as int)),
            wrange(v1@, 0, v1@.len() as int) <= 3 * lens(tv.subrange(0, k as int)),
            wrange(v2@, 0, v2@.len() as int) <= 3 * lens(tv.subrange(0, k as int)),
            v0@.len() <= lens(tv.subrange(0, k as int)),
            v1@.len() <= lens(tv.subrange(0, k as int)),
            v2@.len() <= lens(tv.subrange(0, k as int)),
            cost <= 61 * lens(tv.subrange(0, k as int)) + k,
        decreases nk - k,
    {
        let t = tr.texts[k].as_slice();
        let items = &tr.infos[k].items;
        let gids = &tr.gids[k];
        let ni = items.len();
        let ghost base = lens(tv.subrange(0, k as int));
        let ghost mut pos: int = 0;
        let ghost mut ck: nat = 0;
        let ghost w00 = wrange(v0@, 0, v0@.len() as int);
        let ghost w10 = wrange(v1@, 0, v1@.len() as int);
        let ghost w20 = wrange(v2@, 0, v2@.len() as int);
        let ghost n00 = v0@.len();
        let ghost n10 = v1@.len();
        let ghost n20 = v2@.len();
        proof {
            assert(info_ok(tv[k as int], tr.infos@[k as int], tv));
            assert(gids@.len() == ni);
        }
        let mut q: usize = 0;
        while q < ni
            invariant
                ge_ok(tr, g, pre, tv),
                nk == tv.len() == tr.texts@.len(),
                forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k],
                forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv),
                tr.infos@.len() == tv.len() && tr.gids@.len() == tv.len(),
                forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
                d0 == unparsed_def(),
                d1 == external_def(),
                d2 == entity_value_lt(),
                glen == g.gk@.len() == g.gnm@.len(),
                k < nk,
                t@ == tv[k as int],
                items@ == tr.infos@[k as int].items@,
                gids@ == tr.gids@[k as int]@,
                ni == items@.len() == gids@.len(),
                q <= ni,
                0 <= pos <= t@.len(),
                q < ni ==> items@[q as int].start == pos,
                q == ni && ni > 0 ==> pos == t@.len(),
                part_ok(u0@, v0@, g, pre, d0, k as int, q as int),
                spans_ok(u0@, v0@, 0, v0@.len() as int),
                part_ok(u1@, v1@, g, pre, d1, k as int, q as int),
                spans_ok(u1@, v1@, 0, v1@.len() as int),
                part_ok(u2@, v2@, g, pre, d2, k as int, q as int),
                spans_ok(u2@, v2@, 0, v2@.len() as int),
                wrange(v0@, 0, v0@.len() as int) <= w00 + 3 * pos,
                wrange(v1@, 0, v1@.len() as int) <= w10 + 3 * pos,
                wrange(v2@, 0, v2@.len() as int) <= w20 + 3 * pos,
                v0@.len() <= n00 + pos,
                v1@.len() <= n10 + pos,
                v2@.len() <= n20 + pos,
                ck <= 61 * pos,
            decreases ni - q,
        {
            let it = items[q];
            let ghost len = it.end - it.start;
            let ghost (a0, b0, a1, b1, a2, b2) = (u0@, v0@, u1@, v1@, u2@, v2@);
            proof {
                assert(crate::skeleton::item_ok(t@, it));
                lemma_gid(tr, g, pre, tv, k as int, q as int);
            }
            let mut hit = false;
            let mut i: usize = 0;
            if let Some(j) = gids[q] {
                    i = j;
                    hit = g.gk[j] == k && g.gq[j] == q;
                    proof {
                        if !hit {
                            assert forall|i2: int| 0 <= i2 < g.gnm@.len() implies !(tr.gids@[k as int]@[q as int] == Some(i2 as usize) && #[trigger] g.gk@[i2] == k && g.gq@[i2] == q) by {
                                if tr.gids@[k as int]@[q as int] == Some(i2 as usize) {
                                    assert(i2 == j);
                                }
                            }
                        }
                    }
            }
            let mut add0 = false;
            let mut add1 = false;
            let mut add2 = false;
            let ghost mut cq: nat = 1;
            if hit {
                let ghost n = g.gnm@[i as int];
                proof {
                    lemma_entry(tr, g, pre, tv, i as int);
                    reveal(ge_ok);
                    assert(item_text(tr.infos@, tv, k as int, q as int) == t@.subrange(it.start as int, it.end as int));
                    assert(forall|def: Lang| #[trigger] ge_bound(pre, n, def) == ge_decl_def(n, def)(item_text(tr.infos@, tv, k as int, q as int)));
                }
                let (kd, Ghost(c1)) = def_kinds(t, it.start, it.end, Ghost(n));
                let ghost mut cp: nat = 0;
                add0 = kd.unparsed;
                add1 = kd.ext;
                add2 = kd.lt;
                if add0 {
                    let Ghost(c) = push_name(&mut u0, &mut v0, t, kd.name_start, kd.name_end);
                    proof {
                        lemma_pushed(a0, b0, u0@, v0@, n);
                        cp = cp + c;
                    }
                }
                if add1 {
                    let Ghost(c) = push_name(&mut u1, &mut v1, t, kd.name_start, kd.name_end);
                    proof {
                        lemma_pushed(a1, b1, u1@, v1@, n);
                        cp = cp + c;
                    }
                }
                if add2 {
                    let Ghost(c) = push_name(&mut u2, &mut v2, t, kd.name_start, kd.name_end);
                    proof {
                        lemma_pushed(a2, b2, u2@, v2@, n);
                        cp = cp + c;
                    }
                }
                proof {
                    cq = c1 + cp + 1;
                    assert(cq <= 61 * len);
                }
            }
            proof {
                lemma_part_next(tr, g, pre, tv, d0, k as int, q as int, hit, i as int, a0, b0, u0@, v0@, add0);
                lemma_part_next(tr, g, pre, tv, d1, k as int, q as int, hit, i as int, a1, b1, u1@, v1@, add1);
                lemma_part_next(tr, g, pre, tv, d2, k as int, q as int, hit, i as int, a2, b2, u2@, v2@, add2);
                ck = ck + cq;
                pos = it.end as int;
            }
            q += 1;
        }
        proof {
            reveal(part_ok);
            lemma_seen_next(tr, g, pre, tv, d0, k as int);
            lemma_seen_next(tr, g, pre, tv, d1, k as int);
            lemma_seen_next(tr, g, pre, tv, d2, k as int);
            assert(tv.subrange(0, k + 1).drop_last() =~= tv.subrange(0, k as int));
            assert(lens(tv.subrange(0, k + 1)) == base + tv[k as int].len());
            cost = cost + ck + 1;
        }
        k += 1;
    }
    proof {
        lemma_seen_all(tr, g, pre, tv, d0);
        lemma_seen_all(tr, g, pre, tv, d1);
        lemma_seen_all(tr, g, pre, tv, d2);
        assert(tv.subrange(0, nk as int) =~= tv);
    }
    proof {
        reveal(part_ok);
        crate::peids::lemma_sort_bound_mono(wrange(v0@, 0, v0@.len() as int), v0@.len() as nat, 3 * lens(tv), lens(tv));
        crate::peids::lemma_sort_bound_mono(wrange(v1@, 0, v1@.len() as int), v1@.len() as nat, 3 * lens(tv), lens(tv));
        crate::peids::lemma_sort_bound_mono(wrange(v2@, 0, v2@.len() as int), v2@.len() as nat, 3 * lens(tv), lens(tv));
    }
    let (r0, Ghost(s0)) = sort_list(u0, v0);
    let (r1, Ghost(s1)) = sort_list(u1, v1);
    let (r2, Ghost(s2)) = sort_list(u2, v2);
    (r0, r1, r2, Ghost(cost + s0 + s1 + s2 + 1))
}

} // verus!
