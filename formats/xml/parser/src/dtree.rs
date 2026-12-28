//! The declaration tree of decision 0019, built (decision 0018, step 5, for Bind): the internal
//! subset at the root, and for each internal parameter-entity declaration among a node's items
//! ([72] `PEDecl` with an [9] `EntityValue`, XML 1.0 (Fifth Edition) §4.2), its replacement text
//! (§4.5) as a child. Each node keeps its items ([28b] `intSubset`, when its text is
//! `wfc_pes_in_internal_subset`) and, for each declaration with a child, the declared name and the
//! child's index. The texts' lengths add up to the tree's `S` (`theorems::tree_sum`), and there
//! are `m` of them, so building it costs `O(S)`.

use crate::pedecl::pe_decl_parts;
#[cfg(verus_only)]
use crate::readsplit::{lemma_first_decl, lemma_first_peref, lemma_first_space};
use crate::rtitems::text_items;
use crate::skeleton::{Item, Part};
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, part_lang, subset_kind};
#[cfg(verus_only)]
use crate::theorems::{has_pe_ref, kids_sum, ref_sum, tree_sum};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{p_int_subset, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{
    ipd, ipd_name, ipd_of, ipd_rt, lemma_ipd_choose, lemma_short_not_ipd,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{first_item, pe_text_rule};
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;

verus! {

// --- Sums over the tree -------------------------------------------------------------------------

/// The sum of `tree_sum` over the texts `s`.
pub open spec fn sum_ts(s: Seq<Seq<u32>>, len: bool) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_ts(s.drop_last(), len) + tree_sum(s.last(), len)
    }
}

/// One more text.
pub proof fn lemma_sum_ts_push(s: Seq<Seq<u32>>, r: Seq<u32>, len: bool)
    ensures
        sum_ts(s.push(r), len) == sum_ts(s, len) + tree_sum(r, len),
{
    assert(s.push(r).drop_last() =~= s);
}

/// The first text and the rest.
pub proof fn lemma_sum_ts_front(s: Seq<Seq<u32>>, len: bool)
    requires
        s.len() > 0,
    ensures
        sum_ts(s, len) == tree_sum(s[0], len) + sum_ts(s.drop_first(), len),
    decreases s.len(),
{
    if s.len() > 1 {
        lemma_sum_ts_front(s.drop_last(), len);
        assert(s.drop_last().drop_first() =~= s.drop_first().drop_last());
        assert(s.drop_first().last() == s.last());
        assert(s.drop_last()[0] == s[0]);
        assert(sum_ts(s.drop_first(), len) == sum_ts(s.drop_first().drop_last(), len) + tree_sum(s.drop_first().last(), len));
    } else {
        assert(s.drop_first().len() == 0);
        assert(s.drop_last().len() == 0);
        assert(s.last() == s[0]);
        assert(sum_ts(s.drop_last(), len) == 0);
        assert(sum_ts(s.drop_first(), len) == 0);
    }
}

/// The kids of the item at `[p, e)` of `t`: its replacement text when it is an internal
/// parameter-entity declaration.
pub open spec fn kid_of(t: Seq<u32>, p: int, e: int) -> bool {
    let it = t.subrange(p, e);
    ipd_of(it) && ipd_rt(it).len() < it.len()
}

/// A run of white space at the start has no kids, and the rest is still in the grammar.
proof fn lemma_kids_spaces(t: Seq<u32>, p: int, e: int, len: bool)
    requires
        0 <= p <= e <= t.len(),
        forall|q: int| p <= q < e ==> space()(#[trigger] t[q]),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        kids_sum(t.subrange(p, t.len() as int), len) == kids_sum(t.subrange(e, t.len() as int), len),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
    decreases e - p,
{
    if p < e {
        let n = t.len() as int;
        let u = t.subrange(p, n);
        assert(u[0] == t[p]);
        lemma_first_space(u);
        assert(u.subrange(1, u.len() as int) =~= t.subrange(p + 1, n));
        lemma_short_not_ipd(u.subrange(0, 1));
        lemma_kids_spaces(t, p + 1, e, len);
    }
}

/// `ref_sum` over a run of white space at the start: as after it.
proof fn lemma_refs_spaces(t: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= t.len(),
        forall|q: int| p <= q < e ==> space()(#[trigger] t[q]),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        ref_sum(t.subrange(p, t.len() as int)) == ref_sum(t.subrange(e, t.len() as int)),
    decreases e - p,
{
    if p < e {
        let n = t.len() as int;
        let u = t.subrange(p, n);
        assert(u[0] == t[p]);
        lemma_first_space(u);
        assert(u.subrange(1, u.len() as int) =~= t.subrange(p + 1, n));
        lemma_short_not_ipd(u.subrange(0, 1));
        lemma_refs_spaces(t, p + 1, e);
    }
}

/// `ref_sum` from a declaration or a reference at `[p, e)`: its kid's part (if any), then the
/// rest's.
proof fn lemma_refs_item(t: Seq<u32>, p: int, e: int, decl: bool)
    requires
        0 <= p < e <= t.len(),
        decl ==> crate::skeleton::part_lang(Part::Decl)(t.subrange(p, e)),
        !decl ==> crate::skeleton::part_lang(Part::PERef)(t.subrange(p, e)),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        ref_sum(t.subrange(p, t.len() as int)) == ref_sum(t.subrange(e, t.len() as int)) + (if kid_of(t, p, e) {
            rk(ipd_rt(t.subrange(p, e)))
        } else {
            0
        }),
{
    let n = t.len() as int;
    let u = t.subrange(p, n);
    assert(u.subrange(0, e - p) =~= t.subrange(p, e));
    assert(u.subrange(e - p, u.len() as int) =~= t.subrange(e, n));
    lemma_kids_item(t, p, e, true, decl);
    if decl {
        lemma_first_decl(u, e - p);
    } else {
        lemma_first_peref(u, e - p);
    }
}

/// A declaration or a reference at `[p, e)` is the first item of the rest from `p`: its kid (if
/// any), then the kids of the rest.
proof fn lemma_kids_item(t: Seq<u32>, p: int, e: int, len: bool, decl: bool)
    requires
        0 <= p < e <= t.len(),
        decl ==> crate::skeleton::part_lang(Part::Decl)(t.subrange(p, e)),
        !decl ==> crate::skeleton::part_lang(Part::PERef)(t.subrange(p, e)),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        kids_sum(t.subrange(p, t.len() as int), len) == kids_sum(t.subrange(e, t.len() as int), len) + (if kid_of(t, p, e) {
            tree_sum(ipd_rt(t.subrange(p, e)), len)
        } else {
            0
        }),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
        !decl ==> !kid_of(t, p, e),
{
    let n = t.len() as int;
    let u = t.subrange(p, n);
    assert(u.subrange(0, e - p) =~= t.subrange(p, e));
    assert(u.subrange(e - p, u.len() as int) =~= t.subrange(e, n));
    if decl {
        lemma_first_decl(u, e - p);
    } else {
        lemma_first_peref(u, e - p);
        if ipd_of(t.subrange(p, e)) {
            let (nm, r) = choose|nm: Seq<u32>, r: Seq<u32>| #[trigger] ipd(t.subrange(p, e), nm, r);
            lemma_ipd_choose(t.subrange(p, e), nm, r);
            crate::pedecl::lemma_ipd_head(t.subrange(p, e), nm, r);
            pruvo_xml_spec::interp::references::lemma_pe_reference_shape(t.subrange(p, e));
        }
    }
}

/// Two runs of texts one after the other.
pub proof fn lemma_sum_ts_cat(a: Seq<Seq<u32>>, b: Seq<Seq<u32>>, len: bool)
    ensures
        sum_ts(a + b, len) == sum_ts(a, len) + sum_ts(b, len),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_sum_ts_cat(a, b.drop_last(), len);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// A kid's part of the tree's `R` (`theorems::ref_sum`): its own length when it has a reference,
/// and the part beneath it.
pub open spec fn rk(r: Seq<u32>) -> nat {
    (if has_pe_ref(r) {
        r.len()
    } else {
        0
    }) + ref_sum(r)
}

/// The sum of `rk` over the texts `s`.
pub open spec fn rsum_ts(s: Seq<Seq<u32>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        rsum_ts(s.drop_last()) + rk(s.last())
    }
}

/// The texts' own parts of `R`: the length of each text that has a reference.
pub open spec fn rown(s: Seq<Seq<u32>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        rown(s.drop_last()) + (if has_pe_ref(s.last()) {
            s.last().len()
        } else {
            0
        })
    }
}

/// `rsum_ts` of two lists.
pub proof fn lemma_rsum_cat(a: Seq<Seq<u32>>, b: Seq<Seq<u32>>)
    ensures
        rsum_ts(a + b) == rsum_ts(a) + rsum_ts(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_rsum_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// `rsum_ts` of a list is its first text's part and the rest's.
pub proof fn lemma_rsum_front(s: Seq<Seq<u32>>)
    requires
        s.len() > 0,
    ensures
        rsum_ts(s) == rk(s[0]) + rsum_ts(s.drop_first()),
{
    assert(s =~= seq![s[0]] + s.drop_first());
    lemma_rsum_cat(seq![s[0]], s.drop_first());
    assert(seq![s[0]].drop_last() =~= Seq::<Seq<u32>>::empty());
    assert(rsum_ts(Seq::<Seq<u32>>::empty()) == 0);
    assert(seq![s[0]].last() == s[0]);
    assert(rsum_ts(seq![s[0]]) == rk(s[0]));
}

/// `rown` with one more text.
pub proof fn lemma_rown_push(s: Seq<Seq<u32>>, r: Seq<u32>)
    ensures
        rown(s.push(r)) == rown(s) + (if has_pe_ref(r) {
            r.len()
        } else {
            0
        }),
{
    assert(s.push(r).drop_last() =~= s);
}

/// Each text counts at least once in the number of nodes.
pub proof fn lemma_sum_ts_count(s: Seq<Seq<u32>>)
    ensures
        sum_ts(s, false) >= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_ts_count(s.drop_last());
    }
}

/// The sum of the texts' lengths.
pub open spec fn lens(s: Seq<Seq<u32>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        lens(s.drop_last()) + s.last().len()
    }
}

// --- The tree -----------------------------------------------------------------------------------

/// An item's link to its kid: the declared name's span `[name_start, name_end)` in the node's text,
/// and the kid's index among the nodes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Link {
    pub name_start: usize,
    pub name_end: usize,
    pub node: usize,
}

/// A node: whether its text is `wfc_pes_in_internal_subset` (`ok`), whether it is [28b]
/// `intSubset` (`gram`), its items when it is `ok`, and for each item its link to a kid, if it has
/// one.
pub struct Info {
    pub ok: bool,
    pub gram: bool,
    pub items: Vec<Item>,
    pub links: Vec<Option<Link>>,
}

/// The text of an item.
pub open spec fn sub(t: Seq<u32>, it: Item) -> Seq<u32> {
    t.subrange(it.start as int, it.end as int)
}

/// The link of the item `it` of `t` is right, among the nodes' texts `texts`.
pub open spec fn link_ok(t: Seq<u32>, it: Item, l: Link, texts: Seq<Seq<u32>>) -> bool {
    &&& it.start <= l.name_start <= l.name_end <= it.end
    &&& ipd_name(sub(t, it)) == t.subrange(l.name_start as int, l.name_end as int)
    &&& l.node < texts.len()
    &&& texts[l.node as int] == ipd_rt(sub(t, it))
}

/// `inf` describes the node with text `t`, among the nodes' texts `texts`.
pub open spec fn info_ok(t: Seq<u32>, inf: Info, texts: Seq<Seq<u32>>) -> bool {
    &&& inf.ok == wfc_pes_in_internal_subset()(t)
    &&& inf.gram == p_int_subset()(t)
    &&& inf.ok ==> items_tile(t, inf.items@, 0, t.len() as int, subset_kind())
    &&& !inf.ok ==> inf.items@.len() == 0
    &&& inf.links@.len() == inf.items@.len()
    &&& forall|q: int| 0 <= q < inf.items@.len() ==> (#[trigger] inf.links@[q] is Some) == (inf.items@[q].kind == Part::Decl
        && ipd_of(sub(t, inf.items@[q])))
    &&& forall|q: int| 0 <= q < inf.items@.len() && #[trigger] inf.links@[q] is Some ==> link_ok(t, inf.items@[q], inf.links@[q]->Some_0, texts)
}

/// The constraint the text of the node `inf`, which is not `wfc_pes_in_internal_subset`, breaks where
/// it is included (`params::pe_text_rule`).
pub fn text_rule(inf: &Info, Ghost(t): Ghost<Seq<u32>>, Ghost(texts): Ghost<Seq<Seq<u32>>>) -> (r: Rule)
    requires
        info_ok(t, *inf, texts),
    ensures
        r == pe_text_rule(t),
{
    if inf.gram {
        Rule::WfcPEsInInternalSubset
    } else {
        Rule::WfcPeBetweenDeclarations
    }
}

/// The kids of a node's linked items come in increasing order of index.
pub open spec fn links_up(ls: Seq<Option<Link>>) -> bool {
    forall|z1: int, z2: int|
        0 <= z1 < z2 < ls.len() && #[trigger] ls[z1] is Some && #[trigger] ls[z2] is Some ==> ls[z1]->Some_0.node
            < ls[z2]->Some_0.node
}

/// Every linked item of the nodes `infos` has its own kid, with an index after its node's: the
/// kids of node `k1`'s items come before those of node `k2`'s when `k1 < k2`, and in item order
/// within a node.
pub open spec fn kids_distinct(infos: Seq<Info>) -> bool {
    &&& forall|k: int| 0 <= k < infos.len() ==> links_up(#[trigger] infos[k].links@)
    &&& forall|k: int, q: int|
        0 <= k < infos.len() && 0 <= q < infos[k].links@.len() && #[trigger] infos[k].links@[q] is Some ==> k
            < infos[k].links@[q]->Some_0.node
    &&& forall|k1: int, q1: int, k2: int, q2: int|
        0 <= k1 < k2 < infos.len() && 0 <= q1 < infos[k1].links@.len() && 0 <= q2 < infos[k2].links@.len()
            && #[trigger] infos[k1].links@[q1] is Some && #[trigger] infos[k2].links@[q2] is Some ==> infos[k1].links@[q1]->Some_0.node
            < infos[k2].links@[q2]->Some_0.node
}

/// The tree is small enough for Bind's arithmetic: its texts' lengths `s` and its number of nodes
/// `m`, with room to spare. `build_tree` and `peids::pe_ids` both ask it.
pub open spec fn size_ok(s: nat, m: nat) -> bool {
    s + m + 2 < usize::MAX / 8
}

/// What `expand` returns: the node's description, its kids' texts, those texts as a ghost, and
/// the cost.
pub type Expanded = (Info, Vec<Vec<u32>>, Ghost<Seq<Seq<u32>>>, Ghost<nat>);

/// What `build_tree` returns: the nodes' texts, their descriptions, the texts as a ghost, and the
/// cost.
pub type Built = (Vec<Vec<u32>>, Vec<Info>, Ghost<Seq<Seq<u32>>>, Ghost<nat>);

/// Where item `q` starts, or the end after the last one.
pub open spec fn pos(v: Seq<Item>, q: int, n: int) -> int {
    if q < v.len() {
        v[q].start as int
    } else {
        n
    }
}

/// One node: its items and links, its kids' texts (the kid of the `j`-th linked item is node
/// `base + j`), and its cost, at most `650 * t.len() + 1000`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn expand(t: &[u32], base: usize) -> (res: Expanded)
    requires
        base + 2 * t@.len() + 2 < usize::MAX,
    ensures
        ({
            let (inf, kids, ks, c) = res;
            &&& ks@.len() == kids@.len() <= t@.len()
            &&& forall|j: int| 0 <= j < ks@.len() ==> #[trigger] ks@[j] == kids@[j]@
            &&& info_ok(t@, inf, Seq::<Seq<u32>>::new(base as nat, |j: int| Seq::<u32>::empty()) + ks@)
            &&& forall|q: int| 0 <= q < inf.items@.len() && #[trigger] inf.links@[q] is Some ==> base <= inf.links@[q]->Some_0.node
            &&& links_up(inf.links@)
            &&& sum_ts(ks@, true) == kids_sum(t@, true)
            &&& sum_ts(ks@, false) == kids_sum(t@, false)
            &&& rsum_ts(ks@) == ref_sum(t@)
            &&& c@ <= 650 * t@.len() + 1000
        }),
{
    let ghost pad = Seq::<Seq<u32>>::new(base as nat, |j: int| Seq::<u32>::empty());
    let ghost n: usize = t@.len() as usize;
    let (ok, items, gram, Ghost(c0)) = text_items(t);
    let mut links: Vec<Option<Link>> = Vec::new();
    let mut kids: Vec<Vec<u32>> = Vec::new();
    let ghost mut ks: Seq<Seq<u32>> = Seq::empty();
    let ghost mut cost: nat = c0 + 32;
    if !ok {
        proof {
            assert(kids_sum(t@, true) == 0);
            assert(kids_sum(t@, false) == 0);
        }
        let inf = Info { ok: false, gram, items: Vec::new(), links };
        return (inf, kids, Ghost(ks), Ghost(cost + 16));
    }
    proof {
        assert(t@.subrange(0, n as int) =~= t@);
    }
    let mut q: usize = 0;
    while q < items.len()
        invariant
            ok,
            n == t@.len(),
            base + 2 * n + 2 < usize::MAX,
            pad == Seq::<Seq<u32>>::new(base as nat, |j: int| Seq::<u32>::empty()),
            items_tile(t@, items@, 0, n as int, subset_kind()),
            wfc_pes_in_internal_subset()(t@),
            q <= items@.len(),
            links@.len() == q,
            ks.len() == kids@.len() <= pos(items@, q as int, n as int),
            forall|j: int| 0 <= j < ks.len() ==> #[trigger] ks[j] == kids@[j]@,
            0 <= pos(items@, q as int, n as int) <= n,
            wfc_pes_in_internal_subset()(t@.subrange(pos(items@, q as int, n as int), n as int)),
            kids_sum(t@, true) == sum_ts(ks, true) + kids_sum(t@.subrange(pos(items@, q as int, n as int), n as int), true),
            kids_sum(t@, false) == sum_ts(ks, false) + kids_sum(t@.subrange(pos(items@, q as int, n as int), n as int), false),
            ref_sum(t@) == rsum_ts(ks) + ref_sum(t@.subrange(pos(items@, q as int, n as int), n as int)),
            forall|z: int| 0 <= z < q ==> (#[trigger] links@[z] is Some) == (items@[z].kind == Part::Decl && ipd_of(sub(t@, items@[z]))),
            forall|z: int| 0 <= z < q && #[trigger] links@[z] is Some ==> link_ok(t@, items@[z], links@[z]->Some_0, pad + ks)
                && base <= links@[z]->Some_0.node,
            links_up(links@),
            forall|z: int| 0 <= z < q && #[trigger] links@[z] is Some ==> links@[z]->Some_0.node < base + ks.len(),
            cost <= c0 + 32 + 211 * pos(items@, q as int, n as int),
        decreases items@.len() - q,
    {
        let it = items[q];
        let ghost p = it.start as int;
        let ghost e = it.end as int;
        proof {
            assert(item_ok(t@, items@[q as int]));
            assert(pos(items@, q as int, n as int) == p);
            if q + 1 < items@.len() {
                assert(items@[q as int].end == items@[q + 1].start);
            } else {
                assert(items@.last() == items@[q as int]);
            }
            assert(pos(items@, q + 1, n as int) == e);
        }
        let ghost ks0 = ks;
        let link = match it.kind {
            Part::S => {
                proof {
                    lemma_plus_class(space(), t@.subrange(p, e));
                    assert forall|z: int| p <= z < e implies space()(#[trigger] t@[z]) by {
                        assert(t@.subrange(p, e)[z - p] == t@[z]);
                    }
                    lemma_kids_spaces(t@, p, e, true);
                    lemma_kids_spaces(t@, p, e, false);
                    lemma_refs_spaces(t@, p, e);
                }
                proof { cost = cost + 1; }
                None
            },
            Part::PERef => {
                proof {
                    lemma_kids_item(t@, p, e, true, false);
                    lemma_kids_item(t@, p, e, false, false);
                    lemma_refs_item(t@, p, e, false);
                }
                proof { cost = cost + 1; }
                None
            },
            _ => {
                proof {
                    assert(it.kind == Part::Decl);
                    lemma_kids_item(t@, p, e, true, true);
                    lemma_kids_item(t@, p, e, false, true);
                    lemma_refs_item(t@, p, e, true);
                }
                let (pp, Ghost(c1)) = pe_decl_parts(t, it.start, it.end);
                proof { cost = cost + c1; }
                match pp {
                    Some((s, f, rt)) => {
                        let node = base + kids.len();
                        proof {
                            let d = t@.subrange(p, e);
                            let (nm, r) = choose|nm: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, nm, r);
                            lemma_ipd_choose(d, nm, r);
                            assert(kid_of(t@, p, e));
                            lemma_sum_ts_push(ks, rt@, true);
                            lemma_sum_ts_push(ks, rt@, false);
                            assert(ks.push(rt@).drop_last() =~= ks);
                            ks = ks.push(rt@);
                        }
                        kids.push(rt);
                        proof { cost = cost + 4; }
                        Some(Link { name_start: s, name_end: f, node })
                    },
                    None => None,
                }
            },
        };
        let ghost old_links = links@;
        links.push(link);
        proof {
            cost = cost + 4;
            assert(pad + ks0 =~= (pad + ks).subrange(0, (base + ks0.len()) as int));
            assert forall|z: int| 0 <= z < q && #[trigger] links@[z] is Some implies link_ok(t@, items@[z], links@[z]->Some_0, pad + ks)
                && base <= links@[z]->Some_0.node by {
                let l = links@[z]->Some_0;
                assert(link_ok(t@, items@[z], l, pad + ks0));
                assert((pad + ks)[l.node as int] == (pad + ks0)[l.node as int]);
            }
            if link is Some {
                let l = link->Some_0;
                assert((pad + ks)[l.node as int] == ks[ks.len() - 1]);
            }
            assert forall|z1: int, z2: int|
                0 <= z1 < z2 < links@.len() && #[trigger] links@[z1] is Some && #[trigger] links@[z2] is Some implies links@[z1]->Some_0.node
                < links@[z2]->Some_0.node by {
                if z2 < q {
                    assert(links@[z1] == old_links[z1] && links@[z2] == old_links[z2]);
                } else {
                    assert(links@[z1] == old_links[z1]);
                }
            }
            assert(e - p >= 1);
        }
        q += 1;
    }
    proof {
        assert(pos(items@, q as int, n as int) == n);
        assert(t@.subrange(n as int, n as int).len() == 0);
    }
    let inf = Info { ok: true, gram, items, links };
    (inf, kids, Ghost(ks), Ghost(cost))
}

/// One more text in the lengths' sum.
pub proof fn lemma_lens_push(s: Seq<Seq<u32>>, r: Seq<u32>)
    ensures
        lens(s.push(r)) == lens(s) + r.len(),
{
    assert(s.push(r).drop_last() =~= s);
}

/// The nodes grew: a description against the old texts holds against the new ones.
proof fn lemma_info_grow(t: Seq<u32>, inf: Info, texts: Seq<Seq<u32>>, more: Seq<Seq<u32>>)
    requires
        info_ok(t, inf, texts),
    ensures
        info_ok(t, inf, texts + more),
{
    assert forall|q: int| 0 <= q < inf.items@.len() && #[trigger] inf.links@[q] is Some implies link_ok(
        t,
        inf.items@[q],
        inf.links@[q]->Some_0,
        texts + more,
    ) by {
        let l = inf.links@[q]->Some_0;
        assert(link_ok(t, inf.items@[q], l, texts));
        assert((texts + more)[l.node as int] == texts[l.node as int]);
    }
}

/// A description against the padded kids holds against the real nodes before them.
proof fn lemma_info_place(t: Seq<u32>, inf: Info, texts: Seq<Seq<u32>>, ks: Seq<Seq<u32>>)
    requires
        info_ok(t, inf, Seq::<Seq<u32>>::new(texts.len(), |j: int| Seq::<u32>::empty()) + ks),
        forall|q: int| 0 <= q < inf.items@.len() && #[trigger] inf.links@[q] is Some ==> texts.len() <= inf.links@[q]->Some_0.node,
    ensures
        info_ok(t, inf, texts + ks),
{
    let pad = Seq::<Seq<u32>>::new(texts.len(), |j: int| Seq::<u32>::empty());
    assert forall|q: int| 0 <= q < inf.items@.len() && #[trigger] inf.links@[q] is Some implies link_ok(
        t,
        inf.items@[q],
        inf.links@[q]->Some_0,
        texts + ks,
    ) by {
        let l = inf.links@[q]->Some_0;
        assert(link_ok(t, inf.items@[q], l, pad + ks));
        assert((pad + ks)[l.node as int] == ks[l.node - texts.len()]);
        assert((texts + ks)[l.node as int] == ks[l.node - texts.len()]);
    }
}

/// A node's text is no longer than its subtree's sum.
pub proof fn lemma_len_le(t: Seq<u32>)
    ensures
        t.len() <= tree_sum(t, true),
{
}

/// The declaration tree of the text `x`: the nodes' texts (`x` first) and their descriptions
/// (`info_ok`). The texts' lengths add up to `tree_sum(x, true)`, and there are `tree_sum(x,
/// false)` of them. Cost: at most `660 * S + 1100 * m + 4 * x.len() + 64`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn build_tree(x: &[u32]) -> (res: Built)
    requires
        size_ok(tree_sum(x@, true), tree_sum(x@, false)),
    ensures
        ({
            let (texts, infos, tv, c) = res;
            &&& tv@.len() == texts@.len() == infos@.len() == tree_sum(x@, false)
            &&& forall|k: int| 0 <= k < tv@.len() ==> #[trigger] tv@[k] == texts@[k]@
            &&& tv@[0] == x@
            &&& forall|k: int| 0 <= k < tv@.len() ==> info_ok(#[trigger] tv@[k], infos@[k], tv@)
            &&& lens(tv@) == tree_sum(x@, true)
            &&& kids_distinct(infos@)
            &&& rown(tv@) == rk(x@)
            &&& c@ <= 660 * tree_sum(x@, true) + 1100 * tree_sum(x@, false) + 4 * x@.len() + 64
        }),
{
    let mut root: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < x.len()
        invariant
            i <= x@.len(),
            root@ == x@.subrange(0, i as int),
        decreases x@.len() - i,
    {
        root.push(x[i]);
        i += 1;
        proof {
            assert(root@ =~= x@.subrange(0, i as int));
        }
    }
    proof {
        assert(root@ =~= x@);
    }
    let mut texts: Vec<Vec<u32>> = Vec::new();
    texts.push(root);
    let mut infos: Vec<Info> = Vec::new();
    let ghost mut tv: Seq<Seq<u32>> = seq![x@];
    let ghost mut cost: nat = 4 * x@.len() + 16 + 20 + 16;
    let ghost s_all = tree_sum(x@, true);
    let ghost m_all = tree_sum(x@, false);
    proof {
        assert(tv.subrange(0, 0).len() == 0);
        assert(tv.subrange(0, 1) =~= tv);
        assert(sum_ts(tv, true) == tree_sum(x@, true)) by {
            assert(tv.drop_last().len() == 0);
            assert(sum_ts(tv.drop_last(), true) == 0);
            assert(tv.last() == x@);
        }
        assert(sum_ts(tv, false) == tree_sum(x@, false)) by {
            assert(tv.drop_last().len() == 0);
            assert(sum_ts(tv.drop_last(), false) == 0);
            assert(tv.last() == x@);
        }
        assert(rsum_ts(tv) == rk(x@)) by {
            assert(tv.drop_last().len() == 0);
            assert(rsum_ts(tv.drop_last()) == 0);
            assert(tv.last() == x@);
        }
    }
    let mut next: usize = 0;
    while next < texts.len()
        invariant
            s_all == tree_sum(x@, true),
            m_all == tree_sum(x@, false),
            s_all + m_all + 2 < usize::MAX / 4,
            next <= texts@.len() == tv.len(),
            infos@.len() == next,
            tv.len() >= 1,
            tv[0] == x@,
            forall|k: int| 0 <= k < tv.len() ==> #[trigger] tv[k] == texts@[k]@,
            forall|k: int| 0 <= k < next ==> info_ok(#[trigger] tv[k], infos@[k], tv),
            kids_distinct(infos@),
            next < tv.len() || next == tv.len(),
            lens(tv.subrange(0, next as int)) + sum_ts(tv.subrange(next as int, tv.len() as int), true) == s_all,
            next + sum_ts(tv.subrange(next as int, tv.len() as int), false) == m_all,
            rown(tv.subrange(0, next as int)) + rsum_ts(tv.subrange(next as int, tv.len() as int)) == rk(x@),
            cost <= 4 * x@.len() + 52 + 660 * lens(tv.subrange(0, next as int)) + 1100 * next,
        decreases sum_ts(tv.subrange(next as int, tv.len() as int), false),
    {
        let ghost rest = tv.subrange(next as int, tv.len() as int);
        let ghost t0 = tv[next as int];
        proof {
            lemma_sum_ts_front(rest, true);
            lemma_sum_ts_front(rest, false);
            lemma_rsum_front(rest);
            assert(rest[0] == t0);
            lemma_len_le(t0);
            lemma_sum_ts_count(rest.drop_first());
            assert(rest.drop_first() =~= tv.subrange(next + 1, tv.len() as int));
            assert(texts@.len() <= m_all);
        }
        let base = texts.len();
        let (inf, mut kids, Ghost(ks), Ghost(c1)) = expand(&texts[next], base);
        proof {
            lemma_info_place(t0, inf, tv, ks);
            assert forall|k: int| 0 <= k < next implies info_ok(#[trigger] (tv + ks)[k], infos@[k], tv + ks) by {
                assert((tv + ks)[k] == tv[k]);
                lemma_info_grow(tv[k], infos@[k], tv, ks);
            }
            lemma_sum_ts_cat(tv.subrange(next + 1, tv.len() as int), ks, true);
            lemma_sum_ts_cat(tv.subrange(next + 1, tv.len() as int), ks, false);
            lemma_rsum_cat(tv.subrange(next + 1, tv.len() as int), ks);
            lemma_rown_push(tv.subrange(0, next as int), t0);
            assert((tv + ks).subrange(next + 1, (tv + ks).len() as int) =~= tv.subrange(next + 1, tv.len() as int) + ks);
            assert((tv + ks).subrange(0, next + 1) =~= tv.subrange(0, next as int).push(t0));
            lemma_lens_push(tv.subrange(0, next as int), t0);
            lemma_sum_ts_count(ks);
        }
        let ghost kn = kids@.len();
        proof {
            assert forall|k: int, q: int|
                0 <= k < next && 0 <= q < infos@[k].links@.len() && #[trigger] infos@[k].links@[q] is Some implies infos@[k].links@[q]->Some_0.node
                < base by {
                assert(info_ok(tv[k], infos@[k], tv));
                assert(link_ok(tv[k], infos@[k].items@[q], infos@[k].links@[q]->Some_0, tv));
            }
        }
        let ghost old_infos = infos@;
        texts.append(&mut kids);
        infos.push(inf);
        proof {
            cost = cost + c1 + kn + 4 + 1;
            tv = tv + ks;
            assert forall|k: int| 0 <= k < tv.len() implies #[trigger] tv[k] == texts@[k]@ by {
                if k >= base {
                    assert(tv[k] == ks[k - base]);
                }
            }
            assert(infos@[next as int] == inf);
            assert(tv[next as int] == t0);
            assert forall|k: int, q: int|
                0 <= k < infos@.len() && 0 <= q < infos@[k].links@.len() && #[trigger] infos@[k].links@[q] is Some implies k
                < infos@[k].links@[q]->Some_0.node by {
                if k == next {
                    assert(base > next);
                }
            }
            assert forall|k1: int, q1: int, k2: int, q2: int|
                0 <= k1 < k2 < infos@.len() && 0 <= q1 < infos@[k1].links@.len() && 0 <= q2 < infos@[k2].links@.len()
                    && #[trigger] infos@[k1].links@[q1] is Some && #[trigger] infos@[k2].links@[q2] is Some implies infos@[k1].links@[q1]->Some_0.node
                < infos@[k2].links@[q2]->Some_0.node by {
                if k2 == next {
                    assert(infos@[k1] == old_infos[k1]);
                }
            }
        }
        next += 1;
    }
    proof {
        assert(tv.subrange(0, next as int) =~= tv);
        assert(tv.subrange(next as int, tv.len() as int).len() == 0);
    }
    (texts, infos, Ghost(tv), Ghost(cost))
}

/// The tree has at most one node more than its texts have characters: each kid comes from an item
/// of its parent's text, and items are not empty.
pub proof fn lemma_count_le(t: Seq<u32>)
    ensures
        tree_sum(t, false) <= tree_sum(t, true) + 1,
    decreases t.len(), 1nat,
{
    lemma_kids_count_le(t);
}

/// The kids beneath `t` number at most `t.len()` more than their texts' lengths.
proof fn lemma_kids_count_le(t: Seq<u32>)
    ensures
        kids_sum(t, false) <= kids_sum(t, true) + t.len(),
    decreases t.len(), 0nat,
{
    if t.len() == 0 || !wfc_pes_in_internal_subset()(t) {
    } else {
        let i = first_item(t);
        if 1 <= i <= t.len() {
            let it = t.subrange(0, i);
            let rest = t.subrange(i, t.len() as int);
            lemma_kids_count_le(rest);
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                lemma_count_le(ipd_rt(it));
            }
        }
    }
}


/// **The declaration tree's texts add up to at most the square of its root's length**: each kid
/// is a replacement text shorter than the declaration it comes from, and a node's declarations do
/// not overlap. So `lg S` is at most `2 · lg |t|` plus a constant (T4b).
pub proof fn lemma_sum_square(t: Seq<u32>)
    ensures
        tree_sum(t, true) <= t.len() * t.len(),
    decreases t.len(), 1nat,
{
    if t.len() > 0 {
        lemma_kids_square(t, t.len() as int);
        assert(t.len() + (t.len() - 1) * t.len() == t.len() * t.len()) by (nonlinear_arith);
    } else {
        assert(kids_sum(t, true) == 0);
    }
}

/// The kids of `u`, a text no longer than `l`, add up to at most `(l - 1) · |u|`.
proof fn lemma_kids_square(u: Seq<u32>, l: int)
    requires
        1 <= l,
        u.len() <= l,
    ensures
        kids_sum(u, true) <= (l - 1) * u.len(),
    decreases u.len(), 0nat,
{
    if u.len() == 0 || !wfc_pes_in_internal_subset()(u) {
        assert((l - 1) * u.len() >= 0) by (nonlinear_arith)
            requires
                l >= 1,
        ;
    } else {
        let i = first_item(u);
        if 1 <= i <= u.len() {
            let it = u.subrange(0, i);
            let rest = u.subrange(i, u.len() as int);
            lemma_kids_square(rest, l);
            assert(it.len() == i && rest.len() == u.len() - i);
            assert(kids_sum(u, true) == kids_sum(rest, true) + if ipd_of(it) && ipd_rt(it).len() < it.len() {
                tree_sum(ipd_rt(it), true)
            } else {
                0
            });
            assert((l - 1) * rest.len() <= (l - 1) * u.len()) by (nonlinear_arith)
                requires
                    rest.len() <= u.len(),
                    l >= 1,
            ;
            if ipd_of(it) && ipd_rt(it).len() < it.len() {
                let r = ipd_rt(it);
                lemma_sum_square(r);
                assert(r.len() * r.len() <= (l - 1) * r.len()) by (nonlinear_arith)
                    requires
                        r.len() <= l - 1,
                ;
                assert((l - 1) * r.len() + (l - 1) * rest.len() <= (l - 1) * u.len()) by (nonlinear_arith)
                    requires
                        r.len() + rest.len() <= u.len(),
                        l >= 1,
                ;
            }
        } else {
            assert((l - 1) * u.len() >= 0) by (nonlinear_arith)
                requires
                    l >= 1,
            ;
        }
    }
}

} // verus!
