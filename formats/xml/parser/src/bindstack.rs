//! Bind's reading of the internal subset without recursion (decision 0019): an explicit stack of
//! frames, one per replacement text being read, so that the depth of nested parameter entities
//! never reaches the native call stack. A frame reads its node's items one at a time; a reference
//! is finished at once (not read, failing, or found in the cache, `bindcache`) or pushes a frame
//! for its replacement text, which pops back into the reference when it is read. Each suspended
//! frame keeps the state from just before its reference, so the popped reading is stored in the
//! cache as before (`bind::lemma_fresh`).

use crate::bind::{RdX, St, Tree};
#[cfg(verus_only)]
use crate::bind::{node_name, st_ok, tree_ok, wrap};
use crate::bindcache::Cache;
#[cfg(verus_only)]
use crate::bindcache::{cache_ok, chain_ok, keeps, rbound, wt};
#[cfg(verus_only)]
use crate::skeleton::Item;
use crate::skeleton::Part;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{atoms, ires};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{closed, fam, good, stack_ok};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::prepend;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{Read, read_text};
use vstd::prelude::*;

verus! {

/// A frame: the node `k` being read, its next item `q`, its fuel `f`, and whether a reference was
/// among its items before `q` (`refs`). While a frame for a replacement text is above it, the
/// reference being read: name number `i`, node `c`, and the cutoff flag and epoch before it.
#[derive(Clone, Copy)]
pub struct Frame {
    pub k: usize,
    pub q: usize,
    pub f: usize,
    pub refs: bool,
    pub i: usize,
    pub c: usize,
    pub cut_x: bool,
    pub epoch_x: usize,
}

/// A frame's ghost part: where its reading started (`pre0`, `own0`, `cut0`), what it has emitted
/// (`acc`), its stack (`st`), and, while suspended, the state from just before its reference
/// (`sst`, `sca`).
pub struct GF {
    pub pre0: Seq<u32>,
    pub own0: Seq<u32>,
    pub cut0: bool,
    pub acc: Seq<u32>,
    pub st: Seq<Seq<u32>>,
    pub sst: St,
    pub sca: Cache,
}

/// The machine's ghost state: the frames' ghost parts, the spec's state `(pre, own, stack)` of the
/// reading so far, and its cost.
pub struct GS {
    pub frs: Seq<GF>,
    pub pre: Seq<u32>,
    pub own: Seq<u32>,
    pub stack: Seq<Seq<u32>>,
    pub cost: nat,
}

/// The items of node `k`.
pub open spec fn itm(tr: &Tree, k: int) -> Seq<Item> {
    tr.infos@[k].items@
}

/// The text of node `k` from its item `q` on.
pub open spec fn rest_of(tr: &Tree, tv: Seq<Seq<u32>>, k: int, q: int) -> Seq<u32> {
    tv[k].subrange(crate::dtree::pos(itm(tr, k), q, tv[k].len() as int), tv[k].len() as int)
}

/// The text of node `k` after its item `q`.
pub open spec fn after_of(tr: &Tree, tv: Seq<Seq<u32>>, k: int, q: int) -> Seq<u32> {
    tv[k].subrange(itm(tr, k)[q].end as int, tv[k].len() as int)
}

/// The reading of a text that starts with a reference to the internal entity `nn` with
/// replacement text `r`, followed by `af` (`params::read_item`, then `read_text`): the
/// replacement text between two spaces, then the rest.
pub open spec fn ref_rest(
    f: nat,
    sa: bool,
    p: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    nn: Seq<u32>,
    r: Seq<u32>,
    af: Seq<u32>,
) -> Read {
    match wrap(read_text((f - 1) as nat, sa, p + str(" "), own, cut, st.push(nn), r)) {
        Read::Ok(o, c1) => prepend(o, read_text(f, sa, p + o, own, c1, st, af)),
        other => other,
    }
}

/// The entry of node `c` can be used in the state `st` (the hit test of `m_ref`).
pub open spec fn is_hit(ca: &Cache, c: int, st: &St) -> bool {
    &&& ca.ent@[c].has
    &&& ca.ent@[c].cut0 == st.cut
    &&& (ca.ent@[c].strict || ca.ent@[c].epoch0 == st.epoch)
}

/// What a frame's whole reading is: `read_text` of its node from where it started.
pub open spec fn whole(sa: bool, tv: Seq<Seq<u32>>, e: Frame, g: GF) -> Read {
    read_text(e.f as nat, sa, g.pre0, g.own0, g.cut0, g.st, tv[e.k as int])
}

/// The facts of frame `j` that the reading above it does not change: its node and position, its
/// fuel and stack, and, while suspended, the reference it is reading, the snapshot from just
/// before it, and how its reading goes on from the reference's replacement text.
pub open spec fn fr_ok(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    j: int,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
) -> bool {
    let e = fv[j];
    let g = frs[j];
    let t = fv.len() - 1;
    let k = e.k as int;
    &&& e.k < tv.len()
    &&& tr.infos@[k].ok
    &&& e.q <= itm(tr, k).len()
    &&& e.f + j == ff
    &&& j <= stack.len()
    &&& g.st == stack.subrange(0, j)
    &&& fam(rest_of(tr, tv, k, e.q as int)).subset_of(fa)
    &&& wfc_pes_in_internal_subset()(rest_of(tr, tv, k, e.q as int))
    &&& e.refs == exists|z: int| 0 <= z < e.q && #[trigger] itm(tr, k)[z].kind == Part::PERef
    &&& j == 0 ==> e.k == 0 && g.pre0 == Seq::<u32>::empty() && g.own0 == Seq::<u32>::empty() && !g.cut0
    &&& j > 0 ==> g.own0 == own
    &&& j < t ==> {
        let p = g.pre0 + g.acc;
        let nn = nm[e.i as int];
        &&& e.q < itm(tr, k).len()
        &&& itm(tr, k)[e.q as int].kind == Part::PERef
        &&& tr.ids@[k]@[e.q as int] == Some(e.i)
        &&& e.i < nm.len()
        &&& j < stack.len()
        &&& stack[j] == nn
        &&& e.c == fv[j + 1].k
        &&& frs[j + 1].pre0 == p + str(" ")
        &&& frs[j + 1].cut0 == e.cut_x
        &&& g.sst.tb.pe_int@.len() == nm.len()
        &&& g.sst.tb.pe_int@[e.i as int] == e.c
        &&& st_ok(tr, &g.sst, p, own, g.st, nm, tv)
        &&& cache_ok(tr, &g.sca, p, g.sst.epoch as nat, g.sst.cut, sa, tv, nm, fa)
        &&& rbound(&g.sca, tr, sa, tv)
        &&& e.cut_x == g.sst.cut
        &&& e.epoch_x == g.sst.epoch
        &&& !is_hit(&g.sca, e.c as int, &g.sst)
        &&& good(p, fa)
        &&& stack_ok(g.st, fa)
        &&& 2 * fa.len() + 1 < e.f + g.st.len()
        &&& e.f > 0
        &&& !g.st.contains(nn)
        &&& whole(sa, tv, e, g) == prepend(g.acc, read_text(e.f as nat, sa, p, own, e.cut_x, g.st, rest_of(tr, tv, k, e.q as int)))
        &&& read_text(e.f as nat, sa, p, own, e.cut_x, g.st, rest_of(tr, tv, k, e.q as int)) == ref_rest(
            e.f as nat,
            sa,
            p,
            own,
            e.cut_x,
            g.st,
            nn,
            tv[e.c as int],
            after_of(tr, tv, k, e.q as int),
        )
        &&& wfc_pes_in_internal_subset()(after_of(tr, tv, k, e.q as int))
        &&& crate::dtree::pos(itm(tr, k), e.q + 1, tv[k].len() as int) == itm(tr, k)[e.q as int].end
    }
}

/// The facts of suspended frame `j` that the reading above it keeps true as it goes on: the state
/// only moves forward from its snapshot, the cache keeps its child's entry, and its reference
/// still resolves to its child's text.
pub open spec fn fr_dyn(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    j: int,
    epoch: nat,
    cut: bool,
    ca: &Cache,
    pre: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
) -> bool {
    let e = fv[j];
    let g = frs[j];
    &&& g.sst.epoch <= epoch
    &&& g.sst.cut ==> cut
    &&& g.sst.cut ==> epoch == g.sst.epoch
    &&& keeps(&g.sca, ca, tr, tv, g.st.push(nm[e.i as int]))
    &&& ires(pre, stack[j]) == Some(tv[e.c as int])
}

/// The frames' part of the cost bound: `900` steps per character read so far and `30` per frame.
pub open spec fn bsum(tr: &Tree, tv: Seq<Seq<u32>>, fv: Seq<Frame>) -> int
    decreases fv.len(),
{
    if fv.len() == 0 {
        0
    } else {
        bsum(tr, tv, fv.drop_last()) + 900 * crate::dtree::pos(
            itm(tr, fv.last().k as int),
            fv.last().q as int,
            tv[fv.last().k as int].len() as int,
        ) + 30
    }
}

/// The weights of the frames above the root.
pub open spec fn nsum(tv: Seq<Seq<u32>>, fv: Seq<Frame>) -> int
    decreases fv.len(),
{
    if fv.len() <= 1 {
        0
    } else {
        nsum(tv, fv.drop_last()) + tv[fv.last().k as int].len() + 1
    }
}

/// The nodes of the frames above the root.
pub open spec fn kset(fv: Seq<Frame>) -> spec_fn(int) -> bool {
    |c: int| exists|j: int| 1 <= j < fv.len() && fv[j].k as int == c
}

/// `x` with `c` too.
pub open spec fn with(x: spec_fn(int) -> bool, c: int) -> spec_fn(int) -> bool {
    |d: int| x(d) || d == c
}

/// Nothing.
pub open spec fn none() -> spec_fn(int) -> bool {
    |d: int| false
}

/// The weights of the first `n` nodes not in `x`.
pub open spec fn xsum(tv: Seq<Seq<u32>>, x: spec_fn(int) -> bool, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        xsum(tv, x, n - 1) + (if x(n - 1) {
            0
        } else {
            tv[n - 1].len() + 1
        })
    }
}

/// Leaving out one more node takes its weight off.
pub proof fn lemma_xsum_insert(tv: Seq<Seq<u32>>, x: spec_fn(int) -> bool, c: int, n: int)
    requires
        0 <= c < n <= tv.len(),
        !x(c),
    ensures
        xsum(tv, with(x, c), n) + tv[c].len() + 1 == xsum(tv, x, n),
    decreases n,
{
    if n - 1 > c {
        lemma_xsum_insert(tv, x, c, n - 1);
        assert(with(x, c)(n - 1) == x(n - 1));
    } else {
        lemma_xsum_same(tv, x, with(x, c), n - 1);
        assert(with(x, c)(c));
    }
}

/// Sets that agree below `n`, equal sums.
pub proof fn lemma_xsum_same(tv: Seq<Seq<u32>>, x: spec_fn(int) -> bool, y: spec_fn(int) -> bool, n: int)
    requires
        forall|c: int| 0 <= c < n ==> #[trigger] x(c) == y(c),
    ensures
        xsum(tv, x, n) == xsum(tv, y, n),
    decreases n,
{
    if n > 0 {
        lemma_xsum_same(tv, x, y, n - 1);
    }
}

/// Leaving nothing out, all the weights, the root's too.
pub proof fn lemma_xsum_all(tv: Seq<Seq<u32>>, n: int)
    requires
        1 <= n <= tv.len(),
    ensures
        xsum(tv, none(), n) == crate::bindcache::asum(tv, n) + tv[0].len() + 1,
    decreases n,
{
    assert(!none()(n - 1));
    if n > 1 {
        lemma_xsum_all(tv, n - 1);
    } else {
        assert(xsum(tv, none(), 0) == 0);
    }
}

/// The weights left out are at most all of them.
pub proof fn lemma_xsum_le(tv: Seq<Seq<u32>>, x: spec_fn(int) -> bool, n: int)
    ensures
        xsum(tv, x, n) <= xsum(tv, none(), n),
        0 <= xsum(tv, x, n),
    decreases n,
{
    if n > 0 {
        lemma_xsum_le(tv, x, n - 1);
        assert(!none()(n - 1));
    }
}

/// **The machine's invariant.** Every frame's facts (`fr_ok`, `fr_dyn`); the top frame's reading
/// so far, as `params::read_text` gives it; the tables, the cache and the chain for the state
/// `(pre, own, stack)`; the fuel; and the cost, within the potential and the frames' part.
#[verifier::opaque]
pub open spec fn mach_ok(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
) -> bool {
    let t = fv.len() - 1;
    let top = fv[t];
    let gt = g.frs[t];
    &&& fv.len() >= 1
    &&& g.frs.len() == fv.len()
    &&& g.stack.len() == t
    &&& tree_ok(tr, tv, nm)
    &&& closed(fa)
    &&& ff < usize::MAX
    &&& forall|j: int| 0 <= j <= t ==> fr_ok(tr, fv, g.frs, j, ff, sa, tv, nm, fa, g.own, g.stack)
    &&& forall|j: int| 0 <= j < t ==> fr_dyn(tr, fv, g.frs, j, st.epoch as nat, st.cut, ca, g.pre, g.stack, nm, tv)
    &&& g.pre == gt.pre0 + gt.acc
    &&& whole(sa, tv, top, gt) == prepend(gt.acc, read_text(top.f as nat, sa, g.pre, g.own, st.cut, g.stack, rest_of(tr, tv, top.k as int, top.q as int)))
    &&& st_ok(tr, st, g.pre, g.own, g.stack, nm, tv)
    &&& cache_ok(tr, ca, g.pre, st.epoch as nat, st.cut, sa, tv, nm, fa)
    &&& rbound(ca, tr, sa, tv)
    &&& good(g.pre, fa)
    &&& stack_ok(g.stack, fa)
    &&& 2 * fa.len() + 1 < top.f + g.stack.len()
    &&& chain_ok(g.pre, g.stack, tv[top.k as int])
    &&& g.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + bsum(tr, tv, fv)
    &&& nsum(tv, fv) + xsum(tv, kset(fv), tv.len() as int) == xsum(tv, none(), tv.len() as int)
}

// --- Failure, from the top frame to the root ---------------------------------------------------------

/// A failure of the frame at `j` is the failure of every frame below it: each suspended frame's
/// reading goes on only after its reference's replacement text is read (`ref_rest`).
pub proof fn lemma_unwind(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    j: int,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    r: Read,
)
    requires
        0 <= j < fv.len(),
        frs.len() == fv.len(),
        stack.len() == fv.len() - 1,
        forall|i: int| 0 <= i < fv.len() ==> fr_ok(tr, fv, frs, i, ff, sa, tv, nm, fa, own, stack),
        whole(sa, tv, fv[j], frs[j]) == r,
        !(r is Ok),
    ensures
        whole(sa, tv, fv[0], frs[0]) == r,
    decreases j,
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(is_hit);
    hide(after_of);
    hide(rest_of);
    hide(wfc_pes_in_internal_subset);
    if j > 0 {
        let i = j - 1;
        assert(fr_ok(tr, fv, frs, i, ff, sa, tv, nm, fa, own, stack));
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        let e = fv[i];
        let g = frs[i];
        let p = g.pre0 + g.acc;
        let nn = nm[e.i as int];
        assert(stack.subrange(0, j) =~= stack.subrange(0, i).push(stack[i]));
        assert(whole(sa, tv, fv[j], frs[j]) == read_text((e.f - 1) as nat, sa, p + str(" "), own, e.cut_x, g.st.push(nn), tv[e.c as int]));
        assert(prepend(g.acc, r) == r);
        lemma_unwind(tr, fv, frs, i, ff, sa, tv, nm, fa, own, stack, r);
    }
}

// --- What a step keeps --------------------------------------------------------------------------------

/// The suspended frames' moving facts survive a step of the reading: more atoms, the epoch and the
/// cutoff flag only moving forward (the epoch frozen after the cutoff), and the cache keeping the
/// entries of the names on the stack.
pub proof fn lemma_dyn_keep(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    t: int,
    epoch: nat,
    epoch2: nat,
    cut: bool,
    cut2: bool,
    ca: &Cache,
    ca2: &Cache,
    pre: Seq<u32>,
    w: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
)
    requires
        forall|j: int| 0 <= j < t ==> fr_dyn(tr, fv, frs, j, epoch, cut, ca, pre, stack, nm, tv),
        forall|j: int| 0 <= j < t ==> (#[trigger] frs[j]).st.push(nm[fv[j].i as int]) == stack.subrange(0, j + 1),
        t <= stack.len(),
        epoch <= epoch2,
        cut ==> cut2,
        cut ==> epoch2 == epoch,
        keeps(ca, ca2, tr, tv, stack),
        atoms(pre),
        atoms(w),
    ensures
        forall|j: int| 0 <= j < t ==> fr_dyn(tr, fv, frs, j, epoch2, cut2, ca2, pre + w, stack, nm, tv),
{
    hide(read_text);
    hide(ires);
    hide(node_name);
    assert forall|j: int| 0 <= j < t implies fr_dyn(tr, fv, frs, j, epoch2, cut2, ca2, pre + w, stack, nm, tv) by {
        assert(fr_dyn(tr, fv, frs, j, epoch, cut, ca, pre, stack, nm, tv));
        let s1 = frs[j].st.push(nm[fv[j].i as int]);
        assert(s1 == stack.subrange(0, j + 1));
        assert forall|n: Seq<u32>| #[trigger] s1.contains(n) implies stack.contains(n) by {
            let z = choose|z: int| 0 <= z < s1.len() && s1[z] == n;
            assert(stack[z] == n);
        }
        crate::bindcache::lemma_keeps_trans(
            crate::bindcache::cview(&frs[j].sca),
            crate::bindcache::cview(ca),
            crate::bindcache::cview(ca2),
            tr,
            tv,
            s1,
            stack,
        );
        crate::bindcache::lemma_prefix_ires(pre, w, stack[j]);
    }
}

// --- The frames below the top ---------------------------------------------------------------------------

/// A step of the top frame that keeps its node and where it started leaves the frames below it
/// right.
pub proof fn lemma_below_same(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    fv2: Seq<Frame>,
    frs2: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    own2: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        fv2.len() == fv.len(),
        frs.len() == fv.len(),
        frs2.len() == fv.len(),
        forall|j: int| 0 <= j < fv.len() - 1 ==> fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
        forall|j: int| 0 <= j < fv.len() - 1 ==> fv2[j] == fv[j] && frs2[j] == frs[j],
        fv2[fv.len() - 1].k == fv[fv.len() - 1].k,
        frs2[fv.len() - 1].pre0 == frs[fv.len() - 1].pre0,
        frs2[fv.len() - 1].cut0 == frs[fv.len() - 1].cut0,
        fv.len() > 1 ==> own2 == own,
    ensures
        forall|j: int| 0 <= j < fv.len() - 1 ==> fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own2, stack),
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(is_hit);
    hide(after_of);
    hide(rest_of);
    hide(wfc_pes_in_internal_subset);
    hide(whole);
    hide(ref_rest);
    assert forall|j: int| 0 <= j < fv.len() - 1 implies fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own2, stack) by {
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        assert(fv2[j] == fv[j] && frs2[j] == frs[j]);
        if j + 1 < fv.len() - 1 {
            assert(fv2[j + 1] == fv[j + 1] && frs2[j + 1] == frs[j + 1]);
        }
    }
}

/// Changing the top frame's position changes the frames' part of the cost by `900` per character.
pub proof fn lemma_bsum_top(tr: &Tree, tv: Seq<Seq<u32>>, fv: Seq<Frame>, e2: Frame)
    requires
        fv.len() >= 1,
        e2.k == fv[fv.len() - 1].k,
    ensures
        bsum(tr, tv, fv.update(fv.len() - 1, e2)) == bsum(tr, tv, fv) - 900 * crate::dtree::pos(
            itm(tr, e2.k as int),
            fv[fv.len() - 1].q as int,
            tv[e2.k as int].len() as int,
        ) + 900 * crate::dtree::pos(itm(tr, e2.k as int), e2.q as int, tv[e2.k as int].len() as int),
        nsum(tv, fv.update(fv.len() - 1, e2)) == nsum(tv, fv),
{
    let f2 = fv.update(fv.len() - 1, e2);
    assert(f2.drop_last() =~= fv.drop_last());
    assert(f2.last() == e2);
    assert(fv.last() == fv[fv.len() - 1]);
}

// --- The cost -----------------------------------------------------------------------------------------

/// The frames' part of the cost is within the root's weight and the weights of the frames above it.
pub proof fn lemma_bsum_le(tr: &Tree, tv: Seq<Seq<u32>>, fv: Seq<Frame>)
    requires
        fv.len() >= 1,
        forall|j: int| 0 <= j < fv.len() ==> (#[trigger] fv[j]).k < tv.len() && 0 <= crate::dtree::pos(
            itm(tr, fv[j].k as int),
            fv[j].q as int,
            tv[fv[j].k as int].len() as int,
        ) <= tv[fv[j].k as int].len(),
    ensures
        bsum(tr, tv, fv) <= 1000 * (tv[fv[0].k as int].len() + 1) + 1000 * nsum(tv, fv),
    decreases fv.len(),
{
    if fv.len() > 1 {
        let d = fv.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).k < tv.len() && 0 <= crate::dtree::pos(
            itm(tr, d[j].k as int),
            d[j].q as int,
            tv[d[j].k as int].len() as int,
        ) <= tv[d[j].k as int].len() by {
            assert(d[j] == fv[j]);
        }
        lemma_bsum_le(tr, tv, d);
        assert(d[0] == fv[0]);
        let l = fv[fv.len() - 1];
        assert(fv.last() == l);
        let pl = crate::dtree::pos(itm(tr, l.k as int), l.q as int, tv[l.k as int].len() as int);
        assert(bsum(tr, tv, fv) == bsum(tr, tv, d) + 900 * pl + 30);
        assert(nsum(tv, fv) == nsum(tv, d) + tv[l.k as int].len() + 1);
        assert(0 <= pl <= tv[l.k as int].len());
    } else {
        let l = fv[0];
        assert(fv.last() == l);
        assert(fv.drop_last().len() == 0);
        let pl = crate::dtree::pos(itm(tr, l.k as int), l.q as int, tv[l.k as int].len() as int);
        assert(bsum(tr, tv, fv) == bsum(tr, tv, fv.drop_last()) + 900 * pl + 30);
        assert(bsum(tr, tv, fv.drop_last()) == 0);
        assert(nsum(tv, fv) == 0);
        assert(0 <= pl <= tv[l.k as int].len());
    }
}

// --- The top frame's facts --------------------------------------------------------------------------

/// The facts of a top frame (one with nothing above it).
pub open spec fn top_ok(
    tr: &Tree,
    e: Frame,
    g: GF,
    j: int,
    ff: nat,
    tv: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
) -> bool {
    let k = e.k as int;
    &&& e.k < tv.len()
    &&& tr.infos@[k].ok
    &&& e.q <= itm(tr, k).len()
    &&& e.f + j == ff
    &&& j <= stack.len()
    &&& g.st == stack.subrange(0, j)
    &&& fam(rest_of(tr, tv, k, e.q as int)).subset_of(fa)
    &&& wfc_pes_in_internal_subset()(rest_of(tr, tv, k, e.q as int))
    &&& e.refs == exists|z: int| 0 <= z < e.q && #[trigger] itm(tr, k)[z].kind == Part::PERef
    &&& j == 0 ==> e.k == 0 && g.pre0 == Seq::<u32>::empty() && g.own0 == Seq::<u32>::empty() && !g.cut0
    &&& j > 0 ==> g.own0 == own
}

/// The top frame's `fr_ok` is `top_ok`.
pub proof fn lemma_fr_top(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
    ensures
        fr_ok(tr, fv, frs, fv.len() - 1, ff, sa, tv, nm, fa, own, stack) == top_ok(
            tr,
            fv[fv.len() - 1],
            frs[fv.len() - 1],
            fv.len() - 1,
            ff,
            tv,
            fa,
            own,
            stack,
        ),
{
}

/// The tables describe the state `(pre, own, stack)` of `g`.
pub open spec fn tables_ok_of(st: &St, g: GS, nm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    crate::bind::tables_ok(&st.tb, g.pre, g.own, g.stack, nm, tv)
}

/// Each suspended frame's stack, with its reference's name, is a prefix of the stack.
pub proof fn lemma_stack_prefixes(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        frs.len() == fv.len(),
        forall|j: int| 0 <= j < fv.len() ==> fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
    ensures
        forall|j: int| 0 <= j < fv.len() - 1 ==> (#[trigger] frs[j]).st.push(nm[fv[j].i as int]) == stack.subrange(0, j + 1),
{
    assert forall|j: int| 0 <= j < fv.len() - 1 implies (#[trigger] frs[j]).st.push(nm[fv[j].i as int]) == stack.subrange(0, j + 1) by {
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        assert(stack.subrange(0, j + 1) =~= stack.subrange(0, j).push(stack[j]));
    }
}

/// Changing the top frame but not its node keeps the frames' nodes.
pub proof fn lemma_kset_top(tv: Seq<Seq<u32>>, fv: Seq<Frame>, e: Frame)
    requires
        fv.len() >= 1,
        e.k == fv[fv.len() - 1].k,
    ensures
        xsum(tv, kset(fv.update(fv.len() - 1, e)), tv.len() as int) == xsum(tv, kset(fv), tv.len() as int),
{
    let fv2 = fv.update(fv.len() - 1, e);
    assert forall|c: int| 0 <= c < tv.len() implies #[trigger] kset(fv2)(c) == kset(fv)(c) by {
        if kset(fv2)(c) {
            let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == c;
            assert(fv[j].k == fv2[j].k);
        }
        if kset(fv)(c) {
            let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == c;
            assert(fv[j].k == fv2[j].k);
        }
    }
    lemma_xsum_same(tv, kset(fv2), kset(fv), tv.len() as int);
}

/// **Advancing the top frame** past its item `q`, which emitted `w` and left the state `st`, keeps
/// the machine's invariant: the step relation for the item, and the state after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_advance(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    e: Frame,
    g: GS,
    w: Seq<u32>,
    own2: Seq<u32>,
    cost2: nat,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 1,
        ({
            let t = fv.len() - 1;
            let e0 = fv[t];
            let k = e0.k as int;
            let q = e0.q as int;
            let it = itm(tr, k)[q];
            &&& e.k == e0.k
            &&& e.f == e0.f
            &&& q < itm(tr, k).len()
            &&& e.q == e0.q + 1
            &&& e.refs == (e0.refs || it.kind == Part::PERef)
            &&& crate::dtree::pos(itm(tr, k), q + 1, tv[k].len() as int) == it.end
            &&& crate::dtree::pos(itm(tr, k), q, tv[k].len() as int) == it.start
            &&& it.start < it.end
            &&& read_text(e0.f as nat, sa, g.pre, g.own, st0.cut, g.stack, rest_of(tr, tv, k, q)) == prepend(
                w,
                read_text(e0.f as nat, sa, g.pre + w, own2, st.cut, g.stack, rest_of(tr, tv, k, q + 1)),
            )
            &&& wfc_pes_in_internal_subset()(rest_of(tr, tv, k, q + 1))
            &&& fam(rest_of(tr, tv, k, q + 1)).subset_of(fam(rest_of(tr, tv, k, q)))
            &&& cost2 <= g.cost + 900 * (it.end - it.start)
        }),
        st_ok(tr, st, g.pre + w, own2, g.stack, nm, tv),
        cache_ok(tr, ca, g.pre + w, st.epoch as nat, st.cut, sa, tv, nm, fa),
        good(g.pre + w, fa),
        chain_ok(g.pre + w, g.stack, tv[e.k as int]),
        atoms(w),
        st0.epoch <= st.epoch,
        st0.cut ==> st.cut,
        st0.cut ==> st.epoch == st0.epoch,
        fv.len() > 1 ==> own2 == g.own,
        cost2 >= g.cost + 1,
    ensures
        mach_ok(tr, st, ca, fv.update(fv.len() - 1, e), advance(g, w, own2, cost2), ff, sa, tv, nm, fa),
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let e0 = fv[t];
    let k = e0.k as int;
    let q = e0.q as int;
    let gt = g.frs[t];
    let fv2 = fv.update(t, e);
    let g2 = advance(g, w, own2, cost2);
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(atoms(g.pre)) by {
        reveal(st_ok);
        crate::bindcache::lemma_tables_count(&st0.tb, g.pre, g.own, g.stack, nm, tv);
    }
    pruvo_xml_spec::interp::params::lemma_prepend(
        gt.acc,
        w,
        read_text(e0.f as nat, sa, g.pre + w, own2, st.cut, g.stack, rest_of(tr, tv, k, q + 1)),
    );
    assert(g.pre + w =~= gt.pre0 + (gt.acc + w));
    lemma_below_same(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g2.own, g.stack);
    lemma_stack_prefixes(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    lemma_dyn_keep(tr, fv, g.frs, t, st0.epoch as nat, st.epoch as nat, st0.cut, st.cut, ca, ca, g.pre, w, g.stack, nm, tv);
    assert forall|j: int| 0 <= j < t implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, g2.pre, g.stack, nm, tv) by {
        assert(fr_dyn(tr, fv, g.frs, j, st.epoch as nat, st.cut, ca, g.pre + w, g.stack, nm, tv));
        assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
        reveal(fr_dyn);
    }
    assert(top_ok(tr, e, g2.frs[t], t, ff, tv, fa, g2.own, g.stack)) by {
        reveal(top_ok);
        reveal(fam);
        assert forall|z: int| 0 <= z < e.q && #[trigger] itm(tr, k)[z].kind == Part::PERef implies (z < q || itm(tr, k)[q].kind == Part::PERef) by {}
        if itm(tr, k)[q].kind == Part::PERef {
            assert(itm(tr, k)[q].kind == Part::PERef);
        }
    }
    assert(fv2[t] == e);
    lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g2.own, g.stack);
    lemma_bsum_top(tr, tv, fv, e);
    lemma_kset_top(tv, fv, e);
    let gt2 = g2.frs[t];
    assert(whole(sa, tv, e, gt2) == whole(sa, tv, fv[t], gt)) by {
        reveal(whole);
    }
    reveal(mach_ok);
}

/// Frame `j`, above the root, is on the node named by `stack[j - 1]` (`lemma_kset_names`).
#[verifier::spinoff_prover]
pub proof fn lemma_kset_name_at(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    j: int,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        1 <= j < fv.len(),
        frs.len() == fv.len(),
        tree_ok(tr, tv, nm),
        fr_ok(tr, fv, frs, j - 1, ff, sa, tv, nm, fa, own, stack),
        fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
    ensures
        node_name(tr, tv, fv[j].k as int) == stack[j - 1],
{
    hide(read_text);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(is_hit);
    hide(whole);
    hide(ref_rest);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(st_ok);
    let e = fv[j - 1];
    let g = frs[j - 1];
    let pi = g.sst.tb.pe_int@;
    assert(fv[j].k < tv.len()) by {
        reveal(fr_ok);
    }
    assert(st_ok(tr, &g.sst, g.pre0 + g.acc, own, g.st, nm, tv) && e.c == fv[j].k && pi[e.i as int] == e.c
        && e.i < nm.len() && pi.len() == nm.len() && stack[j - 1] == nm[e.i as int]) by {
        reveal(fr_ok);
    }
    assert(crate::bind::names_ok(pi, tr, tv, nm)) by {
        reveal(st_ok);
    }
    crate::bind::lemma_tree_node(tr, tv, nm, 0);
    assert(pi[e.i as int] != crate::bind::NONE);
}

/// The frames above the root are on nodes named by the stack: frame `j` reads the replacement text
/// of `stack[j - 1]`.
pub proof fn lemma_kset_names(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        frs.len() == fv.len(),
        tree_ok(tr, tv, nm),
        forall|j: int| 0 <= j < fv.len() ==> fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
    ensures
        forall|j: int| 1 <= j < fv.len() ==> node_name(tr, tv, (#[trigger] fv[j]).k as int) == stack[j - 1],
{
    hide(fr_ok);
    assert forall|j: int| 1 <= j < fv.len() implies node_name(tr, tv, (#[trigger] fv[j]).k as int) == stack[j - 1] by {
        assert(fr_ok(tr, fv, frs, j - 1, ff, sa, tv, nm, fa, own, stack));
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        lemma_kset_name_at(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack);
    }
}

/// The frames below the top keep their facts when a frame is pushed on top of it.
pub proof fn lemma_below_push(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    fv2: Seq<Frame>,
    frs2: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nn: Seq<u32>,
)
    requires
        fv.len() >= 1,
        fv2.len() == fv.len() + 1,
        frs.len() == fv.len(),
        frs2.len() == fv2.len(),
        stack.len() == fv.len() - 1,
        forall|j: int| 0 <= j < fv.len() - 1 ==> fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
        forall|j: int| 0 <= j < fv.len() - 1 ==> fv2[j] == fv[j] && frs2[j] == frs[j],
        fv2[fv.len() - 1].k == fv[fv.len() - 1].k,
        frs2[fv.len() - 1].pre0 == frs[fv.len() - 1].pre0,
        frs2[fv.len() - 1].cut0 == frs[fv.len() - 1].cut0,
    ensures
        forall|j: int| 0 <= j < fv.len() - 1 ==> fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own, stack.push(nn)),
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(is_hit);
    hide(after_of);
    hide(rest_of);
    hide(wfc_pes_in_internal_subset);
    hide(whole);
    hide(ref_rest);
    let s2 = stack.push(nn);
    assert forall|j: int| 0 <= j < fv.len() - 1 implies fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own, s2) by {
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        assert(fv2[j] == fv[j] && frs2[j] == frs[j]);
        assert(s2.subrange(0, j) =~= stack.subrange(0, j));
        assert(s2[j] == stack[j]);
        if j + 1 < fv.len() - 1 {
            assert(fv2[j + 1] == fv[j + 1] && frs2[j + 1] == frs[j + 1]);
        }
    }
}

// --- The steps ------------------------------------------------------------------------------------------

/// The top frame with its position and emitted output moved past an item that emitted `w`; the
/// machine's state after it (`own2`, `cost2`).
pub open spec fn advance(g: GS, w: Seq<u32>, own2: Seq<u32>, cost2: nat) -> GS {
    let t = g.frs.len() - 1;
    let gt = g.frs[t];
    GS {
        frs: g.frs.update(t, GF { pre0: gt.pre0, own0: gt.own0, cut0: gt.cut0, acc: gt.acc + w, st: gt.st, sst: gt.sst, sca: gt.sca }),
        pre: g.pre + w,
        own: own2,
        stack: g.stack,
        cost: cost2,
    }
}

/// **A run of white space** at the top frame: read as `bind::lemma_step_space` says, and emitted.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn m_space(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, st, ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::S,
    ensures
        mach_ok(tr, st, ca, final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len(),
        r@.cost >= g.cost + 1,
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    proof {
        reveal(mach_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost w = crate::dtree::sub(tk, it);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(fr_ok(tr, fv, g.frs, t as int, ff, sa, tv, nm, fa, g.own, g.stack));
        lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        reveal(top_ok);
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        crate::bind::lemma_step_space(tr, st, e.f as nat, sa, g.pre, g.own, g.stack, tv, nm, k, q);
        crate::bind::lemma_fam_step(tk, itm(tr, k), q);
        crate::bind::lemma_good_item(tk, it, fa);
        assert(atoms(g.pre)) by {
            reveal(st_ok);
            crate::bindcache::lemma_tables_count(&st.tb, g.pre, g.own, g.stack, nm, tv);
        }
    }
    let ni = tr.infos[e.k].items.len();
    proof {
        assert(e.q < ni);
    }
    e.q += 1;
    frames.set(t, e);
    let ghost g2 = advance(g, w, crate::bind::own_run(g.stack, g.own, w), g.cost + 2);
    proof {
        let fv2 = frames@;
        let gt = g.frs[t as int];
        assert(fv2 == fv.update(t as int, e));
        assert(rest_of(tr, tv, k, q) == tk.subrange(it.start as int, n));
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        pruvo_xml_spec::interp::fuel::lemma_good_cat(g.pre, w, fa);
        crate::bindcache::lemma_cache_step(tr, ca, g.pre, w, st.epoch as nat, st.epoch as nat, st.cut, st.cut, sa, tv, nm, fa);
        crate::bindcache::lemma_chain_grow(g.pre, w, g.stack, tk);
        pruvo_xml_spec::interp::params::lemma_prepend(
            gt.acc,
            w,
            read_text(e.f as nat, sa, g.pre + w, g2.own, st.cut, g.stack, tk.subrange(it.end as int, n)),
        );
        assert(g.pre + w =~= gt.pre0 + (gt.acc + w));
        lemma_below_same(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g2.own, g.stack);
        assert forall|j: int| 0 <= j < t implies (#[trigger] g.frs[j]).st.push(nm[fv[j].i as int]) == g.stack.subrange(0, j + 1) by {
            assert(fr_ok(tr, fv, g.frs, j, ff, sa, tv, nm, fa, g.own, g.stack));
            reveal(fr_ok);
            assert(g.stack.subrange(0, j + 1) =~= g.stack.subrange(0, j).push(g.stack[j]));
        }
        lemma_dyn_keep(tr, fv, g.frs, t as int, st.epoch as nat, st.epoch as nat, st.cut, st.cut, ca, ca, g.pre, w, g.stack, nm, tv);
        assert forall|j: int| 0 <= j < t implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, g2.pre, g.stack, nm, tv) by {
            assert(fr_dyn(tr, fv, g.frs, j, st.epoch as nat, st.cut, ca, g.pre + w, g.stack, nm, tv));
            assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
            reveal(fr_dyn);
        }
        assert(top_ok(tr, e, g2.frs[t as int], t as int, ff, tv, fa, g2.own, g.stack)) by {
            reveal(top_ok);
            reveal(fam);
            assert forall|z: int| 0 <= z < e.q && #[trigger] itm(tr, k)[z].kind == Part::PERef implies z < q by {}
        }
        assert(fv2[t as int] == e);
        lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g2.own, g.stack);
        lemma_bsum_top(tr, tv, fv, e);
        assert(it.end > it.start);
        let gt2 = g2.frs[t as int];
        assert(g2.pre == gt2.pre0 + gt2.acc);
        assert(whole(sa, tv, e, gt2) == whole(sa, tv, fv[t as int], gt)) by {
            reveal(whole);
        }
        assert(whole(sa, tv, e, gt2) == prepend(gt2.acc, read_text(e.f as nat, sa, g2.pre, g2.own, st.cut, g.stack, rest_of(tr, tv, k, e.q as int))));
        assert(st_ok(tr, st, g2.pre, g2.own, g.stack, nm, tv));
        assert(cache_ok(tr, ca, g2.pre, st.epoch as nat, st.cut, sa, tv, nm, fa));
        assert(good(g2.pre, fa));
        assert(chain_ok(g2.pre, g.stack, tv[e.k as int]));
        assert(g2.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + bsum(tr, tv, fv2));
        assert(xsum(tv, kset(fv2), tv.len() as int) == xsum(tv, kset(fv), tv.len() as int)) by {
            assert forall|c: int| 0 <= c < tv.len() implies #[trigger] kset(fv2)(c) == kset(fv)(c) by {
                if kset(fv2)(c) {
                    let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == c;
                    assert(fv[j].k == fv2[j].k);
                }
                if kset(fv)(c) {
                    let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == c;
                    assert(fv[j].k == fv2[j].k);
                }
            }
            lemma_xsum_same(tv, kset(fv2), kset(fv), tv.len() as int);
        }
        reveal(mach_ok);
    }
    Ghost(g2)
}


/// **A declaration** at the top frame: read by `bind::step_decl`, emitted unless skipped after the
/// cutoff, and recorded in the tables.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn m_decl(
    tr: &Tree,
    st: &mut St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, old(st), ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::Decl,
    ensures
        mach_ok(tr, final(st), ca, final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len(),
        r@.cost >= g.cost + 1,
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    proof {
        reveal(mach_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost w = crate::dtree::sub(tk, it);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(fr_ok(tr, fv, g.frs, t as int, ff, sa, tv, nm, fa, g.own, g.stack));
        lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        reveal(top_ok);
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        crate::bind::lemma_fam_step(tk, itm(tr, k), q);
        crate::bind::lemma_good_item(tk, it, fa);
        assert(atoms(g.pre)) by {
            reveal(st_ok);
            crate::bindcache::lemma_tables_count(&st.tb, g.pre, g.own, g.stack, nm, tv);
        }
    }
    let ni = tr.infos[e.k].items.len();
    proof {
        assert(e.q < ni);
    }
    let ghost st0 = *st;
    let (Ghost(out), Ghost(own1), Ghost(dc)) = crate::bind::step_decl(
        tr,
        e.k,
        e.q,
        st,
        e.f,
        sa,
        t,
        Ghost(g.pre),
        Ghost(g.own),
        Ghost(g.stack),
        Ghost(tv),
        Ghost(nm),
    );
    e.q += 1;
    frames.set(t, e);
    let ghost g2 = advance(g, out, own1, g.cost + dc + 1);
    proof {
        let fv2 = frames@;
        let gt = g.frs[t as int];
        assert(fv2 == fv.update(t as int, e));
        assert(rest_of(tr, tv, k, q) == tk.subrange(it.start as int, n));
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        pruvo_xml_spec::interp::fuel::lemma_good_empty(fa);
        if out.len() > 0 {
            assert(out == w);
        }
        pruvo_xml_spec::interp::fuel::lemma_good_cat(g.pre, out, fa);
        crate::bindcache::lemma_cache_step(tr, ca, g.pre, out, st0.epoch as nat, st.epoch as nat, st0.cut, st.cut, sa, tv, nm, fa);
        crate::bindcache::lemma_chain_grow(g.pre, out, g.stack, tk);
        pruvo_xml_spec::interp::params::lemma_prepend(
            gt.acc,
            out,
            read_text(e.f as nat, sa, g.pre + out, g2.own, st.cut, g.stack, tk.subrange(it.end as int, n)),
        );
        assert(g.pre + out =~= gt.pre0 + (gt.acc + out));
        lemma_below_same(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g2.own, g.stack);
        assert forall|j: int| 0 <= j < t implies (#[trigger] g.frs[j]).st.push(nm[fv[j].i as int]) == g.stack.subrange(0, j + 1) by {
            assert(fr_ok(tr, fv, g.frs, j, ff, sa, tv, nm, fa, g.own, g.stack));
            reveal(fr_ok);
            assert(g.stack.subrange(0, j + 1) =~= g.stack.subrange(0, j).push(g.stack[j]));
        }
        lemma_dyn_keep(tr, fv, g.frs, t as int, st0.epoch as nat, st.epoch as nat, st0.cut, st.cut, ca, ca, g.pre, out, g.stack, nm, tv);
        assert forall|j: int| 0 <= j < t implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, g2.pre, g.stack, nm, tv) by {
            assert(fr_dyn(tr, fv, g.frs, j, st.epoch as nat, st.cut, ca, g.pre + out, g.stack, nm, tv));
            assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
            reveal(fr_dyn);
        }
        assert(top_ok(tr, e, g2.frs[t as int], t as int, ff, tv, fa, g2.own, g.stack)) by {
            reveal(top_ok);
            reveal(fam);
            assert forall|z: int| 0 <= z < e.q && #[trigger] itm(tr, k)[z].kind == Part::PERef implies z < q by {}
        }
        assert(fv2[t as int] == e);
        lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g2.own, g.stack);
        lemma_bsum_top(tr, tv, fv, e);
        assert(it.end > it.start);
        assert(dc + 1 <= 900 * (it.end - it.start));
        let gt2 = g2.frs[t as int];
        assert(g2.pre == gt2.pre0 + gt2.acc);
        assert(whole(sa, tv, e, gt2) == whole(sa, tv, fv[t as int], gt)) by {
            reveal(whole);
        }
        assert(whole(sa, tv, e, gt2) == prepend(gt2.acc, read_text(e.f as nat, sa, g2.pre, g2.own, st.cut, g.stack, rest_of(tr, tv, k, e.q as int))));
        assert(st_ok(tr, st, g2.pre, g2.own, g.stack, nm, tv));
        assert(cache_ok(tr, ca, g2.pre, st.epoch as nat, st.cut, sa, tv, nm, fa));
        assert(good(g2.pre, fa));
        assert(chain_ok(g2.pre, g.stack, tv[e.k as int]));
        assert(g2.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + bsum(tr, tv, fv2));
        assert(xsum(tv, kset(fv2), tv.len() as int) == xsum(tv, kset(fv), tv.len() as int)) by {
            assert forall|c: int| 0 <= c < tv.len() implies #[trigger] kset(fv2)(c) == kset(fv)(c) by {
                if kset(fv2)(c) {
                    let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == c;
                    assert(fv[j].k == fv2[j].k);
                }
                if kset(fv)(c) {
                    let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == c;
                    assert(fv[j].k == fv2[j].k);
                }
            }
            lemma_xsum_same(tv, kset(fv2), kset(fv), tv.len() as int);
        }
        reveal(mach_ok);
    }
    Ghost(g2)
}


/// What a reference step leads to: go on, stop with a failure, or read the reference's
/// replacement text (name number `i`, node `c`), from the cache or in a new frame.
pub enum MR {
    Go,
    Stop(RdX),
    Hit { i: usize, c: usize },
    Push { i: usize, c: usize },
}

/// The spec's outcome of a failure or of running out of fuel.
pub open spec fn rd_of(x: RdX) -> Read {
    match x {
        RdX::Fail(r) => Read::Fail(r),
        _ => Read::Fuel,
    }
}

/// The reference that is the top frame's next item, name number `i` bound to node `c`, passed the
/// checks of `params::read_item`: its replacement text is to be read.
pub open spec fn ready(tr: &Tree, st: &St, fv: Seq<Frame>, g: GS, i: usize, c: usize, sa: bool, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>) -> bool {
    let t = fv.len() - 1;
    let e = fv[t];
    let k = e.k as int;
    &&& e.q < itm(tr, k).len()
    &&& itm(tr, k)[e.q as int].kind == Part::PERef
    &&& tr.ids@[k]@[e.q as int] == Some(i)
    &&& i < nm.len()
    &&& st.tb.pe_int@.len() == nm.len()
    &&& st.tb.pe_int@[i as int] == c
    &&& c < tv.len()
    &&& e.f > 0
    &&& !g.stack.contains(nm[i as int])
    &&& tr.infos@[c as int].ok
}

/// **A reference to a name not bound to an internal entity**, the top frame's next item: not read
/// (§5.1); it sets the cutoff without `standalone='yes'`.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn m_unbound(
    tr: &Tree,
    st: &mut St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    i: usize,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, old(st), ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::PERef,
        tr.ids@[old(frames)@.last().k as int]@[old(frames)@.last().q as int] == Some(i),
        i < nm.len(),
        old(st).tb.pe_int@.len() == nm.len(),
        old(st).tb.pe_int@[i as int] == crate::bind::NONE,
    ensures
        mach_ok(tr, final(st), ca, final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len(),
        r@.cost >= g.cost + 1,
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    proof {
        reveal(mach_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost d = crate::dtree::sub(tk, it);
    let ghost gt = g.frs[t as int];
    let ghost u = tk.subrange(it.start as int, n);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(g.frs.last() == gt);
        lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        reveal(top_ok);
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        crate::bind::lemma_tree_id(tr, tv, nm, k, q);
        assert(rest_of(tr, tv, k, q) == u);
        assert(u.subrange(0, it.end - it.start) =~= d);
        assert(u.subrange(it.end - it.start, u.len() as int) =~= tk.subrange(it.end as int, n));
        assert(pruvo_xml_spec::references::p_pe_reference()(d)) by {
            reveal(crate::dtree::info_ok);
        }
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        crate::bind::lemma_read_peref(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, u, it.end - it.start);
        assert(tables_ok_of(st, g, nm, tv)) by {
            reveal(st_ok);
        }
    }
    let ghost nn = nm[i as int];
    proof {
        assert(crate::peids::pe_name_of(tk, it) == Some(nn));
        assert(nn == d.subrange(1, d.len() - 1));
        crate::bind::lemma_ref_cases(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, d, nn);
        crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    }
    let ghost st0 = *st;
    st.cut = st.cut || !sa;
    let ni = tr.infos[e.k].items.len();
    proof {
        assert(e.q < ni);
    }
    e.q += 1;
    e.refs = true;
    frames.set(t, e);
    let ghost w = Seq::<u32>::empty();
    let ghost g2 = advance(g, w, g.own, g.cost + 3);
    proof {
        let fv2 = frames@;
        assert(fv2 == fv.update(t as int, e));
        assert(g.pre + w =~= g.pre);
        assert(gt.acc + w =~= gt.acc);
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        crate::bind::lemma_fam_step(tk, itm(tr, k), q);
        pruvo_xml_spec::interp::bind::lemma_atoms_empty();
        crate::bindcache::lemma_cache_step(tr, ca, g.pre, w, st0.epoch as nat, st.epoch as nat, st0.cut, st.cut, sa, tv, nm, fa);
        pruvo_xml_spec::interp::params::lemma_prepend(
            gt.acc,
            w,
            read_text(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, tk.subrange(it.end as int, n)),
        );
        lemma_below_same(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g2.own, g.stack);
        lemma_stack_prefixes(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        lemma_dyn_keep(tr, fv, g.frs, t as int, st0.epoch as nat, st.epoch as nat, st0.cut, st.cut, ca, ca, g.pre, w, g.stack, nm, tv);
        assert forall|j: int| 0 <= j < t implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, g2.pre, g.stack, nm, tv) by {
            assert(fr_dyn(tr, fv, g.frs, j, st.epoch as nat, st.cut, ca, g.pre + w, g.stack, nm, tv));
            assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
            reveal(fr_dyn);
        }
        assert(top_ok(tr, e, g2.frs[t as int], t as int, ff, tv, fa, g2.own, g.stack)) by {
            reveal(top_ok);
            reveal(fam);
            assert(itm(tr, k)[q].kind == Part::PERef);
        }
        assert(fv2[t as int] == e);
        lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g2.own, g.stack);
        lemma_bsum_top(tr, tv, fv, e);
        assert(it.end > it.start);
        lemma_kset_top(tv, fv, e);
        let gt2 = g2.frs[t as int];
        assert(whole(sa, tv, e, gt2) == whole(sa, tv, fv[t as int], gt)) by {
            reveal(whole);
        }
        assert(st_ok(tr, st, g2.pre, g2.own, g.stack, nm, tv)) by {
            reveal(st_ok);
        }
        reveal(mach_ok);
    }
    Ghost(g2)
}

/// **A cache hit**: the top frame's next item is a reference (name number `i`, node `c`) whose
/// replacement text's entry can be used (`bind::lemma_hit`): its output between two spaces is
/// emitted, and the cutoff flag is the entry's.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn m_hit(
    tr: &Tree,
    st: &mut St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    i: usize,
    c: usize,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, old(st), ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::PERef,
        ready(tr, old(st), old(frames)@, g, i, c, sa, tv, nm),
        is_hit(ca, c as int, old(st)),
    ensures
        mach_ok(tr, final(st), ca, final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len(),
        r@.cost >= g.cost + 1,
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    proof {
        reveal(mach_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost d = crate::dtree::sub(tk, it);
    let ghost gt = g.frs[t as int];
    let ghost u = tk.subrange(it.start as int, n);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(g.frs.last() == gt);
        lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        reveal(top_ok);
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        crate::bind::lemma_tree_id(tr, tv, nm, k, q);
        assert(rest_of(tr, tv, k, q) == u);
        assert(u.subrange(0, it.end - it.start) =~= d);
        assert(u.subrange(it.end - it.start, u.len() as int) =~= tk.subrange(it.end as int, n));
        assert(pruvo_xml_spec::references::p_pe_reference()(d)) by {
            reveal(crate::dtree::info_ok);
        }
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        crate::bind::lemma_read_peref(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, u, it.end - it.start);
        assert(tables_ok_of(st, g, nm, tv)) by {
            reveal(st_ok);
        }
    }
    let ghost nn = nm[i as int];
    proof {
        assert(crate::peids::pe_name_of(tk, it) == Some(nn));
        assert(nn == d.subrange(1, d.len() - 1));
        crate::bind::lemma_ref_cases(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, d, nn);
        crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, i as int);
        crate::bind::lemma_tree_node(tr, tv, nm, c as int);
        crate::bind::lemma_node_ends(tr, tv, nm, c as int);
        crate::bind::lemma_hit(tr, st, ca, k, q, i as int, c as int, e.f as nat, sa, g.pre, g.own, g.stack, tv, nm, fa);
        crate::bindcache::lemma_cache_at(tr, ca, c as int, g.pre, st.epoch as nat, st.cut, sa, tv, nm, fa);
    }
    let ghost st0 = *st;
    let ghost o = ca.recs@[c as int].1;
    let ghost w = str(" ") + o + str(" ");
    st.cut = ca.ent[c].cut1;
    let ni = tr.infos[e.k].items.len();
    proof {
        assert(e.q < ni);
    }
    e.q += 1;
    e.refs = true;
    frames.set(t, e);
    let ghost g2 = advance(g, w, g.own, g.cost + 4);
    proof {
        reveal_strlit(" ");
        assert(read_text((e.f - 1) as nat, sa, g.pre + str(" "), g.own, st0.cut, g.stack.push(nn), tv[c as int]) == Read::Ok(o, st.cut));
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        crate::bind::lemma_fam_step(tk, itm(tr, k), q);
        assert(it.end - it.start >= 3) by {
            pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        }
        assert(st_ok(tr, st, g.pre + w, g.own, g.stack, nm, tv)) by {
            reveal(st_ok);
        }
        lemma_advance(tr, &st0, st, ca, fv, e, g, w, g.own, g.cost + 4, ff, sa, tv, nm, fa);
        assert(frames@ == fv.update(t as int, e));
    }
    Ghost(g2)
}

/// **A reference** at the top frame, as `params::read_item` reads it: a name not bound to an
/// internal entity, which is not read (and sets the cutoff without `standalone='yes'`); fuel; WFC
/// No Recursion; WFC PE Between Declarations. A reference that passes them is `Ready`.
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn m_ref(
    tr: &Tree,
    st: &mut St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: (MR, Ghost<GS>))
    requires
        mach_ok(tr, old(st), ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::PERef,
    ensures
        r.0 is Go ==> mach_ok(tr, final(st), ca, final(frames)@, r.1@, ff, sa, tv, nm, fa) && final(frames)@.len() == old(frames)@.len()
            && r.1@.cost >= g.cost + 1,
        r.0 matches MR::Stop(x) ==> !(x is Ok) && final(frames)@ == old(frames)@ && *final(st) == *old(st) && whole(
            sa,
            tv,
            old(frames)@.last(),
            g.frs.last(),
        ) == rd_of(x),
        r.0 matches MR::Hit { i, c } ==> *final(st) == *old(st) && final(frames)@ == old(frames)@ && ready(
            tr,
            old(st),
            old(frames)@,
            g,
            i,
            c,
            sa,
            tv,
            nm,
        ) && is_hit(ca, c as int, old(st)),
        r.0 matches MR::Push { i, c } ==> *final(st) == *old(st) && final(frames)@ == old(frames)@ && ready(
            tr,
            old(st),
            old(frames)@,
            g,
            i,
            c,
            sa,
            tv,
            nm,
        ) && !is_hit(ca, c as int, old(st)),
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    proof {
        reveal(mach_ok);
    }
    let t = frames.len() - 1;
    let e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost d = crate::dtree::sub(tk, it);
    let ghost gt = g.frs[t as int];
    let ghost u = tk.subrange(it.start as int, n);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(g.frs.last() == gt);
        lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
        reveal(top_ok);
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        crate::bind::lemma_tree_id(tr, tv, nm, k, q);
        assert(rest_of(tr, tv, k, q) == u);
        assert(u.subrange(0, it.end - it.start) =~= d);
        assert(u.subrange(it.end - it.start, u.len() as int) =~= tk.subrange(it.end as int, n));
        assert(pruvo_xml_spec::references::p_pe_reference()(d)) by {
            reveal(crate::dtree::info_ok);
        }
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        crate::bind::lemma_read_peref(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, u, it.end - it.start);
        assert(tables_ok_of(st, g, nm, tv)) by {
            reveal(st_ok);
        }
    }
    let i = match tr.ids[e.k][e.q] {
        Some(i) => i,
        None => {
            proof {
                assert(crate::peids::pe_name_of(tk, it) is Some);
            }
            return (MR::Stop(RdX::Fuel), Ghost(g));
        },
    };
    let ghost nn = nm[i as int];
    proof {
        assert(crate::peids::pe_name_of(tk, it) == Some(nn));
        assert(nn == d.subrange(1, d.len() - 1));
        crate::bind::lemma_ref_cases(e.f as nat, sa, g.pre, g.own, st.cut, g.stack, d, nn);
        crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    }
    let c = st.tb.pe_int[i];
    if c == crate::bind::NONE {
        let Ghost(g2) = m_unbound(tr, st, ca, frames, i, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
        return (MR::Go, Ghost(g2));
    }
    if e.f == 0 {
        proof {
            pruvo_xml_spec::interp::params::lemma_prepend(gt.acc, Seq::empty(), Read::Fuel);
        }
        return (MR::Stop(RdX::Fuel), Ghost(g));
    }
    if st.tb.on_st[i] {
        proof {
            pruvo_xml_spec::interp::params::lemma_prepend(gt.acc, Seq::empty(), Read::Fail(pruvo_xml_spec::rules::Rule::WfcNoRecursion));
        }
        return (MR::Stop(RdX::Fail(pruvo_xml_spec::rules::Rule::WfcNoRecursion)), Ghost(g));
    }
    proof {
        crate::bind::lemma_tree_node(tr, tv, nm, c as int);
    }
    if !tr.infos[c].ok {
        proof {
            reveal(crate::dtree::info_ok);
            pruvo_xml_spec::interp::params::lemma_prepend(gt.acc, Seq::empty(), Read::Fail(pruvo_xml_spec::params::pe_text_rule(tv[c as int])));
        }
        return (MR::Stop(RdX::Fail(crate::dtree::text_rule(&tr.infos[c], Ghost(tv[c as int]), Ghost(tv)))), Ghost(g));
    }
    proof {
        crate::bindcache::lemma_cache_at(tr, ca, c as int, g.pre, st.epoch as nat, st.cut, sa, tv, nm, fa);
    }
    if ca.ent[c].has && ca.ent[c].cut0 == st.cut && (ca.ent[c].strict || ca.ent[c].epoch0 == st.epoch) {
        (MR::Hit { i, c }, Ghost(g))
    } else {
        (MR::Push { i, c }, Ghost(g))
    }
}


/// The frame a reference's replacement text is read in.
pub open spec fn child_of(p: Frame, c: usize) -> Frame {
    Frame { k: c, q: 0, f: (p.f - 1) as usize, refs: false, i: 0, c: 0, cut_x: false, epoch_x: 0 }
}

/// The machine's ghost state after a push: the top frame keeps the state before the reference
/// (`st0`, `ca0`), the name `nn` goes on the stack, and a frame starts after a space.
pub open spec fn push_gs(g: GS, st0: St, ca0: Cache, nn: Seq<u32>) -> GS {
    let t = g.frs.len() - 1;
    let gt = g.frs[t];
    GS {
        frs: g.frs.update(t, GF { pre0: gt.pre0, own0: gt.own0, cut0: gt.cut0, acc: gt.acc, st: gt.st, sst: st0, sca: ca0 }).push(
            GF { pre0: g.pre + str(" "), own0: g.own, cut0: st0.cut, acc: Seq::empty(), st: g.stack.push(nn), sst: st0, sca: ca0 },
        ),
        pre: g.pre + str(" "),
        own: g.own,
        stack: g.stack.push(nn),
        cost: g.cost + 4,
    }
}

/// **The suspended frame after a push**: the top frame's facts, its reference, and the snapshot
/// from just before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
pub proof fn lemma_push_parent(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    i: usize,
    c: usize,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 1,
        ready(tr, st0, fv, g, i, c, sa, tv, nm),
        !is_hit(ca, c as int, st0),
        ({
            let t = fv.len() - 1;
            let p = Frame { k: fv[t].k, q: fv[t].q, f: fv[t].f, refs: fv[t].refs, i: i, c: c, cut_x: st0.cut, epoch_x: st0.epoch };
            fv2 == fv.update(t, p).push(child_of(p, c))
        }),
        st.tb.pe_int@ == st0.tb.pe_int@,
        st.tb.pe_dec@ == st0.tb.pe_dec@,
        st.tb.own_dec@ == st0.tb.own_dec@,
        st.tb.on_st@ == st0.tb.on_st@.update(i as int, true),
        st.epoch == st0.epoch,
        st.cut == st0.cut,
        st.ge == st0.ge,
    ensures
        ({
            let t = fv.len() - 1;
            let g2 = push_gs(g, *st0, *ca, nm[i as int]);
            fr_ok(tr, fv2, g2.frs, t, ff, sa, tv, nm, fa, g.own, g.stack.push(nm[i as int]))
        }),
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let p0 = fv[t];
    let p = Frame { k: p0.k, q: p0.q, f: p0.f, refs: p0.refs, i: i, c: c, cut_x: st0.cut, epoch_x: st0.epoch };
    let ch = child_of(p, c);
    let k = p.k as int;
    let q = p.q as int;
    let tk = tv[k];
    let n = tk.len() as int;
    let it = itm(tr, k)[q];
    let d = crate::dtree::sub(tk, it);
    let gt = g.frs[t];
    let u = tk.subrange(it.start as int, n);
    let nn = nm[i as int];
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    assert(fv.last() == fv[t as int]);
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    reveal(top_ok);
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_item(tr, tv, nm, k, q);
    crate::bind::lemma_tree_id(tr, tv, nm, k, q);
    assert(rest_of(tr, tv, k, q) == u);
    assert(u.subrange(0, it.end - it.start) =~= d);
    assert(u.subrange(it.end - it.start, u.len() as int) =~= tk.subrange(it.end as int, n));
    assert(pruvo_xml_spec::references::p_pe_reference()(d)) by {
    reveal(crate::dtree::info_ok);
    }
    pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
    crate::bind::lemma_read_peref(p.f as nat, sa, g.pre, g.own, st0.cut, g.stack, u, it.end - it.start);
    assert(tables_ok_of(st0, g, nm, tv)) by {
    reveal(st_ok);
    }
    assert(crate::peids::pe_name_of(tk, it) == Some(nn));
    assert(nn == d.subrange(1, d.len() - 1));
    crate::bind::lemma_ref_cases(p.f as nat, sa, g.pre, g.own, st0.cut, g.stack, d, nn);
    crate::bind::lemma_tables_at(&st0.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    crate::bind::lemma_tree_node(tr, tv, nm, c as int);
    crate::bind::lemma_node_ends(tr, tv, nm, c as int);
    assert(tv[c as int].subrange(0, tv[c as int].len() as int) =~= tv[c as int]);
    assert(rest_of(tr, tv, c as int, 0) == tv[c as int]);
    assert(ref_rest(p.f as nat, sa, g.pre, g.own, st0.cut, g.stack, nn, tv[c as int], after_of(tr, tv, k, q)) == read_text(
    p.f as nat,
    sa,
    g.pre,
    g.own,
    st0.cut,
    g.stack,
    u,
    )) by {
    reveal(ref_rest);
    }
    crate::bind::lemma_push_ok(g.pre, g.stack, nn, tv[c as int], fa);
    crate::bind::lemma_after_spaces(g.pre, sp, nn);
    assert(good(g.pre, fa) && stack_ok(g.stack, fa) && closed(fa));
    crate::bind::lemma_ref_refers(tr, tv, nm, k, q, nn);

    let g2 = push_gs(g, *st0, *ca, nn);
    let fv1 = fv.update(t, p);
    let gp = g2.frs[t];
    let gc = g2.frs[t + 1];
    let s2 = g.stack.push(nn);
    let pre2 = g.pre + sp;
    assert(g2.frs.len() == fv2.len());
    assert(fv2[t] == p && fv2[t + 1] == ch);
    assert(g.stack.subrange(0, t) =~= g.stack);
    assert(s2.subrange(0, t + 1) =~= s2);
    // The suspended frame.
    assert(gt.st == g.stack) by {
        reveal(top_ok);
    }
    assert(gp.st == g.stack);
    assert(gp.pre0 + gp.acc == g.pre);
    assert(whole(sa, tv, p, gp) == whole(sa, tv, p0, gt)) by {
        reveal(whole);
    }
    assert(whole(sa, tv, p, gp) == prepend(gp.acc, read_text(p.f as nat, sa, g.pre, g.own, p.cut_x, g.stack, rest_of(tr, tv, k, q))));
    assert(read_text(p.f as nat, sa, g.pre, g.own, p.cut_x, g.stack, rest_of(tr, tv, k, q)) == ref_rest(
        p.f as nat,
        sa,
        g.pre,
        g.own,
        p.cut_x,
        g.stack,
        nn,
        tv[p.c as int],
        after_of(tr, tv, k, q),
    ));
    assert(wfc_pes_in_internal_subset()(after_of(tr, tv, k, q)));
    assert(st_ok(tr, &gp.sst, g.pre, g.own, gp.st, nm, tv));
    assert(cache_ok(tr, &gp.sca, g.pre, gp.sst.epoch as nat, gp.sst.cut, sa, tv, nm, fa));
    assert(rbound(&gp.sca, tr, sa, tv));
    assert(!is_hit(&gp.sca, p.c as int, &gp.sst));
    assert(good(g.pre, fa) && stack_ok(gp.st, fa));
    assert(2 * fa.len() + 1 < p.f + gp.st.len());
    assert(g2.frs[t + 1].pre0 == g.pre + str(" "));
    assert(fv2[t + 1].k == p.c);
    assert(s2[t] == nm[p.i as int]);
    assert(top_ok(tr, p, gp, t, ff, tv, fa, g.own, s2)) by {
        reveal(top_ok);
        assert(s2.subrange(0, t) =~= g.stack);
    }
    assert(fr_ok(tr, fv2, g2.frs, t, ff, sa, tv, nm, fa, g.own, s2)) by {
        reveal(fr_ok);
        reveal(top_ok);
    }
}

/// Pushing a frame for node `c` adds `c` to the nodes of the stack.
#[verifier::spinoff_prover]
proof fn lemma_kset_push(tv: Seq<Seq<u32>>, fv: Seq<Frame>, fv2: Seq<Frame>, c: usize)
    requires
        fv.len() >= 1,
        fv2.len() == fv.len() + 1,
        forall|j: int| 0 <= j < fv.len() ==> (#[trigger] fv2[j]).k == fv[j].k,
        fv2.last().k == c,
    ensures
        xsum(tv, kset(fv2), tv.len() as int) == xsum(tv, with(kset(fv), c as int), tv.len() as int),
{
    assert(fv2[fv.len() as int].k == c);
    assert forall|x: int| 0 <= x < tv.len() implies #[trigger] kset(fv2)(x) == with(kset(fv), c as int)(x) by {
        if kset(fv2)(x) {
            let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == x;
            if j < fv.len() {
                assert(fv2[j].k == fv[j].k);
            }
        }
        if kset(fv)(x) {
            let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == x;
            assert(fv2[j].k == fv[j].k);
        }
    }
    lemma_xsum_same(tv, kset(fv2), with(kset(fv), c as int), tv.len() as int);
}

/// **The state after a push** is right.
#[verifier::spinoff_prover]
#[verifier::rlimit(800)]
pub proof fn lemma_push_done(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    i: usize,
    c: usize,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 1,
        ready(tr, st0, fv, g, i, c, sa, tv, nm),
        !is_hit(ca, c as int, st0),
        ({
            let t = fv.len() - 1;
            let p = Frame { k: fv[t].k, q: fv[t].q, f: fv[t].f, refs: fv[t].refs, i: i, c: c, cut_x: st0.cut, epoch_x: st0.epoch };
            fv2 == fv.update(t, p).push(child_of(p, c))
        }),
        st.tb.pe_int@ == st0.tb.pe_int@,
        st.tb.pe_dec@ == st0.tb.pe_dec@,
        st.tb.own_dec@ == st0.tb.own_dec@,
        st.tb.on_st@ == st0.tb.on_st@.update(i as int, true),
        st.epoch == st0.epoch,
        st.cut == st0.cut,
        st.ge == st0.ge,
    ensures
        mach_ok(tr, st, ca, fv2, push_gs(g, *st0, *ca, nm[i as int]), ff, sa, tv, nm, fa),
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let p0 = fv[t];
    let p = Frame { k: p0.k, q: p0.q, f: p0.f, refs: p0.refs, i: i, c: c, cut_x: st0.cut, epoch_x: st0.epoch };
    let ch = child_of(p, c);
    let k = p.k as int;
    let q = p.q as int;
    let tk = tv[k];
    let n = tk.len() as int;
    let it = itm(tr, k)[q];
    let d = crate::dtree::sub(tk, it);
    let gt = g.frs[t];
    let u = tk.subrange(it.start as int, n);
    let nn = nm[i as int];
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    assert(fv.last() == fv[t as int]);
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    reveal(top_ok);
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_item(tr, tv, nm, k, q);
    crate::bind::lemma_tree_id(tr, tv, nm, k, q);
    assert(rest_of(tr, tv, k, q) == u);
    assert(pruvo_xml_spec::references::p_pe_reference()(d)) by {
    reveal(crate::dtree::info_ok);
    }
    pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
    assert(tables_ok_of(st0, g, nm, tv)) by {
    reveal(st_ok);
    }
    assert(crate::peids::pe_name_of(tk, it) == Some(nn));
    assert(nn == d.subrange(1, d.len() - 1));
    crate::bind::lemma_tables_at(&st0.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    crate::bind::lemma_tree_node(tr, tv, nm, c as int);
    crate::bind::lemma_node_ends(tr, tv, nm, c as int);
    assert(tv[c as int].subrange(0, tv[c as int].len() as int) =~= tv[c as int]);
    assert(rest_of(tr, tv, c as int, 0) == tv[c as int]);
    crate::bind::lemma_push_ok(g.pre, g.stack, nn, tv[c as int], fa);
    crate::bind::lemma_after_spaces(g.pre, sp, nn);
    assert(good(g.pre, fa) && stack_ok(g.stack, fa) && closed(fa));
    crate::bind::lemma_ref_refers(tr, tv, nm, k, q, nn);

    let g2 = push_gs(g, *st0, *ca, nn);
    let fv1 = fv.update(t, p);
    let gp = g2.frs[t];
    let gc = g2.frs[t + 1];
    let s2 = g.stack.push(nn);
    let pre2 = g.pre + sp;
    assert(g2.frs.len() == fv2.len());
    assert(fv2[t] == p && fv2[t + 1] == ch);
    assert(g.stack.subrange(0, t) =~= g.stack);
    assert(s2.subrange(0, t + 1) =~= s2);
    // The frames below.
    lemma_below_push(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g.stack, nn);
    // The suspended frame.
    lemma_push_parent(tr, st0, st, ca, fv, fv2, g, i, c, ff, sa, tv, nm, fa);
    // The new top frame.
    assert(top_ok(tr, ch, gc, t + 1, ff, tv, fa, g.own, s2)) by {
        reveal(top_ok);
        assert(ch.f + t + 1 == ff);
    }
    lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, s2);
    // The moving facts.
    lemma_stack_prefixes(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(atoms(g.pre)) by {
        reveal(st_ok);
        crate::bindcache::lemma_tables_count(&st0.tb, g.pre, g.own, g.stack, nm, tv);
    }
    crate::bind::lemma_after_spaces(g.pre, sp, Seq::empty());
    lemma_dyn_keep(tr, fv, g.frs, t, st0.epoch as nat, st0.epoch as nat, st0.cut, st0.cut, ca, ca, g.pre, sp, g.stack, nm, tv);
    assert forall|j: int| 0 <= j < t + 1 implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, pre2, s2, nm, tv) by {
        reveal(fr_dyn);
        if j < t {
            assert(fr_dyn(tr, fv, g.frs, j, st0.epoch as nat, st0.cut, ca, pre2, g.stack, nm, tv));
            assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
            assert(s2[j] == g.stack[j]);
        } else {
            assert(s2[t] == nn);
        }
    }
    // The top frame's reading.
    pruvo_xml_spec::interp::params::lemma_prepend(
        Seq::empty(),
        Seq::empty(),
        read_text(ch.f as nat, sa, pre2, g.own, st.cut, s2, tv[c as int]),
    );
    assert(pre2 =~= gc.pre0 + gc.acc);
    assert(whole(sa, tv, ch, gc) == read_text(ch.f as nat, sa, pre2, g.own, st.cut, s2, tv[c as int])) by {
        reveal(whole);
    }
    // The state.
    assert(st_ok(tr, st, pre2, g.own, s2, nm, tv)) by {
        reveal(st_ok);
        crate::bind::lemma_tables_spaces(&st0.tb, g.pre, g.own, g.stack, nm, tv, sp);
        crate::bind::lemma_tables_stack(st0.tb.pe_int@, st0.tb.pe_dec@, st0.tb.own_dec@, st0.tb.on_st@, pre2, g.own, g.stack, nm, tv, i as int);
        crate::getab::lemma_spaces(sp);
        crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, g.pre, sp, tv);
    }
    crate::bindcache::lemma_cache_step(tr, ca, g.pre, sp, st0.epoch as nat, st0.epoch as nat, st0.cut, st0.cut, sa, tv, nm, fa);
    pruvo_xml_spec::interp::fuel::lemma_good_space(fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(g.pre, sp, fa);
    crate::bindcache::lemma_chain_grow(g.pre, sp, g.stack, tk);
    crate::bindcache::lemma_chain_include(pre2, g.stack, tk, nn, tv[c as int]);
    // The cost.
    lemma_bsum_top(tr, tv, fv, p);
    assert(fv2.drop_last() == fv1);
    assert(fv2.last() == ch);
    assert(crate::dtree::pos(itm(tr, c as int), 0, tv[c as int].len() as int) == 0);
    assert(bsum(tr, tv, fv2) == bsum(tr, tv, fv1) + 30);
    assert(nsum(tv, fv2) == nsum(tv, fv1) + tv[c as int].len() + 1);
    lemma_kset_names(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(node_name(tr, tv, c as int) == nn) by {
        reveal(st_ok);
    }
    assert(!kset(fv)(c as int)) by {
        if kset(fv)(c as int) {
            let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == c as int;
            assert(g.stack[j - 1] == nn);
        }
    }
    lemma_xsum_insert(tv, kset(fv), c as int, tv.len() as int);
    lemma_kset_push(tv, fv, fv2, c);
    reveal(mach_ok);
}

/// **A push**: the top frame's reference (name number `i`, node `c`) is ready and not in the
/// cache. The top frame keeps the state before it, the name goes on the stack, and a frame for the
/// replacement text starts after a space.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
pub(crate) fn m_push(
    tr: &Tree,
    st: &mut St,
    ca: &Cache,
    frames: &mut Vec<Frame>,
    i: usize,
    c: usize,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, old(st), ca, old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 1,
        ready(tr, old(st), old(frames)@, g, i, c, sa, tv, nm),
        !is_hit(ca, c as int, old(st)),
    ensures
        mach_ok(tr, final(st), ca, final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len() + 1,
        r@.cost >= g.cost + 1,
{
    proof {
        reveal(mach_ok);
        assert(tables_ok_of(st, g, nm, tv)) by {
            reveal(st_ok);
        }
        crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    }
    let t = frames.len() - 1;
    let mut p = frames[t];
    let ghost fv = frames@;
    let ghost st0 = *st;
    st.tb.on_st.set(i, true);
    p.i = i;
    p.c = c;
    p.cut_x = st.cut;
    p.epoch_x = st.epoch;
    frames.set(t, p);
    let child = Frame { k: c, q: 0, f: p.f - 1, refs: false, i: 0, c: 0, cut_x: false, epoch_x: 0 };
    frames.push(child);
    let ghost g2 = push_gs(g, st0, *ca, nm[i as int]);
    proof {
        assert(frames@ == fv.update(t as int, p).push(child_of(p, c)));
        lemma_push_done(tr, &st0, st, ca, fv, frames@, g, i, c, ff, sa, tv, nm, fa);
    }
    Ghost(g2)
}


/// The machine's ghost state after a pop: the top frame's output, between two spaces, goes into
/// its parent's, and its name leaves the stack.
pub open spec fn pop_gs(g: GS) -> GS {
    let t = g.frs.len() - 1;
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    GS {
        frs: g.frs.drop_last().update(
            t - 1,
            GF {
                pre0: gp.pre0,
                own0: gp.own0,
                cut0: gp.cut0,
                acc: gp.acc + (str(" ") + gc.acc + str(" ")),
                st: gp.st,
                sst: gp.sst,
                sca: gp.sca,
            },
        ),
        pre: g.pre + str(" "),
        own: g.own,
        stack: g.stack.drop_last(),
        cost: g.cost + 6,
    }
}

/// The entry a finished frame leaves in the cache (`bind::lemma_fresh`), and what storing it needs.
pub open spec fn pop_entry(sa: bool, cut: bool, ch: Frame, p: Frame) -> crate::bindcache::Entry {
    crate::bindcache::Entry { has: true, strict: (sa && !ch.refs) || (!sa && !cut), epoch0: p.epoch_x, cut0: p.cut_x, cut1: cut }
}

/// The reading a finished frame records.
pub open spec fn pop_rec(g: GS, p: Frame, nn: Seq<u32>) -> (Seq<u32>, Seq<u32>, Seq<Seq<u32>>, nat) {
    let t = g.frs.len() - 1;
    let gp = g.frs[t - 1];
    (gp.pre0 + gp.acc + str(" "), g.frs[t].acc, gp.st.push(nn), (p.f - 1) as nat)
}

/// **A finished frame's entry**: its whole reading succeeded, and its parent's snapshot gives the
/// entry's state, so the entry is right and the node has been read once more.
#[verifier::spinoff_prover]
#[verifier::rlimit(600)]
pub proof fn lemma_pop_entry(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 2,
        fv.last().q == itm(tr, fv.last().k as int).len(),
    ensures
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            let nn = nm[p.i as int];
            &&& p.c < tv.len()
            &&& p.k < tv.len()
            &&& p.i < nm.len()
            &&& st.tb.on_st@.len() == nm.len()
            &&& p.f > 0
            &&& p.q < itm(tr, p.k as int).len()
            &&& read_text((p.f - 1) as nat, sa, g.frs[t - 1].pre0 + g.frs[t - 1].acc + str(" "), g.own, p.cut_x, g.frs[t - 1].st.push(nn), tv[p.c as int])
                == Read::Ok(g.frs[t].acc, st.cut)
            &&& crate::bindcache::entry_ok(
                tr,
                pop_entry(sa, st.cut, fv[t], p),
                pop_rec(g, p, nn),
                ca.reads@[p.c as int] + 1,
                p.c as int,
                g.pre,
                st.epoch as nat,
                st.cut,
                sa,
                tv,
                nm,
                fa,
            )
        }),
{
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_dyn);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let ch = fv[t];
    let p = fv[t - 1];
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    let nn = nm[p.i as int];
    let pp = gp.pre0 + gp.acc;
    assert(fv.last() == ch);
    assert(fr_ok(tr, fv, g.frs, t - 1, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(fr_ok(tr, fv, g.frs, t, ff, sa, tv, nm, fa, g.own, g.stack));
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(top_ok(tr, ch, gc, t, ff, tv, fa, g.own, g.stack));
    reveal(top_ok);
    assert(fr_dyn(tr, fv, g.frs, t - 1, st.epoch as nat, st.cut, ca, g.pre, g.stack, nm, tv));
    reveal(fr_dyn);
    let k = ch.k as int;
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_ends(tr, tv, nm, k);
    assert(rest_of(tr, tv, k, ch.q as int).len() == 0);
    assert(read_text(ch.f as nat, sa, g.pre, g.own, st.cut, g.stack, rest_of(tr, tv, k, ch.q as int)) == Read::Ok(Seq::empty(), st.cut));
    assert(gc.acc + Seq::<u32>::empty() =~= gc.acc);
    assert(g.stack.subrange(0, t) =~= g.stack);
    assert(g.stack =~= gp.st.push(nn));
    assert(whole(sa, tv, ch, gc) == read_text((p.f - 1) as nat, sa, pp + str(" "), g.own, p.cut_x, gp.st.push(nn), tv[p.c as int]));
    assert(read_text((p.f - 1) as nat, sa, pp + str(" "), g.own, gp.sst.cut, gp.st.push(nn), tv[p.c as int]) == Read::Ok(gc.acc, st.cut));
    // The child's node has a reference item exactly when the frame met one.
    assert(ch.refs == crate::bindcache::node_refs(tr, p.c as int));
    crate::bind::lemma_tree_id(tr, tv, nm, p.k as int, p.q as int);
    crate::bind::lemma_fresh(
        tr,
        &gp.sst,
        &gp.sca,
        p.k as int,
        p.q as int,
        p.i as int,
        p.c as int,
        p.f as nat,
        sa,
        pp,
        g.own,
        gp.st,
        tv,
        nm,
        fa,
        gc.acc,
        st.epoch as nat,
        st.cut,
        ch.refs,
        pop_entry(sa, st.cut, ch, p),
    );
    // The cache kept the entry while the child was read.
    assert(node_name(tr, tv, p.c as int) == nn) by {
        reveal(st_ok);
    }
    assert(gp.st.push(nn).contains(nn)) by {
        assert(gp.st.push(nn)[gp.st.len() as int] == nn);
    }
    assert(ca.reads@[p.c as int] == gp.sca.reads@[p.c as int]);
    assert(pp + str(" ") + gc.acc == g.pre);
    assert(tables_ok_of(st, g, nm, tv)) by {
        reveal(st_ok);
    }
    crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, p.i as int);
}


/// The frames below the parent keep their facts when the top frame is popped.
pub proof fn lemma_below_pop(
    tr: &Tree,
    fv: Seq<Frame>,
    frs: Seq<GF>,
    fv2: Seq<Frame>,
    frs2: Seq<GF>,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 2,
        fv2.len() == fv.len() - 1,
        frs.len() == fv.len(),
        frs2.len() == fv2.len(),
        stack.len() == fv.len() - 1,
        forall|j: int| 0 <= j < fv.len() - 2 ==> fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack),
        forall|j: int| 0 <= j < fv.len() - 2 ==> fv2[j] == fv[j] && frs2[j] == frs[j],
        fv2[fv.len() - 2].k == fv[fv.len() - 2].k,
        frs2[fv.len() - 2].pre0 == frs[fv.len() - 2].pre0,
        frs2[fv.len() - 2].cut0 == frs[fv.len() - 2].cut0,
    ensures
        forall|j: int| 0 <= j < fv.len() - 2 ==> fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own, stack.drop_last()),
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(is_hit);
    hide(after_of);
    hide(rest_of);
    hide(wfc_pes_in_internal_subset);
    hide(whole);
    hide(ref_rest);
    let s2 = stack.drop_last();
    assert forall|j: int| 0 <= j < fv.len() - 2 implies fr_ok(tr, fv2, frs2, j, ff, sa, tv, nm, fa, own, s2) by {
        assert(fr_ok(tr, fv, frs, j, ff, sa, tv, nm, fa, own, stack));
        assert(fv2[j] == fv[j] && frs2[j] == frs[j]);
        assert(s2.subrange(0, j) =~= stack.subrange(0, j));
        assert(s2[j] == stack[j]);
        if j + 1 < fv.len() - 2 {
            assert(fv2[j + 1] == fv[j + 1] && frs2[j + 1] == frs[j + 1]);
        }
    }
}

/// **The cost after a pop**: the child's frame leaves `bsum` and `nsum`, its node joins the
/// nodes `xsum` counts, and the read stored in the cache pays for the step.
#[verifier::spinoff_prover]
pub proof fn lemma_pop_cost(
    tr: &Tree,
    tv: Seq<Seq<u32>>,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    ca0: &Cache,
    ca: &Cache,
    nn: Seq<u32>,
    s2: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 2,
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            let ch = fv[t];
            let c = ch.k as int;
            let k = p.k as int;
            &&& c == p.c
            &&& c < tv.len()
            &&& k < tv.len()
            &&& crate::dtree::pos(itm(tr, k), p.q + 1, tv[k].len() as int) >= crate::dtree::pos(itm(tr, k), p.q as int, tv[k].len() as int) + 3
            &&& crate::dtree::pos(itm(tr, c), ch.q as int, tv[c].len() as int) == tv[c].len()
            &&& fv2.len() == t
            &&& fv2[t - 1].k == p.k
            &&& fv2[t - 1].q == p.q + 1
            &&& forall|j: int| 0 <= j < t - 1 ==> fv2[j] == fv[j]
            &&& g.cost <= (crate::bindcache::BIND_K as nat) * wt(ca0, tv) + bsum(tr, tv, fv)
            &&& nsum(tv, fv) + xsum(tv, kset(fv), tv.len() as int) == xsum(tv, none(), tv.len() as int)
            &&& wt(ca, tv) == wt(ca0, tv) + tv[c].len() + 1
            &&& forall|j: int| 1 <= j < fv.len() ==> node_name(tr, tv, (#[trigger] fv[j]).k as int) == g.stack[j - 1]
            &&& g.stack == s2.push(nn)
            &&& g.stack.len() == t
            &&& !s2.contains(nn)
            &&& node_name(tr, tv, c) == nn
        }),
    ensures
        pop_gs(g).cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + bsum(tr, tv, fv2),
        nsum(tv, fv2) + xsum(tv, kset(fv2), tv.len() as int) == xsum(tv, none(), tv.len() as int),
{
    let t = fv.len() - 1;
    let p = fv[t - 1];
    let ch = fv[t];
    let c = ch.k as int;
    let d = fv.drop_last();
    let p2 = fv2[t - 1];
    assert(fv2 =~= d.update(t - 1, p2));
    lemma_bsum_top(tr, tv, d, p2);
    assert(d[t - 1] == p);
    assert(bsum(tr, tv, fv) == bsum(tr, tv, d) + 900 * tv[c].len() + 30);
    assert(nsum(tv, fv) == nsum(tv, d) + tv[c].len() + 1);
    assert(!kset(fv2)(c)) by {
        if kset(fv2)(c) {
            let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == c;
            assert(fv[j].k == fv2[j].k);
            assert(node_name(tr, tv, fv[j].k as int) == g.stack[j - 1]);
            assert(s2[j - 1] == g.stack[j - 1]);
            assert(s2[j - 1] == nn);
            assert(s2.contains(nn));
        }
    }
    lemma_xsum_insert(tv, kset(fv2), c, tv.len() as int);
    assert forall|x: int| 0 <= x < tv.len() implies #[trigger] kset(fv)(x) == with(kset(fv2), c)(x) by {
        if kset(fv)(x) {
            let j = choose|j: int| 1 <= j < fv.len() && fv[j].k as int == x;
            if j < t {
                assert(fv2[j].k == fv[j].k);
            }
        }
        if kset(fv2)(x) {
            let j = choose|j: int| 1 <= j < fv2.len() && fv2[j].k as int == x;
            assert(fv2[j].k == fv[j].k);
        }
    }
    lemma_xsum_same(tv, kset(fv), with(kset(fv2), c), tv.len() as int);
}

/// The reading after a pop: the parent's frame goes on after its reference (`lemma_pop_done`).
#[verifier::spinoff_prover]
#[verifier::rlimit(1500)]
pub proof fn lemma_pop_read(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca0: &Cache,
    ca: &Cache,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca0, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 2,
        fv.last().q == itm(tr, fv.last().k as int).len(),
        fv[fv.len() - 2].q < usize::MAX,
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            let c = p.c as int;
            let nn = nm[p.i as int];
            &&& ca.ent@ == ca0.ent@.update(c, pop_entry(sa, st0.cut, fv[t], p))
            &&& ca.recs@ == ca0.recs@.update(c, pop_rec(g, p, nn))
            &&& ca.reads@ == ca0.reads@.update(c, ca0.reads@[c] + 1)
            &&& wt(ca, tv) == wt(ca0, tv) + tv[c].len() + 1
            &&& cache_ok(tr, ca, g.pre, st0.epoch as nat, st0.cut, sa, tv, nm, fa)
            &&& st.tb.pe_int@ == st0.tb.pe_int@
            &&& st.tb.pe_dec@ == st0.tb.pe_dec@
            &&& st.tb.own_dec@ == st0.tb.own_dec@
            &&& st.tb.on_st@ == st0.tb.on_st@.update(p.i as int, false)
            &&& st.epoch == st0.epoch
            &&& st.cut == st0.cut
            &&& st.ge == st0.ge
            &&& fv2 == fv.drop_last().update(
                t - 1,
                Frame { k: p.k, q: (p.q + 1) as usize, f: p.f, refs: true, i: p.i, c: p.c, cut_x: p.cut_x, epoch_x: p.epoch_x },
            )
        }),
    ensures
        ({
            let t = fv.len() - 1;
            let ch = fv[t];
            let p = fv[t - 1];
            let c = p.c as int;
            let k = p.k as int;
            let q = p.q as int;
            let g2 = pop_gs(g);
            let s2 = g.stack.drop_last();
            let nn = nm[p.i as int];
            let p2 = fv2[t - 1];
            let gp2 = g2.frs[t - 1];
            &&& forall|j: int| 0 <= j <= t - 1 ==> fr_ok(tr, fv2, g2.frs, j, ff, sa, tv, nm, fa, g.own, s2)
            &&& g2.pre == gp2.pre0 + gp2.acc
            &&& whole(sa, tv, p2, gp2) == prepend(gp2.acc, read_text(p2.f as nat, sa, g2.pre, g.own, st.cut, s2, rest_of(tr, tv, p2.k as int, p2.q as int)))
            &&& stack_ok(s2, fa)
            &&& 2 * fa.len() + 1 < p2.f + s2.len()
            &&& good(g2.pre, fa)
            &&& c == ch.k
            &&& c < tv.len()
            &&& k < tv.len()
            &&& crate::dtree::pos(itm(tr, k), q + 1, tv[k].len() as int) >= crate::dtree::pos(itm(tr, k), q, tv[k].len() as int) + 3
            &&& crate::dtree::pos(itm(tr, c), ch.q as int, tv[c].len() as int) == tv[c].len()
            &&& forall|j: int| 1 <= j < fv.len() ==> node_name(tr, tv, (#[trigger] fv[j]).k as int) == g.stack[j - 1]
            &&& g.stack == s2.push(nn)
            &&& !s2.contains(nn)
            &&& node_name(tr, tv, c) == nn
        }),
{
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let ch = fv[t];
    let p = fv[t - 1];
    let c = p.c as int;
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    let nn = nm[p.i as int];
    let pp = gp.pre0 + gp.acc;
    let sp = str(" ");
    let oi = gc.acc;
    let w = sp + oi + sp;
    let g2 = pop_gs(g);
    let s2 = g.stack.drop_last();
    let pre2 = g.pre + sp;
    let p2 = fv2[t - 1];
    let gp2 = g2.frs[t - 1];
    let k = p.k as int;
    let q = p.q as int;
    let tk = tv[k];
    let n = tk.len() as int;
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    lemma_pop_entry(tr, st0, ca0, fv, g, ff, sa, tv, nm, fa);
    assert(fv.last() == ch);
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(fr_ok(tr, fv, g.frs, t, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(tr.infos@[ch.k as int].ok && ch.k < tv.len()) by {
        reveal(top_ok);
    }
    assert(fr_ok(tr, fv, g.frs, t - 1, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(fr_dyn(tr, fv, g.frs, t - 1, st0.epoch as nat, st0.cut, ca0, g.pre, g.stack, nm, tv));
    let it = itm(tr, k)[q];
    // What the parent's suspended facts give.
    assert(p.k < tv.len() && tr.infos@[k].ok && gp.st == s2 && s2.push(nn) == g.stack && !s2.contains(nn) && c == ch.k && gc.pre0 == pp + sp && p.q < itm(tr, k).len()
        && crate::dtree::pos(itm(tr, k), q + 1, n) == it.end && wfc_pes_in_internal_subset()(after_of(tr, tv, k, q))
        && fam(rest_of(tr, tv, k, q)).subset_of(fa) && stack_ok(gp.st, fa) && 2 * fa.len() + 1 < p.f + gp.st.len()
        && itm(tr, k)[q].kind == Part::PERef && st_ok(tr, &gp.sst, pp, g.own, gp.st, nm, tv) && gp.sst.tb.pe_int@[p.i as int] == p.c
        && whole(sa, tv, p, gp) == prepend(gp.acc, read_text(p.f as nat, sa, pp, g.own, p.cut_x, gp.st, rest_of(tr, tv, k, q)))
        && read_text(p.f as nat, sa, pp, g.own, p.cut_x, gp.st, rest_of(tr, tv, k, q)) == ref_rest(
        p.f as nat,
        sa,
        pp,
        g.own,
        p.cut_x,
        gp.st,
        nn,
        tv[c],
        after_of(tr, tv, k, q),
    )) by {
        reveal(fr_ok);
        assert(g.stack.subrange(0, t) =~= g.stack);
        assert(g.stack.subrange(0, t - 1) =~= s2);
        assert(s2.push(nn) =~= g.stack);
    }
    assert(g.pre == pp + sp + oi);
    // The parent's reading goes on after the reference.
    assert(ref_rest(p.f as nat, sa, pp, g.own, p.cut_x, gp.st, nn, tv[c], after_of(tr, tv, k, q)) == prepend(
        w,
        read_text(p.f as nat, sa, pp + w, g.own, st0.cut, gp.st, after_of(tr, tv, k, q)),
    )) by {
        reveal(ref_rest);
        assert(sp + oi + sp == w);
    }
    pruvo_xml_spec::interp::params::lemma_prepend(gp.acc, w, read_text(p.f as nat, sa, pp + w, g.own, st0.cut, gp.st, after_of(tr, tv, k, q)));
    assert(pp + w =~= pre2);
    assert(gp2.pre0 + gp2.acc =~= pre2);
    assert(rest_of(tr, tv, k, q + 1) == after_of(tr, tv, k, q));
    assert(whole(sa, tv, p2, gp2) == whole(sa, tv, p, gp)) by {
        reveal(whole);
    }
    // The frames below and the parent.
    lemma_below_pop(tr, fv, g.frs, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_item(tr, tv, nm, k, q);
    crate::bind::lemma_node_ends(tr, tv, nm, k);
    assert(rest_of(tr, tv, k, q) == tk.subrange(it.start as int, n));
    crate::bind::lemma_fam_step(tk, itm(tr, k), q);
    assert(top_ok(tr, p2, gp2, t - 1, ff, tv, fa, g.own, s2)) by {
        reveal(fr_ok);
        reveal(top_ok);
        reveal(fam);
        assert(s2.subrange(0, t - 1) =~= s2);
        assert(itm(tr, k)[q].kind == Part::PERef);
        assert(p2.k < tv.len() && tr.infos@[k].ok);
        assert(p2.q <= itm(tr, k).len());
        assert(p2.f + (t - 1) == ff);
        assert(gp2.st == s2.subrange(0, t - 1));
        assert(fam(rest_of(tr, tv, k, q + 1)).subset_of(fa));
        assert(wfc_pes_in_internal_subset()(rest_of(tr, tv, k, q + 1)));
        assert(p2.refs == exists|z: int| 0 <= z < p2.q && #[trigger] itm(tr, k)[z].kind == Part::PERef);
        assert(t - 1 == 0 ==> p2.k == 0 && gp2.pre0 == Seq::<u32>::empty() && gp2.own0 == Seq::<u32>::empty() && !gp2.cut0);
        assert(t - 1 > 0 ==> gp2.own0 == g.own);
    }
    lemma_fr_top(tr, fv2, g2.frs, ff, sa, tv, nm, fa, g.own, s2);
    pruvo_xml_spec::interp::fuel::lemma_good_space(fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(g.pre, sp, fa);
    assert(node_name(tr, tv, c) == nn) by {
        reveal(st_ok);
    }
    // The cost.
    assert(crate::dtree::pos(itm(tr, c), ch.q as int, tv[c].len() as int) == tv[c].len()) by {
        crate::bind::lemma_tree_node(tr, tv, nm, c);
        crate::bind::lemma_node_ends(tr, tv, nm, c);
    }
    assert(it.end - it.start >= 3) by {
        reveal(crate::dtree::info_ok);
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(crate::dtree::sub(tk, it));
    }
    lemma_kset_names(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    lemma_stack_prefixes(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
}

/// The tables, the cache and the chain after a pop (`lemma_pop_done`).
#[verifier::spinoff_prover]
#[verifier::rlimit(1500)]
pub proof fn lemma_pop_tables(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca0: &Cache,
    ca: &Cache,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca0, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 2,
        fv.last().q == itm(tr, fv.last().k as int).len(),
        fv[fv.len() - 2].q < usize::MAX,
        node_name(tr, tv, fv[fv.len() - 2].c as int) == nm[fv[fv.len() - 2].i as int],
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            let c = p.c as int;
            let nn = nm[p.i as int];
            &&& ca.ent@ == ca0.ent@.update(c, pop_entry(sa, st0.cut, fv[t], p))
            &&& ca.recs@ == ca0.recs@.update(c, pop_rec(g, p, nn))
            &&& ca.reads@ == ca0.reads@.update(c, ca0.reads@[c] + 1)
            &&& wt(ca, tv) == wt(ca0, tv) + tv[c].len() + 1
            &&& cache_ok(tr, ca, g.pre, st0.epoch as nat, st0.cut, sa, tv, nm, fa)
            &&& st.tb.pe_int@ == st0.tb.pe_int@
            &&& st.tb.pe_dec@ == st0.tb.pe_dec@
            &&& st.tb.own_dec@ == st0.tb.own_dec@
            &&& st.tb.on_st@ == st0.tb.on_st@.update(p.i as int, false)
            &&& st.epoch == st0.epoch
            &&& st.cut == st0.cut
            &&& st.ge == st0.ge
            &&& fv2 == fv.drop_last().update(
                t - 1,
                Frame { k: p.k, q: (p.q + 1) as usize, f: p.f, refs: true, i: p.i, c: p.c, cut_x: p.cut_x, epoch_x: p.epoch_x },
            )
        }),
    ensures
        ({
            let t = fv.len() - 1;
            let ch = fv[t];
            let p = fv[t - 1];
            let c = p.c as int;
            let k = p.k as int;
            let q = p.q as int;
            let g2 = pop_gs(g);
            let s2 = g.stack.drop_last();
            let nn = nm[p.i as int];
            let p2 = fv2[t - 1];
            let gp2 = g2.frs[t - 1];
            &&& forall|j: int| 0 <= j < t - 1 ==> fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, g2.pre, s2, nm, tv)
            &&& st_ok(tr, st, g2.pre, g.own, s2, nm, tv)
            &&& cache_ok(tr, ca, g2.pre, st.epoch as nat, st.cut, sa, tv, nm, fa)
            &&& rbound(ca, tr, sa, tv)
            &&& chain_ok(g2.pre, s2, tv[k])
        }),
{
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(top_ok);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let ch = fv[t];
    let p = fv[t - 1];
    let c = p.c as int;
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    let nn = nm[p.i as int];
    let pp = gp.pre0 + gp.acc;
    let sp = str(" ");
    let oi = gc.acc;
    let w = sp + oi + sp;
    let g2 = pop_gs(g);
    let s2 = g.stack.drop_last();
    let pre2 = g.pre + sp;
    let p2 = fv2[t - 1];
    let gp2 = g2.frs[t - 1];
    let k = p.k as int;
    let q = p.q as int;
    let tk = tv[k];
    let n = tk.len() as int;
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    lemma_pop_entry(tr, st0, ca0, fv, g, ff, sa, tv, nm, fa);
    assert(fv.last() == ch);
    lemma_fr_top(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(fr_ok(tr, fv, g.frs, t, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(tr.infos@[ch.k as int].ok && ch.k < tv.len()) by {
        reveal(top_ok);
    }
    assert(fr_ok(tr, fv, g.frs, t - 1, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(fr_dyn(tr, fv, g.frs, t - 1, st0.epoch as nat, st0.cut, ca0, g.pre, g.stack, nm, tv));
    let it = itm(tr, k)[q];
    // What the parent's suspended facts give.
    assert(p.k < tv.len() && tr.infos@[k].ok && gp.st == s2 && s2.push(nn) == g.stack && !s2.contains(nn) && c == ch.k && gc.pre0 == pp + sp
        && st_ok(tr, &gp.sst, pp, g.own, gp.st, nm, tv) && gp.sst.tb.pe_int@[p.i as int] == p.c) by {
        reveal(fr_ok);
        assert(g.stack.subrange(0, t) =~= g.stack);
        assert(g.stack.subrange(0, t - 1) =~= s2);
        assert(s2.push(nn) =~= g.stack);
    }
    assert(g.pre == pp + sp + oi);
    // The moving facts of the frames below.
    lemma_stack_prefixes(tr, fv, g.frs, ff, sa, tv, nm, fa, g.own, g.stack);
    assert(node_name(tr, tv, c) == nn) by {
        reveal(st_ok);
    }
    assert(crate::bindcache::keeps(ca0, ca, tr, tv, s2)) by {
        assert forall|d: int| 0 <= d < tv.len() && #[trigger] s2.contains(node_name(tr, tv, d)) implies ca.ent@[d] == ca0.ent@[d] && ca.recs@[d]
            == ca0.recs@[d] && ca.reads@[d] == ca0.reads@[d] by {
            if d == c {
                assert(s2.contains(nn));
            }
        }
    }
    assert(atoms(g.pre)) by {
        reveal(st_ok);
        crate::bindcache::lemma_tables_count(&st0.tb, g.pre, g.own, g.stack, nm, tv);
    }
    crate::bind::lemma_after_spaces(g.pre, sp, Seq::empty());
    assert forall|j: int| 0 <= j < t - 1 implies fr_dyn(tr, fv, g.frs, j, st0.epoch as nat, st0.cut, ca0, g.pre, s2, nm, tv) by {
        assert(fr_dyn(tr, fv, g.frs, j, st0.epoch as nat, st0.cut, ca0, g.pre, g.stack, nm, tv));
        assert(s2[j] == g.stack[j]);
        reveal(fr_dyn);
    }
    assert forall|j: int| 0 <= j < t - 1 implies (#[trigger] g.frs[j]).st.push(nm[fv[j].i as int]) == s2.subrange(0, j + 1) by {
        assert(g.frs[j].st.push(nm[fv[j].i as int]) == g.stack.subrange(0, j + 1));
        assert(s2.subrange(0, j + 1) =~= g.stack.subrange(0, j + 1));
    }
    lemma_dyn_keep(tr, fv, g.frs, t - 1, st0.epoch as nat, st0.epoch as nat, st0.cut, st0.cut, ca0, ca, g.pre, sp, s2, nm, tv);
    assert forall|j: int| 0 <= j < t - 1 implies fr_dyn(tr, fv2, g2.frs, j, st.epoch as nat, st.cut, ca, pre2, s2, nm, tv) by {
        assert(fr_dyn(tr, fv, g.frs, j, st0.epoch as nat, st0.cut, ca, g.pre + sp, s2, nm, tv));
        assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
        reveal(fr_dyn);
    }
    // The state.
    assert(st_ok(tr, st, pre2, g.own, s2, nm, tv)) by {
        reveal(st_ok);
        crate::bind::lemma_tables_stack(st0.tb.pe_int@, st0.tb.pe_dec@, st0.tb.own_dec@, st0.tb.on_st@, g.pre, g.own, s2, nm, tv, p.i as int);
        crate::bind::lemma_tables_spaces(&st.tb, g.pre, g.own, s2, nm, tv, sp);
        crate::getab::lemma_spaces(sp);
        crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, g.pre, sp, tv);
    }
    crate::bindcache::lemma_cache_step(tr, ca, g.pre, sp, st0.epoch as nat, st0.epoch as nat, st0.cut, st0.cut, sa, tv, nm, fa);
    assert(rbound(ca, tr, sa, tv)) by {
        crate::bindcache::lemma_cache_at(tr, ca, c, g.pre, st0.epoch as nat, st0.cut, sa, tv, nm, fa);
        crate::bind::lemma_tree_node(tr, tv, nm, 0);
        crate::bind::lemma_epoch_le(tr, st0, g.pre, g.own, g.stack, nm, tv);
        reveal(rbound);
        reveal(st_ok);
        crate::bind::lemma_epoch_le(tr, &gp.sst, pp, g.own, gp.st, nm, tv);
        assert(c > 0);
        assert forall|d: int| 0 <= d < tv.len() implies #[trigger] ca.reads@[d] <= 2 + (if sa && crate::bindcache::node_refs(tr, d) {
            tv.len()
        } else {
            0
        }) by {
            if d != c {
                assert(ca.reads@[d] == ca0.reads@[d]);
            }
        }
    }
    assert(ires(g.pre, nn) == Some(tv[c])) by {
        reveal(fr_dyn);
    }
    if t - 1 > 0 {
        assert(fr_ok(tr, fv, g.frs, t - 2, ff, sa, tv, nm, fa, g.own, g.stack));
        assert(fr_dyn(tr, fv, g.frs, t - 2, st0.epoch as nat, st0.cut, ca0, g.pre, g.stack, nm, tv));
        assert(s2.last() == g.stack[t - 2]);
        assert(ires(g.pre, s2.last()) == Some(tk)) by {
            reveal(fr_ok);
            reveal(fr_dyn);
        }
    }
    crate::bindcache::lemma_chain_pop(g.pre, s2, nn, tv[c], tk);
    crate::bindcache::lemma_chain_grow(g.pre, sp, s2, tk);
}

/// **The state after a pop** is right: the entry stored, the name off the stack, and the parent
/// past its reference.
#[verifier::spinoff_prover]
#[verifier::rlimit(1000)]
pub proof fn lemma_pop_done(
    tr: &Tree,
    st0: &St,
    st: &St,
    ca0: &Cache,
    ca: &Cache,
    fv: Seq<Frame>,
    fv2: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st0, ca0, fv, g, ff, sa, tv, nm, fa),
        fv.len() >= 2,
        fv.last().q == itm(tr, fv.last().k as int).len(),
        fv[fv.len() - 2].q < usize::MAX,
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            let c = p.c as int;
            let nn = nm[p.i as int];
            &&& ca.ent@ == ca0.ent@.update(c, pop_entry(sa, st0.cut, fv[t], p))
            &&& ca.recs@ == ca0.recs@.update(c, pop_rec(g, p, nn))
            &&& ca.reads@ == ca0.reads@.update(c, ca0.reads@[c] + 1)
            &&& wt(ca, tv) == wt(ca0, tv) + tv[c].len() + 1
            &&& cache_ok(tr, ca, g.pre, st0.epoch as nat, st0.cut, sa, tv, nm, fa)
            &&& st.tb.pe_int@ == st0.tb.pe_int@
            &&& st.tb.pe_dec@ == st0.tb.pe_dec@
            &&& st.tb.own_dec@ == st0.tb.own_dec@
            &&& st.tb.on_st@ == st0.tb.on_st@.update(p.i as int, false)
            &&& st.epoch == st0.epoch
            &&& st.cut == st0.cut
            &&& st.ge == st0.ge
            &&& fv2 == fv.drop_last().update(
                t - 1,
                Frame { k: p.k, q: (p.q + 1) as usize, f: p.f, refs: true, i: p.i, c: p.c, cut_x: p.cut_x, epoch_x: p.epoch_x },
            )
        }),
    ensures
        mach_ok(tr, st, ca, fv2, pop_gs(g), ff, sa, tv, nm, fa),
{
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_ok);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(rbound);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    let g2 = pop_gs(g);
    let s2 = g.stack.drop_last();
    let nn = nm[fv[t - 1].i as int];
    lemma_pop_read(tr, st0, st, ca0, ca, fv, fv2, g, ff, sa, tv, nm, fa);
    assert(fv[t - 1].c == fv[t].k);
    lemma_pop_tables(tr, st0, st, ca0, ca, fv, fv2, g, ff, sa, tv, nm, fa);
    lemma_pop_cost(tr, tv, fv, fv2, g, ca0, ca, nn, s2);
    assert(g2.stack == s2);
    assert(fv2.len() == t);
    reveal(mach_ok);
}

/// **A pop**: the top frame has read its node; its reading is stored in the cache, its name
/// leaves the stack, and its parent goes on after the reference with the reading between two
/// spaces.
#[allow(unused_variables)] // ghost-only parameters and bounds, used by the contracts and proofs
#[allow(clippy::too_many_arguments)]
pub(crate) fn m_pop(
    tr: &Tree,
    st: &mut St,
    ca: &mut Cache,
    frames: &mut Vec<Frame>,
    Ghost(g): Ghost<GS>,
    Ghost(ff): Ghost<nat>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (r: Ghost<GS>)
    requires
        mach_ok(tr, old(st), old(ca), old(frames)@, g, ff, sa, tv, nm, fa),
        old(frames)@.len() >= 2,
        old(frames)@.last().q == itm(tr, old(frames)@.last().k as int).len(),
    ensures
        mach_ok(tr, final(st), final(ca), final(frames)@, r@, ff, sa, tv, nm, fa),
        final(frames)@.len() == old(frames)@.len() - 1,
        r@.cost >= g.cost + 1,
{
    let ghost fv = frames@;
    proof {
        lemma_pop_entry(tr, st, ca, fv, g, ff, sa, tv, nm, fa);
        lemma_mach_top(tr, st, ca, fv, g, ff, sa, tv, nm, fa);
    }
    let t = frames.len() - 1;
    let ch = frames[t];
    let mut p = frames[t - 1];
    let ne = crate::bindcache::Entry {
        has: true,
        strict: (sa && !ch.refs) || (!sa && !st.cut),
        epoch0: p.epoch_x,
        cut0: p.cut_x,
        cut1: st.cut,
    };
    let ghost st0 = *st;
    let ghost ca0 = *ca;
    let ghost nn = nm[p.i as int];
    proof {
        assert(fv.last() == ch);
        assert(ne == pop_entry(sa, st.cut, ch, p));
    }
    crate::bindcache::store_entry(
        ca,
        p.c,
        ne,
        Ghost(pop_rec(g, p, nn)),
        tr,
        Ghost(g.pre),
        Ghost(st.epoch as nat),
        Ghost(st.cut),
        Ghost(sa),
        Ghost(tv),
        Ghost(nm),
        Ghost(fa),
    );
    st.tb.on_st.set(p.i, false);
    frames.pop();
    let ni = tr.infos[p.k].items.len();
    proof {
        assert(p.q < ni);
    }
    p.q += 1;
    p.refs = true;
    frames.set(t - 1, p);
    proof {
        assert(frames@ == fv.drop_last().update(t - 1, p));
        lemma_pop_done(tr, &st0, st, &ca0, ca, fv, frames@, g, ff, sa, tv, nm, fa);
    }
    Ghost(pop_gs(g))
}


/// The bound on the reading's steps: `BIND_K` per unit of the potential's bound, of the root's
/// weight, and of all the nodes' weights.
pub open spec fn cap(sa: bool, tv: Seq<Seq<u32>>) -> nat {
    let m = tv.len() as int;
    ((crate::bindcache::BIND_K as nat) * (2 * crate::bindcache::asum(tv, m) + (if sa {
        2 * (tv.len() as nat) * crate::bindcache::bsum(tv, m)
    } else {
        0
    })) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (crate::bindcache::BIND_K as nat) * xsum(tv, none(), m)) as nat
}

/// The machine's cost so far is within the potential, the root's weight and all the nodes'
/// weights, and so within `cap`.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_cost_now(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
    ensures
        g.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (
        crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int),
        g.cost <= cap(sa, tv),
        tv.len() > 0,
{
    hide(read_text);
    hide(pruvo_xml_spec::params::read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(fr_dyn);
    hide(whole);
    hide(st_ok);
    hide(chain_ok);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ref_rest);
    reveal(mach_ok);
    let m = tv.len() as int;
    assert(fr_ok(tr, fv, g.frs, 0, ff, sa, tv, nm, fa, g.own, g.stack));
    assert forall|j: int| 0 <= j < fv.len() implies (#[trigger] fv[j]).k < tv.len() && 0 <= crate::dtree::pos(
        itm(tr, fv[j].k as int),
        fv[j].q as int,
        tv[fv[j].k as int].len() as int,
    ) <= tv[fv[j].k as int].len() by {
        assert(fr_ok(tr, fv, g.frs, j, ff, sa, tv, nm, fa, g.own, g.stack));
        crate::bind::lemma_tree_node(tr, tv, nm, fv[j].k as int);
        if fv[j].q < itm(tr, fv[j].k as int).len() {
            crate::bind::lemma_node_item(tr, tv, nm, fv[j].k as int, fv[j].q as int);
        }
    }
    lemma_bsum_le(tr, tv, fv);
    lemma_xsum_le(tv, kset(fv), m);
    assert forall|c: int| 1 <= c < tv.len() && #[trigger] crate::bindcache::node_refs(tr, c) implies crate::theorems::has_pe_ref(tv[c]) by {
        crate::bind::lemma_node_hpr(tr, tv, nm, c);
    }
    reveal(rbound);
    crate::bindcache::lemma_wsum_bound(ca.reads@, tr, tv, sa, tv.len() as nat, m);
}

/// The machine's invariant at the start: the root frame, nothing read.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_mach_init(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        tree_ok(tr, tv, nm),
        tv.len() > 0,
        tr.infos@[0].ok,
        st_ok(tr, st, Seq::empty(), Seq::empty(), Seq::empty(), nm, tv),
        !st.cut,
        cache_ok(tr, ca, Seq::empty(), st.epoch as nat, st.cut, sa, tv, nm, fa),
        rbound(ca, tr, sa, tv),
        closed(fa),
        good(Seq::empty(), fa),
        2 * fa.len() + 1 < ff,
        ff < usize::MAX,
        fam(tv[0]).subset_of(fa),
        fv == seq![Frame { k: 0, q: 0, f: ff as usize, refs: false, i: 0, c: 0, cut_x: false, epoch_x: 0 }],
        g == (GS {
            frs: seq![GF { pre0: Seq::empty(), own0: Seq::empty(), cut0: false, acc: Seq::empty(), st: Seq::empty(), sst: *st, sca: *ca }],
            pre: Seq::empty(),
            own: Seq::empty(),
            stack: Seq::empty(),
            cost: 1,
        }),
    ensures
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(fam);
    crate::bind::lemma_tree_node(tr, tv, nm, 0);
    crate::bind::lemma_node_ends(tr, tv, nm, 0);
    assert(tv[0].subrange(0, tv[0].len() as int) =~= tv[0]);
    assert(rest_of(tr, tv, 0, 0) == tv[0]);
    assert(Seq::<Seq<u32>>::empty().subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(fr_ok(tr, fv, g.frs, 0, ff, sa, tv, nm, fa, g.own, g.stack));
    pruvo_xml_spec::interp::params::lemma_prepend(Seq::empty(), Seq::empty(), read_text(ff, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), tv[0]));
    assert(Seq::<u32>::empty() + Seq::<u32>::empty() =~= Seq::<u32>::empty());
    assert(stack_ok(Seq::empty(), fa)) by {
        assert(Seq::<Seq<u32>>::empty().no_duplicates());
    }
    assert(fv.drop_last().len() == 0);
    assert(fv.last() == fv[0]);
    assert(crate::dtree::pos(itm(tr, 0), 0, tv[0].len() as int) == 0);
    assert(bsum(tr, tv, fv.drop_last()) == 0);
    assert(bsum(tr, tv, fv) == bsum(tr, tv, fv.drop_last()) + 900 * crate::dtree::pos(itm(tr, 0), 0, tv[0].len() as int) + 30);
    assert(bsum(tr, tv, fv) == 30);
    assert(nsum(tv, fv) == 0);
    assert forall|x: int| 0 <= x < tv.len() implies #[trigger] kset(fv)(x) == none()(x) by {}
    lemma_xsum_same(tv, kset(fv), none(), tv.len() as int);
    reveal(mach_ok);
}

/// The top frame's node and position, and the tree, from the machine's invariant.
pub proof fn lemma_mach_top(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
    ensures
        fv.len() >= 1,
        tree_ok(tr, tv, nm),
        fv.last().k < tv.len(),
        tr.infos@[fv.last().k as int].ok,
        fv.last().q <= itm(tr, fv.last().k as int).len(),
        tr.infos@.len() == tv.len(),
        cache_ok(tr, ca, g.pre, st.epoch as nat, st.cut, sa, tv, nm, fa),
        rbound(ca, tr, sa, tv),
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(fr_dyn);
    hide(whole);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    assert(fr_ok(tr, fv, g.frs, t, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(fv.last() == fv[t]);
    crate::bind::lemma_tree_node(tr, tv, nm, 0);
}

/// A failure at the top frame is the reading's failure.
pub proof fn lemma_mach_stop(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    r: Read,
)
    requires
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
        whole(sa, tv, fv.last(), g.frs.last()) == r,
        !(r is Ok),
    ensures
        read_text(ff, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), tv[0]) == r,
{
    hide(read_text);
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(fr_dyn);
    hide(ref_rest);
    reveal(mach_ok);
    let t = fv.len() - 1;
    assert(fv.last() == fv[t]);
    assert(g.frs.last() == g.frs[t]);
    lemma_unwind(tr, fv, g.frs, t, ff, sa, tv, nm, fa, g.own, g.stack, r);
    assert(fr_ok(tr, fv, g.frs, 0, ff, sa, tv, nm, fa, g.own, g.stack));
    assert(Seq::<Seq<u32>>::empty().subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
    assert(g.stack.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
}

/// The root frame has read its node: the reading's outcome.
pub proof fn lemma_mach_done(
    tr: &Tree,
    st: &St,
    ca: &Cache,
    fv: Seq<Frame>,
    g: GS,
    ff: nat,
    sa: bool,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        mach_ok(tr, st, ca, fv, g, ff, sa, tv, nm, fa),
        fv.len() == 1,
        fv[0].q == itm(tr, fv[0].k as int).len(),
    ensures
        read_text(ff, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), tv[0]) == Read::Ok(g.pre, st.cut),
{
    hide(st_ok);
    hide(rbound);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(fr_dyn);
    hide(ref_rest);
    reveal(mach_ok);
    let e = fv[0];
    let gt = g.frs[0];
    assert(fr_ok(tr, fv, g.frs, 0, ff, sa, tv, nm, fa, g.own, g.stack));
    crate::bind::lemma_tree_node(tr, tv, nm, 0);
    crate::bind::lemma_node_ends(tr, tv, nm, 0);
    assert(rest_of(tr, tv, 0, e.q as int).len() == 0);
    assert(gt.acc + Seq::<u32>::empty() =~= gt.acc);
    assert(gt.pre0 + gt.acc =~= gt.acc);
    assert(g.stack.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
}

/// **The reading of the internal subset** (node `0`) with fuel `f`, as `params::read_text` reads
/// it, with an explicit stack of frames: no native recursion, whatever the nesting of parameter
/// entities.
#[allow(clippy::too_many_arguments)]
pub(crate) fn read_all(
    tr: &Tree,
    st: &mut St,
    ca: &mut Cache,
    f: usize,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(fa): Ghost<Set<Seq<u32>>>,
) -> (res: (RdX, Ghost<Seq<u32>>, Ghost<nat>))
    requires
        tree_ok(tr, tv, nm),
        tv.len() > 0,
        st_ok(tr, old(st), Seq::empty(), Seq::empty(), Seq::empty(), nm, tv),
        !old(st).cut,
        cache_ok(tr, old(ca), Seq::empty(), old(st).epoch as nat, false, sa, tv, nm, fa),
        rbound(old(ca), tr, sa, tv),
        closed(fa),
        good(Seq::empty(), fa),
        2 * fa.len() + 1 < f,
        f < usize::MAX,
        fam(tv[0]).subset_of(fa),
    ensures
        crate::bind::rd_matches(res.0, res.1@, final(st).cut, read_text(f as nat, sa, Seq::empty(), Seq::empty(), false, Seq::empty(), tv[0])),
        res.0 is Ok ==> crate::getab::ge_ok(tr, &final(st).ge, res.1@, tv),
        rbound(final(ca), tr, sa, tv),
        res.2@ <= (crate::bindcache::BIND_K as nat) * wt(final(ca), tv) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (
        crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int),
{
    proof {
        crate::bind::lemma_tree_node(tr, tv, nm, 0);
    }
    if !tr.infos[0].ok {
        proof {
            reveal(crate::dtree::info_ok);
            assert(Seq::<u32>::empty() + Seq::<u32>::empty() =~= Seq::<u32>::empty());
            lemma_xsum_le(tv, none(), tv.len() as int);
            assert((crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int) >= 0) by (nonlinear_arith)
                requires
                    (crate::bindcache::BIND_K as nat) == 1000,
                    xsum(tv, none(), tv.len() as int) >= 0,
            ;
            assert((crate::bindcache::BIND_K as nat) * wt(ca, tv) >= 0) by (nonlinear_arith)
                requires
                    (crate::bindcache::BIND_K as nat) == 1000,
                    wt(ca, tv) >= 0,
            ;
            assert((crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) >= 1) by (nonlinear_arith)
                requires
                    (crate::bindcache::BIND_K as nat) == 1000,
            ;
            assert(1 <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int));
        }
        return (RdX::Ok, Ghost(Seq::empty()), Ghost(1));
    }
    let mut frames: Vec<Frame> = Vec::new();
    frames.push(Frame { k: 0, q: 0, f, refs: false, i: 0, c: 0, cut_x: false, epoch_x: 0 });
    let ghost mut g = GS {
        frs: seq![GF { pre0: Seq::empty(), own0: Seq::empty(), cut0: false, acc: Seq::empty(), st: Seq::empty(), sst: *st, sca: *ca }],
        pre: Seq::empty(),
        own: Seq::empty(),
        stack: Seq::empty(),
        cost: 1,
    };
    let ghost ff = f as nat;
    proof {
        assert(frames@ =~= seq![Frame { k: 0, q: 0, f: f, refs: false, i: 0, c: 0, cut_x: false, epoch_x: 0 }]);
        lemma_mach_init(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
        lemma_cost_now(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
    }
    let ghost bnd = cap(sa, tv);
    let mut fin = false;
    while !fin
        invariant
            mach_ok(tr, st, ca, frames@, g, ff, sa, tv, nm, fa),
            g.cost <= bnd,
            bnd == cap(sa, tv),
            ff == f as nat,
            frames@.len() >= 1,
            fin ==> frames@.len() == 1 && frames@[0].q == itm(tr, frames@[0].k as int).len(),
        decreases bnd - g.cost + (if fin { 0int } else { 1int }),
    {
        let t = frames.len() - 1;
        let e = frames[t];
        proof {
            lemma_mach_top(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
            assert(frames@.last() == e);
        }
        let n_items = tr.infos[e.k].items.len();
        if e.q == n_items {
            if t == 0 {
                fin = true;
            } else {
                let Ghost(g2) = m_pop(tr, st, ca, &mut frames, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                proof {
                    g = g2;
                }
            }
        } else {
            let kind = tr.infos[e.k].items[e.q].kind;
            proof {
                crate::bind::lemma_node_item(tr, tv, nm, e.k as int, e.q as int);
            }
            match kind {
                Part::S => {
                    let Ghost(g2) = m_space(tr, st, ca, &mut frames, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                    proof {
                        g = g2;
                    }
                },
                Part::Decl => {
                    let Ghost(g2) = m_decl(tr, st, ca, &mut frames, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                    proof {
                        g = g2;
                    }
                },
                _ => {
                    let (mr, Ghost(g2)) = m_ref(tr, st, ca, &mut frames, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                    match mr {
                        MR::Go => {
                            proof {
                                g = g2;
                            }
                        },
                        MR::Stop(x) => {
                            proof {
                                assert(mach_ok(tr, st, ca, frames@, g, ff, sa, tv, nm, fa));
                                assert(whole(sa, tv, frames@.last(), g.frs.last()) == rd_of(x));
                                lemma_mach_stop(tr, st, ca, frames@, g, ff, sa, tv, nm, fa, rd_of(x));
                                lemma_cost_now(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
                                assert(ff == f as nat);
                                assert(g.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int));
                            }
                            return (x, Ghost(Seq::empty()), Ghost(g.cost));
                        },
                        MR::Hit { i, c } => {
                            let Ghost(g3) = m_hit(tr, st, ca, &mut frames, i, c, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                            proof {
                                g = g3;
                            }
                        },
                        MR::Push { i, c } => {
                            let Ghost(g3) = m_push(tr, st, ca, &mut frames, i, c, Ghost(g), Ghost(ff), sa, Ghost(tv), Ghost(nm), Ghost(fa));
                            proof {
                                g = g3;
                            }
                        },
                    }
                },
            }
        }
        proof {
            lemma_cost_now(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
        }
    }
    proof {
        lemma_mach_done(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
        lemma_mach_top(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
        lemma_cost_now(tr, st, ca, frames@, g, ff, sa, tv, nm, fa);
        assert(g.cost <= (crate::bindcache::BIND_K as nat) * wt(ca, tv) + (crate::bindcache::BIND_K as nat) * (tv[0].len() + 1) + (crate::bindcache::BIND_K as nat) * xsum(tv, none(), tv.len() as int));
        assert(crate::getab::ge_ok(tr, &st.ge, g.pre, tv)) by {
            reveal(mach_ok);
            reveal(st_ok);
        }
    }
    (RdX::Ok, Ghost(g.pre), Ghost(g.cost))
}

} // verus!
