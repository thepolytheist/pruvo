//! The budgeted reading of the internal subset as a machine (decision 0018, step 5d): the frames of
//! `bindstack`, without the cache, each with where its budgeted reading started (`pre0`, `own0`,
//! `cut0`, `m0`) and what it has emitted (`acc`). A frame's whole reading is `params::read_text_b`
//! of its node at fuel `lim.0 + 1 - j`, `j` its depth: a reference included at depth `lim.0` already
//! exceeds the depth limit, so the fuel never runs out. A suspended frame is at a reference, and its
//! reading goes on through the replacement text (`ref_rest_b`).

use crate::bind::{NONE, St, Tree};
#[cfg(verus_only)]
use crate::bind::{own_run, st_ok, tree_ok};
#[cfg(verus_only)]
use crate::bindstack::{after_of, itm, rest_of};
#[cfg(verus_only)]
use crate::dtree::sub;
#[cfg(verus_only)]
use crate::gepos::{gpos_ok, lemma_gpos_fill, lemma_gpos_grow, lemma_gpos_more};
#[cfg(verus_only)]
use crate::readb::wrap_b;
use crate::skeleton::Part;
#[cfg(verus_only)]
use pruvo_spec::common::space;
#[cfg(verus_only)]
use pruvo_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::bind::atoms;
#[cfg(verus_only)]
use pruvo_spec::interp::dfltlegal::decls;
#[cfg(verus_only)]
use pruvo_spec::interp::grammar::lemma_plus_class;
use pruvo_spec::interp::params::ReadBX;
#[cfg(verus_only)]
use pruvo_spec::interp::params::{lemma_prepend_b, mv, prepend_b, rbx_view};
use pruvo_spec::model::Limit;
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, first_over, measure_inc, read_text_b};
use pruvo_spec::rules::Rule;
use vstd::prelude::*;

verus! {

/// A frame: the node `k` being read and its next item `q`; while a frame for a replacement text is
/// above it, the reference being read: name number `i`, node `c`.
#[derive(Clone, Copy)]
pub struct FB {
    pub k: usize,
    pub q: usize,
    pub i: usize,
    pub c: usize,
}

/// A frame's ghost part: where its budgeted reading started (`pre0`, `own0`, `cut0`, `m0`), what it
/// has emitted (`acc`), its stack (`st`), and, while suspended, the cutoff flag and measure just
/// before its reference (`cutx`, `mx`).
pub struct GB {
    pub pre0: Seq<u32>,
    pub own0: Seq<u32>,
    pub cut0: bool,
    pub m0: (nat, nat, nat),
    pub acc: Seq<u32>,
    pub st: Seq<Seq<u32>>,
    pub cutx: bool,
    pub mx: (nat, nat, nat),
}

/// The machine's ghost state: the frames' ghost parts, the spec's state `(pre, own, stack, m)` of
/// the reading so far, and its cost.
pub struct GSB {
    pub frs: Seq<GB>,
    pub pre: Seq<u32>,
    pub own: Seq<u32>,
    pub stack: Seq<Seq<u32>>,
    pub m: (nat, nat, nat),
    pub cost: nat,
}

/// The fuel of the frame at depth `j`.
pub open spec fn fuel_of(lim: (nat, nat, nat), j: int) -> nat {
    (lim.0 + 1 - j) as nat
}

/// A frame's whole reading: `read_text_b` of its node from where it started.
pub open spec fn whole_b(sa: bool, lim: (nat, nat, nat), tv: Seq<Seq<u32>>, e: FB, g: GB, j: int) -> ReadB {
    read_text_b(fuel_of(lim, j), sa, lim, g.pre0, g.own0, g.cut0, g.st, g.m0, tv[e.k as int])
}

/// The budgeted reading of a text that starts with a reference to the internal entity `nn` with
/// replacement text `r`, read at the measure `m`, followed by `af`: the replacement text, counted
/// at the depth one more than the stack and read between two spaces, then the rest.
pub open spec fn ref_rest_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    p: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    m: (nat, nat, nat),
    nn: Seq<u32>,
    r: Seq<u32>,
    af: Seq<u32>,
) -> ReadB {
    match wrap_b(read_text_b((f - 1) as nat, sa, lim, p + str(" "), own, cut, st.push(nn), measure_inc(m, st.len() + 1, r), r)) {
        ReadB::Ok(o, c1, m2) => prepend_b(o, read_text_b(f, sa, lim, p + o, own, c1, st, m2, af)),
        other => other,
    }
}

/// The facts of frame `j` that the reading above it does not change.
pub open spec fn frb_ok(
    tr: &Tree,
    fv: Seq<FB>,
    frs: Seq<GB>,
    j: int,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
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
    &&& j <= lim.0
    &&& j <= stack.len()
    &&& g.st == stack.subrange(0, j)
    &&& wfc_pes_in_internal_subset()(rest_of(tr, tv, k, e.q as int))
    &&& j == 0 ==> e.k == 0 && g.pre0 == Seq::<u32>::empty() && g.own0 == Seq::<u32>::empty() && !g.cut0 && g.m0 == (
    0nat,
    0nat,
    0nat,
    )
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
        &&& !g.st.contains(nn)
        &&& e.c == fv[j + 1].k
        &&& frs[j + 1].pre0 == p + str(" ")
        &&& frs[j + 1].cut0 == g.cutx
        &&& frs[j + 1].m0 == measure_inc(g.mx, (j + 1) as nat, tv[e.c as int])
        &&& whole_b(sa, lim, tv, e, g, j) == prepend_b(
            g.acc,
            ref_rest_b(fuel_of(lim, j), sa, lim, p, own, g.cutx, g.st, g.mx, nn, tv[e.c as int], after_of(tr, tv, k, e.q as int)),
        )
        &&& wfc_pes_in_internal_subset()(after_of(tr, tv, k, e.q as int))
        &&& crate::dtree::pos(itm(tr, k), e.q + 1, tv[k].len() as int) == itm(tr, k)[e.q as int].end
    }
}

/// The steps per character of text read, and per inclusion, of the budgeted reading.
pub const RK: u64 = 1000;

/// The text the frames `fv` have left to read.
pub open spec fn rsum(tr: &Tree, tv: Seq<Seq<u32>>, fv: Seq<FB>) -> nat
    decreases fv.len(),
{
    if fv.len() == 0 {
        0
    } else {
        rsum(tr, tv, fv.drop_last()) + rest_of(tr, tv, fv.last().k as int, fv.last().q as int).len()
    }
}

/// The budgeted reading's cost bound with the measure `m`: `RK` steps per character of the
/// internal subset, per character of replacement text included, and three per inclusion.
pub open spec fn cap_b(tv: Seq<Seq<u32>>, m: (nat, nat, nat)) -> nat {
    (RK as nat) * (tv[0].len() + m.2 + 3 * m.1) + (RK as nat)
}

/// The machine's invariant: every frame's facts, the top frame's reading so far, the state, and
/// the measure within the budget.
#[verifier::opaque]
pub open spec fn mb_ok(
    tr: &Tree,
    st: &St,
    fv: Seq<FB>,
    g: GSB,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
) -> bool {
    let t = fv.len() - 1;
    let top = fv[t];
    let gt = g.frs[t];
    &&& fv.len() >= 1
    &&& g.frs.len() == fv.len()
    &&& g.stack.len() == t
    &&& tree_ok(tr, tv, nm)
    &&& forall|j: int| 0 <= j <= t ==> frb_ok(tr, fv, g.frs, j, sa, lim, tv, nm, g.own, g.stack)
    &&& g.pre == gt.pre0 + gt.acc
    &&& whole_b(sa, lim, tv, top, gt, t) == prepend_b(
        gt.acc,
        read_text_b(fuel_of(lim, t), sa, lim, g.pre, g.own, st.cut, g.stack, g.m, rest_of(tr, tv, top.k as int, top.q as int)),
    )
    &&& st_ok(tr, st, g.pre, g.own, g.stack, nm, tv)
    &&& first_over(g.m, lim) is None
    &&& g.cost + (RK as nat) * rsum(tr, tv, fv) <= cap_b(tv, g.m)
}

/// A reading that does not succeed in the frame at `j` is the reading of every frame below it:
/// each suspended frame's reading goes on only after its reference's replacement text is read.
pub proof fn lemma_unwind_b(
    tr: &Tree,
    fv: Seq<FB>,
    frs: Seq<GB>,
    j: int,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    r: ReadB,
)
    requires
        0 <= j < fv.len(),
        frs.len() == fv.len(),
        stack.len() == fv.len() - 1,
        forall|i: int| 0 <= i < fv.len() ==> frb_ok(tr, fv, frs, i, sa, lim, tv, nm, own, stack),
        whole_b(sa, lim, tv, fv[j], frs[j], j) == r,
        !(r is Ok),
    ensures
        whole_b(sa, lim, tv, fv[0], frs[0], 0) == r,
    decreases j,
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    if j > 0 {
        let i = j - 1;
        assert(frb_ok(tr, fv, frs, i, sa, lim, tv, nm, own, stack));
        assert(frb_ok(tr, fv, frs, j, sa, lim, tv, nm, own, stack));
        let e = fv[i];
        let g = frs[i];
        let nn = nm[e.i as int];
        assert(frs[j].st == stack.subrange(0, j));
        assert(stack.subrange(0, j) =~= stack.subrange(0, i).push(stack[i]));
        assert(g.st.len() + 1 == j);
        assert(whole_b(sa, lim, tv, fv[j], frs[j], j) == read_text_b(
            (fuel_of(lim, i) - 1) as nat,
            sa,
            lim,
            g.pre0 + g.acc + str(" "),
            own,
            g.cutx,
            g.st.push(nn),
            measure_inc(g.mx, g.st.len() + 1, tv[e.c as int]),
            tv[e.c as int],
        ));
        assert(whole_b(sa, lim, tv, e, g, i) == r);
        lemma_unwind_b(tr, fv, frs, i, sa, lim, tv, nm, own, stack, r);
    }
}

// --- Emitting ---------------------------------------------------------------------------------------

/// Appends `t[a..b]` to `out`: one step per character.
pub fn emit(out: &mut Vec<u32>, t: &[u32], a: usize, b: usize) -> (c: Ghost<nat>)
    requires
        a <= b <= t@.len(),
    ensures
        final(out)@ == old(out)@ + t@.subrange(a as int, b as int),
        c@ <= 2 * (b - a) + 1,
{
    let ghost o0 = out@;
    let mut j = a;
    while j < b
        invariant
            a <= j <= b <= t@.len(),
            out@ == o0 + t@.subrange(a as int, j as int),
        decreases b - j,
    {
        out.push(t[j]);
        proof {
            assert(t@.subrange(a as int, j + 1) =~= t@.subrange(a as int, j as int).push(t@[j as int]));
        }
        j += 1;
    }
    Ghost((2 * (b - a) + 1) as nat)
}

/// The ghost state after the top frame emits `w`, with the internal subset's own declarations
/// `own2`.
pub open spec fn advb(g: GSB, w: Seq<u32>, own2: Seq<u32>, cost2: nat) -> GSB {
    let t = g.frs.len() - 1;
    let gt = g.frs[t];
    GSB {
        frs: g.frs.update(t, GB { acc: gt.acc + w, ..gt }),
        pre: g.pre + w,
        own: own2,
        stack: g.stack,
        m: g.m,
        cost: cost2,
    }
}

/// The frames below the top keep their facts when the top frame moves to its next item and emits,
/// and the internal subset's own declarations change only at the top level.
proof fn lemma_below_keep(
    tr: &Tree,
    fv: Seq<FB>,
    g: GSB,
    fv2: Seq<FB>,
    g2: GSB,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        g.frs.len() == fv.len(),
        g.stack.len() == fv.len() - 1,
        forall|j: int| 0 <= j < fv.len() - 1 ==> frb_ok(tr, fv, g.frs, j, sa, lim, tv, nm, g.own, g.stack),
        fv2.len() == fv.len(),
        g2.frs.len() == g.frs.len(),
        forall|j: int| 0 <= j < fv.len() - 1 ==> fv2[j] == fv[j] && g2.frs[j] == g.frs[j],
        fv2.last().k == fv.last().k,
        g2.frs.last().pre0 == g.frs.last().pre0,
        g2.frs.last().cut0 == g.frs.last().cut0,
        g2.frs.last().m0 == g.frs.last().m0,
        g2.stack == g.stack,
        fv.len() > 1 ==> g2.own == g.own,
    ensures
        forall|j: int| 0 <= j < fv.len() - 1 ==> frb_ok(tr, fv2, g2.frs, j, sa, lim, tv, nm, g2.own, g2.stack),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    assert forall|j: int| 0 <= j < fv.len() - 1 implies frb_ok(tr, fv2, g2.frs, j, sa, lim, tv, nm, g2.own, g2.stack) by {
        assert(frb_ok(tr, fv, g.frs, j, sa, lim, tv, nm, g.own, g.stack));
        let t = fv.len() - 1;
        if j + 1 < t {
            assert(fv2[j + 1] == fv[j + 1] && g2.frs[j + 1] == g.frs[j + 1]);
        } else {
            assert(fv2[j + 1] == fv2.last());
            assert(g2.frs[j + 1] == g2.frs.last());
        }
    }
}


/// Replacing the top frame changes what is left to read by the difference of the two frames'.
proof fn lemma_rsum_top(tr: &Tree, tv: Seq<Seq<u32>>, fv: Seq<FB>, e2: FB)
    requires
        fv.len() >= 1,
    ensures
        rsum(tr, tv, fv.update(fv.len() - 1, e2)) + rest_of(tr, tv, fv.last().k as int, fv.last().q as int).len() == rsum(tr, tv, fv)
            + rest_of(tr, tv, e2.k as int, e2.q as int).len(),
        rsum(tr, tv, fv.push(e2)) == rsum(tr, tv, fv) + rest_of(tr, tv, e2.k as int, e2.q as int).len(),
{
    let t = fv.len() - 1;
    let fv2 = fv.update(t, e2);
    assert(fv2.drop_last() =~= fv.drop_last());
    assert(fv2.last() == e2);
    assert(fv.push(e2).drop_last() =~= fv);
}

/// The top frame moves past an item that emits `o1`, with the internal subset's own declarations
/// `own1` after it, when the reading of its rest goes on after the item in the same cutoff state
/// and measure.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_adv(
    tr: &Tree,
    st: &St,
    st2: &St,
    fv: Seq<FB>,
    g: GSB,
    o1: Seq<u32>,
    own1: Seq<u32>,
    cost2: nat,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        mb_ok(tr, st, fv, g, sa, lim, tv, nm),
        fv.last().q < itm(tr, fv.last().k as int).len(),
        fv.last().q < usize::MAX,
        ({
            let t = fv.len() - 1;
            let k = fv[t].k as int;
            let q = fv[t].q as int;
            let f = fuel_of(lim, t);
            &&& wfc_pes_in_internal_subset()(rest_of(tr, tv, k, q + 1))
            &&& read_text_b(f, sa, lim, g.pre, g.own, st.cut, g.stack, g.m, rest_of(tr, tv, k, q)) == prepend_b(
                o1,
                read_text_b(f, sa, lim, g.pre + o1, own1, st2.cut, g.stack, g.m, rest_of(tr, tv, k, q + 1)),
            )
        }),
        fv.len() > 1 ==> own1 == g.own,
        st_ok(tr, st2, g.pre + o1, own1, g.stack, nm, tv),
        cost2 + (RK as nat) * rest_of(tr, tv, fv.last().k as int, fv.last().q as int + 1).len() <= g.cost + (RK as nat) * rest_of(
            tr,
            tv,
            fv.last().k as int,
            fv.last().q as int,
        ).len(),
    ensures
        ({
            let t = fv.len() - 1;
            let e = fv[t];
            mb_ok(tr, st2, fv.update(t, FB { q: (e.q + 1) as usize, ..e }), advb(g, o1, own1, cost2), sa, lim, tv, nm)
        }),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    reveal(mb_ok);
    let t = fv.len() - 1;
    let e0 = fv[t];
    let e = FB { q: (e0.q + 1) as usize, ..e0 };
    let fv2 = fv.update(t, e);
    let g2 = advb(g, o1, own1, cost2);
    let gt = g.frs[t];
    let k = e0.k as int;
    let q = e0.q as int;
    let f = fuel_of(lim, t);
    assert(fv.last() == fv[t]);
    assert(frb_ok(tr, fv, g.frs, t, sa, lim, tv, nm, g.own, g.stack));
    lemma_prepend_b(gt.acc, o1, read_text_b(f, sa, lim, g.pre + o1, own1, st2.cut, g.stack, g.m, rest_of(tr, tv, k, q + 1)));
    assert(g.pre + o1 =~= gt.pre0 + (gt.acc + o1));
    lemma_below_keep(tr, fv, g, fv2, g2, sa, lim, tv, nm);
    assert(frb_ok(tr, fv2, g2.frs, t, sa, lim, tv, nm, g2.own, g2.stack));
    assert(whole_b(sa, lim, tv, e, g2.frs[t], t) == whole_b(sa, lim, tv, e0, gt, t)) by {
        reveal(whole_b);
    }
    assert(fv2[t] == e);
    lemma_rsum_top(tr, tv, fv, e);
}

// --- White space --------------------------------------------------------------------------------------

/// **A run of white space** at the top frame: emitted, and the reading goes on after it.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn mb_space(
    tr: &Tree,
    st: &St,
    frames: &mut Vec<FB>,
    out: &mut Vec<u32>,
    Ghost(g): Ghost<GSB>,
    sa: bool,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (r: Ghost<GSB>)
    requires
        mb_ok(tr, st, old(frames)@, g, sa, lim, tv, nm),
        old(out)@ == g.pre,
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::S,
    ensures
        mb_ok(tr, st, final(frames)@, r@, sa, lim, tv, nm),
        final(out)@ == r@.pre,
        final(frames)@.len() == old(frames)@.len(),
        r@.m == g.m,
        r@.stack == g.stack,
        r@.cost >= g.cost + 1,
        old(out)@.len() <= final(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    proof {
        reveal(mb_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost w = sub(tk, it);
    proof {
        assert(fv.last() == fv[t as int]);
        assert(frb_ok(tr, fv, g.frs, t as int, sa, lim, tv, nm, g.own, g.stack));
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        assert(rest_of(tr, tv, k, q) == tk.subrange(it.start as int, n));
        crate::bind::lemma_step_space(tr, st, 0, sa, g.pre, g.own, g.stack, tv, nm, k, q);
        let u = tk.subrange(it.start as int, n);
        let l = it.end - it.start;
        assert(u.subrange(0, l) =~= w);
        assert(u.subrange(l, u.len() as int) =~= tk.subrange(it.end as int, n));
        assert(crate::skeleton::item_ok(tk, it));
        lemma_plus_class(space(), w);
        assert forall|z: int| 0 <= z < l implies space()(#[trigger] u[z]) by {
            assert(w[z] == u[z]);
        }
        crate::readb::lemma_read_spaces_b(fuel_of(lim, t as int), sa, lim, g.pre, g.own, st.cut, g.stack, g.m, u, l);
    }
    let ni = tr.infos[e.k].items.len();
    let it_x = tr.infos[e.k].items[e.q];
    let Ghost(c) = emit(out, tr.texts[e.k].as_slice(), it_x.start, it_x.end);
    proof {
        assert(e.q < ni);
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        assert(it.start < it.end);
        lemma_adv(tr, st, st, fv, g, w, own_run(g.stack, g.own, w), g.cost + c + 1, sa, lim, tv, nm);
    }
    e.q += 1;
    frames.set(t, e);
    let ghost g2 = advb(g, w, own_run(g.stack, g.own, w), g.cost + c + 1);
    proof {
        assert(frames@ == fv.update(t as int, e));
    }
    Ghost(g2)
}

// --- A declaration ------------------------------------------------------------------------------------

/// **A declaration** at the top frame: recorded in the tables (`bind::step_decl`), emitted unless
/// skipped after the cutoff, and the reading goes on after it.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn mb_decl(
    tr: &Tree,
    st: &mut St,
    frames: &mut Vec<FB>,
    out: &mut Vec<u32>,
    gend: &mut Vec<usize>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(g): Ghost<GSB>,
    sa: bool,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (r: (Ghost<GSB>, Ghost<Seq<int>>))
    requires
        gpos_ok(old(st).ge.gk@, old(st).ge.gnm@, gs, old(gend)@, g.pre),
        mb_ok(tr, old(st), old(frames)@, g, sa, lim, tv, nm),
        old(out)@ == g.pre,
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::Decl,
    ensures
        mb_ok(tr, final(st), final(frames)@, r.0@, sa, lim, tv, nm),
        final(out)@ == r.0@.pre,
        final(frames)@.len() == old(frames)@.len(),
        r.0@.m == g.m,
        r.0@.stack == g.stack,
        r.0@.cost >= g.cost + 1,
        old(out)@.len() <= final(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        gpos_ok(final(st).ge.gk@, final(st).ge.gnm@, r.1@, final(gend)@, final(out)@),
        final(st).ge.gnm == old(st).ge.gnm,
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    hide(crate::bind::decl_out);
    proof {
        reveal(mb_ok);
    }
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost tk = tv[k];
    let ghost n = tk.len() as int;
    let ghost it = itm(tr, k)[q];
    let ghost w = sub(tk, it);
    let ghost cut0 = st.cut;
    let ghost old_st = *st;
    proof {
        assert(fv.last() == fv[t as int]);
        assert(frb_ok(tr, fv, g.frs, t as int, sa, lim, tv, nm, g.own, g.stack));
        crate::bind::lemma_tree_node(tr, tv, nm, k);
        crate::bind::lemma_node_item(tr, tv, nm, k, q);
        assert(rest_of(tr, tv, k, q) == tk.subrange(it.start as int, n));
        let u = tk.subrange(it.start as int, n);
        let l = it.end - it.start;
        assert(u.subrange(0, l) =~= w);
        assert(u.subrange(l, u.len() as int) =~= tk.subrange(it.end as int, n));
        assert(crate::skeleton::item_ok(tk, it));
        assert(crate::skeleton::part_lang(Part::Decl) == pruvo_spec::dtd::p_markupdecl());
        crate::readb::lemma_read_decl_b(fuel_of(lim, t as int), sa, lim, g.pre, g.own, st.cut, g.stack, g.m, u, l);
    }
    let it_x = tr.infos[e.k].items[e.q];
    let ghost mut c0: nat = 0;
    let skip = if st.cut {
        let (b, Ghost(c)) = crate::bind::is_ent_or_att(tr.texts[e.k].as_slice(), it_x.start, it_x.end);
        proof {
            c0 = c;
        }
        b
    } else {
        false
    };
    proof {
        lemma_st_ge(tr, &old_st, g.pre, g.own, g.stack, nm, tv);
        assert(old_st.ge.gk@.len() == old_st.ge.gnm@.len());
    }
    let gid = tr.gids[e.k][e.q];
    let was = match gid {
        Some(gi) => gi < st.ge.gk.len() && st.ge.gk[gi] == NONE,
        None => false,
    };
    let ghost gk0 = st.ge.gk@;
    let (Ghost(o1), Ghost(own1), Ghost(c1)) = crate::bind::step_decl(
        tr,
        e.k,
        e.q,
        st,
        0,
        sa,
        t,
        Ghost(g.pre),
        Ghost(g.own),
        Ghost(g.stack),
        Ghost(tv),
        Ghost(nm),
    );
    proof {
        reveal(crate::bind::decl_out);
        reveal(crate::bind::own_is);
        assert(tr.texts@[k]@.subrange(it_x.start as int, it_x.end as int) == w);
    }
    let ghost mut c2: nat = 0;
    if !skip {
        let Ghost(c) = emit(out, tr.texts[e.k].as_slice(), it_x.start, it_x.end);
        proof {
            c2 = c;
        }
    } else {
        proof {
            assert(o1 =~= Seq::<u32>::empty());
            assert(out@ + o1 =~= out@);
        }
    }
    proof {
        lemma_st_ge(tr, st, g.pre + o1, own1, g.stack, nm, tv);
        crate::atroots::lemma_atoms_decls(g.pre);
        assert(o1 == w || o1.len() == 0);
    }
    let Ghost(gs2) = note_fill(tr, st, gend, e.k, e.q, was, out.len(), Ghost(gk0), Ghost(gs), Ghost(g.pre), Ghost(o1), Ghost(w), Ghost(tv));
    let ni = tr.infos[e.k].items.len();
    proof {
        assert(e.q < ni);
        assert(rest_of(tr, tv, k, q + 1) == tk.subrange(it.end as int, n));
        assert(it.start < it.end);
        lemma_adv(tr, &old_st, st, fv, g, o1, own1, g.cost + c0 + c1 + c2 + 2, sa, lim, tv, nm);
    }
    e.q += 1;
    frames.set(t, e);
    let ghost g2 = advb(g, o1, own1, g.cost + c0 + c1 + c2 + 2);
    proof {
        assert(frames@ == fv.update(t as int, e));
    }
    (Ghost(g2), Ghost(gs2))
}

// --- A reference -------------------------------------------------------------------------------------

/// The ghost state after the top frame, at its reference to `nn`, includes the replacement text
/// with the measure `m1`: a frame for it on top, starting after a space.
pub open spec fn pushb(g: GSB, cut: bool, nn: Seq<u32>, m1: (nat, nat, nat), cost2: nat) -> GSB {
    let t = g.frs.len() - 1;
    let gt = g.frs[t];
    GSB {
        frs: g.frs.update(t, GB { cutx: cut, mx: g.m, ..gt }).push(
            GB {
                pre0: g.pre + str(" "),
                own0: g.own,
                cut0: cut,
                m0: m1,
                acc: Seq::empty(),
                st: g.stack.push(nn),
                cutx: false,
                mx: (0nat, 0nat, 0nat),
            },
        ),
        pre: g.pre + str(" "),
        own: g.own,
        stack: g.stack.push(nn),
        m: m1,
        cost: cost2,
    }
}

/// The reference at the top frame, by the cases of `params::read_item_b`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
proof fn lemma_ref_at(
    tr: &Tree,
    st: &St,
    fv: Seq<FB>,
    g: GSB,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
) -> (i: usize)
    requires
        fv.len() >= 1,
        mb_ok(tr, st, fv, g, sa, lim, tv, nm),
        fv.last().q < itm(tr, fv.last().k as int).len(),
        itm(tr, fv.last().k as int)[fv.last().q as int].kind == Part::PERef,
    ensures
        ({
            let t = fv.len() - 1;
            let e = fv[t];
            let k = e.k as int;
            let q = e.q as int;
            let f = fuel_of(lim, t);
            let nn = nm[i as int];
            let rest = rest_of(tr, tv, k, q);
            let af = rest_of(tr, tv, k, q + 1);
            let gt = g.frs[t];
            &&& tr.ids@[k]@[q] == Some(i)
            &&& i < nm.len()
            &&& f >= 1
            &&& t <= lim.0
            &&& wfc_pes_in_internal_subset()(af)
            &&& af == after_of(tr, tv, k, q)
            &&& crate::dtree::pos(itm(tr, k), q + 1, tv[k].len() as int) == itm(tr, k)[q].end
            &&& st.tb.pe_int@.len() == nm.len() && st.tb.own_dec@.len() == nm.len() && st.tb.on_st@.len() == nm.len()
            &&& (sa && t == 0 && !st.tb.own_dec@[i as int]) ==> whole_b(sa, lim, tv, e, gt, t) == ReadB::Fail(Rule::WfcEntityDeclared)
            &&& !(sa && t == 0 && !st.tb.own_dec@[i as int]) && st.tb.pe_int@[i as int] == NONE ==> read_text_b(
                f,
                sa,
                lim,
                g.pre,
                g.own,
                st.cut,
                g.stack,
                g.m,
                rest,
            ) == read_text_b(f, sa, lim, g.pre, g.own, st.cut || !sa, g.stack, g.m, af)
            &&& !(sa && t == 0 && !st.tb.own_dec@[i as int]) && st.tb.pe_int@[i as int] != NONE ==> {
                let c = st.tb.pe_int@[i as int];
                let r = tv[c as int];
                &&& c < tv.len()
                &&& (st.tb.on_st@[i as int] ==> whole_b(sa, lim, tv, e, gt, t) == ReadB::Fail(Rule::WfcNoRecursion))
                &&& (!st.tb.on_st@[i as int] && !tr.infos@[c as int].ok ==> whole_b(sa, lim, tv, e, gt, t) == ReadB::Fail(
                    Rule::WfcPeBetweenDeclarations,
                ))
                &&& (!st.tb.on_st@[i as int] && tr.infos@[c as int].ok) ==> {
                    let m1 = measure_inc(g.m, (t + 1) as nat, r);
                    &&& !g.stack.contains(nn)
                    &&& wfc_pes_in_internal_subset()(r)
                    &&& (first_over(m1, lim) matches Some(l) ==> whole_b(sa, lim, tv, e, gt, t) == ReadB::Limit(l))
                    &&& (first_over(m1, lim) is None ==> read_text_b(f, sa, lim, g.pre, g.own, st.cut, g.stack, g.m, rest) == ref_rest_b(
                        f,
                        sa,
                        lim,
                        g.pre,
                        g.own,
                        st.cut,
                        g.stack,
                        g.m,
                        nn,
                        r,
                        af,
                    ))
                }
            }
        }),
{
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    reveal(mb_ok);
    let t = fv.len() - 1;
    let e = fv[t];
    let k = e.k as int;
    let q = e.q as int;
    let tk = tv[k];
    let n = tk.len() as int;
    let it = itm(tr, k)[q];
    let d = sub(tk, it);
    let gt = g.frs[t];
    let u = tk.subrange(it.start as int, n);
    let f = fuel_of(lim, t);
    assert(fv.last() == fv[t]);
    assert(frb_ok(tr, fv, g.frs, t, sa, lim, tv, nm, g.own, g.stack));
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_item(tr, tv, nm, k, q);
    crate::bind::lemma_tree_id(tr, tv, nm, k, q);
    assert(rest_of(tr, tv, k, q) == u);
    assert(u.subrange(0, it.end - it.start) =~= d);
    assert(u.subrange(it.end - it.start, u.len() as int) =~= tk.subrange(it.end as int, n));
    assert(pruvo_spec::references::p_pe_reference()(d)) by {
        reveal(crate::dtree::info_ok);
    }
    pruvo_spec::interp::references::lemma_pe_reference_shape(d);
    crate::readb::lemma_read_peref_b(f, sa, lim, g.pre, g.own, st.cut, g.stack, g.m, u, it.end - it.start);
    assert(crate::peids::pe_name_of(tk, it) is Some);
    let i = tr.ids@[k]@[q]->Some_0;
    let nn = nm[i as int];
    assert(crate::peids::pe_name_of(tk, it) == Some(nn));
    assert(nn == d.subrange(1, d.len() - 1));
    crate::readb::lemma_ref_cases_b(f, sa, lim, g.pre, g.own, st.cut, g.stack, g.m, d, nn);
    assert(crate::bind::tables_ok(&st.tb, g.pre, g.own, g.stack, nm, tv)) by {
        reveal(st_ok);
    }
    crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, i as int);
    lemma_prepend_b(gt.acc, Seq::empty(), ReadB::Fail(Rule::WfcEntityDeclared));
    lemma_prepend_b(gt.acc, Seq::empty(), ReadB::Fail(Rule::WfcNoRecursion));
    lemma_prepend_b(gt.acc, Seq::empty(), ReadB::Fail(Rule::WfcPeBetweenDeclarations));
    lemma_prepend_b(Seq::empty(), Seq::empty(), read_text_b(f, sa, lim, g.pre, g.own, st.cut || !sa, g.stack, g.m, tk.subrange(it.end as int, n)));
    assert(g.pre + Seq::<u32>::empty() =~= g.pre);
    let c = st.tb.pe_int@[i as int];
    if !(sa && t == 0 && !st.tb.own_dec@[i as int]) && c != NONE {
        crate::bind::lemma_tree_node(tr, tv, nm, c as int);
        if !st.tb.on_st@[i as int] && tr.infos@[c as int].ok {
            reveal(crate::dtree::info_ok);
            let r = tv[c as int];
            let m1 = measure_inc(g.m, (t + 1) as nat, r);
            if let Some(l) = first_over(m1, lim) {
                lemma_prepend_b(gt.acc, Seq::empty(), ReadB::Limit(l));
            }
        } else if !st.tb.on_st@[i as int] {
            reveal(crate::dtree::info_ok);
        }
    }
    i
}

/// After a push, the machine's invariant holds: the parent is suspended at its reference, and the
/// child reads the replacement text from its start.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_push_ok(
    tr: &Tree,
    st0: &St,
    st: &St,
    fv: Seq<FB>,
    g: GSB,
    i: usize,
    c: usize,
    cost2: nat,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        mb_ok(tr, st0, fv, g, sa, lim, tv, nm),
        fv.last().q < itm(tr, fv.last().k as int).len(),
        itm(tr, fv.last().k as int)[fv.last().q as int].kind == Part::PERef,
        tr.ids@[fv.last().k as int]@[fv.last().q as int] == Some(i),
        i < nm.len(),
        st0.tb.pe_int@.len() == nm.len(),
        st0.tb.pe_int@[i as int] == c,
        c < tv.len(),
        tr.infos@[c as int].ok,
        !g.stack.contains(nm[i as int]),
        fv.len() - 1 <= lim.0,
        fuel_of(lim, fv.len() - 1) >= 1,
        first_over(measure_inc(g.m, fv.len() as nat, tv[c as int]), lim) is None,
        read_text_b(
            fuel_of(lim, fv.len() - 1),
            sa,
            lim,
            g.pre,
            g.own,
            st0.cut,
            g.stack,
            g.m,
            rest_of(tr, tv, fv.last().k as int, fv.last().q as int),
        ) == ref_rest_b(
            fuel_of(lim, fv.len() - 1),
            sa,
            lim,
            g.pre,
            g.own,
            st0.cut,
            g.stack,
            g.m,
            nm[i as int],
            tv[c as int],
            after_of(tr, tv, fv.last().k as int, fv.last().q as int),
        ),
        wfc_pes_in_internal_subset()(after_of(tr, tv, fv.last().k as int, fv.last().q as int)),
        crate::dtree::pos(itm(tr, fv.last().k as int), fv.last().q + 1, tv[fv.last().k as int].len() as int) == itm(
            tr,
            fv.last().k as int,
        )[fv.last().q as int].end,
        st.tb.pe_int@ == st0.tb.pe_int@,
        st.tb.pe_dec@ == st0.tb.pe_dec@,
        st.tb.own_dec@ == st0.tb.own_dec@,
        st.tb.on_st@ == st0.tb.on_st@.update(i as int, true),
        st.epoch == st0.epoch,
        st.cut == st0.cut,
        st.ge == st0.ge,
        cost2 <= g.cost + 3 * (RK as nat),
    ensures
        ({
            let t = fv.len() - 1;
            let p = FB { i: i, c: c, ..fv[t] };
            let m1 = measure_inc(g.m, fv.len() as nat, tv[c as int]);
            mb_ok(
                tr,
                st,
                fv.update(t, p).push(FB { k: c, q: 0, i: 0, c: 0 }),
                pushb(g, st0.cut, nm[i as int], m1, cost2),
                sa,
                lim,
                tv,
                nm,
            )
        }),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    hide(ref_rest_b);
    reveal(mb_ok);
    let t = fv.len() - 1;
    let p0 = fv[t];
    let p = FB { i: i, c: c, ..p0 };
    let ch = FB { k: c, q: 0, i: 0, c: 0 };
    let fv2 = fv.update(t, p).push(ch);
    let nn = nm[i as int];
    let r = tv[c as int];
    let m1 = measure_inc(g.m, fv.len() as nat, r);
    let g2 = pushb(g, st0.cut, nn, m1, cost2);
    let gt = g.frs[t];
    let sp = str(" ");
    let pre2 = g.pre + sp;
    let s2 = g.stack.push(nn);
    assert(fv.last() == fv[t]);
    assert(frb_ok(tr, fv, g.frs, t, sa, lim, tv, nm, g.own, g.stack));
    crate::bind::lemma_tree_node(tr, tv, nm, c as int);
    crate::bind::lemma_node_ends(tr, tv, nm, c as int);
    assert(rest_of(tr, tv, c as int, 0) =~= r);
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    // The frames below the parent.
    assert forall|j: int| 0 <= j < t implies frb_ok(tr, fv2, g2.frs, j, sa, lim, tv, nm, g2.own, g2.stack) by {
        assert(frb_ok(tr, fv, g.frs, j, sa, lim, tv, nm, g.own, g.stack));
        assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
        assert(s2.subrange(0, j) =~= g.stack.subrange(0, j));
        if j + 1 < t {
            assert(fv2[j + 1] == fv[j + 1] && g2.frs[j + 1] == g.frs[j + 1]);
        } else {
            assert(fv2[j + 1] == p && g2.frs[j + 1] == GB { cutx: st0.cut, mx: g.m, ..gt });
        }
    }
    // The parent, suspended at its reference.
    assert(gt.st == g.stack.subrange(0, t));
    assert(g.stack.subrange(0, t) =~= g.stack);
    assert(s2.subrange(0, t) =~= g.stack);
    assert(whole_b(sa, lim, tv, p, g2.frs[t], t) == whole_b(sa, lim, tv, p0, gt, t)) by {
        reveal(whole_b);
    }
    assert(frb_ok(tr, fv2, g2.frs, t, sa, lim, tv, nm, g2.own, g2.stack));
    // The child.
    assert(m1.0 >= fv.len());
    assert(s2.subrange(0, t + 1) =~= s2);
    assert(whole_b(sa, lim, tv, ch, g2.frs[t + 1], t + 1) == read_text_b(fuel_of(lim, t + 1), sa, lim, pre2, g.own, st0.cut, s2, m1, r)) by {
        reveal(whole_b);
    }
    lemma_prepend_b(Seq::empty(), Seq::empty(), read_text_b(fuel_of(lim, t + 1), sa, lim, pre2, g.own, st0.cut, s2, m1, r));
    assert(pre2 =~= pre2 + Seq::<u32>::empty());
    assert(frb_ok(tr, fv2, g2.frs, t + 1, sa, lim, tv, nm, g2.own, g2.stack));
    // The state.
    assert(st_ok(tr, st, pre2, g.own, s2, nm, tv)) by {
        reveal(st_ok);
        crate::bind::lemma_tables_spaces(&st0.tb, g.pre, g.own, g.stack, nm, tv, sp);
        crate::bind::lemma_tables_stack(st0.tb.pe_int@, st0.tb.pe_dec@, st0.tb.own_dec@, st0.tb.on_st@, pre2, g.own, g.stack, nm, tv, i as int);
        crate::getab::lemma_spaces(sp);
        crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, g.pre, sp, tv);
    }
    assert(fv2.len() - 1 == t + 1);
    assert(fv2[t + 1] == ch);
    lemma_rsum_top(tr, tv, fv, p);
    lemma_rsum_top(tr, tv, fv.update(t, p), ch);
}

/// **A reference** at the top frame, by the cases of `params::read_item_b`: a failure or a limit
/// stops the reading (`Some`, the top frame's whole reading); a name not bound to an internal entity
/// is passed, setting the cutoff without `standalone='yes'`; otherwise a frame for the replacement
/// text is pushed, after a space, with the measure of one more inclusion.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn mb_ref(
    tr: &Tree,
    st: &mut St,
    frames: &mut Vec<FB>,
    out: &mut Vec<u32>,
    m: &mut (u64, u64, u64),
    lim: (u64, u64, u64),
    Ghost(g): Ghost<GSB>,
    sa: bool,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (r: (Option<ReadBX>, Ghost<GSB>))
    requires
        mb_ok(tr, old(st), old(frames)@, g, sa, mv(lim), tv, nm),
        old(out)@ == g.pre,
        mv(*old(m)) == g.m,
        old(frames)@.len() >= 1,
        old(frames)@.last().q < itm(tr, old(frames)@.last().k as int).len(),
        itm(tr, old(frames)@.last().k as int)[old(frames)@.last().q as int].kind == Part::PERef,
    ensures
        r.0 is None ==> mb_ok(tr, final(st), final(frames)@, r.1@, sa, mv(lim), tv, nm) && final(out)@ == r.1@.pre && mv(*final(m))
            == r.1@.m && r.1@.cost >= g.cost + 1,
        final(st).ge == old(st).ge,
        old(out)@.len() <= final(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
        r.0 matches Some(x) ==> (x is Fail || x is Limit) && final(frames)@ == old(frames)@ && whole_b(
            sa,
            mv(lim),
            tv,
            old(frames)@.last(),
            g.frs.last(),
            old(frames)@.len() - 1,
        ) == rbx_view(x),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    hide(ref_rest_b);
    let ghost limn = mv(lim);
    let t = frames.len() - 1;
    let mut e = frames[t];
    let ghost fv = frames@;
    let ghost k = e.k as int;
    let ghost q = e.q as int;
    let ghost i0 = lemma_ref_at(tr, st, fv, g, sa, limn, tv, nm);
    proof {
        reveal(mb_ok);
        assert(fv.last() == fv[t as int]);
        assert(g.frs.last() == g.frs[t as int]);
        assert(frb_ok(tr, fv, g.frs, t as int, sa, limn, tv, nm, g.own, g.stack));
        crate::bind::lemma_tree_node(tr, tv, nm, k);
    }
    let i = match tr.ids[e.k][e.q] {
        Some(i) => i,
        None => {
            proof {
                assert(false);
            }
            return (Some(ReadBX::Fuel), Ghost(g));
        },
    };
    if sa && t == 0 && !st.tb.own_dec[i] {
        return (Some(ReadBX::Fail(Rule::WfcEntityDeclared)), Ghost(g));
    }
    let c = st.tb.pe_int[i];
    let ni = tr.infos[e.k].items.len();
    if c == NONE {
        let ghost st0 = *st;
        st.cut = st.cut || !sa;
        let ghost own1 = g.own;
        proof {
            assert(e.q < ni);
            assert(st_ok(tr, st, g.pre + Seq::<u32>::empty(), own1, g.stack, nm, tv)) by {
                reveal(st_ok);
                assert(g.pre + Seq::<u32>::empty() =~= g.pre);
            }
            assert(g.pre + Seq::<u32>::empty() =~= g.pre);
            crate::bind::lemma_tree_node(tr, tv, nm, k);
            crate::bind::lemma_node_item(tr, tv, nm, k, q);
            lemma_prepend_b(Seq::empty(), Seq::empty(), read_text_b(fuel_of(limn, t as int), sa, limn, g.pre, g.own, st.cut, g.stack, g.m, rest_of(tr, tv, k, q + 1)));
            lemma_adv(tr, &st0, st, fv, g, Seq::empty(), own1, g.cost + 2, sa, limn, tv, nm);
        }
        e.q += 1;
        frames.set(t, e);
        let ghost g2 = advb(g, Seq::empty(), own1, g.cost + 2);
        proof {
            assert(frames@ == fv.update(t as int, e));
            assert(out@ == g2.pre);
        }
        return (None, Ghost(g2));
    }
    if st.tb.on_st[i] {
        return (Some(ReadBX::Fail(Rule::WfcNoRecursion)), Ghost(g));
    }
    proof {
        crate::bind::lemma_tree_node(tr, tv, nm, c as int);
    }
    if !tr.infos[c].ok {
        return (Some(ReadBX::Fail(Rule::WfcPeBetweenDeclarations)), Ghost(g));
    }
    let rl = tr.texts[c].len();
    let d = t + 1;
    if d as u64 > lim.0 {
        return (Some(ReadBX::Limit(Limit::EntityExpansionDepth)), Ghost(g));
    }
    if m.1 >= lim.1 {
        return (Some(ReadBX::Limit(Limit::EntityExpansionCount)), Ghost(g));
    }
    if rl as u64 > lim.2 - m.2 {
        return (Some(ReadBX::Limit(Limit::EntityExpansionSize)), Ghost(g));
    }
    let ghost st0 = *st;
    let ghost m1 = measure_inc(g.m, (t + 1) as nat, tv[c as int]);
    st.tb.on_st.set(i, true);
    out.push(0x20);
    let m0 = if m.0 < d as u64 {
        d as u64
    } else {
        m.0
    };
    *m = (m0, m.1 + 1, m.2 + rl as u64);
    e.i = i;
    e.c = c;
    frames.set(t, e);
    frames.push(FB { k: c, q: 0, i: 0, c: 0 });
    let ghost g2 = pushb(g, st0.cut, nm[i as int], m1, g.cost + 3);
    proof {
        assert(mv(*m) == m1);
        assert(frames@ == fv.update(t as int, FB { i: i, c: c, ..fv[t as int] }).push(FB { k: c, q: 0, i: 0, c: 0 }));
        lemma_push_ok(tr, &st0, st, fv, g, i, c, g.cost + 3, sa, limn, tv, nm);
        reveal_strlit(" ");
        assert(str(" ") =~= seq![0x20u32]);
        assert(out@ == g.pre + str(" "));
    }
    (None, Ghost(g2))
}

// --- The end of a replacement text ------------------------------------------------------------------

/// The ghost state after the top frame ends: its output, between two spaces, goes into its
/// parent's, which moves past its reference, and its name leaves the stack.
pub open spec fn popb(g: GSB, cost2: nat) -> GSB {
    let t = g.frs.len() - 1;
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    let o = str(" ") + gc.acc + str(" ");
    GSB {
        frs: g.frs.drop_last().update(t - 1, GB { acc: gp.acc + o, ..gp }),
        pre: g.pre + str(" "),
        own: g.own,
        stack: g.stack.drop_last(),
        m: g.m,
        cost: cost2,
    }
}

/// A frame that has read all its items reads to its whole reading's end: success, with what it
/// emitted.
proof fn lemma_done_b(
    tr: &Tree,
    st: &St,
    fv: Seq<FB>,
    g: GSB,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 1,
        mb_ok(tr, st, fv, g, sa, lim, tv, nm),
        fv.last().q == itm(tr, fv.last().k as int).len(),
    ensures
        whole_b(sa, lim, tv, fv.last(), g.frs.last(), fv.len() - 1) == ReadB::Ok(g.frs.last().acc, st.cut, g.m),
        rest_of(tr, tv, fv.last().k as int, fv.last().q as int).len() == 0,
{
    reveal(mb_ok);
    let t = fv.len() - 1;
    let e = fv[t];
    assert(fv.last() == e);
    assert(g.frs.last() == g.frs[t]);
    assert(frb_ok(tr, fv, g.frs, t, sa, lim, tv, nm, g.own, g.stack));
    let r = rest_of(tr, tv, e.k as int, e.q as int);
    assert(r.len() == 0);
    assert(g.frs[t].acc + Seq::<u32>::empty() =~= g.frs[t].acc);
}

/// After a pop, the machine's invariant holds: the parent goes on after its reference.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_pop_ok(
    tr: &Tree,
    st0: &St,
    st: &St,
    fv: Seq<FB>,
    g: GSB,
    cost2: nat,
    sa: bool,
    lim: (nat, nat, nat),
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        fv.len() >= 2,
        mb_ok(tr, st0, fv, g, sa, lim, tv, nm),
        fv.last().q == itm(tr, fv.last().k as int).len(),
        fv[fv.len() - 2].q < usize::MAX,
        st.tb.pe_int@ == st0.tb.pe_int@,
        st.tb.pe_dec@ == st0.tb.pe_dec@,
        st.tb.own_dec@ == st0.tb.own_dec@,
        st.tb.on_st@ == st0.tb.on_st@.update(fv[fv.len() - 2].i as int, false),
        st.epoch == st0.epoch,
        st.cut == st0.cut,
        st.ge == st0.ge,
        cost2 <= g.cost + 3 * (RK as nat),
    ensures
        ({
            let t = fv.len() - 1;
            let p = fv[t - 1];
            mb_ok(tr, st, fv.drop_last().update(t - 1, FB { q: (p.q + 1) as usize, ..p }), popb(g, cost2), sa, lim, tv, nm)
        }),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    lemma_done_b(tr, st0, fv, g, sa, lim, tv, nm);
    reveal(mb_ok);
    let t = fv.len() - 1;
    let ch = fv[t];
    let p = fv[t - 1];
    let p2 = FB { q: (p.q + 1) as usize, ..p };
    let fv2 = fv.drop_last().update(t - 1, p2);
    let g2 = popb(g, cost2);
    let gc = g.frs[t];
    let gp = g.frs[t - 1];
    let sp = str(" ");
    let o = sp + gc.acc + sp;
    let pp = gp.pre0 + gp.acc;
    let s2 = g.stack.drop_last();
    let nn = nm[p.i as int];
    let k = p.k as int;
    let q = p.q as int;
    let f = fuel_of(lim, t - 1);
    assert(fv.last() == ch && g.frs.last() == gc);
    assert(frb_ok(tr, fv, g.frs, t, sa, lim, tv, nm, g.own, g.stack));
    assert(frb_ok(tr, fv, g.frs, t - 1, sa, lim, tv, nm, g.own, g.stack));
    // The child's reading, as the parent's continuation reads it.
    assert(gc.st == g.stack.subrange(0, t));
    assert(gp.st == g.stack.subrange(0, t - 1));
    assert(g.stack.subrange(0, t) =~= g.stack.subrange(0, t - 1).push(g.stack[t - 1]));
    assert(g.stack.subrange(0, t) =~= g.stack);
    assert(s2 =~= g.stack.subrange(0, t - 1));
    assert(whole_b(sa, lim, tv, ch, gc, t) == read_text_b(
        (f - 1) as nat,
        sa,
        lim,
        pp + sp,
        g.own,
        gp.cutx,
        gp.st.push(nn),
        measure_inc(gp.mx, gp.st.len() + 1, tv[p.c as int]),
        tv[p.c as int],
    )) by {
        reveal(whole_b);
    }
    assert(g.pre == pp + sp + gc.acc);
    assert(pp + o =~= g.pre + sp);
    lemma_prepend_b(
        gp.acc,
        o,
        read_text_b(f, sa, lim, pp + o, g.own, st.cut, s2, g.m, after_of(tr, tv, k, q)),
    );
    assert(gp.acc + o =~= gp.acc + o);
    assert(g.pre + sp =~= gp.pre0 + (gp.acc + o));
    assert(rest_of(tr, tv, k, q + 1) == after_of(tr, tv, k, q));
    // The frames below the parent.
    assert forall|j: int| 0 <= j < t - 1 implies frb_ok(tr, fv2, g2.frs, j, sa, lim, tv, nm, g2.own, g2.stack) by {
        assert(frb_ok(tr, fv, g.frs, j, sa, lim, tv, nm, g.own, g.stack));
        assert(fv2[j] == fv[j] && g2.frs[j] == g.frs[j]);
        assert(s2.subrange(0, j) =~= g.stack.subrange(0, j));
        if j + 1 < t - 1 {
            assert(fv2[j + 1] == fv[j + 1] && g2.frs[j + 1] == g.frs[j + 1]);
        } else {
            assert(fv2[j + 1] == p2);
        }
    }
    // The parent.
    assert(whole_b(sa, lim, tv, p2, g2.frs[t - 1], t - 1) == whole_b(sa, lim, tv, p, gp, t - 1)) by {
        reveal(whole_b);
    }
    assert(s2.subrange(0, t - 1) =~= s2);
    assert(frb_ok(tr, fv2, g2.frs, t - 1, sa, lim, tv, nm, g2.own, g2.stack));
    assert(fv2.len() - 1 == t - 1);
    assert(fv2[t - 1] == p2);
    // The state.
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(st_ok(tr, st, g.pre + sp, g.own, s2, nm, tv)) by {
        reveal(st_ok);
        assert(g.stack =~= s2.push(nn));
        crate::bind::lemma_tables_stack(st0.tb.pe_int@, st0.tb.pe_dec@, st0.tb.own_dec@, st0.tb.on_st@, g.pre, g.own, s2, nm, tv, p.i as int);
        crate::bind::lemma_tables_spaces(&st.tb, g.pre, g.own, s2, nm, tv, sp);
        crate::getab::lemma_spaces(sp);
        crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, g.pre, sp, tv);
    }
    // The cost.
    crate::bind::lemma_tree_node(tr, tv, nm, k);
    crate::bind::lemma_node_item(tr, tv, nm, k, q);
    assert(fv.drop_last().drop_last() =~= fv2.drop_last());
    assert(fv.drop_last().last() == p);
    assert(fv2.last() == p2);
    assert(rsum(tr, tv, fv) == rsum(tr, tv, fv.drop_last()));
    assert(rsum(tr, tv, fv.drop_last()) == rsum(tr, tv, fv2.drop_last()) + rest_of(tr, tv, k, q).len());
    assert(rsum(tr, tv, fv2) == rsum(tr, tv, fv2.drop_last()) + rest_of(tr, tv, k, q + 1).len());
    let it = itm(tr, k)[q];
    let d = sub(tv[k], it);
    assert(crate::skeleton::item_ok(tv[k], it));
    assert(pruvo_spec::references::p_pe_reference()(d));
    pruvo_spec::interp::references::lemma_pe_reference_shape(d);
    assert(it.end - it.start >= 3);
    assert(rest_of(tr, tv, k, q).len() == rest_of(tr, tv, k, q + 1).len() + (it.end - it.start));
    let a = rsum(tr, tv, fv2.drop_last());
    let b = rest_of(tr, tv, k, q + 1).len();
    let l = (it.end - it.start) as nat;
    assert((RK as nat) * (a + b + l) == (RK as nat) * (a + b) + (RK as nat) * l) by (nonlinear_arith);
    assert((RK as nat) * l >= 3 * (RK as nat)) by (nonlinear_arith)
        requires
            l >= 3,
    ;
    assert(g2.cost + (RK as nat) * rsum(tr, tv, fv2) <= cap_b(tv, g2.m));
    assert(g2.pre == g2.frs[t - 1].pre0 + g2.frs[t - 1].acc);
    assert(whole_b(sa, lim, tv, fv2[t - 1], g2.frs[t - 1], t - 1) == prepend_b(
        g2.frs[t - 1].acc,
        read_text_b(fuel_of(lim, t - 1), sa, lim, g2.pre, g2.own, st.cut, g2.stack, g2.m, rest_of(tr, tv, k, q + 1)),
    ));
    assert(first_over(g2.m, lim) is None);
}

/// **The end of a replacement text**: the top frame, above another, has read all its items; its
/// output goes into its parent's between two spaces, and its name leaves the stack.
#[allow(unused_variables)]
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub fn mb_pop(
    tr: &Tree,
    st: &mut St,
    frames: &mut Vec<FB>,
    out: &mut Vec<u32>,
    Ghost(g): Ghost<GSB>,
    sa: bool,
    Ghost(lim): Ghost<(nat, nat, nat)>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (r: Ghost<GSB>)
    requires
        mb_ok(tr, old(st), old(frames)@, g, sa, lim, tv, nm),
        old(out)@ == g.pre,
        old(frames)@.len() >= 2,
        old(frames)@.last().q == itm(tr, old(frames)@.last().k as int).len(),
    ensures
        mb_ok(tr, final(st), final(frames)@, r@, sa, lim, tv, nm),
        final(out)@ == r@.pre,
        final(frames)@.len() == old(frames)@.len() - 1,
        r@.m == g.m,
        r@.cost >= g.cost + 1,
        final(st).ge == old(st).ge,
        old(out)@.len() <= final(out)@.len(),
        final(out)@.subrange(0, old(out)@.len() as int) == old(out)@,
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    hide(ref_rest_b);
    let ghost fv = frames@;
    let ghost st0 = *st;
    proof {
        reveal(mb_ok);
        let t = fv.len() - 1;
        assert(frb_ok(tr, fv, g.frs, t - 1, sa, lim, tv, nm, g.own, g.stack));
        crate::bind::lemma_tree_node(tr, tv, nm, fv[t - 1].k as int);
        assert(crate::bind::tables_ok(&st.tb, g.pre, g.own, g.stack, nm, tv)) by {
            reveal(st_ok);
        }
        crate::bind::lemma_tables_at(&st.tb, g.pre, g.own, g.stack, nm, tv, fv[t - 1].i as int);
    }
    frames.pop();
    let t = frames.len() - 1;
    let mut p = frames[t];
    let ni = tr.infos[p.k].items.len();
    proof {
        assert(frames@ == fv.drop_last());
        assert(p == fv[t as int]);
        assert(p.q < ni);
    }
    st.tb.on_st.set(p.i, false);
    out.push(0x20);
    p.q += 1;
    frames.set(t, p);
    let ghost g2 = popb(g, g.cost + 2);
    proof {
        lemma_pop_ok(tr, &st0, st, fv, g, g.cost + 2, sa, lim, tv, nm);
        assert(frames@ == fv.drop_last().update(t as int, FB { q: (fv[t as int].q + 1) as usize, ..fv[t as int] }));
        reveal_strlit(" ");
        assert(str(" ") =~= seq![0x20u32]);
        assert(out@ == g.pre + str(" "));
    }
    Ghost(g2)
}

/// The cost bound grows with the measure.
proof fn lemma_cap_mono(tv: Seq<Seq<u32>>, m: (nat, nat, nat), l: (nat, nat, nat))
    requires
        tv.len() > 0,
        m.1 <= l.1,
        m.2 <= l.2,
    ensures
        cap_b(tv, m) <= cap_b(tv, l),
{
    assert((RK as nat) * (tv[0].len() + m.2 + 3 * m.1) <= (RK as nat) * (tv[0].len() + l.2 + 3 * l.1)) by (nonlinear_arith)
        requires
            m.1 <= l.1,
            m.2 <= l.2,
    ;
}

/// **The budgeted reading of the internal subset** (node `0`), as `params::dtd_read_b` reads it
/// with the budget `lim`: with an explicit stack of frames, at most `RK` steps per character of the
/// subset and of the replacement text included, and `3 * RK` per inclusion.
#[allow(clippy::too_many_arguments)]
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub fn read_b(
    tr: &Tree,
    st: &mut St,
    gend: &mut Vec<usize>,
    Ghost(gs0): Ghost<Seq<int>>,
    sa: bool,
    lim: (u64, u64, u64),
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (r: (ReadBX, Ghost<nat>, Ghost<Seq<int>>))
    requires
        tree_ok(tr, tv, nm),
        tv.len() > 0,
        st_ok(tr, old(st), Seq::empty(), Seq::empty(), Seq::empty(), nm, tv),
        !old(st).cut,
        gpos_ok(old(st).ge.gk@, old(st).ge.gnm@, gs0, old(gend)@, Seq::empty()),
    ensures
        rbx_view(r.0) == pruvo_spec::params::dtd_read_b(sa, mv(lim), tv[0]),
        r.1@ <= cap_b(tv, mv(lim)) + 1,
        final(st).ge.gnm == old(st).ge.gnm,
        r.0 matches ReadBX::Ok(o, _, _) ==> gpos_ok(final(st).ge.gk@, final(st).ge.gnm@, r.2@, final(gend)@, o@),
        r.0 matches ReadBX::Ok(o, _, _) ==> crate::getab::ge_ok(tr, &final(st).ge, o@, tv),
{
    hide(read_text_b);
    hide(wfc_pes_in_internal_subset);
    hide(st_ok);
    hide(whole_b);
    hide(gpos_ok);
    let ghost limn = mv(lim);
    proof {
        crate::bind::lemma_tree_node(tr, tv, nm, 0);
        lemma_cap_mono(tv, (0nat, 0nat, 0nat), limn);
    }
    if !tr.infos[0].ok {
        proof {
            reveal(crate::dtree::info_ok);
            reveal(read_text_b);
            assert(mv((0u64, 0u64, 0u64)) == (0nat, 0nat, 0nat));
        }
        proof {
            lemma_st_ge(tr, st, Seq::empty(), Seq::empty(), Seq::empty(), nm, tv);
        }
        let e: Vec<u32> = Vec::new();
        proof {
            assert(e@ =~= Seq::<u32>::empty());
        }
        return (ReadBX::Ok(e, false, (0, 0, 0)), Ghost(1), Ghost(gs0));
    }
    let mut frames: Vec<FB> = Vec::new();
    frames.push(FB { k: 0, q: 0, i: 0, c: 0 });
    let mut out: Vec<u32> = Vec::new();
    let mut m: (u64, u64, u64) = (0, 0, 0);
    let ghost g0 = GB {
        pre0: Seq::empty(),
        own0: Seq::empty(),
        cut0: false,
        m0: (0nat, 0nat, 0nat),
        acc: Seq::empty(),
        st: Seq::empty(),
        cutx: false,
        mx: (0nat, 0nat, 0nat),
    };
    let ghost mut g = GSB { frs: seq![g0], pre: Seq::empty(), own: Seq::empty(), stack: Seq::empty(), m: (0nat, 0nat, 0nat), cost: 1 };
    proof {
        let fv = frames@;
        assert(fv =~= seq![FB { k: 0, q: 0, i: 0, c: 0 }]);
        crate::bind::lemma_node_ends(tr, tv, nm, 0);
        assert(rest_of(tr, tv, 0, 0) =~= tv[0]);
        assert(Seq::<Seq<u32>>::empty().subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
        assert(frb_ok(tr, fv, g.frs, 0, sa, limn, tv, nm, g.own, g.stack));
        assert(whole_b(sa, limn, tv, fv[0], g0, 0) == read_text_b(limn.0 + 1, sa, limn, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), tv[0])) by {
            reveal(whole_b);
        }
        lemma_prepend_b(Seq::empty(), Seq::empty(), read_text_b(limn.0 + 1, sa, limn, Seq::empty(), Seq::empty(), false, Seq::empty(), (0nat, 0nat, 0nat), tv[0]));
        assert(Seq::<u32>::empty() + Seq::<u32>::empty() =~= Seq::<u32>::empty());
        assert(fv.drop_last() =~= Seq::<FB>::empty());
        assert(rsum(tr, tv, Seq::<FB>::empty()) == 0);
        assert(fv.last() == FB { k: 0, q: 0, i: 0, c: 0 });
        assert(rsum(tr, tv, fv) == rsum(tr, tv, fv.drop_last()) + rest_of(tr, tv, 0, 0).len());
        assert(rsum(tr, tv, fv) == tv[0].len());
        assert(1 + (RK as nat) * tv[0].len() <= cap_b(tv, (0nat, 0nat, 0nat))) by (nonlinear_arith);
        reveal(mb_ok);
        assert(mb_ok(tr, st, frames@, g, sa, limn, tv, nm));
    }
    let ghost bnd = cap_b(tv, limn);
    let mut fin = false;
    let ghost mut gs = gs0;
    let ghost gnm0 = st.ge.gnm;
    while !fin
        invariant
            gpos_ok(st.ge.gk@, st.ge.gnm@, gs, gend@, out@),
            st.ge.gnm == gnm0,
            gnm0 == old(st).ge.gnm,
            mb_ok(tr, st, frames@, g, sa, limn, tv, nm),
            limn == mv(lim),
            out@ == g.pre,
            mv(m) == g.m,
            g.cost <= bnd,
            bnd == cap_b(tv, limn),
            tv.len() > 0,
            frames@.len() >= 1,
            fin ==> frames@.len() == 1 && frames@[0].q == itm(tr, frames@[0].k as int).len(),
        decreases bnd - g.cost + (if fin { 0int } else { 1int }),
    {
        let t = frames.len() - 1;
        let e = frames[t];
        proof {
            reveal(mb_ok);
            assert(frames@.last() == e);
            assert(frb_ok(tr, frames@, g.frs, t as int, sa, limn, tv, nm, g.own, g.stack));
            crate::bind::lemma_tree_node(tr, tv, nm, e.k as int);
        }
        let n_items = tr.infos[e.k].items.len();
        if e.q == n_items {
            if t == 0 {
                fin = true;
            } else {
                let ghost o0 = out@;
                let Ghost(g2) = mb_pop(tr, st, &mut frames, &mut out, Ghost(g), sa, Ghost(limn), Ghost(tv), Ghost(nm));
                proof {
                    g = g2;
                    lemma_gpos_grow(st.ge.gk@, st.ge.gnm@, gs, gend@, o0, out@);
                }
            }
        } else {
            let kind = tr.infos[e.k].items[e.q].kind;
            proof {
                crate::bind::lemma_node_item(tr, tv, nm, e.k as int, e.q as int);
            }
            match kind {
                Part::S => {
                    let ghost o0 = out@;
                    let Ghost(g2) = mb_space(tr, st, &mut frames, &mut out, Ghost(g), sa, Ghost(limn), Ghost(tv), Ghost(nm));
                    proof {
                        g = g2;
                        lemma_gpos_grow(st.ge.gk@, st.ge.gnm@, gs, gend@, o0, out@);
                    }
                },
                Part::Decl => {
                    let (Ghost(g2), Ghost(gs2)) = mb_decl(tr, st, &mut frames, &mut out, gend, Ghost(gs), Ghost(g), sa, Ghost(limn), Ghost(tv), Ghost(nm));
                    proof {
                        g = g2;
                        gs = gs2;
                    }
                },
                Part::PERef => {
                    let ghost o0 = out@;
                    let (x, Ghost(g2)) = mb_ref(tr, st, &mut frames, &mut out, &mut m, lim, Ghost(g), sa, Ghost(tv), Ghost(nm));
                    if let Some(x) = x {
                        proof {
                            reveal(mb_ok);
                            let fv = frames@;
                            lemma_unwind_b(tr, fv, g.frs, fv.len() - 1, sa, limn, tv, nm, g.own, g.stack, rbx_view(x));
                            assert(whole_b(sa, limn, tv, fv[0], g.frs[0], 0) == read_text_b(
                                limn.0 + 1,
                                sa,
                                limn,
                                Seq::empty(),
                                Seq::empty(),
                                false,
                                Seq::empty(),
                                (0nat, 0nat, 0nat),
                                tv[0],
                            )) by {
                                assert(frb_ok(tr, fv, g.frs, 0, sa, limn, tv, nm, g.own, g.stack));
                                assert(g.stack.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
                                assert(fuel_of(limn, 0) == limn.0 + 1);
                                reveal(whole_b);
                            }
                        }
                        // The last iteration, which ends the reading, counts one step.
                        return (x, Ghost(g.cost + 1), Ghost(gs));
                    }
                    proof {
                        g = g2;
                        lemma_gpos_grow(st.ge.gk@, st.ge.gnm@, gs, gend@, o0, out@);
                    }
                },
                _ => {
                    proof {
                        assert(false);
                    }
                },
            }
        }
        proof {
            reveal(mb_ok);
            lemma_cap_mono(tv, g.m, limn);
        }
    }
    proof {
        let fv = frames@;
        lemma_done_b(tr, st, fv, g, sa, limn, tv, nm);
        reveal(mb_ok);
        assert(frb_ok(tr, fv, g.frs, 0, sa, limn, tv, nm, g.own, g.stack));
        assert(fv.last() == fv[0] && g.frs.last() == g.frs[0]);
        assert(whole_b(sa, limn, tv, fv[0], g.frs[0], 0) == read_text_b(
            limn.0 + 1,
            sa,
            limn,
            Seq::empty(),
            Seq::empty(),
            false,
            Seq::empty(),
            (0nat, 0nat, 0nat),
            tv[0],
        )) by {
            assert(g.stack.subrange(0, 0) =~= Seq::<Seq<u32>>::empty());
            assert(fuel_of(limn, 0) == limn.0 + 1);
            reveal(whole_b);
        }
        assert(g.pre =~= g.frs[0].acc);
        assert(st_ok(tr, st, g.pre, g.own, g.stack, nm, tv));
        lemma_st_ge(tr, st, g.pre, g.own, g.stack, nm, tv);
        assert(crate::getab::ge_ok(tr, &st.ge, out@, tv));
        assert(gpos_ok(st.ge.gk@, st.ge.gnm@, gs, gend@, out@));
    }
    // The last iteration, which finds the reading done, counts one step.
    (ReadBX::Ok(out, st.cut, m), Ghost(g.cost + 1), Ghost(gs))
}

/// **The budgeted reading of an internal subset Bind has read** (`bind::bind_read`'s tree): with
/// its own table of general-entity bindings (`r.2`, numbered by `r.3`), the tree's own one left as
/// it was, and where each entity's binding declaration ends in the DTD as read (`r.4`, `gepos`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(clippy::type_complexity)]
pub fn read_budgeted(b: &mut crate::bind::BindOut, sa: bool, lim: (u64, u64, u64)) -> (r: (
    ReadBX,
    Ghost<nat>,
    crate::getab::GeTab,
    Vec<Vec<Option<usize>>>,
    Vec<usize>,
    Ghost<Seq<int>>,
))
    requires
        tree_ok(&old(b).tr, old(b).tv@, old(b).nm@),
        old(b).npe as nat == old(b).nm@.len(),
        old(b).tv@.len() > 0,
        crate::dtree::size_ok(crate::dtree::lens(old(b).tv@), old(b).tv@.len() as nat),
    ensures
        rbx_view(r.0) == pruvo_spec::params::dtd_read_b(sa, mv(lim), old(b).tv@[0]),
        *final(b) == *old(b),
        r.1@ <= cap_b(old(b).tv@, mv(lim)) + crate::peids::ids_bound(crate::dtree::lens(old(b).tv@), old(b).tv@.len() as nat) + 5
            * crate::dtree::lens(old(b).tv@) + 5 * old(b).npe + 6,
        r.0 matches ReadBX::Ok(o, _, _) ==> gpos_ok(r.2.gk@, r.2.gnm@, r.5@, r.4@, o@) && crate::getab::ge_ok_s(
            r.3@,
            old(b).tr.infos@,
            r.2.gk@,
            r.2.gq@,
            r.2.gnm@,
            o@,
            old(b).tv@,
        ),
        crate::getab::names_within(r.2.gnm@, old(b).tv@),
{
    let ghost tv = b.tv@;
    let ghost nm = b.nm@;
    proof {
        reveal(tree_ok);
    }
    let (mut gids2, ge2, Ghost(c0)) = crate::getab::ge_init(b.tr.texts.as_slice(), b.tr.infos.as_slice(), Ghost(tv));
    let n = ge2.gk.len();
    proof {
        reveal(crate::getab::names_within);
    }
    let mut gend: Vec<usize> = Vec::new();
    let ghost mut cg: nat = 0;
    while gend.len() < n
        invariant
            gend@.len() <= n,
            cg <= 2 * gend@.len(),
        decreases n - gend@.len(),
    {
        gend.push(0);
        proof {
            cg = cg + 2;
        }
    }
    let ghost gs0 = Seq::new(n as nat, |i: int| 0int);
    proof {
        assert forall|i: int| 0 <= i < ge2.gnm@.len() implies #[trigger] ge2.gk@[i] == NONE by {
            if ge2.gk@[i] != NONE {
                assert(crate::gebinds::ge_declares(Seq::empty(), ge2.gnm@[i]));
                let e = Seq::<u32>::empty();
                let nn = ge2.gnm@[i];
                let ed = pruvo_spec::entity_decl::p_entity_def();
                let j = choose|j: int| #[trigger] crate::gebinds::ge_decl_at(e, nn, j, ed);
                assert(j == 0);
                assert(e.subrange(j, 0) =~= e);
                let k = choose|k: int| 0 <= k <= e.len() && #[trigger] pruvo_spec::entities::ge_decl_def(nn, ed)(e.subrange(0, k)) && pruvo_spec::params::any_text()(e.subrange(k, e.len() as int));
                assert(e.subrange(0, k) =~= e);
                crate::gebinds::lemma_gdd(nn, ed, e);
            }
        }
        assert(gpos_ok(ge2.gk@, ge2.gnm@, gs0, gend@, Seq::empty()));
    }
    let ghost b0 = *b;
    core::mem::swap(&mut b.tr.gids, &mut gids2);
    proof {
        reveal(tree_ok);
        assert(tree_ok(&b.tr, tv, nm));
    }
    let (mut st, Ghost(c1)) = crate::bind::fresh_st(&b.tr, b.npe, ge2, Ghost(tv), Ghost(nm));
    let (r, Ghost(c2), Ghost(gs)) = read_b(&b.tr, &mut st, &mut gend, Ghost(gs0), sa, lim, Ghost(tv), Ghost(nm));
    core::mem::swap(&mut b.tr.gids, &mut gids2);
    proof {
        assert(*b == b0);
    }
    // The two swaps, the loop's last test, and this call.
    (r, Ghost(c0 + c1 + c2 + cg + 4), st.ge, gids2, gend, Ghost(gs))
}

/// The general-entity table's facts in a state of the reading.
pub proof fn lemma_st_ge(tr: &Tree, st: &St, pre: Seq<u32>, own: Seq<u32>, stack: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>)
    requires
        st_ok(tr, st, pre, own, stack, nm, tv),
    ensures
        atoms(pre),
        crate::getab::ge_ok(tr, &st.ge, pre, tv),
        st.ge.gk@.len() == st.ge.gnm@.len(),
        tr.gids@.len() == tv.len(),
        forall|i: int| 0 <= i < st.ge.gnm@.len() ==> (#[trigger] st.ge.gk@[i] != NONE) == crate::gebinds::ge_declares(pre, st.ge.gnm@[i]),
        forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.gids@[k])@.len() == tr.infos@[k].items@.len(),
        forall|k: int, q: int|
            0 <= k < tv.len() && 0 <= q < tr.gids@[k]@.len() && #[trigger] tr.gids@[k]@[q] is Some ==> tr.gids@[k]@[q]->Some_0
                < st.ge.gnm@.len(),
{
}

/// The record of binding declarations after `mb_decl`'s declaration `w` of item `q` of node `k`,
/// read as `o1` after `pre`: filled for its entry when that entry was empty and is now filled.
#[allow(clippy::too_many_arguments, clippy::collapsible_if)]
pub fn note_fill(
    tr: &Tree,
    st: &St,
    gend: &mut Vec<usize>,
    k: usize,
    q: usize,
    was: bool,
    len: usize,
    Ghost(gk0): Ghost<Seq<usize>>,
    Ghost(gs): Ghost<Seq<int>>,
    Ghost(pre): Ghost<Seq<u32>>,
    Ghost(o1): Ghost<Seq<u32>>,
    Ghost(w): Ghost<Seq<u32>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
) -> (r: Ghost<Seq<int>>)
    requires
        gpos_ok(gk0, st.ge.gnm@, gs, old(gend)@, pre),
        gk0.len() == st.ge.gnm@.len(),
        st.ge.gk@.len() == st.ge.gnm@.len(),
        forall|i: int| 0 <= i < st.ge.gnm@.len() ==> (#[trigger] gk0[i] != NONE) == crate::gebinds::ge_declares(pre, st.ge.gnm@[i]),
        forall|i: int| 0 <= i < st.ge.gnm@.len() ==> (#[trigger] st.ge.gk@[i] != NONE) == crate::gebinds::ge_declares(pre + o1, st.ge.gnm@[i]),
        k < tr.gids@.len(),
        q < tr.gids@[k as int]@.len(),
        tr.gids@[k as int]@[q as int] matches Some(gi) ==> gi < st.ge.gnm@.len(),
        st.ge.gk@ == gk0 || (tr.gids@[k as int]@[q as int] matches Some(gi) && gi < gk0.len() && gk0[gi as int] == NONE
            && st.ge.gk@ == gk0.update(gi as int, k)),
        was == (tr.gids@[k as int]@[q as int] matches Some(gi) && gi < gk0.len() && gk0[gi as int] == NONE),
        decls(pre),
        o1 == w || o1.len() == 0,
        p_markupdecl()(w),
        k != NONE,
        len == (pre + o1).len(),
    ensures
        gpos_ok(st.ge.gk@, st.ge.gnm@, r@, final(gend)@, pre + o1),
{
    let gid = tr.gids[k][q];
    if let Some(gi) = gid {
        if was && st.ge.gk[gi] != NONE {
            proof {
                if o1.len() == 0 {
                    assert(pre + o1 =~= pre);
                }
                lemma_gpos_fill(gk0, st.ge.gnm@, gs, gend@, pre, o1, gi as int, k);
            }
            gend.set(gi, len);
            return Ghost(gs.update(gi as int, pre.len() as int));
        }
    }
    proof {
        lemma_gpos_more(gk0, st.ge.gnm@, gs, gend@, pre, o1);
    }
    Ghost(gs)
}

} // verus!
