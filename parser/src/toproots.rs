//! The default values of the internal subset itself (decision 0018, step 5d; decision 0020; WFC
//! Entity Declared on default values, `expansion::default_reachable_declaring`). That constraint
//! looks only at the roots of `params::dtd_roots` that are in the internal subset itself (`top`),
//! each with the subset's own declarations before it (`own`), and only where it applies
//! (`entities::prolog_declaring`): with `standalone='yes'`, or with an internal-only DTD, one with
//! no external identifier, whose subset has no parameter-entity reference. In both cases the
//! reading never reaches its cutoff (§5.1), which is all `lemma_tops_dtd` needs (`sa`, or no
//! reference item): those roots are then exactly the subset's own [52] `AttlistDecl` items, in
//! order, each with the subset's items before it other than its parameter-entity references.

#[cfg(verus_only)]
use crate::bind::{
    lemma_read_decl, lemma_read_peref, lemma_read_spaces, lemma_space_item, own_run,
};
#[cfg(verus_only)]
use crate::dtree::sub;
#[cfg(verus_only)]
use crate::skeleton::Item;
#[cfg(verus_only)]
use crate::skeleton::Part;
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, subset_kind};
#[cfg(verus_only)]
use pruvo_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_spec::dtd::{p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_spec::entity_decl::p_pe_def;
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::params::prepend;
#[cfg(verus_only)]
use pruvo_spec::params::{
    DefaultRoot, Read, dtd_read, dtd_read_at, dtd_roots, entity_or_attlist_decl, first_item,
    pe_binds, pe_rt, pe_rt_of, read_item, read_text, roots_item, roots_text,
};
#[cfg(verus_only)]
use pruvo_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

/// The roots of `rs` in the internal subset itself, each as `(own, decl)`.
pub open spec fn tops(rs: Seq<DefaultRoot>) -> Seq<(Seq<u32>, Seq<u32>)>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        let r = rs[0];
        (if r.2 {
            seq![(r.1, r.3)]
        } else {
            Seq::empty()
        }) + tops(rs.subrange(1, rs.len() as int))
    }
}

/// The subset's own text before item `q`: its items before `q`, without its parameter-entity
/// references.
pub open spec fn own_before(t: Seq<u32>, v: Seq<Item>, q: int) -> Seq<u32>
    decreases q,
{
    if q <= 0 {
        Seq::empty()
    } else {
        own_before(t, v, q - 1) + if v[q - 1].kind == Part::PERef {
            Seq::empty()
        } else {
            sub(t, v[q - 1])
        }
    }
}

/// The `AttlistDecl` items from `q` on, each with the subset's own text before it.
pub open spec fn att_from(t: Seq<u32>, v: Seq<Item>, q: int) -> Seq<(Seq<u32>, Seq<u32>)>
    decreases v.len() - q,
{
    if q < 0 || q >= v.len() {
        Seq::empty()
    } else {
        (if v[q].kind == Part::Decl && p_attlist_decl()(sub(t, v[q])) {
            seq![(own_before(t, v, q), sub(t, v[q]))]
        } else {
            Seq::empty()
        }) + att_from(t, v, q + 1)
    }
}

/// `tops` distributes over concatenation.
pub proof fn lemma_tops_cat(a: Seq<DefaultRoot>, b: Seq<DefaultRoot>)
    ensures
        tops(a + b) == tops(a) + tops(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(tops(a) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty());
        assert(tops(a) + tops(b) =~= tops(b));
    } else {
        let a1 = a.subrange(1, a.len() as int);
        assert((a + b).subrange(1, (a + b).len() as int) =~= a1 + b);
        assert((a + b)[0] == a[0]);
        lemma_tops_cat(a1, b);
        let h = if a[0].2 {
            seq![(a[0].1, a[0].3)]
        } else {
            Seq::<(Seq<u32>, Seq<u32>)>::empty()
        };
        assert(h + (tops(a1) + tops(b)) =~= (h + tops(a1)) + tops(b));
    }
}

/// No roots is no top roots.
pub proof fn lemma_tops_empty(a: Seq<DefaultRoot>)
    requires
        a.len() == 0,
    ensures
        tops(a) == Seq::<(Seq<u32>, Seq<u32>)>::empty(),
{
}

// --- Inside a parameter entity, no root is top ---------------------------------------------------

/// An item read inside a parameter entity has no top roots.
pub proof fn lemma_nest_item(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        st.len() > 0,
    ensures
        tops(roots_item(f, sa, pre, own, cut, st, it)) == Seq::<(Seq<u32>, Seq<u32>)>::empty(),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(entity_or_attlist_decl);
    let rs = roots_item(f, sa, pre, own, cut, st, it);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if !(sa && st.len() == 0 && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_nest_text((f - 1) as nat, sa, pre + str(" "), own, cut, st.push(n), r);
            }
        }
    } else if !(cut && entity_or_attlist_decl()(it)) && p_attlist_decl()(it) {
        let e = Seq::<DefaultRoot>::empty();
        assert(rs == seq![(pre, own, false, it)]);
        assert(rs.subrange(1, 1) =~= e);
        lemma_tops_empty(e);
        assert(tops(rs) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty() + tops(e));
    }
}

/// A text read inside a parameter entity has no top roots.
pub proof fn lemma_nest_text(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        st.len() > 0,
    ensures
        tops(roots_text(f, sa, pre, own, cut, st, t)) == Seq::<(Seq<u32>, Seq<u32>)>::empty(),
    decreases f, t.len(), 1nat,
{
    hide(pruvo_spec::params::item);
    hide(pruvo_spec::params::item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        pruvo_spec::interp::fuel::lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        let own2 = if st.len() == 0 && !p_pe_reference()(it) {
            own + it
        } else {
            own
        };
        let r1 = roots_item(f, sa, pre, own, cut, st, it);
        lemma_nest_item(f, sa, pre, own, cut, st, it);
        match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                let r2 = roots_text(f, sa, pre + o1, own2, c1, st, rest);
                lemma_nest_text(f, sa, pre + o1, own2, c1, st, rest);
                lemma_tops_cat(r1, r2);
                assert(roots_text(f, sa, pre, own, cut, st, t) == r1 + r2);
            },
            _ => {
                assert(roots_text(f, sa, pre, own, cut, st, t) == r1);
            },
        }
    }
}

// --- With `standalone='yes'`, the reading is never cut -------------------------------------------

/// With `standalone='yes'`, an item read uncut leaves the reading uncut.
pub proof fn lemma_sa_item(f: nat, pre: Seq<u32>, own: Seq<u32>, st: Seq<Seq<u32>>, it: Seq<u32>)
    ensures
        read_item(f, true, pre, own, false, st, it) matches Read::Ok(_, c) ==> !c,
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    hide(pruvo_spec::params::pe_first);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 {
                lemma_sa_text((f - 1) as nat, pre + str(" "), own, st.push(n), r);
            }
        }
    }
}

/// With `standalone='yes'`, a text read uncut leaves the reading uncut.
pub proof fn lemma_sa_text(f: nat, pre: Seq<u32>, own: Seq<u32>, st: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        read_text(f, true, pre, own, false, st, t) matches Read::Ok(_, c) ==> !c,
    decreases f, t.len(), 1nat,
{
    hide(pruvo_spec::params::item);
    hide(pruvo_spec::params::item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        pruvo_spec::interp::fuel::lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        let own2 = if st.len() == 0 && !p_pe_reference()(it) {
            own + it
        } else {
            own
        };
        lemma_sa_item(f, pre, own, st, it);
        match read_item(f, true, pre, own, false, st, it) {
            Read::Ok(o1, c1) => {
                lemma_sa_text(f, pre + o1, own2, st, rest);
            },
            _ => {},
        }
    }
}

// --- One item at a time ---------------------------------------------------------------------------

/// An `AttlistDecl` is not white space.
proof fn lemma_att_not_space(w: Seq<u32>)
    requires
        w.len() > 0,
        space()(w[0]),
    ensures
        !p_attlist_decl()(w),
{
    if p_attlist_decl()(w) {
        crate::atroots::lemma_att_lt(w);
    }
}

/// A run of `e` white-space characters at the start of `u` reads no roots.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_roots_spaces(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, u: Seq<u32>, e: int)
    requires
        wfc_pes_in_internal_subset()(u),
        0 <= e <= u.len(),
        forall|q: int| 0 <= q < e ==> space()(#[trigger] u[q]),
    ensures
        roots_text(f, sa, pre, own, cut, st, u) == roots_text(
            f,
            sa,
            pre + u.subrange(0, e),
            own_run(st, own, u.subrange(0, e)),
            cut,
            st,
            u.subrange(e, u.len() as int),
        ),
    decreases e,
{
    hide(pruvo_spec::params::item);
    hide(pruvo_spec::params::item_split);
    hide(p_markupdecl);
    let n = u.len() as int;
    if e == 0 {
        assert(u.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(u.subrange(0, n) =~= u);
        assert(pre + Seq::<u32>::empty() =~= pre);
        assert(own + Seq::<u32>::empty() =~= own);
    } else {
        crate::readsplit::lemma_first_space(u);
        let it = u.subrange(0, 1);
        assert(it[0] == u[0]);
        lemma_space_item(it);
        lemma_att_not_space(it);
        let rest = u.subrange(1, n);
        let own1 = own_run(st, own, it);
        assert(read_item(f, sa, pre, own, cut, st, it) == Read::Ok(it, cut));
        assert(roots_item(f, sa, pre, own, cut, st, it) =~= Seq::<DefaultRoot>::empty());
        assert(roots_text(f, sa, pre, own, cut, st, u) == Seq::<DefaultRoot>::empty() + roots_text(f, sa, pre + it, own1, cut, st, rest));
        assert(Seq::<DefaultRoot>::empty() + roots_text(f, sa, pre + it, own1, cut, st, rest) =~= roots_text(f, sa, pre + it, own1, cut, st, rest));
        assert forall|q: int| 0 <= q < e - 1 implies space()(#[trigger] rest[q]) by {
            assert(rest[q] == u[q + 1]);
        }
        lemma_roots_spaces(f, sa, pre + it, own1, cut, st, rest, e - 1);
        let w = u.subrange(0, e);
        assert(it + rest.subrange(0, e - 1) =~= w);
        assert(rest.subrange(e - 1, rest.len() as int) =~= u.subrange(e, n));
        assert(pre + it + rest.subrange(0, e - 1) =~= pre + w);
        assert(own_run(st, own1, rest.subrange(0, e - 1)) =~= own_run(st, own, w));
    }
}

/// The roots of a [29] `markupdecl` read in the state `(pre, own, cut, st)`.
pub open spec fn decl_roots(pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, d: Seq<u32>) -> Seq<DefaultRoot> {
    if cut && entity_or_attlist_decl()(d) {
        Seq::empty()
    } else if p_attlist_decl()(d) {
        seq![(pre, own, st.len() == 0, d)]
    } else {
        Seq::empty()
    }
}

/// A [29] `markupdecl` ending at `e` at the start of `u` reads its own roots, and the reading goes
/// on after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_roots_decl(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, u: Seq<u32>, e: int)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_markupdecl()(u.subrange(0, e)),
    ensures
        roots_text(f, sa, pre, own, cut, st, u) == decl_roots(pre, own, cut, st, u.subrange(0, e)) + roots_text(
            f,
            sa,
            pre + crate::bind::decl_out(cut, u.subrange(0, e)),
            own_run(st, own, u.subrange(0, e)),
            cut,
            st,
            u.subrange(e, u.len() as int),
        ),
{
    hide(pruvo_spec::params::pe_first);
    hide(pruvo_spec::params::item);
    hide(pruvo_spec::params::item_split);
    crate::readsplit::lemma_first_decl(u, e);
    let d = u.subrange(0, e);
    pruvo_spec::interp::unique::lemma_markupdecl_lt(d);
    if p_pe_reference()(d) {
        pruvo_spec::interp::references::lemma_pe_reference_shape(d);
    }
    assert(!p_pe_reference()(d));
    assert(roots_item(f, sa, pre, own, cut, st, d) == decl_roots(pre, own, cut, st, d));
    assert(read_item(f, sa, pre, own, cut, st, d) == Read::Ok(crate::bind::decl_out(cut, d), cut));
}

/// A [69] `PEReference` ending at `e` at the start of `u` reads its roots as `params::roots_item`
/// does, and the reading goes on after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_roots_peref(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, u: Seq<u32>, e: int)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_pe_reference()(u.subrange(0, e)),
    ensures
        roots_text(f, sa, pre, own, cut, st, u) == roots_item(f, sa, pre, own, cut, st, u.subrange(0, e)) + match read_item(
            f,
            sa,
            pre,
            own,
            cut,
            st,
            u.subrange(0, e),
        ) {
            Read::Ok(o1, c1) => roots_text(f, sa, pre + o1, own, c1, st, u.subrange(e, u.len() as int)),
            _ => Seq::<DefaultRoot>::empty(),
        },
{
    hide(pruvo_spec::params::item);
    hide(pruvo_spec::params::item_split);
    crate::readsplit::lemma_first_peref(u, e);
    let it = u.subrange(0, e);
    match read_item(f, sa, pre, own, cut, st, it) {
        Read::Ok(o1, c1) => {},
        _ => {
            let r1 = roots_item(f, sa, pre, own, cut, st, it);
            assert(r1 + Seq::<DefaultRoot>::empty() =~= r1);
        },
    }
}

/// A [69] `PEReference` in the internal subset itself reads no top roots.
pub proof fn lemma_top_peref(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, it: Seq<u32>)
    requires
        p_pe_reference()(it),
    ensures
        tops(roots_item(f, sa, pre, own, cut, Seq::empty(), it)) == Seq::<(Seq<u32>, Seq<u32>)>::empty(),
{
    hide(wfc_pes_in_internal_subset);
    hide(pe_binds);
    pruvo_spec::interp::references::lemma_pe_reference_shape(it);
    let st = Seq::<Seq<u32>>::empty();
    let n = it.subrange(1, it.len() - 1);
    if !(sa && !pe_binds(own, n, p_pe_def())) && exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
        let r = pe_rt(pre, n);
        if f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r) {
            assert(st.push(n).len() > 0);
            lemma_nest_text((f - 1) as nat, sa, pre + str(" "), own, cut, st.push(n), r);
        }
    }
}

// --- The subset's own items --------------------------------------------------------------------------

/// Where item `q` starts, or the end after the last.
pub open spec fn at(t: Seq<u32>, v: Seq<Item>, q: int) -> int {
    if 0 <= q < v.len() {
        v[q].start as int
    } else {
        t.len() as int
    }
}

/// **From item `q` on, the reading's top roots are the `AttlistDecl` items**, each with the subset's
/// own text before it, when the reading succeeds and is never cut.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_tops_from(f: nat, sa: bool, pre: Seq<u32>, x: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(x, v, 0, x.len() as int, subset_kind()),
        0 <= q <= v.len(),
        wfc_pes_in_internal_subset()(x.subrange(at(x, v, q), x.len() as int)),
        read_text(f, sa, pre, own_before(x, v, q), false, Seq::empty(), x.subrange(at(x, v, q), x.len() as int)) is Ok,
        sa || forall|k: int| q <= k < v.len() ==> (#[trigger] v[k]).kind != Part::PERef,
    ensures
        tops(roots_text(f, sa, pre, own_before(x, v, q), false, Seq::empty(), x.subrange(at(x, v, q), x.len() as int))) == att_from(
            x,
            v,
            q,
        ),
    decreases v.len() - q,
{
    hide(wfc_pes_in_internal_subset);
    hide(read_item);
    hide(roots_item);
    hide(p_markupdecl);
    hide(p_pe_reference);
    hide(p_attlist_decl);
    hide(entity_or_attlist_decl);
    let st = Seq::<Seq<u32>>::empty();
    let own = own_before(x, v, q);
    let len = x.len() as int;
    let u = x.subrange(at(x, v, q), len);
    let rs = roots_text(f, sa, pre, own, false, st, u);
    if q == v.len() {
        if v.len() > 0 {
            assert(v[v.len() - 1].end == len);
        }
        assert(u.len() == 0);
        assert(rs =~= Seq::<DefaultRoot>::empty());
        lemma_tops_empty(rs);
        assert(att_from(x, v, q) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty());
    } else {
        let it = v[q];
        assert(item_ok(x, it) && subset_kind()(it.kind));
        let p = it.start as int;
        let e = it.end as int;
        let d = sub(x, it);
        assert(u.subrange(0, e - p) =~= d);
        assert(u.subrange(e - p, u.len() as int) =~= x.subrange(at(x, v, q + 1), len)) by {
            if q + 1 < v.len() {
                assert(v[q].end == v[q + 1].start);
            } else {
                assert(v.last() == v[q]);
            }
        }
        let rest = x.subrange(at(x, v, q + 1), len);
        let own1 = own_before(x, v, q + 1);
        let tail = att_from(x, v, q + 1);
        if it.kind == Part::S {
            assert(p_s()(d));
            lemma_plus_class_s(d);
            assert forall|k: int| 0 <= k < e - p implies space()(#[trigger] u[k]) by {
                assert(u[k] == d[k]);
            }
            lemma_read_spaces(f, sa, pre, own, false, st, u, e - p);
            lemma_roots_spaces(f, sa, pre, own, false, st, u, e - p);
            assert(own_run(st, own, d) == own1);
            lemma_tops_from(f, sa, pre + d, x, v, q + 1);
            assert(att_from(x, v, q) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty() + tail);
        } else if it.kind == Part::Decl {
            assert(p_markupdecl()(d));
            lemma_read_decl(f, sa, pre, own, false, st, u, e - p);
            lemma_roots_decl(f, sa, pre, own, false, st, u, e - p);
            assert(crate::bind::decl_out(false, d) == d);
            assert(own_run(st, own, d) == own1);
            lemma_tops_from(f, sa, pre + d, x, v, q + 1);
            let r1 = decl_roots(pre, own, false, st, d);
            lemma_tops_cat(r1, roots_text(f, sa, pre + d, own1, false, st, rest));
            if p_attlist_decl()(d) {
                assert(r1 == seq![(pre, own, true, d)]);
                assert(r1.subrange(1, 1) =~= Seq::<DefaultRoot>::empty());
                lemma_tops_empty(r1.subrange(1, 1));
                assert(tops(r1) =~= seq![(own, d)]);
            } else {
                assert(r1 =~= Seq::<DefaultRoot>::empty());
                lemma_tops_empty(r1);
                assert(att_from(x, v, q) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty() + tail);
            }
        } else {
            assert(it.kind == Part::PERef);
            assert(sa);
            assert(p_pe_reference()(d));
            lemma_read_peref(f, sa, pre, own, false, st, u, e - p);
            lemma_roots_peref(f, sa, pre, own, false, st, u, e - p);
            let ri = read_item(f, sa, pre, own, false, st, d);
            assert(ri is Ok);
            let o1 = ri->Ok_0;
            let c1 = ri->Ok_1;
            lemma_sa_item(f, pre, own, st, d);
            assert(!c1);
            assert(own1 =~= own);
            lemma_tops_from(f, sa, pre + o1, x, v, q + 1);
            let r1 = roots_item(f, sa, pre, own, false, st, d);
            lemma_top_peref(f, sa, pre, own, false, d);
            lemma_tops_cat(r1, roots_text(f, sa, pre + o1, own, false, st, rest));
            assert(att_from(x, v, q) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty() + tail);
            assert(tops(rs) =~= Seq::<(Seq<u32>, Seq<u32>)>::empty() + tail);
        }
    }
}

/// White space is white-space characters.
proof fn lemma_plus_class_s(d: Seq<u32>)
    requires
        p_s()(d),
    ensures
        forall|k: int| 0 <= k < d.len() ==> space()(#[trigger] d[k]),
{
    pruvo_spec::interp::grammar::lemma_plus_class(space(), d);
}

/// **The roots of the DTD as read that are in the internal subset itself are its `AttlistDecl`
/// items**, each with the subset's own text before it, where the reading is never cut: with
/// `standalone='yes'`, or with no parameter-entity reference in the subset.
pub proof fn lemma_tops_dtd(sa: bool, x: Seq<u32>, v: Seq<Item>)
    requires
        items_tile(x, v, 0, x.len() as int, subset_kind()),
        wfc_pes_in_internal_subset()(x),
        dtd_read(sa, x) is Ok,
        sa || forall|k: int| 0 <= k < v.len() ==> (#[trigger] v[k]).kind != Part::PERef,
    ensures
        tops(dtd_roots(sa, x)) == att_from(x, v, 0),
{
    let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
    assert(dtd_read(sa, x) == dtd_read_at(f, sa, x));
    assert(x.subrange(at(x, v, 0), x.len() as int) =~= x);
    assert(own_before(x, v, 0) =~= Seq::<u32>::empty());
    lemma_tops_from(f, sa, Seq::empty(), x, v, 0);
}

// --- The subset's own text before an item, as items ---------------------------------------------------

/// The items of `own_before(t, v, q)`, laid end to end: `v`'s before `q` other than its
/// parameter-entity references.
pub open spec fn own_items(t: Seq<u32>, v: Seq<Item>, q: int) -> Seq<Item>
    decreases q,
{
    if q <= 0 {
        Seq::empty()
    } else if v[q - 1].kind == Part::PERef {
        own_items(t, v, q - 1)
    } else {
        let a = own_before(t, v, q - 1).len();
        own_items(t, v, q - 1).push(Item { kind: v[q - 1].kind, start: a as usize, end: (a + (v[q - 1].end - v[q - 1].start)) as usize })
    }
}

/// Item `k` of `own_items` is item `r` of `v`, moved.
pub open spec fn moved(o: Seq<u32>, w: Seq<Item>, k: int, t: Seq<u32>, v: Seq<Item>, r: int) -> bool {
    &&& v[r].kind != Part::PERef
    &&& w[k].kind == v[r].kind
    &&& sub(o, w[k]) == sub(t, v[r])
}

/// Items still tile a text extended at its end.
proof fn lemma_tile_extend(t: Seq<u32>, d: Seq<u32>, w: Seq<Item>, j: int)
    requires
        items_tile(t, w, 0, j, subset_kind()),
        j <= t.len(),
    ensures
        items_tile(t + d, w, 0, j, subset_kind()),
        forall|k: int| 0 <= k < w.len() ==> sub(t + d, #[trigger] w[k]) == sub(t, w[k]),
{
    assert forall|k: int| 0 <= k < w.len() implies item_ok(t + d, #[trigger] w[k]) && subset_kind()(w[k].kind) && sub(t + d, w[k]) == sub(
        t,
        w[k],
    ) by {
        assert(item_ok(t, w[k]));
        assert((t + d).subrange(w[k].start as int, w[k].end as int) =~= t.subrange(w[k].start as int, w[k].end as int));
    }
}

/// **`own_items` tiles `own_before`**, each item one of `v`'s other than a reference, and each of
/// those one of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub proof fn lemma_own_tile(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q <= v.len(),
        t.len() <= usize::MAX,
    ensures
        items_tile(own_before(t, v, q), own_items(t, v, q), 0, own_before(t, v, q).len() as int, subset_kind()),
        own_before(t, v, q).len() <= if q > 0 {
            v[q - 1].end as int
        } else {
            0
        },
        forall|k: int|
            0 <= k < own_items(t, v, q).len() ==> (#[trigger] own_items(t, v, q)[k]).kind != Part::PERef && exists|r: int|
                0 <= r < q && #[trigger] moved(own_before(t, v, q), own_items(t, v, q), k, t, v, r),
        forall|r: int|
            0 <= r < q && (#[trigger] v[r]).kind != Part::PERef ==> exists|k: int|
                0 <= k < own_items(t, v, q).len() && moved(own_before(t, v, q), own_items(t, v, q), k, t, v, r),
    decreases q,
{
    hide(item_ok);
    hide(items_tile);
    hide(p_attlist_decl);
    if q == 0 {
        crate::skeleton::lemma_items_empty(Seq::<u32>::empty(), 0, subset_kind());
    } else {
        lemma_own_tile(t, v, q - 1);
        let o0 = own_before(t, v, q - 1);
        let w0 = own_items(t, v, q - 1);
        let o = own_before(t, v, q);
        let w = own_items(t, v, q);
        let it = v[q - 1];
        assert(item_ok(t, it) && subset_kind()(it.kind)) by {
            reveal(items_tile);
        }
        assert(it.start < it.end <= t.len()) by {
            reveal(item_ok);
        }
        assert(q >= 2 ==> v[q - 2].end == v[q - 1].start) by {
            reveal(items_tile);
        }
        assert(q < 2 ==> v[0].start == 0) by {
            reveal(items_tile);
        }
        if it.kind == Part::PERef {
            assert(o =~= o0);
            assert(w == w0);
        } else {
            let d = sub(t, it);
            assert(o == o0 + d);
            lemma_tile_extend(o0, d, w0, o0.len() as int);
            let a = o0.len();
            let ni = Item { kind: it.kind, start: a as usize, end: (a + (it.end - it.start)) as usize };
            assert(w == w0.push(ni));
            assert(sub(o, ni) =~= d);
            assert(item_ok(o, ni)) by {
                reveal(item_ok);
                assert(item_ok(t, it));
            }
            crate::skeleton::lemma_items_push(o, w0, 0, a as int, ni, subset_kind());
            assert forall|k: int| 0 <= k < w.len() implies (#[trigger] w[k]).kind != Part::PERef && exists|r: int| 0 <= r < q && #[trigger] moved(o, w, k, t, v, r) by {
                if k < w0.len() {
                    let r = choose|r: int| 0 <= r < q - 1 && #[trigger] moved(o0, w0, k, t, v, r);
                    assert(w[k] == w0[k]);
                    assert(moved(o, w, k, t, v, r));
                } else {
                    assert(moved(o, w, k, t, v, q - 1));
                }
            }
            assert forall|r: int| 0 <= r < q && (#[trigger] v[r]).kind != Part::PERef implies exists|k: int|
                0 <= k < w.len() && moved(o, w, k, t, v, r) by {
                if r < q - 1 {
                    let k = choose|k: int| 0 <= k < w0.len() && moved(o0, w0, k, t, v, r);
                    assert(w[k] == w0[k]);
                    assert(moved(o, w, k, t, v, r));
                } else {
                    assert(moved(o, w, w0.len() as int, t, v, r));
                }
            }
        }
    }
}

/// **The subset's own text before item `q` declares `n` exactly when one of `v`'s declaration
/// items before `q` is a `GEDecl` named `n`** (`entities::ge_declared_in`, WFC Entity Declared).
pub proof fn lemma_own_declared(t: Seq<u32>, v: Seq<Item>, q: int, n: Seq<u32>)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q <= v.len(),
        t.len() <= usize::MAX,
    ensures
        pruvo_spec::entities::ge_declared_in(own_before(t, v, q), n) == (pruvo_spec::names::p_name_grammar()(n) && exists|r: int|
            0 <= r < q && #[trigger] crate::rawbind::named_at(t, v, r, n)),
{
    let o = own_before(t, v, q);
    let w = own_items(t, v, q);
    lemma_own_tile(t, v, q);
    assert(o.subrange(0, o.len() as int) =~= o);
    crate::entnames::lemma_declared_iff(o, w, 0, o.len() as int, n);
    let ge = pruvo_spec::entities::ge_decl_named(n);
    if exists|k: int| 0 <= k < w.len() && w[k].kind == Part::Decl && #[trigger] ge(o.subrange(w[k].start as int, w[k].end as int)) {
        let k = choose|k: int| 0 <= k < w.len() && w[k].kind == Part::Decl && #[trigger] ge(o.subrange(w[k].start as int, w[k].end as int));
        let r = choose|r: int| 0 <= r < q && #[trigger] moved(o, w, k, t, v, r);
        assert(crate::rawbind::named_at(t, v, r, n));
    }
    if exists|r: int| 0 <= r < q && #[trigger] crate::rawbind::named_at(t, v, r, n) {
        let r = choose|r: int| 0 <= r < q && #[trigger] crate::rawbind::named_at(t, v, r, n);
        let k = choose|k: int| 0 <= k < w.len() && moved(o, w, k, t, v, r);
        assert(w[k].kind == Part::Decl && ge(o.subrange(w[k].start as int, w[k].end as int)));
    }
}

// --- The `AttlistDecl` items, before an item ---------------------------------------------------------

/// The `AttlistDecl` items before `q`, each with the subset's own text before it.
pub open spec fn att_upto(t: Seq<u32>, v: Seq<Item>, q: int) -> Seq<(Seq<u32>, Seq<u32>)>
    decreases q,
{
    if q <= 0 {
        Seq::empty()
    } else {
        att_upto(t, v, q - 1) + if v[q - 1].kind == Part::Decl && p_attlist_decl()(sub(t, v[q - 1])) {
            seq![(own_before(t, v, q - 1), sub(t, v[q - 1]))]
        } else {
            Seq::empty()
        }
    }
}

/// The items before `q`, then those from `q`, are all of them.
pub proof fn lemma_upto_from(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        0 <= q <= v.len(),
    ensures
        att_upto(t, v, q) + att_from(t, v, q) == att_from(t, v, 0),
    decreases q,
{
    if q == 0 {
        assert(Seq::<(Seq<u32>, Seq<u32>)>::empty() + att_from(t, v, 0) =~= att_from(t, v, 0));
    } else {
        lemma_upto_from(t, v, q - 1);
        let h = if v[q - 1].kind == Part::Decl && p_attlist_decl()(sub(t, v[q - 1])) {
            seq![(own_before(t, v, q - 1), sub(t, v[q - 1]))]
        } else {
            Seq::<(Seq<u32>, Seq<u32>)>::empty()
        };
        assert(att_from(t, v, q - 1) == h + att_from(t, v, q));
        assert(att_upto(t, v, q) == att_upto(t, v, q - 1) + h);
        assert(att_upto(t, v, q - 1) + (h + att_from(t, v, q)) =~= (att_upto(t, v, q - 1) + h) + att_from(t, v, q));
    }
}

} // verus!
