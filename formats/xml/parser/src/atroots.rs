//! The attribute-list declarations of the DTD as read (`params::dtd_roots`, decision 0009), by
//! position. A run of declarations and white space splits one way at its declarations
//! (`interp::unique::lemma_aligned`), so its [52] `AttlistDecl`s are the places `[p, e)` where a
//! run ends and an `AttlistDecl` follows (`att_at`). `dtd_roots` lists them in order, each with the
//! DTD as read before it (`lemma_dtd_roots_list`): the reader can record them as it writes the
//! DTD, from what it has written so far.

use crate::doctype::rec_markupdecl;
#[cfg(verus_only)]
use crate::dtree::Info;
#[cfg(verus_only)]
use crate::getab::item_text;
#[cfg(verus_only)]
use crate::lex::{cost_ok, one_end};
#[cfg(verus_only)]
use pruvo_xml_spec::attlist::p_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::markupdecl_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::wfc_pes_in_internal_subset;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::atoms;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::lemma_atoms_cat;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::dfltlegal::{
    decls, lemma_decls_atoms, lemma_decls_cat, lemma_decls_one, lemma_decls_space,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    atoms_ok, lemma_aligned, lemma_atom, lemma_atom_bounds, lemma_markupdecl_lt,
};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{
    DefaultRoot, Read, ReadB, dtd_read, dtd_read_at, dtd_read_b, dtd_roots, entity_or_attlist_decl,
    first_item, item, pe_binds, pe_rt, pe_rt_of, read_item, read_text, roots_item, roots_text,
};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

/// `x[p..e]` is an [52] `AttlistDecl` after a run of declarations and white space `x[..p]`.
pub open spec fn att_at(x: Seq<u32>, p: int, e: int) -> bool {
    &&& 0 <= p <= e <= x.len()
    &&& decls(x.subrange(0, p))
    &&& p_attlist_decl()(x.subrange(p, e))
}

/// The roots `rs` are, in order, the `AttlistDecl`s of `x` that start at or after `lo`: each with
/// the text before it and its own text.
pub open spec fn roots_list(rs: Seq<DefaultRoot>, x: Seq<u32>, lo: int) -> bool {
    &&& forall|k: int|
        0 <= k < rs.len() ==> lo <= (#[trigger] rs[k]).0.len() && att_at(x, rs[k].0.len() as int, (rs[k].0.len() + rs[k].3.len()) as int)
            && rs[k].0 == x.subrange(0, rs[k].0.len() as int) && rs[k].3 == x.subrange(rs[k].0.len() as int, (rs[k].0.len() + rs[k].3.len()) as int)
    &&& forall|k: int, l: int| 0 <= k < l < rs.len() ==> (#[trigger] rs[k]).0.len() < (#[trigger] rs[l]).0.len()
    &&& forall|p: int, e: int| lo <= p && #[trigger] att_at(x, p, e) ==> exists|k: int| 0 <= k < rs.len() && (#[trigger] rs[k]).0.len() == p
}

/// An `AttlistDecl` is a [29] `markupdecl` and starts with `<`.
pub proof fn lemma_att_lt(t: Seq<u32>)
    requires
        p_attlist_decl()(t),
    ensures
        p_markupdecl()(t),
        t.len() > 0,
        t[0] == 0x3C,
{
    lemma_markupdecl_lt(t);
}

/// Boundaries that grow step by step grow throughout.
pub proof fn lemma_b_mono(x: Seq<u32>, b: Seq<int>, k: int, l: int)
    requires
        atoms_ok(x, b),
        0 <= k < l < b.len(),
    ensures
        b[k] < b[l],
    decreases l - k,
{
    lemma_atom(x, b, k);
    if k + 1 < l {
        lemma_b_mono(x, b, k + 1, l);
    }
}

/// In a run `y + z` of two runs, an `AttlistDecl` lies wholly in `y` or wholly in `z`.
pub proof fn lemma_att_side(y: Seq<u32>, z: Seq<u32>, p: int, e: int)
    requires
        decls(y),
        decls(z),
        att_at(y + z, p, e),
    ensures
        p < y.len() ==> e <= y.len(),
        p >= y.len() || e <= y.len(),
{
    let x = y + z;
    let b1 = lemma_decls_atoms(y);
    let b2 = lemma_decls_atoms(z);
    let bb = lemma_atoms_cat(y, b1, z, b2);
    lemma_att_lt(x.subrange(p, e));
    lemma_aligned(x, bb, p, e);
    let k = choose|k: int| 0 <= k && k + 1 < bb.len() && bb[k] == p && #[trigger] bb[k + 1] == e;
    lemma_atom(y, b1, 0);
    let m = b1.len() - 1;
    assert(bb[m] == y.len());
    lemma_atom(z, b2, 0);
    assert(bb[m] == y.len() + b2[0]);
    if p < y.len() {
        if k + 1 > m {
            lemma_b_mono(x, bb, m, k);
            assert(false);
        }
        if k + 1 < m {
            lemma_b_mono(x, bb, k + 1, m);
        }
    }
}

/// An `AttlistDecl` of a prefix is one of the whole.
pub proof fn lemma_att_more(y: Seq<u32>, z: Seq<u32>, p: int, e: int)
    requires
        att_at(y, p, e),
    ensures
        att_at(y + z, p, e),
{
    assert((y + z).subrange(0, p) =~= y.subrange(0, p));
    assert((y + z).subrange(p, e) =~= y.subrange(p, e));
}

/// An `AttlistDecl` of the whole within a prefix is one of the prefix.
pub proof fn lemma_att_less(y: Seq<u32>, z: Seq<u32>, p: int, e: int)
    requires
        att_at(y + z, p, e),
        e <= y.len(),
    ensures
        att_at(y, p, e),
{
    assert((y + z).subrange(0, p) =~= y.subrange(0, p));
    assert((y + z).subrange(p, e) =~= y.subrange(p, e));
}

/// A list over a prefix is one over the whole, for the declarations that end in the prefix.
pub proof fn lemma_list_more(rs: Seq<DefaultRoot>, y: Seq<u32>, z: Seq<u32>, lo: int)
    requires
        roots_list(rs, y, lo),
    ensures
        forall|k: int|
            0 <= k < rs.len() ==> lo <= (#[trigger] rs[k]).0.len() && att_at(y + z, rs[k].0.len() as int, (rs[k].0.len() + rs[k].3.len()) as int)
                && rs[k].0 == (y + z).subrange(0, rs[k].0.len() as int) && rs[k].3 == (y + z).subrange(
                rs[k].0.len() as int,
                (rs[k].0.len() + rs[k].3.len()) as int,
            ) && rs[k].0.len() + rs[k].3.len() <= y.len(),
{
    assert forall|k: int| 0 <= k < rs.len() implies lo <= (#[trigger] rs[k]).0.len() && att_at(
        y + z,
        rs[k].0.len() as int,
        (rs[k].0.len() + rs[k].3.len()) as int,
    ) && rs[k].0 == (y + z).subrange(0, rs[k].0.len() as int) && rs[k].3 == (y + z).subrange(
        rs[k].0.len() as int,
        (rs[k].0.len() + rs[k].3.len()) as int,
    ) && rs[k].0.len() + rs[k].3.len() <= y.len() by {
        let p = rs[k].0.len() as int;
        let e = p + rs[k].3.len();
        lemma_att_more(y, z, p, e);
        assert((y + z).subrange(0, p) =~= y.subrange(0, p));
        assert((y + z).subrange(p, e) =~= y.subrange(p, e));
    }
}

/// Two lists, the second after the first, make one.
pub proof fn lemma_list_cat(r1: Seq<DefaultRoot>, r2: Seq<DefaultRoot>, y: Seq<u32>, z: Seq<u32>, lo: int)
    requires
        decls(y.subrange(lo, y.len() as int)),
        0 <= lo <= y.len(),
        decls(y.subrange(0, lo)),
        decls(z),
        roots_list(r1, y, lo),
        roots_list(r2, y + z, y.len() as int),
    ensures
        roots_list(r1 + r2, y + z, lo),
{
    let x = y + z;
    let rs = r1 + r2;
    assert(y.subrange(0, lo) + y.subrange(lo, y.len() as int) =~= y);
    lemma_decls_cat(y.subrange(0, lo), y.subrange(lo, y.len() as int));
    lemma_list_more(r1, y, z, lo);
    assert forall|k: int| 0 <= k < rs.len() implies lo <= (#[trigger] rs[k]).0.len() && att_at(
        x,
        rs[k].0.len() as int,
        (rs[k].0.len() + rs[k].3.len()) as int,
    ) && rs[k].0 == x.subrange(0, rs[k].0.len() as int) && rs[k].3 == x.subrange(rs[k].0.len() as int, (rs[k].0.len() + rs[k].3.len()) as int) by {
        if k < r1.len() {
            assert(rs[k] == r1[k]);
        } else {
            assert(rs[k] == r2[k - r1.len()]);
        }
    }
    assert forall|k: int, l: int| 0 <= k < l < rs.len() implies (#[trigger] rs[k]).0.len() < (#[trigger] rs[l]).0.len() by {
        if l < r1.len() {
            assert(rs[k] == r1[k] && rs[l] == r1[l]);
        } else if k >= r1.len() {
            assert(rs[k] == r2[k - r1.len()] && rs[l] == r2[l - r1.len()]);
        } else {
            assert(rs[k] == r1[k] && rs[l] == r2[l - r1.len()]);
            lemma_att_lt(rs[k].3);
        }
    }
    assert forall|p: int, e: int| lo <= p && #[trigger] att_at(x, p, e) implies exists|k: int| 0 <= k < rs.len() && (#[trigger] rs[k]).0.len() == p by {
        if p < y.len() {
            lemma_att_side(y, z, p, e);
            lemma_att_less(y, z, p, e);
            let k = choose|k: int| 0 <= k < r1.len() && (#[trigger] r1[k]).0.len() == p;
            assert(rs[k] == r1[k]);
        } else {
            let k = choose|k: int| 0 <= k < r2.len() && (#[trigger] r2[k]).0.len() == p;
            assert(rs[r1.len() + k] == r2[k]);
        }
    }
}

/// A list over `y` is one over `y` with white space after it.
pub proof fn lemma_list_space(rs: Seq<DefaultRoot>, y: Seq<u32>, lo: int)
    requires
        0 <= lo <= y.len(),
        decls(y),
        roots_list(rs, y, lo),
    ensures
        roots_list(rs, y + str(" "), lo),
{
    reveal_strlit(" ");
    lemma_decls_space();
    lemma_list_more(rs, y, str(" "), lo);
    assert forall|p: int, e: int| lo <= p && #[trigger] att_at(y + str(" "), p, e) implies exists|k: int|
        0 <= k < rs.len() && (#[trigger] rs[k]).0.len() == p by {
        lemma_att_side(y, str(" "), p, e);
        if p >= y.len() {
            lemma_att_lt((y + str(" ")).subrange(p, e));
            assert((y + str(" ")).subrange(p, e)[0] == (y + str(" "))[p]);
            assert(false);
        }
        lemma_att_less(y, str(" "), p, e);
    }
}

/// No `AttlistDecl` starts at or after the end of `x`.
pub proof fn lemma_list_none(x: Seq<u32>)
    ensures
        roots_list(Seq::empty(), x, x.len() as int),
{
    assert forall|p: int, e: int| x.len() <= p && #[trigger] att_at(x, p, e) implies false by {
        lemma_att_lt(x.subrange(p, e));
    }
}

/// One declaration or white space `it` after a run `pre`: its only `AttlistDecl` is itself.
pub proof fn lemma_list_one(pre: Seq<u32>, it: Seq<u32>, rs: Seq<DefaultRoot>)
    requires
        decls(pre),
        alt(p_markupdecl(), p_s())(it),
        it.len() > 0,
        p_attlist_decl()(it) ==> rs.len() == 1 && rs[0].0 == pre && rs[0].3 == it,
        !p_attlist_decl()(it) ==> rs.len() == 0,
    ensures
        roots_list(rs, pre + it, pre.len() as int),
{
    hide(p_markupdecl);
    hide(p_attlist_decl);
    hide(decls);
    let x = pre + it;
    lemma_decls_one(it);
    assert(x.subrange(0, pre.len() as int) =~= pre);
    assert(x.subrange(pre.len() as int, x.len() as int) =~= it);
    assert forall|p: int, e: int| pre.len() <= p && #[trigger] att_at(x, p, e) implies p == pre.len() && e == x.len() && p_attlist_decl()(it) by {
        lemma_att_lt(x.subrange(p, e));
        assert(x.subrange(p, e)[0] == x[p]);
        if p_markupdecl()(it) {
            let b1 = lemma_decls_atoms(pre);
            let b2 = seq![0int, it.len() as int];
            assert(atoms_ok(it, b2)) by {
                reveal(atoms_ok);
                assert(it.subrange(0, it.len() as int) =~= it);
            }
            let bb = lemma_atoms_cat(pre, b1, it, b2);
            reveal(decls);
            lemma_aligned(x, bb, p, e);
            let k = choose|k: int| 0 <= k && k + 1 < bb.len() && bb[k] == p && #[trigger] bb[k + 1] == e;
            lemma_atom(pre, b1, 0);
            let m = b1.len() - 1;
            assert(bb[m] == pre.len());
            assert(bb[m + 1] == pre.len() + it.len());
            if k < m {
                lemma_b_mono(x, bb, k, m);
            }
            assert(k == m);
            assert(x.subrange(p, e) =~= it);
        } else {
            // White space: no declaration starts in it.
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), it);
            assert(x[p] == it[p - pre.len()]);
            assert(false);
        }
    }
    if p_attlist_decl()(it) {
        assert(att_at(x, pre.len() as int, x.len() as int));
    }
}

/// A list from `lo + 1` is one from `lo` when `x[lo]` is white space: no declaration starts there.
pub proof fn lemma_list_lower(rs: Seq<DefaultRoot>, x: Seq<u32>, lo: int)
    requires
        0 <= lo < x.len(),
        space()(x[lo]),
        roots_list(rs, x, lo + 1),
    ensures
        roots_list(rs, x, lo),
{
    assert forall|p: int, e: int| lo <= p && #[trigger] att_at(x, p, e) implies exists|k: int| 0 <= k < rs.len() && (#[trigger] rs[k]).0.len() == p by {
        if p == lo {
            lemma_att_lt(x.subrange(p, e));
            assert(x.subrange(p, e)[0] == x[p]);
            assert(false);
        }
    }
}

/// **The roots an item reads are, in order, the `AttlistDecl`s it writes** after the run `pre`.
#[verifier::spinoff_prover]
pub proof fn lemma_item_list(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        item()(it),
        decls(pre),
        read_item(f, sa, pre, own, cut, stack, it) is Ok,
    ensures
        decls(read_item(f, sa, pre, own, cut, stack, it)->Ok_0),
        roots_list(
            roots_item(f, sa, pre, own, cut, stack, it),
            pre + read_item(f, sa, pre, own, cut, stack, it)->Ok_0,
            pre.len() as int,
        ),
    decreases f, it.len(), 0nat,
{
    hide(wfc_pes_in_internal_subset);
    hide(entity_or_attlist_decl);
    hide(pe_binds);
    hide(p_attlist_decl);
    hide(p_markupdecl);
    hide(markupdecl_without_pe);
    hide(p_s);
    hide(decls);
    let o = read_item(f, sa, pre, own, cut, stack, it)->Ok_0;
    let rs = roots_item(f, sa, pre, own, cut, stack, it);
    let e = Seq::<u32>::empty();
    assert(decls(e)) by {
        reveal(decls);
    }
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 && !stack.contains(n) && wfc_pes_in_internal_subset()(r) {
                let g = (f - 1) as nat;
                let pre2 = pre + str(" ");
                reveal_strlit(" ");
                lemma_decls_space();
                lemma_decls_cat(pre, str(" "));
                lemma_text_list(g, sa, pre2, own, cut, stack.push(n), r);
                let o2 = read_text(g, sa, pre2, own, cut, stack.push(n), r)->Ok_0;
                assert(o == str(" ") + o2 + str(" "));
                lemma_decls_cat(str(" "), o2);
                lemma_decls_cat(str(" ") + o2, str(" "));
                assert(rs == roots_text(g, sa, pre2, own, cut, stack.push(n), r));
                lemma_decls_cat(pre2, o2);
                lemma_list_space(rs, pre2 + o2, pre2.len() as int);
                assert(pre2 + o2 + str(" ") =~= pre + o);
                assert(space()((pre + o)[pre.len() as int]));
                lemma_list_lower(rs, pre + o, pre.len() as int);
            } else {
                assert(rs.len() == 0);
                assert(o.len() == 0);
                assert(pre + o =~= pre);
                lemma_list_none(pre);
                assert(rs =~= Seq::<DefaultRoot>::empty());
            }
        } else {
            assert(rs.len() == 0);
            assert(o.len() == 0);
            assert(pre + o =~= pre);
            lemma_list_none(pre);
            assert(rs =~= Seq::<DefaultRoot>::empty());
        }
    } else if cut && entity_or_attlist_decl()(it) {
        assert(rs.len() == 0);
        assert(o.len() == 0);
        assert(pre + o =~= pre);
        lemma_list_none(pre);
        assert(rs =~= Seq::<DefaultRoot>::empty());
    } else {
        assert(o == it);
        reveal(markupdecl_without_pe);
        reveal(p_s);
        if markupdecl_without_pe()(it) {
            pruvo_xml_spec::interp::fuel::lemma_markupdecl_without_pe(it);
        }
        if p_pe_reference()(it) {
            pruvo_xml_spec::interp::references::lemma_pe_reference_shape(it);
        }
        assert(markupdecl_without_pe()(it) || p_s()(it));
        assert(it.len() > 0) by {
            reveal(p_markupdecl);
            if markupdecl_without_pe()(it) {
                lemma_markupdecl_lt(it);
            } else {
                pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), it);
            }
        }
        lemma_decls_one(it);
        if p_attlist_decl()(it) {
            assert(rs == seq![(pre, own, stack.len() == 0, it)]);
        } else {
            assert(rs.len() == 0);
        }
        lemma_list_one(pre, it, rs);
    }
}

/// **The roots a text reads are, in order, the `AttlistDecl`s it writes** after the run `pre`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_text_list(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, stack: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        decls(pre),
        read_text(f, sa, pre, own, cut, stack, t) is Ok,
    ensures
        decls(read_text(f, sa, pre, own, cut, stack, t)->Ok_0),
        roots_list(roots_text(f, sa, pre, own, cut, stack, t), pre + read_text(f, sa, pre, own, cut, stack, t)->Ok_0, pre.len() as int),
    decreases f, t.len(), 1nat,
{
    hide(item);
    hide(wfc_pes_in_internal_subset);
    hide(p_pe_reference);
    hide(entity_or_attlist_decl);
    hide(pe_rt_of);
    hide(pe_binds);
    hide(p_attlist_decl);
    hide(decls);
    hide(roots_list);
    hide(p_markupdecl);
    hide(att_at);
    let o = read_text(f, sa, pre, own, cut, stack, t)->Ok_0;
    let rs = roots_text(f, sa, pre, own, cut, stack, t);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        let i = first_item(t);
        pruvo_xml_spec::interp::fuel::lemma_first_item_ok(t);
        let it = t.subrange(0, i);
        let own2 = if stack.len() == 0 && !p_pe_reference()(it) {
            own + it
        } else {
            own
        };
        let rest = t.subrange(i, t.len() as int);
        let ri = read_item(f, sa, pre, own, cut, stack, it);
        assert(1 <= i <= t.len());
        assert(read_text(f, sa, pre, own, cut, stack, t) == match ri {
            Read::Ok(o1, c1) => match read_text(f, sa, pre + o1, own2, c1, stack, rest) {
                Read::Ok(o2, c2) => Read::Ok(o1 + o2, c2),
                other => other,
            },
            other => other,
        });
        assert(ri is Ok);
        let o1 = ri->Ok_0;
        let c1 = ri->Ok_1;
        lemma_item_list(f, sa, pre, own, cut, stack, it);
        lemma_decls_cat(pre, o1);
        let rt = read_text(f, sa, pre + o1, own2, c1, stack, rest);
        assert(rt is Ok);
        let o2 = rt->Ok_0;
        lemma_text_list(f, sa, pre + o1, own2, c1, stack, rest);
        assert(o == o1 + o2);
        let r1 = roots_item(f, sa, pre, own, cut, stack, it);
        let r2 = roots_text(f, sa, pre + o1, own2, c1, stack, rest);
        assert(rs == r1 + r2);
        assert((pre + o1).subrange(pre.len() as int, (pre + o1).len() as int) =~= o1);
        assert((pre + o1).subrange(0, pre.len() as int) =~= pre);
        lemma_list_cat(r1, r2, pre + o1, o2, pre.len() as int);
        assert(pre + o1 + o2 =~= pre + o);
        lemma_decls_cat(o1, o2);
    } else {
        assert(rs.len() == 0);
        assert(o.len() == 0);
        assert(pre + o =~= pre);
        lemma_list_none(pre);
        assert(rs =~= Seq::<DefaultRoot>::empty());
        assert(decls(o)) by {
            reveal(decls);
        }
    }
}

/// **`dtd_roots` lists, in order, the `AttlistDecl`s of the DTD as read**, each with the DTD as
/// read before it.
pub proof fn lemma_dtd_roots_list(sa: bool, x: Seq<u32>)
    requires
        dtd_read(sa, x) is Ok,
    ensures
        roots_list(dtd_roots(sa, x), dtd_read(sa, x)->Ok_0, 0),
        decls(dtd_read(sa, x)->Ok_0),
{
    let f = choose|f: nat| !(#[trigger] dtd_read_at(f, sa, x) is Fuel) && forall|g: nat| g < f ==> dtd_read_at(g, sa, x) is Fuel;
    assert(dtd_read(sa, x) == dtd_read_at(f, sa, x));
    let e = Seq::<u32>::empty();
    assert(decls(e)) by {
        reveal(decls);
    }
    lemma_text_list(f, sa, e, e, false, Seq::empty(), x);
    assert(e + dtd_read(sa, x)->Ok_0 =~= dtd_read(sa, x)->Ok_0);
}

// --- Two lists of the same text agree --------------------------------------------------------------

/// A split into atoms is a run of declarations and white space.
pub proof fn lemma_atoms_decls(x: Seq<u32>)
    requires
        atoms(x),
    ensures
        decls(x),
{
    let b = choose|b: Seq<int>| #[trigger] atoms_ok(x, b);
    assert(b.len() >= 1 && b[0] == 0) by {
        reveal(atoms_ok);
    }
    lemma_atoms_decls_from(x, b, 0);
    assert(x.subrange(b[0], x.len() as int) =~= x);
}

/// The atoms from `k` on make a run.
pub proof fn lemma_atoms_decls_from(x: Seq<u32>, b: Seq<int>, k: int)
    requires
        atoms_ok(x, b),
        0 <= k < b.len(),
    ensures
        decls(x.subrange(b[k], x.len() as int)),
    decreases b.len() - k,
{
    hide(p_markupdecl);
    lemma_atom(x, b, k);
    lemma_atom_bounds(x, b, k);
    if k + 1 == b.len() {
        assert(x.subrange(b[k], x.len() as int).len() == 0);
        reveal(decls);
    } else {
        lemma_atoms_decls_from(x, b, k + 1);
        lemma_atom_bounds(x, b, k + 1);
        let a = x.subrange(b[k], b[k + 1]);
        if !p_markupdecl()(a) {
            assert forall|q: int| 0 <= q < a.len() implies space()(#[trigger] a[q]) by {
                assert(a[q] == x[b[k] + q]);
            }
            pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), a);
        }
        lemma_decls_one(a);
        lemma_decls_cat(a, x.subrange(b[k + 1], x.len() as int));
        assert(a + x.subrange(b[k + 1], x.len() as int) =~= x.subrange(b[k], x.len() as int));
    }
}

/// A [29] `markupdecl` is an `AttlistDecl` exactly when its second and third characters are `!A`.
pub proof fn lemma_is_attlist(w: Seq<u32>)
    requires
        p_markupdecl()(w),
    ensures
        w.len() > 2,
        p_attlist_decl()(w) == (w[1] == 0x21 && w[2] == 0x41),
{
    pruvo_xml_spec::interp::unique::lemma_markupdecl_prefixes();
}

/// In a run, an `AttlistDecl` that starts at `p` ends at one place.
pub proof fn lemma_end_unique(x: Seq<u32>, p: int, e1: int, e2: int)
    requires
        decls(x),
        att_at(x, p, e1),
        att_at(x, p, e2),
    ensures
        e1 == e2,
{
    let b = lemma_decls_atoms(x);
    lemma_att_lt(x.subrange(p, e1));
    lemma_att_lt(x.subrange(p, e2));
    lemma_aligned(x, b, p, e1);
    lemma_aligned(x, b, p, e2);
    let k1 = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == p && #[trigger] b[k + 1] == e1;
    let k2 = choose|k: int| 0 <= k && k + 1 < b.len() && b[k] == p && #[trigger] b[k + 1] == e2;
    if k1 < k2 {
        lemma_b_mono(x, b, k1, k2);
    } else if k2 < k1 {
        lemma_b_mono(x, b, k2, k1);
    }
}

/// Two lists of the `AttlistDecl`s of the same run agree, entry by entry.
pub proof fn lemma_list_same(r1: Seq<DefaultRoot>, r2: Seq<DefaultRoot>, x: Seq<u32>)
    requires
        decls(x),
        roots_list(r1, x, 0),
        roots_list(r2, x, 0),
    ensures
        r1.len() == r2.len(),
        forall|j: int| 0 <= j < r1.len() ==> (#[trigger] r1[j]).0 == r2[j].0 && r1[j].3 == r2[j].3,
{
    hide(att_at);
    assert forall|j: int| 0 <= j < r1.len() && j < r2.len() implies (#[trigger] r1[j]).0.len() == r2[j].0.len() by {
        lemma_list_same_at(r1, r2, x, j);
    }
    if r1.len() > r2.len() {
        let m = r2.len() as int;
        let p = r1[m].0.len() as int;
        assert(att_at(x, p, p + r1[m].3.len()));
        let l = choose|l: int| 0 <= l < r2.len() && (#[trigger] r2[l]).0.len() == p;
        assert(r1[l].0.len() == r2[l].0.len());
    }
    if r2.len() > r1.len() {
        let m = r1.len() as int;
        let p = r2[m].0.len() as int;
        assert(att_at(x, p, p + r2[m].3.len()));
        let l = choose|l: int| 0 <= l < r1.len() && (#[trigger] r1[l]).0.len() == p;
        assert(r1[l].0.len() == r2[l].0.len());
    }
    assert forall|j: int| 0 <= j < r1.len() implies (#[trigger] r1[j]).0 == r2[j].0 && r1[j].3 == r2[j].3 by {
        let p = r1[j].0.len() as int;
        lemma_end_unique(x, p, p + r1[j].3.len(), p + r2[j].3.len());
    }
}

/// Entry `j` of two lists of the same run starts at the same place.
proof fn lemma_list_same_at(r1: Seq<DefaultRoot>, r2: Seq<DefaultRoot>, x: Seq<u32>, j: int)
    requires
        roots_list(r1, x, 0),
        roots_list(r2, x, 0),
        0 <= j < r1.len(),
        j < r2.len(),
    ensures
        r1[j].0.len() == r2[j].0.len(),
    decreases j,
{
    hide(att_at);
    if j > 0 {
        lemma_list_same_at(r1, r2, x, j - 1);
    }
    let p = r1[j].0.len() as int;
    assert(att_at(x, p, p + r1[j].3.len()));
    let l = choose|l: int| 0 <= l < r2.len() && (#[trigger] r2[l]).0.len() == p;
    let p2 = r2[j].0.len() as int;
    assert(att_at(x, p2, p2 + r2[j].3.len()));
    let m = choose|m: int| 0 <= m < r1.len() && (#[trigger] r1[m]).0.len() == p2;
    if l < j {
        // r2[l] == r1[j], but r1 grows from l to j.
        assert forall|i: int| 0 <= i < j implies (#[trigger] r1[i]).0.len() == r2[i].0.len() by {
            lemma_list_same_at(r1, r2, x, i);
        }
        assert(r1[l].0.len() == r2[l].0.len());
    } else if l > j {
        // r2[j] starts before r1[j]: it is r1[m] for some m < j, which is r2[m].
        assert(p2 < p);
        if m >= j {
            if m > j {
                assert(r1[j].0.len() < r1[m].0.len());
            }
        } else {
            lemma_list_same_at(r1, r2, x, m);
            assert(r2[m].0.len() < r2[j].0.len());
        }
    }
}

// --- The reader's log of the `AttlistDecl`s it writes ----------------------------------------------

/// The log `(lk, lq, ps)` as roots over the DTD as read so far `pre`: entry `j` is item `lq[j]` of
/// node `lk[j]`, written at `ps[j]`.
pub open spec fn at_view(infos: Seq<Info>, tv: Seq<Seq<u32>>, lk: Seq<usize>, lq: Seq<usize>, ps: Seq<int>, pre: Seq<u32>) -> Seq<DefaultRoot> {
    Seq::new(ps.len(), |j: int| (pre.subrange(0, ps[j]), Seq::<u32>::empty(), false, item_text(infos, tv, lk[j] as int, lq[j] as int)))
}

/// The log lists, in order, the `AttlistDecl`s of `pre`.
pub open spec fn at_ok_s(infos: Seq<Info>, tv: Seq<Seq<u32>>, lk: Seq<usize>, lq: Seq<usize>, ps: Seq<int>, pre: Seq<u32>) -> bool {
    &&& lk.len() == ps.len()
    &&& lq.len() == ps.len()
    &&& forall|j: int| 0 <= j < ps.len() ==> (#[trigger] lk[j]) < tv.len() && lq[j] < infos[lk[j] as int].items@.len()
    &&& forall|j: int| 0 <= j < ps.len() ==> 0 <= #[trigger] ps[j] <= pre.len()
    &&& roots_list(at_view(infos, tv, lk, lq, ps, pre), pre, 0)
}

/// The view does not change as `pre` grows.
proof fn lemma_view_more(infos: Seq<Info>, tv: Seq<Seq<u32>>, lk: Seq<usize>, lq: Seq<usize>, ps: Seq<int>, pre: Seq<u32>, w: Seq<u32>)
    requires
        forall|j: int| 0 <= j < ps.len() ==> 0 <= #[trigger] ps[j] <= pre.len(),
    ensures
        at_view(infos, tv, lk, lq, ps, pre + w) == at_view(infos, tv, lk, lq, ps, pre),
{
    assert forall|j: int| 0 <= j < ps.len() implies (pre + w).subrange(0, ps[j]) == pre.subrange(0, #[trigger] ps[j]) by {
        assert((pre + w).subrange(0, ps[j]) =~= pre.subrange(0, ps[j]));
    }
    assert(at_view(infos, tv, lk, lq, ps, pre + w) =~= at_view(infos, tv, lk, lq, ps, pre));
}

/// The empty log lists the `AttlistDecl`s of nothing.
pub proof fn lemma_at_empty(infos: Seq<Info>, tv: Seq<Seq<u32>>)
    ensures
        at_ok_s(infos, tv, Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty()),
{
    let x = Seq::<u32>::empty();
    lemma_list_none(x);
    assert(at_view(infos, tv, Seq::empty(), Seq::empty(), Seq::empty(), x) =~= Seq::<DefaultRoot>::empty());
}

/// Writing `w`, white space or a declaration other than an `AttlistDecl`, leaves the log right.
pub proof fn lemma_at_other(infos: Seq<Info>, tv: Seq<Seq<u32>>, lk: Seq<usize>, lq: Seq<usize>, ps: Seq<int>, pre: Seq<u32>, w: Seq<u32>)
    requires
        at_ok_s(infos, tv, lk, lq, ps, pre),
        atoms(pre),
        w.len() == 0 || (alt(p_markupdecl(), p_s())(w) && !p_attlist_decl()(w)),
    ensures
        at_ok_s(infos, tv, lk, lq, ps, pre + w),
{
    lemma_view_more(infos, tv, lk, lq, ps, pre, w);
    let v = at_view(infos, tv, lk, lq, ps, pre);
    if w.len() == 0 {
        assert(pre + w =~= pre);
    } else {
        lemma_atoms_decls(pre);
        let e = Seq::<DefaultRoot>::empty();
        lemma_list_one(pre, w, e);
        lemma_decls_one(w);
        assert(pre.subrange(0, 0).len() == 0);
        assert(decls(pre.subrange(0, 0))) by {
            reveal(decls);
        }
        assert(pre.subrange(0, pre.len() as int) =~= pre);
        lemma_list_cat(v, e, pre, w, 0);
        assert(v + e =~= v);
    }
}

/// Writing the `AttlistDecl` `w`, item `q` of node `k`, adds it to the log.
pub proof fn lemma_at_push(infos: Seq<Info>, tv: Seq<Seq<u32>>, lk: Seq<usize>, lq: Seq<usize>, ps: Seq<int>, pre: Seq<u32>, k: usize, q: usize)
    requires
        at_ok_s(infos, tv, lk, lq, ps, pre),
        atoms(pre),
        k < tv.len(),
        q < infos[k as int].items@.len(),
        p_attlist_decl()(item_text(infos, tv, k as int, q as int)),
    ensures
        at_ok_s(infos, tv, lk.push(k), lq.push(q), ps.push(pre.len() as int), pre + item_text(infos, tv, k as int, q as int)),
{
    let w = item_text(infos, tv, k as int, q as int);
    let ps2 = ps.push(pre.len() as int);
    let lk2 = lk.push(k);
    let lq2 = lq.push(q);
    lemma_view_more(infos, tv, lk, lq, ps, pre, w);
    let v = at_view(infos, tv, lk, lq, ps, pre);
    lemma_atoms_decls(pre);
    lemma_att_lt(w);
    let one = seq![(pre, Seq::<u32>::empty(), false, w)];
    lemma_list_one(pre, w, one);
    lemma_decls_one(w);
    assert(decls(pre.subrange(0, 0))) by {
        reveal(decls);
    }
    assert(pre.subrange(0, pre.len() as int) =~= pre);
    lemma_list_cat(v, one, pre, w, 0);
    assert(pre.subrange(0, pre.len() as int) =~= pre);
    assert((pre + w).subrange(0, pre.len() as int) =~= pre);
    assert(at_view(infos, tv, lk2, lq2, ps2, pre + w) =~= v + one) by {
        assert forall|j: int| 0 <= j < ps.len() implies (pre + w).subrange(0, #[trigger] ps2[j]) == pre.subrange(0, ps[j]) by {
            assert((pre + w).subrange(0, ps[j]) =~= pre.subrange(0, ps[j]));
        }
    }
}

// --- The `AttlistDecl`s of a run, found by scanning it ---------------------------------------------

/// The roots that the starts `ss` and ends `es` mark in `x`.
pub open spec fn scan_view(x: Seq<u32>, ss: Seq<usize>, es: Seq<usize>) -> Seq<DefaultRoot> {
    Seq::new(ss.len(), |j: int| (x.subrange(0, ss[j] as int), Seq::<u32>::empty(), false, x.subrange(ss[j] as int, es[j] as int)))
}

/// A run that starts with white space goes on as a run after it.
pub proof fn lemma_decls_tail_space(y: Seq<u32>)
    requires
        decls(y),
        y.len() > 0,
        space()(y[0]),
    ensures
        decls(y.subrange(1, y.len() as int)),
{
    hide(p_markupdecl);
    let m = choose|m: int| 1 <= m <= y.len() && #[trigger] alt(p_markupdecl(), p_s())(y.subrange(0, m)) && in_star(
        alt(p_markupdecl(), p_s()),
        y.subrange(m, y.len() as int),
    );
    let a = y.subrange(0, m);
    let rest = y.subrange(m, y.len() as int);
    if p_markupdecl()(a) {
        lemma_markupdecl_lt(a);
        assert(a[0] == y[0]);
        assert(false);
    }
    pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), a);
    if m == 1 {
        assert(y.subrange(1, y.len() as int) =~= rest);
    } else {
        let a1 = y.subrange(1, m);
        assert forall|q: int| 0 <= q < a1.len() implies space()(#[trigger] a1[q]) by {
            assert(a1[q] == a[q + 1]);
        }
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), a1);
        lemma_decls_one(a1);
        lemma_decls_cat(a1, rest);
        assert(a1 + rest =~= y.subrange(1, y.len() as int));
    }
}

/// A run that does not start with white space starts with a [29] `markupdecl`, and goes on as a
/// run after it.
pub proof fn lemma_decls_head(y: Seq<u32>) -> (m: int)
    requires
        decls(y),
        y.len() > 0,
        !space()(y[0]),
    ensures
        1 <= m <= y.len(),
        p_markupdecl()(y.subrange(0, m)),
        decls(y.subrange(m, y.len() as int)),
{
    hide(p_markupdecl);
    let m = choose|m: int| 1 <= m <= y.len() && #[trigger] alt(p_markupdecl(), p_s())(y.subrange(0, m)) && in_star(
        alt(p_markupdecl(), p_s()),
        y.subrange(m, y.len() as int),
    );
    let a = y.subrange(0, m);
    if !p_markupdecl()(a) {
        pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), a);
        assert(a[0] == y[0]);
        assert(false);
    }
    m
}

/// **The `AttlistDecl`s of the run `o`**, in order: their starts and ends. At most `400 · |o| + 1`
/// steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn att_scan(o: &[u32]) -> (r: (Vec<usize>, Vec<usize>, Ghost<nat>))
    requires
        decls(o@),
    ensures
        r.0@.len() == r.1@.len(),
        forall|j: int| 0 <= j < r.0@.len() ==> (#[trigger] r.0@[j]) <= r.1@[j] <= o@.len(),
        roots_list(scan_view(o@, r.0@, r.1@), o@, 0),
        r.2@ <= 400 * o@.len() + 1,
        forall|j: int, k: int| 0 <= j < k < r.0@.len() ==> #[trigger] r.1@[j] <= #[trigger] r.0@[k],
{
    hide(roots_list);
    hide(att_at);
    hide(p_markupdecl);
    hide(p_attlist_decl);
    let n = o.len();
    let mut ss: Vec<usize> = Vec::new();
    let mut es: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(o@.subrange(0, 0).len() == 0);
        assert(decls(o@.subrange(0, 0))) by {
            reveal(decls);
        }
        assert(o@.subrange(0, n as int) =~= o@);
        lemma_list_none(o@.subrange(0, 0));
        assert(scan_view(o@, ss@, es@) =~= Seq::<DefaultRoot>::empty());
    }
    while i < n
        invariant
            i <= n == o@.len(),
            decls(o@.subrange(0, i as int)),
            decls(o@.subrange(i as int, n as int)),
            ss@.len() == es@.len(),
            forall|j: int| 0 <= j < ss@.len() ==> (#[trigger] ss@[j]) <= es@[j],
            forall|j: int| 0 <= j < ss@.len() ==> (#[trigger] es@[j]) <= i,
            forall|j: int, k: int| 0 <= j < k < ss@.len() ==> #[trigger] es@[j] <= #[trigger] ss@[k],
            roots_list(scan_view(o@, ss@, es@), o@.subrange(0, i as int), 0),
            cost <= 400 * i,
        decreases n - i,
    {
        let ghost y = o@.subrange(0, i as int);
        let ghost z = o@.subrange(i as int, n as int);
        let ghost v0 = scan_view(o@, ss@, es@);
        proof {
            assert(z[0] == o@[i as int]);
        }
        if is_space(o[i]) {
            proof {
                lemma_decls_tail_space(z);
                assert(z.subrange(1, z.len() as int) =~= o@.subrange(i + 1, n as int));
                let w = o@.subrange(i as int, i + 1);
                assert(w[0] == o@[i as int]);
                pruvo_xml_spec::interp::grammar::lemma_plus_class(space(), w);
                lemma_att_lt_not(w);
                let e = Seq::<DefaultRoot>::empty();
                lemma_list_one(y, w, e);
                lemma_decls_one(w);
                assert(y.subrange(0, 0).len() == 0);
                assert(decls(y.subrange(0, 0))) by {
                    reveal(decls);
                }
                assert(y.subrange(0, y.len() as int) =~= y);
                lemma_list_cat(v0, e, y, w, 0);
                assert(y + w =~= o@.subrange(0, i + 1));
                assert(v0 + e =~= v0);
                lemma_decls_cat(y, w);
                // The iteration and its `is_space` call.
                cost = cost + 2;
                assert forall|j: int| 0 <= j < ss@.len() implies (#[trigger] ss@[j]) <= es@[j] <= i + 1 by {
                    assert(ss@[j] <= es@[j] <= i);
                }
                assert(decls(o@.subrange(0, i + 1)));
                assert(decls(o@.subrange(i + 1, n as int)));
                assert(roots_list(scan_view(o@, ss@, es@), o@.subrange(0, i + 1), 0));
                assert(cost <= 400 * (i + 1));
            }
            i += 1;
        } else {
            let ghost m = lemma_decls_head(z);
            let (r, _, _, Ghost(c)) = rec_markupdecl(o, i, false);
            proof {
                assert(z.subrange(0, m) =~= o@.subrange(i as int, i + m));
            }
            match r {
                Some(f) => {
                    let ghost w = o@.subrange(i as int, f as int);
                    proof {
                        assert(f == i + m);
                        assert(z.subrange(m, z.len() as int) =~= o@.subrange(f as int, n as int));
                        lemma_markupdecl_lt(w);
                        lemma_is_attlist(w);
                        assert(w[1] == o@[i + 1] && w[2] == o@[i + 2]);
                    }
                    let att = f - i > 2 && o[i + 1] == 0x21 && o[i + 2] == 0x41;
                    let ghost one = if att {
                        seq![(y, Seq::<u32>::empty(), false, w)]
                    } else {
                        Seq::<DefaultRoot>::empty()
                    };
                    proof {
                        lemma_list_one(y, w, one);
                        lemma_decls_one(w);
                        assert(decls(y.subrange(0, 0))) by {
                            reveal(decls);
                        }
                        assert(y.subrange(0, y.len() as int) =~= y);
                        lemma_list_cat(v0, one, y, w, 0);
                        assert(y + w =~= o@.subrange(0, f as int));
                        lemma_decls_cat(y, w);
                    }
                    let ghost ss0 = ss@;
                    let ghost es0 = es@;
                    if att {
                        ss.push(i);
                        es.push(f);
                        proof {
                            assert forall|j: int, k: int| 0 <= j < k < ss@.len() implies #[trigger] es@[j] <= #[trigger] ss@[k] by {
                                if k < ss0.len() {
                                    assert(es@[j] == es0[j] && ss@[k] == ss0[k]);
                                } else {
                                    assert(es@[j] == es0[j]);
                                    assert(es0[j] <= i);
                                }
                            }
                            assert forall|j: int| 0 <= j < ss@.len() implies (#[trigger] ss@[j]) <= es@[j] <= f by {
                                if j < ss0.len() {
                                    assert(ss@[j] == ss0[j] && es@[j] == es0[j]);
                                    assert(ss0[j] <= es0[j] <= i);
                                }
                            }
                            assert(scan_view(o@, ss@, es@) =~= v0 + one) by {
                                assert(o@.subrange(0, i as int) == y);
                            }
                        }
                    } else {
                        proof {
                            assert(v0 + one =~= v0);
                        }
                    }
                    proof {
                        // The iteration, its `is_space` call, the recognizer, and two pushes for an
                        // `AttlistDecl`.
                        cost = cost + c + 2 + if att { 2nat } else { 0nat };
                        assert(f >= i);
                        assert forall|j: int| 0 <= j < ss@.len() implies (#[trigger] ss@[j]) <= es@[j] <= f by {
                            if !att {
                                assert(ss@[j] == ss0[j] && es@[j] == es0[j]);
                                assert(ss0[j] <= es0[j] <= i);
                            }
                        }
                        assert(decls(o@.subrange(0, f as int)));
                        assert(decls(o@.subrange(f as int, n as int)));
                        assert(roots_list(scan_view(o@, ss@, es@), o@.subrange(0, f as int), 0));
                        assert(cost <= 400 * f);
                    }
                    i = f;
                },
                None => {
                    proof {
                        assert(false);
                    }
                    return (ss, es, Ghost(cost + 1));
                },
            }
        }
    }
    proof {
        assert(o@.subrange(0, n as int) =~= o@);
    }
    (ss, es, Ghost(cost + 1))
}

/// White space is not an `AttlistDecl`.
proof fn lemma_att_lt_not(w: Seq<u32>)
    requires
        w.len() > 0,
        space()(w[0]),
    ensures
        !p_attlist_decl()(w),
        alt(p_markupdecl(), p_s())(w) || true,
{
    if p_attlist_decl()(w) {
        lemma_att_lt(w);
    }
}

/// `ss` and `es` place the default values' roots of the internal subset `x0` in its DTD as read
/// `o`, as `dtd_roots_of` finds them: entry `j` is the declaration `o[ss[j]..es[j]]`.
#[verifier::opaque]
pub open spec fn droots_ok(ss: Seq<usize>, es: Seq<usize>, sa: bool, x0: Seq<u32>) -> bool {
    let o = dtd_read(sa, x0)->Ok_0;
    &&& ss.len() == es.len()
    &&& ss.len() == dtd_roots(sa, x0).len()
    &&& forall|j: int|
        0 <= j < ss.len() ==> (#[trigger] ss[j]) <= es[j] <= o.len() && dtd_roots(sa, x0)[j].0 == o.subrange(0, ss[j] as int)
            && dtd_roots(sa, x0)[j].3 == o.subrange(ss[j] as int, es[j] as int)
    &&& forall|j: int, k: int| 0 <= j < k < ss.len() ==> #[trigger] es[j] <= #[trigger] ss[k]
}

/// What `droots_ok` says of the budgeted reading's output `o`.
#[verifier::spinoff_prover]
pub proof fn lemma_droots(ss: Seq<usize>, es: Seq<usize>, o: Seq<u32>, sa: bool, lim: (nat, nat, nat), x0: Seq<u32>)
    requires
        droots_ok(ss, es, sa, x0),
        dtd_read_b(sa, lim, x0) matches ReadB::Ok(o2, _, _) && o2 == o,
    ensures
        ss.len() == es.len(),
        ss.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < ss.len() ==> (#[trigger] ss[j]) <= es[j] <= o.len() && dtd_roots(sa, x0)[j].0 == o.subrange(0, ss[j] as int)
                && dtd_roots(sa, x0)[j].3 == o.subrange(ss[j] as int, es[j] as int),
        forall|j: int, k: int| 0 <= j < k < ss.len() ==> #[trigger] es[j] <= #[trigger] ss[k],
{
    hide(dtd_roots);
    hide(dtd_read);
    hide(dtd_read_b);
    reveal(droots_ok);
    pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
    assert(dtd_read(sa, x0)->Ok_0 == o);
    assert forall|j: int| 0 <= j < ss.len() implies (#[trigger] ss[j]) <= es[j] <= o.len() && dtd_roots(sa, x0)[j].0 == o.subrange(
        0,
        ss[j] as int,
    ) && dtd_roots(sa, x0)[j].3 == o.subrange(ss[j] as int, es[j] as int) by {
        let at = ss[j];
    }
}

/// **The default values' roots of the internal subset `x0`** (`dtd_roots`), from its budgeted
/// reading's output `o`: entry `j` is the declaration `o[ss[j]..es[j]]`, read after `o[..ss[j]]`. At
/// most `400 · |o| + 1` steps.
#[verifier::spinoff_prover]
pub fn dtd_roots_of(o: &[u32], Ghost(sa): Ghost<bool>, Ghost(lim): Ghost<(nat, nat, nat)>, Ghost(x0): Ghost<Seq<u32>>) -> (r: (Vec<usize>, Vec<usize>, Ghost<nat>))
    requires
        dtd_read_b(sa, lim, x0) matches ReadB::Ok(o2, _, _) && o2 == o@,
    ensures
        r.0@.len() == r.1@.len(),
        r.0@.len() == dtd_roots(sa, x0).len(),
        forall|j: int|
            0 <= j < r.0@.len() ==> (#[trigger] r.0@[j]) <= r.1@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(0, r.0@[j] as int)
                && dtd_roots(sa, x0)[j].3 == o@.subrange(r.0@[j] as int, r.1@[j] as int),
        r.2@ <= 400 * o@.len() + 1,
        forall|j: int, k: int| 0 <= j < k < r.0@.len() ==> #[trigger] r.1@[j] <= #[trigger] r.0@[k],
        droots_ok(r.0@, r.1@, sa, x0),
{
    hide(roots_list);
    hide(dtd_roots);
    hide(dtd_read);
    proof {
        pruvo_xml_spec::interp::params::lemma_dtd_read_b(sa, lim, x0);
        assert(dtd_read(sa, x0) is Ok && dtd_read(sa, x0)->Ok_0 == o@);
        lemma_dtd_roots_list(sa, x0);
    }
    let (ss, es, Ghost(c)) = att_scan(o);
    proof {
        let v = scan_view(o@, ss@, es@);
        lemma_list_same(dtd_roots(sa, x0), v, o@);
        assert forall|j: int| 0 <= j < ss@.len() implies (#[trigger] ss@[j]) <= es@[j] <= o@.len() && dtd_roots(sa, x0)[j].0 == o@.subrange(
            0,
            ss@[j] as int,
        ) && dtd_roots(sa, x0)[j].3 == o@.subrange(ss@[j] as int, es@[j] as int) by {
            assert(v[j].0 == o@.subrange(0, ss@[j] as int));
            assert(v[j].3 == o@.subrange(ss@[j] as int, es@[j] as int));
        }
        assert(droots_ok(ss@, es@, sa, x0)) by {
            reveal(droots_ok);
            assert(dtd_read(sa, x0)->Ok_0 == o@);
            let oo = dtd_read(sa, x0)->Ok_0;
            assert(oo == o@);
            assert(ss@.len() == es@.len());
            assert(ss@.len() == dtd_roots(sa, x0).len());
            assert forall|j: int| 0 <= j < ss@.len() implies (#[trigger] ss@[j]) <= es@[j] <= oo.len() && dtd_roots(sa, x0)[j].0 == oo.subrange(
                0,
                ss@[j] as int,
            ) && dtd_roots(sa, x0)[j].3 == oo.subrange(ss@[j] as int, es@[j] as int) by {
                assert(scan_view(o@, ss@, es@)[j].0 == o@.subrange(0, ss@[j] as int));
            }
            assert forall|j: int, k: int| 0 <= j < k < ss@.len() implies #[trigger] es@[j] <= #[trigger] ss@[k] by {}
        }
    }
    (ss, es, Ghost(c))
}

} // verus!
