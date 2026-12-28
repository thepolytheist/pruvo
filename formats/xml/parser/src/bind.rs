//! Bind (decision 0018, section 1; decision 0019): the internal subset read as
//! `params::read_text` reads it, over the declaration tree (`dtree`), with each parameter entity's
//! state kept in tables indexed by its name's number (`peids`). This file holds the tables and
//! their relation to the reading's state; the reading itself follows.

use crate::dtree::{Info, build_tree};
#[cfg(verus_only)]
use crate::dtree::{info_ok, link_ok, sub};
#[cfg(verus_only)]
use crate::pedecl::pdecl;
use crate::peids::pe_ids;
#[cfg(verus_only)]
use crate::peids::pe_name_of;
#[cfg(verus_only)]
use crate::readsplit::lemma_first_space;
#[cfg(verus_only)]
use crate::skeleton::Item;
#[cfg(verus_only)]
use crate::skeleton::Part;
#[cfg(verus_only)]
use crate::skeleton::{item_ok, items_tile, subset_kind};
#[cfg(verus_only)]
use crate::theorems::tree_sum;
#[cfg(verus_only)]
use pruvo_xml_spec::common::space;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::entity_value_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::p_markupdecl;
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{markupdecl_without_pe, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::entity_decl::{entity_decl_with, p_entity_decl};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::str;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::{cat, lit};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{
    atoms, declares, ires, lemma_ires_cat, lemma_res_one, lemma_spaces_declare_nothing,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::bind::{clean_item, clean_text, lemma_ires_of, refers};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{closed, fam, good, stack_ok};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::{ipd, ipd_name, ipd_of, ipd_rt, lemma_ipd_choose};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::def_rt;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::prepend;
#[cfg(verus_only)]
use pruvo_xml_spec::names::p_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::params::dtd_read;
#[cfg(verus_only)]
use pruvo_xml_spec::params::entity_or_attlist_decl;
#[cfg(verus_only)]
use pruvo_xml_spec::params::pe_decl_def;
#[cfg(verus_only)]
use pruvo_xml_spec::params::{Read, read_item, read_text};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{first_item, pe_rt, pe_text_rule};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// No entry: the parameter entity is not bound to an internal entity.
pub const NONE: usize = usize::MAX;

/// The number of entries of `v` that are not `NONE`.
pub open spec fn count_set(v: Seq<usize>) -> nat
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        count_set(v.drop_last()) + (if v.last() != NONE {
            1nat
        } else {
            0
        })
    }
}

/// No more entries are set than there are.
pub proof fn lemma_count_set_le(v: Seq<usize>)
    ensures
        count_set(v) <= v.len(),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_count_set_le(v.drop_last());
    }
}

/// Setting an entry that was `NONE` adds one.
pub proof fn lemma_count_set(v: Seq<usize>, i: int, x: usize)
    requires
        0 <= i < v.len(),
        v[i] == NONE,
        x != NONE,
    ensures
        count_set(v.update(i, x)) == count_set(v) + 1,
    decreases v.len(),
{
    if i < v.len() - 1 {
        lemma_count_set(v.drop_last(), i, x);
        assert(v.update(i, x).drop_last() =~= v.drop_last().update(i, x));
    } else {
        assert(v.update(i, x).drop_last() =~= v.drop_last());
    }
}

/// The tables of Bind, by name number: `pe_int[i]`, the node of the internal entity `i` is bound
/// to (or `NONE`); `pe_dec[i]`, whether `i` is declared; `own_dec[i]`, whether the internal subset
/// itself declares it; `on_st[i]`, whether it is being included.
pub struct Tables {
    pub pe_int: Vec<usize>,
    pub pe_dec: Vec<bool>,
    pub own_dec: Vec<bool>,
    pub on_st: Vec<bool>,
}

/// The tables, as sequences, describe the state `(pre, own, stack)` of the reading, for the names
/// `nm` (name number `i` is `nm[i]`) and the nodes' texts `tv`.
pub open spec fn tables_ok_s(
    pi: Seq<usize>,
    pd: Seq<bool>,
    od: Seq<bool>,
    os: Seq<bool>,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
) -> bool {
    &&& pi.len() == nm.len()
    &&& pd.len() == nm.len()
    &&& od.len() == nm.len()
    &&& os.len() == nm.len()
    &&& forall|j: int, k: int| 0 <= j < nm.len() && 0 <= k < nm.len() && #[trigger] nm[j] == #[trigger] nm[k] ==> j == k
    &&& atoms(pre)
    &&& atoms(own)
    &&& forall|i: int| 0 <= i < nm.len() ==> ((#[trigger] pi[i] != NONE) == (ires(pre, nm[i]) is Some))
    &&& forall|i: int|
        0 <= i < nm.len() && #[trigger] pi[i] != NONE ==> pi[i] < tv.len() && tv[pi[i] as int] == ires(pre, nm[i])->Some_0
    &&& forall|i: int| 0 <= i < nm.len() ==> #[trigger] pd[i] == declares(pre, nm[i])
    &&& forall|i: int| 0 <= i < nm.len() ==> #[trigger] od[i] == declares(own, nm[i])
    &&& forall|i: int| 0 <= i < nm.len() ==> #[trigger] os[i] == stack.contains(nm[i])
    &&& forall|n: Seq<u32>| #[trigger] declares(pre, n) ==> exists|i: int| 0 <= i < nm.len() && nm[i] == n
}

/// The tables describe the state `(pre, own, stack)` of the reading (`tables_ok_s`).
pub open spec fn tables_ok(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
) -> bool {
    tables_ok_s(tb.pe_int@, tb.pe_dec@, tb.own_dec@, tb.on_st@, pre, own, stack, nm, tv)
}

/// After white space, every parameter entity resolves as before.
pub proof fn lemma_after_spaces(pre: Seq<u32>, w: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre),
        w.len() > 0,
        forall|q: int| 0 <= q < w.len() ==> space()(#[trigger] w[q]),
    ensures
        atoms(w),
        ires(pre + w, n) == ires(pre, n),
        declares(pre + w, n) == declares(pre, n),
{
    pruvo_xml_spec::interp::bind::lemma_atoms_one(w);
    lemma_spaces_declare_nothing(w, n);
    lemma_ires_cat(pre, w, n);
}

/// After a declaration `d` that declares no parameter entity, every one resolves as before.
pub proof fn lemma_after_other(pre: Seq<u32>, d: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre),
        p_markupdecl()(d),
        forall|m: Seq<u32>| !#[trigger] pdecl(d, m),
    ensures
        atoms(d),
        ires(pre + d, n) == ires(pre, n),
        declares(pre + d, n) == declares(pre, n),
{
    pruvo_xml_spec::interp::bind::lemma_atoms_one(d);
    lemma_res_one(d, n);
    assert(!pdecl(d, n));
    lemma_ires_cat(pre, d, n);
}

/// The internal resolution a lone internal parameter-entity declaration gives its own name.
proof fn lemma_ires_lone(d: Seq<u32>, n: Seq<u32>)
    requires
        p_markupdecl()(d),
        pdecl(d, n),
        forall|k: Seq<u32>| #[trigger] pdecl(d, k) ==> k == n,
    ensures
        ires(d, n) == (if ipd_of(d) {
            Some(ipd_rt(d))
        } else {
            None::<Seq<u32>>
        }),
{
    hide(pe_decl_def);
    hide(p_markupdecl);
    lemma_res_one(d, n);
    if ipd_of(d) {
        let (nn, r) = choose|nn: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, nn, r);
        lemma_ipd_choose(d, nn, r);
        crate::pedecl::lemma_ipd_pdecl(d, nn, r);
        assert(nn == n);
        assert(pruvo_xml_spec::params::pe_rt_of(d, n, r));
        let r2 = ires(d, n)->Some_0;
        assert(pruvo_xml_spec::params::pe_rt_of(d, n, r2));
        pruvo_xml_spec::interp::fuel::lemma_ipd_unique(d, n, r, n, r2);
    } else {
        assert forall|r: Seq<u32>| !#[trigger] pruvo_xml_spec::params::pe_rt_of(d, n, r) by {
            if pruvo_xml_spec::params::pe_rt_of(d, n, r) {
                assert(ipd(d, n, r));
            }
        }
    }
}

/// After a parameter-entity declaration `d` of the name `m`, `m` resolves as before if it was
/// declared, and as `d` says otherwise; every other name resolves as before.
#[verifier::spinoff_prover]
pub proof fn lemma_after_pdecl(pre: Seq<u32>, d: Seq<u32>, m: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre),
        p_markupdecl()(d),
        pdecl(d, m),
        forall|k: Seq<u32>| #[trigger] pdecl(d, k) ==> k == m,
    ensures
        atoms(d),
        declares(pre + d, n) == (declares(pre, n) || n == m),
        n != m ==> ires(pre + d, n) == ires(pre, n),
        n == m && declares(pre, n) ==> ires(pre + d, n) == ires(pre, n),
        n == m && !declares(pre, n) ==> ires(pre + d, n) == (if ipd_of(d) {
            Some(ipd_rt(d))
        } else {
            None::<Seq<u32>>
        }),
{
    hide(pe_decl_def);
    hide(p_markupdecl);
    pruvo_xml_spec::interp::bind::lemma_atoms_one(d);
    lemma_res_one(d, n);
    lemma_ires_cat(pre, d, n);
    if n != m {
        assert(!pdecl(d, n));
        assert(!declares(d, n));
    }
    if n == m {
        lemma_ires_lone(d, n);
    }
}

/// A name not declared is not bound to an internal entity.
pub proof fn lemma_after_spaces_none(pre: Seq<u32>, n: Seq<u32>)
    requires
        atoms(pre),
        !declares(pre, n),
    ensures
        ires(pre, n) is None,
{
    pruvo_xml_spec::interp::bind::lemma_atoms_empty();
    lemma_ires_cat(pre, Seq::empty(), n);
}

/// White space leaves the tables right: nothing is declared.
pub proof fn lemma_tables_spaces(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    w: Seq<u32>,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
        w.len() > 0,
        forall|q: int| 0 <= q < w.len() ==> space()(#[trigger] w[q]),
    ensures
        tables_ok(tb, pre + w, own, stack, nm, tv),
        stack.len() == 0 ==> tables_ok(tb, pre + w, own + w, stack, nm, tv),
{
    reveal(tables_ok_s);
    assert forall|i: int| 0 <= i < nm.len() implies ires(pre + w, nm[i]) == ires(pre, nm[i]) && declares(pre + w, nm[i])
        == declares(pre, nm[i]) && declares(own + w, nm[i]) == declares(own, nm[i]) by {
        lemma_after_spaces(pre, w, nm[i]);
        lemma_after_spaces(own, w, nm[i]);
    }
    assert forall|n: Seq<u32>| #[trigger] declares(pre + w, n) implies exists|i: int| 0 <= i < nm.len() && nm[i] == n by {
        lemma_after_spaces(pre, w, n);
    }
    pruvo_xml_spec::interp::bind::lemma_atoms_one(w);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(pre, w);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(own, w);
}

/// A declaration with no parameter entity leaves the tables right.
pub proof fn lemma_tables_other(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    d: Seq<u32>,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
        p_markupdecl()(d),
        forall|m: Seq<u32>| !#[trigger] pdecl(d, m),
    ensures
        tables_ok(tb, pre + d, own, stack, nm, tv),
        tables_ok(tb, pre + d, own + d, stack, nm, tv),
        tables_ok(tb, pre, own + d, stack, nm, tv),
{
    reveal(tables_ok_s);
    assert forall|i: int| 0 <= i < nm.len() implies ires(pre + d, nm[i]) == ires(pre, nm[i]) && declares(pre + d, nm[i])
        == declares(pre, nm[i]) && declares(own + d, nm[i]) == declares(own, nm[i]) by {
        lemma_after_other(pre, d, nm[i]);
        lemma_after_other(own, d, nm[i]);
    }
    assert forall|n: Seq<u32>| #[trigger] declares(pre + d, n) implies exists|i: int| 0 <= i < nm.len() && nm[i] == n by {
        lemma_after_other(pre, d, n);
    }
    pruvo_xml_spec::interp::bind::lemma_atoms_one(d);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(pre, d);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(own, d);
}

/// The tables after the parameter-entity declaration `d` of name number `i` (`emit_pdecl`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_tables_pdecl(
    pi: Seq<usize>,
    pd: Seq<bool>,
    od: Seq<bool>,
    os: Seq<bool>,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    d: Seq<u32>,
    i: int,
    link: Option<usize>,
    top: bool,
)
    requires
        tables_ok_s(pi, pd, od, os, pre, own, stack, nm, tv),
        p_markupdecl()(d),
        0 <= i < nm.len(),
        pdecl(d, nm[i]),
        forall|k: Seq<u32>| #[trigger] pdecl(d, k) ==> k == nm[i],
        (link is Some) == ipd_of(d),
        link matches Some(c) ==> c < tv.len() && c != NONE && tv[c as int] == ipd_rt(d),
    ensures
        tables_ok_s(
            if !pd[i] && link is Some { pi.update(i, link->Some_0) } else { pi },
            pd.update(i, true),
            if top { od.update(i, true) } else { od },
            os,
            pre + d,
            if top { own + d } else { own },
            stack,
            nm,
            tv,
        ),
        !pd[i] && link is Some ==> pi[i] == NONE,
        pi.len() == nm.len() && pd.len() == nm.len() && od.len() == nm.len(),
{
    reveal(tables_ok_s);
    let m = nm[i];
    let pi2 = if !pd[i] && link is Some { pi.update(i, link->Some_0) } else { pi };
    let pd2 = pd.update(i, true);
    let od2 = if top { od.update(i, true) } else { od };
    let own2 = if top { own + d } else { own };
    assert forall|j: int| 0 <= j < nm.len() implies ires(pre + d, nm[j]) == (if nm[j] == m && !declares(pre, nm[j]) {
        if ipd_of(d) {
            Some(ipd_rt(d))
        } else {
            None::<Seq<u32>>
        }
    } else {
        ires(pre, nm[j])
    }) && declares(pre + d, nm[j]) == (declares(pre, nm[j]) || nm[j] == m) && declares(own + d, nm[j]) == (declares(own, nm[j])
        || nm[j] == m) by {
        lemma_after_pdecl(pre, d, m, nm[j]);
        lemma_after_pdecl(own, d, m, nm[j]);
    }
    assert forall|j: int| 0 <= j < nm.len() implies ((#[trigger] pi2[j] != NONE) == (ires(pre + d, nm[j]) is Some)) && (pi2[j]
        != NONE ==> pi2[j] < tv.len() && tv[pi2[j] as int] == ires(pre + d, nm[j])->Some_0) && pd2[j] == declares(pre + d, nm[j])
        && od2[j] == declares(own2, nm[j]) by {
        lemma_after_pdecl(pre, d, m, nm[j]);
        lemma_after_pdecl(own, d, m, nm[j]);
        if j == i {
            assert(pd[i] == declares(pre, m));
            if !pd[i] {
                assert(ires(pre, m) is None) by {
                    lemma_after_spaces_none(pre, m);
                }
            }
        } else {
            assert(nm[j] != m);
        }
    }
    assert forall|n: Seq<u32>| #[trigger] declares(pre + d, n) implies exists|j: int| 0 <= j < nm.len() && nm[j] == n by {
        lemma_after_pdecl(pre, d, m, n);
    }
    pruvo_xml_spec::interp::bind::lemma_atoms_one(d);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(pre, d);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(own, d);
    if !pd[i] && link is Some {
        lemma_after_pdecl(pre, d, m, m);
    }
}

/// A parameter-entity declaration `d` of name number `i` added to the internal subset's own
/// declarations only (it is not emitted: after the cutoff).
#[verifier::spinoff_prover]
pub proof fn lemma_tables_own(
    pi: Seq<usize>,
    pd: Seq<bool>,
    od: Seq<bool>,
    os: Seq<bool>,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    d: Seq<u32>,
    i: int,
)
    requires
        tables_ok_s(pi, pd, od, os, pre, own, stack, nm, tv),
        p_markupdecl()(d),
        0 <= i < nm.len(),
        pdecl(d, nm[i]),
        forall|k: Seq<u32>| #[trigger] pdecl(d, k) ==> k == nm[i],
    ensures
        tables_ok_s(pi, pd, od.update(i, true), os, pre, own + d, stack, nm, tv),
{
    reveal(tables_ok_s);
    let m = nm[i];
    assert forall|j: int| 0 <= j < nm.len() implies #[trigger] od.update(i, true)[j] == declares(own + d, nm[j]) by {
        lemma_after_pdecl(own, d, m, nm[j]);
        if j != i {
            assert(nm[j] != m);
        }
    }
    pruvo_xml_spec::interp::bind::lemma_atoms_one(d);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(own, d);
}

/// Emits the parameter-entity declaration `d` of name number `i`: binds it, if it is not bound
/// yet, to the node `link` when internal; and, at the top level (`top`), records it as the internal
/// subset's own. `epoch` counts the names bound to internal entities.
#[allow(clippy::too_many_arguments)]
pub fn emit_pdecl(
    tb: &mut Tables,
    epoch: &mut usize,
    i: usize,
    link: Option<usize>,
    top: bool,
    Ghost(pre): Ghost<Seq<u32>>,
    Ghost(own): Ghost<Seq<u32>>,
    Ghost(stack): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(d): Ghost<Seq<u32>>,
)
    requires
        tables_ok(old(tb), pre, own, stack, nm, tv),
        *old(epoch) == count_set(old(tb).pe_int@),
        p_markupdecl()(d),
        i < nm.len(),
        pdecl(d, nm[i as int]),
        forall|k: Seq<u32>| #[trigger] pdecl(d, k) ==> k == nm[i as int],
        (link is Some) == ipd_of(d),
        link matches Some(c) ==> c < tv.len() && c != NONE && tv[c as int] == ipd_rt(d),
        top ==> stack.len() == 0,
    ensures
        tables_ok(final(tb), pre + d, if top { own + d } else { own }, stack, nm, tv),
        *final(epoch) == count_set(final(tb).pe_int@),
        *old(epoch) <= *final(epoch) <= *old(epoch) + 1,
        link is None ==> final(tb).pe_int@ == old(tb).pe_int@,
        link matches Some(c) ==> final(tb).pe_int@ == old(tb).pe_int@ || final(tb).pe_int@ == old(tb).pe_int@.update(i as int, c),
{
    proof {
        lemma_tables_pdecl(tb.pe_int@, tb.pe_dec@, tb.own_dec@, tb.on_st@, pre, own, stack, nm, tv, d, i as int, link, top);
    }
    let _len = tb.pe_int.len();
    let fresh = !tb.pe_dec[i];
    if let (true, Some(c)) = (fresh, link) {
        proof {
            lemma_count_set(tb.pe_int@, i as int, c);
            lemma_count_set_le(tb.pe_int@.update(i as int, c));
        }
        tb.pe_int.set(i, c);
        *epoch += 1;
    }
    tb.pe_dec.set(i, true);
    if top {
        tb.own_dec.set(i, true);
    }
}

/// Whether the declaration `t[i..b]` is an entity or attribute-list declaration
/// (`params::entity_or_attlist_decl`), which the reading skips after the cutoff (§5.1). At most
/// `186 * (b - i) + 270` steps.
pub fn is_ent_or_att(t: &[u32], i: usize, b: usize) -> (res: (bool, Ghost<nat>))
    requires
        i <= b <= t@.len(),
    ensures
        res.0 == entity_or_attlist_decl()(t@.subrange(i as int, b as int)),
        res.1@ <= 186 * (b - i) + 270,
{
    let d = slice_subrange(t, i, b);
    let n = d.len();
    let (fe, w, _wl, Ghost(c0)) = crate::decls::rec_entity_decl(d, 0, false);
    let (fa, Ghost(c1)) = crate::attlist::rec_attlist_decl(d, 0);
    proof {
        assert(d@.subrange(0, n as int) =~= d@);
        crate::decls::lemma_entity_decl_w();
        assert(entity_value_without_pe() == crate::decls::evp());
        if entity_decl_with(entity_value_without_pe())(d@) {
            assert(p_entity_decl()(d@));
        }
    }
    let ent = match fe {
        Some(f) => f == n && w,
        None => false,
    };
    let att = match fa {
        Some(f) => f == n,
        None => false,
    };
    (ent || att, Ghost(c0 + c1 + 1))
}

// --- Reading by items ------------------------------------------------------------------------------

/// The internal subset's own declarations after the run `w`: it counts at the top level.
pub open spec fn own_run(st: Seq<Seq<u32>>, own: Seq<u32>, w: Seq<u32>) -> Seq<u32> {
    if st.len() == 0 {
        own + w
    } else {
        own
    }
}

/// A single white-space character is no entity or attribute-list declaration and no reference.
pub proof fn lemma_space_item(w: Seq<u32>)
    requires
        w.len() == 1,
        space()(w[0]),
    ensures
        !entity_or_attlist_decl()(w),
        !p_pe_reference()(w),
{
    if p_pe_reference()(w) {
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(w);
    }
    if entity_or_attlist_decl()(w) {
        if entity_decl_with(entity_value_without_pe())(w) {
            assert(markupdecl_without_pe()(w));
            pruvo_xml_spec::interp::fuel::lemma_markupdecl_without_pe(w);
        } else {
            assert(p_markupdecl()(w));
        }
        pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(w);
    }
}

/// Reading a run of `e` white-space characters at the start of `u` emits them, and the reading
/// goes on after them in the same cutoff state.
pub proof fn lemma_read_spaces(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        0 <= e <= u.len(),
        forall|q: int| 0 <= q < e ==> space()(#[trigger] u[q]),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text(f, sa, pre, own, cut, st, u) == prepend(
            u.subrange(0, e),
            read_text(f, sa, pre + u.subrange(0, e), own_run(st, own, u.subrange(0, e)), cut, st, u.subrange(e, u.len() as int)),
        ),
    decreases e,
{
    let n = u.len() as int;
    if e == 0 {
        assert(u.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(u.subrange(0, n) =~= u);
        assert(pre + Seq::<u32>::empty() =~= pre);
        assert(own + Seq::<u32>::empty() =~= own);
        match read_text(f, sa, pre, own, cut, st, u) {
            Read::Ok(o, c) => {
                assert(Seq::<u32>::empty() + o =~= o);
            },
            _ => {},
        }
    } else {
        lemma_first_space(u);
        pruvo_xml_spec::interp::fuel::lemma_first_item_ok(u);
        assert(u.subrange(0, n) =~= u);
        pruvo_xml_spec::interp::params::lemma_text_step(f, sa, pre, own, cut, st, u, 0, 1);
        let it = u.subrange(0, 1);
        assert(it[0] == u[0]);
        lemma_space_item(it);
        let rest = u.subrange(1, n);
        let own1 = pruvo_xml_spec::interp::params::own_after(st, own, it);
        assert forall|q: int| 0 <= q < e - 1 implies space()(#[trigger] rest[q]) by {
            assert(rest[q] == u[q + 1]);
        }
        lemma_read_spaces(f, sa, pre + it, own1, cut, st, rest, e - 1);
        let w = u.subrange(0, e);
        assert(it + rest.subrange(0, e - 1) =~= w);
        assert(rest.subrange(e - 1, rest.len() as int) =~= u.subrange(e, n));
        assert(pre + it + rest.subrange(0, e - 1) =~= pre + w);
        assert(own_run(st, own1, rest.subrange(0, e - 1)) =~= own_run(st, own, w));
        pruvo_xml_spec::interp::params::lemma_prepend(it, rest.subrange(0, e - 1), read_text(f, sa, pre + w, own_run(st, own, w), cut, st, u.subrange(e, n)));
    }
}

/// What reading the declaration `d` emits: nothing after the cutoff for an entity or
/// attribute-list declaration (§5.1), and `d` itself otherwise.
pub open spec fn decl_out(cut: bool, d: Seq<u32>) -> Seq<u32> {
    if cut && entity_or_attlist_decl()(d) {
        Seq::empty()
    } else {
        d
    }
}

/// Reading a [29] `markupdecl` ending at `e` at the start of `u` emits `decl_out`, and the reading
/// goes on after it in the same cutoff state.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_read_decl(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_markupdecl()(u.subrange(0, e)),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text(f, sa, pre, own, cut, st, u) == prepend(
            decl_out(cut, u.subrange(0, e)),
            read_text(
                f,
                sa,
                pre + decl_out(cut, u.subrange(0, e)),
                own_run(st, own, u.subrange(0, e)),
                cut,
                st,
                u.subrange(e, u.len() as int),
            ),
        ),
{
    hide(pruvo_xml_spec::params::pe_first);
    hide(read_text);
    hide(p_markupdecl);
    hide(wfc_pes_in_internal_subset);
    let n = u.len() as int;
    crate::readsplit::lemma_first_decl(u, e);
    pruvo_xml_spec::interp::fuel::lemma_first_item_ok(u);
    assert(u.subrange(0, n) =~= u);
    pruvo_xml_spec::interp::params::lemma_text_step(f, sa, pre, own, cut, st, u, 0, e);
    let d = u.subrange(0, e);
    // A markup declaration starts with `<`, so it is no parameter-entity reference.
    assert(!p_pe_reference()(d)) by {
        pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(d);
        if p_pe_reference()(d) {
            pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        }
    }
    assert(read_item(f, sa, pre, own, cut, st, d) == Read::Ok(decl_out(cut, d), cut));
    assert(pruvo_xml_spec::interp::params::own_after(st, own, d) == own_run(st, own, d));
}

/// Reading a [69] `PEReference` ending at `e` at the start of `u` reads it as `params::read_item`
/// does, and goes on after it; the internal subset's own declarations do not change.
pub proof fn lemma_read_peref(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_pe_reference()(u.subrange(0, e)),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text(f, sa, pre, own, cut, st, u) == match read_item(f, sa, pre, own, cut, st, u.subrange(0, e)) {
            Read::Ok(o1, c1) => prepend(o1, read_text(f, sa, pre + o1, own, c1, st, u.subrange(e, u.len() as int))),
            other => other,
        },
{
    let n = u.len() as int;
    crate::readsplit::lemma_first_peref(u, e);
    pruvo_xml_spec::interp::fuel::lemma_first_item_ok(u);
    assert(u.subrange(0, n) =~= u);
    pruvo_xml_spec::interp::params::lemma_text_step(f, sa, pre, own, cut, st, u, 0, e);
}

// --- The reading ------------------------------------------------------------------------------------

/// The declaration tree with its parameter-entity name numbers (`dtree`, `peids`).
pub struct Tree {
    pub texts: Vec<Vec<u32>>,
    pub infos: Vec<Info>,
    pub ids: Vec<Vec<Option<usize>>>,
    pub gids: Vec<Vec<Option<usize>>>,
}

/// The tree's texts are `tv`, its descriptions are right, and its name numbers name `nm`.
#[verifier::opaque]
pub open spec fn tree_ok(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>) -> bool {
    &&& tr.texts@.len() == tv.len()
    &&& tr.infos@.len() == tv.len()
    &&& tr.ids@.len() == tv.len()
    &&& tv.len() < usize::MAX
    &&& forall|k: int| 0 <= k < tv.len() ==> #[trigger] tr.texts@[k]@ == tv[k]
    &&& forall|k: int| 0 <= k < tv.len() ==> info_ok(tv[k], #[trigger] tr.infos@[k], tv)
    &&& forall|k: int| 0 <= k < tv.len() ==> (#[trigger] tr.ids@[k])@.len() == tr.infos@[k].items@.len()
    &&& forall|k: int, q: int|
        0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() ==> (#[trigger] tr.ids@[k]@[q] is Some) == (pe_name_of(
            tv[k],
            tr.infos@[k].items@[q],
        ) is Some)
    &&& forall|k: int, q: int|
        0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] is Some ==> tr.ids@[k]@[q]->Some_0
            < nm.len() && pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(nm[tr.ids@[k]@[q]->Some_0 as int])
    &&& forall|j: int, k: int| 0 <= j < nm.len() && 0 <= k < nm.len() && #[trigger] nm[j] == #[trigger] nm[k] ==> j == k
    &&& crate::dtree::kids_distinct(tr.infos@)
}

/// Item `q` of node `k` links to node `c`.
pub open spec fn links_to(tr: &Tree, k: int, q: int, c: int) -> bool {
    &&& 0 <= k < tr.infos@.len()
    &&& 0 <= q < tr.infos@[k].links@.len()
    &&& tr.infos@[k].links@[q] is Some
    &&& tr.infos@[k].links@[q]->Some_0.node == c
}

/// The name declared by the item that links to node `c` (one at most, `lemma_node_name`).
pub open spec fn node_name(tr: &Tree, tv: Seq<Seq<u32>>, c: int) -> Seq<u32> {
    if exists|k: int, q: int| #[trigger] links_to(tr, k, q, c) {
        let (k, q) = choose|k: int, q: int| #[trigger] links_to(tr, k, q, c);
        ipd_name(sub(tv[k], tr.infos@[k].items@[q]))
    } else {
        Seq::empty()
    }
}

/// Only one item links to a node, so the node's name is the one its item declares.
pub proof fn lemma_node_name(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int, q: int, c: int)
    requires
        tree_ok(tr, tv, nm),
        links_to(tr, k, q, c),
    ensures
        node_name(tr, tv, c) == ipd_name(sub(tv[k], tr.infos@[k].items@[q])),
{
    reveal(tree_ok);
    let (k2, q2) = choose|k2: int, q2: int| #[trigger] links_to(tr, k2, q2, c);
    let infos = tr.infos@;
    if k < k2 {
        assert(infos[k].links@[q] is Some && infos[k2].links@[q2] is Some);
    } else if k2 < k {
        assert(infos[k].links@[q] is Some && infos[k2].links@[q2] is Some);
    } else if q < q2 {
        assert(crate::dtree::links_up(infos[k].links@));
        assert(infos[k].links@[q] is Some && infos[k].links@[q2] is Some);
    } else if q2 < q {
        assert(crate::dtree::links_up(infos[k].links@));
        assert(infos[k].links@[q] is Some && infos[k].links@[q2] is Some);
    }
}

/// Every name bound to an internal entity is the name of its node: no two names share a node.
pub open spec fn names_ok(pi: Seq<usize>, tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>) -> bool {
    forall|i: int| 0 <= i < nm.len() && i < pi.len() && #[trigger] pi[i] != NONE ==> node_name(tr, tv, pi[i] as int) == nm[i] && pi[i] > 0
}

/// A link goes to a later node, so never to the root.
pub proof fn lemma_link_after(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int, q: int, c: int)
    requires
        tree_ok(tr, tv, nm),
        links_to(tr, k, q, c),
    ensures
        k < c,
{
    reveal(tree_ok);
    assert(tr.infos@[k].links@[q] is Some);
}

/// No more names are bound to internal entities than there are nodes.
pub proof fn lemma_epoch_le(tr: &Tree, st: &St, pre: Seq<u32>, own: Seq<u32>, stack: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>)
    requires
        tree_ok(tr, tv, nm),
        st_ok(tr, st, pre, own, stack, nm, tv),
        tv.len() > 0,
    ensures
        st.epoch <= tv.len(),
{
    hide(ires);
    hide(declares);
    hide(pruvo_xml_spec::params::pe_first);
    hide(node_name);
    hide(info_ok);
    reveal(tables_ok_s);
    lemma_tree_node(tr, tv, nm, 0);
    let pi = st.tb.pe_int@;
    assert forall|i: int, j: int| 0 <= i < pi.len() && 0 <= j < pi.len() && #[trigger] pi[i] == #[trigger] pi[j] && pi[i] != NONE implies i == j by {
        assert(node_name(tr, tv, pi[i] as int) == nm[i]);
        assert(node_name(tr, tv, pi[j] as int) == nm[j]);
        assert(nm[i] == nm[j]);
    }
    crate::bindcache::lemma_count_inj(pi, tv.len() as nat);
}

/// The facts of `tree_ok` about node `k`.
pub proof fn lemma_tree_node(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
    ensures
        tr.texts@.len() == tv.len() && tr.infos@.len() == tv.len() && tr.ids@.len() == tv.len(),
        tv.len() < usize::MAX,
        tr.texts@[k]@ == tv[k],
        info_ok(tv[k], tr.infos@[k], tv),
        tr.ids@[k]@.len() == tr.infos@[k].items@.len(),
{
    reveal(tree_ok);
}

/// The facts of `tree_ok` about item `q` of node `k`.
pub proof fn lemma_tree_id(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int, q: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        0 <= q < tr.infos@[k].items@.len(),
    ensures
        (tr.ids@[k]@[q] is Some) == (pe_name_of(tv[k], tr.infos@[k].items@[q]) is Some),
        tr.ids@[k]@[q] is Some ==> tr.ids@[k]@[q]->Some_0 < nm.len() && pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(
            nm[tr.ids@[k]@[q]->Some_0 as int],
        ),
        forall|j: int, l: int| 0 <= j < nm.len() && 0 <= l < nm.len() && #[trigger] nm[j] == #[trigger] nm[l] ==> j == l,
{
    reveal(tree_ok);
}

/// The facts of `tables_ok_s` about name number `i`.
pub proof fn lemma_tables_at(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    i: int,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
        0 <= i < nm.len(),
    ensures
        tb.pe_int@.len() == nm.len() && tb.pe_dec@.len() == nm.len() && tb.own_dec@.len() == nm.len() && tb.on_st@.len()
            == nm.len(),
        (tb.pe_int@[i] != NONE) == (ires(pre, nm[i]) is Some),
        tb.pe_int@[i] != NONE ==> tb.pe_int@[i] < tv.len() && tv[tb.pe_int@[i] as int] == ires(pre, nm[i])->Some_0,
        tb.pe_dec@[i] == declares(pre, nm[i]),
        tb.own_dec@[i] == declares(own, nm[i]),
        tb.on_st@[i] == stack.contains(nm[i]),
        atoms(pre),
        atoms(own),
{
    reveal(tables_ok_s);
}

/// The reading's state: the tables, the number of names bound to internal entities, the cutoff flag.
pub struct St {
    pub tb: Tables,
    pub epoch: usize,
    pub cut: bool,
    pub ge: crate::getab::GeTab,
}

/// The state describes `(pre, own, stack)`.
pub open spec fn st_ok(tr: &Tree, st: &St, pre: Seq<u32>, own: Seq<u32>, stack: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, tv: Seq<Seq<u32>>) -> bool {
    &&& tables_ok(&st.tb, pre, own, stack, nm, tv)
    &&& names_ok(st.tb.pe_int@, tr, tv, nm)
    &&& st.epoch == count_set(st.tb.pe_int@)
    &&& crate::getab::ge_ok(tr, &st.ge, pre, tv)
}

/// A reading's outcome: success, a failure naming its rule, or fuel exhausted.
pub enum RdX {
    Ok,
    Fail(Rule),
    Fuel,
}

/// The outcome `r` with output `o` and cutoff flag `cut` is the spec's `rd`.
pub open spec fn rd_matches(r: RdX, o: Seq<u32>, cut: bool, rd: Read) -> bool {
    match rd {
        Read::Ok(o2, c2) => r is Ok && o == o2 && cut == c2,
        Read::Fail(rule) => r == RdX::Fail(rule),
        Read::Fuel => r is Fuel,
    }
}

/// Pushing name number `i` on the stack, or popping it, keeps the tables right.
pub proof fn lemma_tables_stack(
    pi: Seq<usize>,
    pd: Seq<bool>,
    od: Seq<bool>,
    os: Seq<bool>,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    i: int,
)
    requires
        0 <= i < nm.len(),
        !stack.contains(nm[i]),
    ensures
        tables_ok_s(pi, pd, od, os, pre, own, stack, nm, tv) ==> tables_ok_s(
            pi,
            pd,
            od,
            os.update(i, true),
            pre,
            own,
            stack.push(nm[i]),
            nm,
            tv,
        ),
        tables_ok_s(pi, pd, od, os, pre, own, stack.push(nm[i]), nm, tv) ==> tables_ok_s(
            pi,
            pd,
            od,
            os.update(i, false),
            pre,
            own,
            stack,
            nm,
            tv,
        ),
{
    reveal(tables_ok_s);
    assert forall|m: Seq<u32>| #[trigger] stack.push(nm[i]).contains(m) == (stack.contains(m) || m == nm[i]) by {
        if stack.push(nm[i]).contains(m) {
            let j = choose|j: int| 0 <= j < stack.push(nm[i]).len() && stack.push(nm[i])[j] == m;
            if j < stack.len() {
                assert(stack[j] == m);
            }
        }
        if stack.contains(m) {
            let j = choose|j: int| 0 <= j < stack.len() && stack[j] == m;
            assert(stack.push(nm[i])[j] == m);
        }
        if m == nm[i] {
            assert(stack.push(nm[i])[stack.len() as int] == m);
        }
    }
}

/// The facts of node `k`'s description about its item `q`: it matches its production, starts where
/// the previous one ends, and ends where the next one starts (or at the end of the text).
pub proof fn lemma_node_item(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int, q: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        tr.infos@[k].ok,
        0 <= q < tr.infos@[k].items@.len(),
    ensures
        item_ok(tv[k], tr.infos@[k].items@[q]),
        tr.infos@[k].items@[q].kind == Part::S || tr.infos@[k].items@[q].kind == Part::PERef || tr.infos@[k].items@[q].kind
            == Part::Decl,
        crate::dtree::pos(tr.infos@[k].items@, q, tv[k].len() as int) == tr.infos@[k].items@[q].start,
        crate::dtree::pos(tr.infos@[k].items@, q + 1, tv[k].len() as int) == tr.infos@[k].items@[q].end,
        tr.infos@[k].links@.len() == tr.infos@[k].items@.len(),
        tr.infos@[k].links@[q] is Some ==> link_ok(tv[k], tr.infos@[k].items@[q], tr.infos@[k].links@[q]->Some_0, tv),
        (tr.infos@[k].links@[q] is Some) == (tr.infos@[k].items@[q].kind == Part::Decl && ipd_of(sub(tv[k], tr.infos@[k].items@[q]))),
{
    lemma_tree_node(tr, tv, nm, k);
    let items = tr.infos@[k].items@;
    assert(items_tile(tv[k], items, 0, tv[k].len() as int, subset_kind()));
    assert(item_ok(tv[k], items[q]));
    if q + 1 < items.len() {
        assert(items[q].end == items[q + 1].start);
    } else {
        assert(items.last() == items[q]);
    }
}

/// The start of node `k`'s items, and the end once they are all read.
pub proof fn lemma_node_ends(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        tr.infos@[k].ok,
    ensures
        crate::dtree::pos(tr.infos@[k].items@, 0, tv[k].len() as int) == 0,
        crate::dtree::pos(tr.infos@[k].items@, tr.infos@[k].items@.len() as int, tv[k].len() as int) == tv[k].len(),
        wfc_pes_in_internal_subset()(tv[k]),
        items_tile(tv[k], tr.infos@[k].items@, 0, tv[k].len() as int, subset_kind()),
{
    lemma_tree_node(tr, tv, nm, k);
    let items = tr.infos@[k].items@;
    if items.len() > 0 {
        assert(items[0].start == 0);
    }
}

/// One step of a reading: the text `u` read from `(pre, own, cut0)` is the step's outcome, then,
/// on success with output `o1`, the rest `ue` read from `(pre + o1, own1, cut1)`.
pub open spec fn step_ok(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut0: bool,
    stack: Seq<Seq<u32>>,
    u: Seq<u32>,
    ue: Seq<u32>,
    r: RdX,
    o1: Seq<u32>,
    own1: Seq<u32>,
    cut1: bool,
) -> bool {
    match r {
        RdX::Ok => read_text(f, sa, pre, own, cut0, stack, u) == prepend(o1, read_text(f, sa, pre + o1, own1, cut1, stack, ue)),
        RdX::Fail(rule) => read_text(f, sa, pre, own, cut0, stack, u) == Read::Fail(rule),
        RdX::Fuel => read_text(f, sa, pre, own, cut0, stack, u) == Read::Fuel,
    }
}

/// The item `q` of node `k`: its text, and the rest of the node's text from it and after it.
pub open spec fn item_text(tr: &Tree, tv: Seq<Seq<u32>>, k: int, q: int) -> Seq<u32> {
    sub(tv[k], tr.infos@[k].items@[q])
}

/// A run of white space, read (`lemma_read_spaces`) with the tables unchanged.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(crate) proof fn lemma_step_space(
    tr: &Tree,
    st: &St,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    k: int,
    q: int,
)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        tr.infos@[k].ok,
        0 <= q < tr.infos@[k].items@.len(),
        tr.infos@[k].items@[q].kind == Part::S,
        wfc_pes_in_internal_subset()(tv[k].subrange(tr.infos@[k].items@[q].start as int, tv[k].len() as int)),
        st_ok(tr, st, pre, own, stack, nm, tv),
    ensures
        ({
            let it = tr.infos@[k].items@[q];
            let w = sub(tv[k], it);
            &&& wfc_pes_in_internal_subset()(tv[k].subrange(it.end as int, tv[k].len() as int))
            &&& step_ok(
                f,
                sa,
                pre,
                own,
                st.cut,
                stack,
                tv[k].subrange(it.start as int, tv[k].len() as int),
                tv[k].subrange(it.end as int, tv[k].len() as int),
                RdX::Ok,
                w,
                own_run(stack, own, w),
                st.cut,
            )
            &&& st_ok(tr, st, pre + w, own_run(stack, own, w), stack, nm, tv)
            &&& atoms(w)
        }),
{
    hide(read_text);
    hide(read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    lemma_node_item(tr, tv, nm, k, q);
    let tk = tv[k];
    let it = tr.infos@[k].items@[q];
    let p = it.start as int;
    let e = it.end as int;
    let n = tk.len() as int;
    let u = tk.subrange(p, n);
    let w = tk.subrange(p, e);
    assert(u.subrange(0, e - p) =~= w);
    assert(u.subrange(e - p, u.len() as int) =~= tk.subrange(e, n));
    lemma_plus_class(space(), w);
    assert forall|z: int| 0 <= z < e - p implies space()(#[trigger] u[z]) by {
        assert(w[z] == u[z]);
    }
    lemma_read_spaces(f, sa, pre, own, st.cut, stack, u, e - p);
    lemma_tables_spaces(&st.tb, pre, own, stack, nm, tv, w);
    assert forall|z: int| 0 <= z < w.len() implies space()(#[trigger] w[z]) by {
        assert(w[z] == u[z]);
    }
    pruvo_xml_spec::interp::bind::lemma_atoms_one(w);
    crate::getab::lemma_spaces(w);
    crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, w, tv);
}

/// The internal subset's own declarations after the run `w` are `o` (`own_run`; opaque, so that
/// callers that do not need it carry no more than the fact's name).
#[verifier::opaque]
pub open spec fn own_is(o: Seq<u32>, st: Seq<Seq<u32>>, own: Seq<u32>, w: Seq<u32>) -> bool {
    o == own_run(st, own, w)
}

/// A declaration, read (`lemma_read_decl`): emitted unless it is skipped after the cutoff, and
/// recorded in the tables.
#[allow(clippy::too_many_arguments, clippy::manual_map, clippy::single_match, clippy::collapsible_match)]
#[verifier::spinoff_prover]
#[verifier::rlimit(400)]
pub(crate) fn step_decl(
    tr: &Tree,
    k: usize,
    q: usize,
    st: &mut St,
    _f: usize,
    _sa: bool,
    depth: usize,
    Ghost(pre): Ghost<Seq<u32>>,
    Ghost(own): Ghost<Seq<u32>>,
    Ghost(stack): Ghost<Seq<Seq<u32>>>,
    Ghost(tv): Ghost<Seq<Seq<u32>>>,
    Ghost(nm): Ghost<Seq<Seq<u32>>>,
) -> (res: (Ghost<Seq<u32>>, Ghost<Seq<u32>>, Ghost<nat>))
    requires
        tree_ok(tr, tv, nm),
        k < tv.len(),
        tr.infos@[k as int].ok,
        q < tr.infos@[k as int].items@.len(),
        tr.infos@[k as int].items@[q as int].kind == Part::Decl,
        wfc_pes_in_internal_subset()(tv[k as int].subrange(tr.infos@[k as int].items@[q as int].start as int, tv[k as int].len() as int)),
        st_ok(tr, old(st), pre, own, stack, nm, tv),
        depth == stack.len(),
    ensures
        ({
            let it = tr.infos@[k as int].items@[q as int];
            let tk = tv[k as int];
            &&& wfc_pes_in_internal_subset()(tk.subrange(it.end as int, tk.len() as int))
            &&& step_ok(
                _f as nat,
                _sa,
                pre,
                own,
                old(st).cut,
                stack,
                tk.subrange(it.start as int, tk.len() as int),
                tk.subrange(it.end as int, tk.len() as int),
                RdX::Ok,
                res.0@,
                res.1@,
                final(st).cut,
            )
            &&& st_ok(tr, final(st), pre + res.0@, res.1@, stack, nm, tv)
            &&& stack.len() > 0 ==> res.1@ == own
            &&& own_is(res.1@, stack, own, sub(tk, it))
            &&& res.0@ == decl_out(old(st).cut, sub(tk, it))
            &&& final(st).cut == old(st).cut
            &&& old(st).epoch <= final(st).epoch
            &&& old(st).cut ==> final(st).epoch == old(st).epoch
            &&& atoms(res.0@)
            &&& res.2@ <= 186 * (it.end - it.start) + 280
        }),
        final(st).ge.gnm == old(st).ge.gnm,
        final(st).ge.gk@ == old(st).ge.gk@ || (tr.gids@[k as int]@[q as int] matches Some(gi) && gi < old(st).ge.gk@.len()
            && old(st).ge.gk@[gi as int] == NONE && final(st).ge.gk@ == old(st).ge.gk@.update(gi as int, k)),
{
    hide(read_text);
    hide(read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(info_ok);
    hide(wfc_pes_in_internal_subset);
    proof {
        lemma_tree_node(tr, tv, nm, k as int);
        lemma_tree_id(tr, tv, nm, k as int, q as int);
        lemma_node_item(tr, tv, nm, k as int, q as int);
    }
    let inf = &tr.infos[k];
    let t = &tr.texts[k];
    let it = inf.items[q];
    let ghost tk = tv[k as int];
    let ghost p = it.start as int;
    let ghost e = it.end as int;
    let ghost n = tk.len() as int;
    let ghost u = tk.subrange(p, n);
    let ghost w = tk.subrange(p, e);
    proof {
        assert(u.subrange(0, e - p) =~= w);
        assert(u.subrange(e - p, u.len() as int) =~= tk.subrange(e, n));
        lemma_read_decl(_f as nat, _sa, pre, own, st.cut, stack, u, e - p);
    }
    let ghost mut cost: nat = 1;
    let skip = if st.cut {
        let (b, Ghost(c)) = is_ent_or_att(t, it.start, it.end);
        proof {
            cost = c + 1;
        }
        b
    } else {
        false
    };
    let ghost out = decl_out(st.cut, w);
    let ghost own1 = own_run(stack, own, w);
    let top = depth == 0;
    match tr.ids[k][q] {
        Some(i) => {
            proof {
                let nn = nm[i as int];
                assert(pe_name_of(tk, it) == Some(nn));
                assert(pdecl(w, nn));
                assert forall|kk: Seq<u32>| #[trigger] pdecl(w, kk) implies kk == nn by {
                    crate::pedecl::lemma_pdecl_unique(w, kk, nn);
                }
                if st.cut {
                    crate::readsplit::lemma_first_decl(u, e - p);
                    crate::bindcache::lemma_pdecl_skipped(w, nn);
                    assert(tr.texts@[k as int]@.subrange(it.start as int, it.end as int) == w);
                }
            }
            if !skip {
                let link = match inf.links[q] {
                    Some(l) => Some(l.node),
                    None => None,
                };
                proof {
                    if link is Some {
                        assert(link_ok(tk, it, inf.links@[q as int]->Some_0, tv));
                    }
                }
                let ghost pi0 = st.tb.pe_int@;
                emit_pdecl(&mut st.tb, &mut st.epoch, i, link, top, Ghost(pre), Ghost(own), Ghost(stack), Ghost(nm), Ghost(tv), Ghost(w));
                proof {
                    if let Some(c) = link {
                        assert(links_to(tr, k as int, q as int, c as int));
                        lemma_node_name(tr, tv, nm, k as int, q as int, c as int);
                        lemma_link_after(tr, tv, nm, k as int, q as int, c as int);
                        let nw = ipd_name(w);
                        assert(pruvo_xml_spec::interp::fuel::ipd(w, nw, ipd_rt(w)));
                        crate::pedecl::lemma_ipd_pdecl(w, nw, ipd_rt(w));
                        assert(nw == nm[i as int]);
                        assert forall|j: int| 0 <= j < nm.len() && j < st.tb.pe_int@.len() && #[trigger] st.tb.pe_int@[j] != NONE implies node_name(
                            tr,
                            tv,
                            st.tb.pe_int@[j] as int,
                        ) == nm[j] && st.tb.pe_int@[j] > 0 by {
                            if st.tb.pe_int@ != pi0 && j != i {
                                assert(st.tb.pe_int@[j] == pi0[j]);
                            }
                        }
                    }
                }
            } else if top {
                proof {
                    lemma_tables_own(st.tb.pe_int@, st.tb.pe_dec@, st.tb.own_dec@, st.tb.on_st@, pre, own, stack, nm, tv, w, i as int);
                    assert(pre + Seq::<u32>::empty() =~= pre);
                }
                st.tb.own_dec.set(i, true);
            } else {
                proof {
                    assert(pre + Seq::<u32>::empty() =~= pre);
                }
            }
            proof {
                if !skip {
                    assert(crate::getab::ge_ok(tr, &st.ge, pre, tv));
                    assert(crate::getab::item_text(tr.infos@, tv, k as int, q as int) == w);
                    assert(crate::peids::ge_name_of(tk, it) is None) by {
                        if crate::peids::ge_name_of(tk, it) is Some {
                            let m = choose|m: Seq<u32>| pruvo_xml_spec::names::p_name_grammar()(m) && #[trigger] pruvo_xml_spec::entities::ge_decl_named(m)(w);
                            crate::getab::lemma_not_both(w, m, nm[i as int]);
                        }
                    }
                    crate::getab::lemma_ge_known_decl(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, tv, k as int, q as int);
                }
            }
        },
        None => {
            proof {
                assert(pe_name_of(tk, it) is None);
                assert forall|kk: Seq<u32>| !#[trigger] pdecl(w, kk) by {}
                lemma_tables_other(&st.tb, pre, own, stack, nm, tv, w);
                assert(pre + Seq::<u32>::empty() =~= pre);
            }
            if !skip {
                let ghost g0 = st.ge;
                proof {
                    // The table's lookup of the item's number and its entry, and the two writes.
                    cost = cost + 4;
                    assert(crate::getab::ge_ok(tr, &st.ge, pre, tv));
                    crate::getab::lemma_one(w, Seq::empty(), pruvo_xml_spec::entity_decl::p_entity_def());
                    assert(crate::getab::item_text(tr.infos@, tv, k as int, q as int) == w);
                }
                match tr.gids[k][q] {
                    Some(gi) => {
                        if st.ge.gk[gi] == NONE {
                            proof {
                                assert(tr.gids@[k as int]@[q as int] is Some);
                                assert((gi as int) < st.ge.gnm@.len());
                                assert(p_markupdecl()(w)) by {
                                    lemma_node_item(tr, tv, nm, k as int, q as int);
                                    assert(item_ok(tk, it));
                                }
                                crate::getab::lemma_ge_new(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, tv, k as int, q as int, gi);
                            }
                            st.ge.gk.set(gi, k);
                            st.ge.gq.set(gi, q);
                        } else {
                            proof {
                                crate::getab::lemma_ge_known_decl(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, tv, k as int, q as int);
                            }
                        }
                    },
                    None => {
                        proof {
                            crate::getab::lemma_ge_known_decl(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, tv, k as int, q as int);
                        }
                    },
                }
            }
        },
    }
    proof {
        pruvo_xml_spec::interp::bind::lemma_atoms_empty();
        if out.len() > 0 {
            pruvo_xml_spec::interp::bind::lemma_atoms_one(w);
        }
    }
    proof {
        reveal(own_is);
    }
    (Ghost(out), Ghost(own1), Ghost(cost + 2))
}

/// The replacement text `r` of an included entity read between two spaces.
pub open spec fn wrap(rd: Read) -> Read {
    match rd {
        Read::Ok(o, c) => Read::Ok(str(" ") + o + str(" "), c),
        other => other,
    }
}

/// `params::read_item` on a reference to `nn`, case by case.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_ref_cases(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    d: Seq<u32>,
    nn: Seq<u32>,
)
    requires
        p_pe_reference()(d),
        d.len() >= 2,
        nn == d.subrange(1, d.len() - 1),
    ensures
        ires(pre, nn) is None ==> read_item(f, sa, pre, own, cut, stack, d)
            == Read::Ok(Seq::empty(), cut || !sa),
        ires(pre, nn) is Some ==> read_item(f, sa, pre, own, cut, stack, d)
            == (if f == 0 {
            Read::Fuel
        } else if stack.contains(nn) {
            Read::Fail(Rule::WfcNoRecursion)
        } else if !wfc_pes_in_internal_subset()(ires(pre, nn)->Some_0) {
            Read::Fail(pe_text_rule(ires(pre, nn)->Some_0))
        } else {
            wrap(read_text((f - 1) as nat, sa, pre + str(" "), own, cut, stack.push(nn), ires(pre, nn)->Some_0))
        }),
{
    lemma_ires_of(pre, nn);
}

/// A reference item of node `k` makes its text refer to the name.
pub proof fn lemma_ref_refers(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, k: int, q: int, a: Seq<u32>)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        0 <= q < tr.infos@[k].items@.len(),
        tr.infos@[k].items@[q].kind == Part::PERef,
        pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(a),
    ensures
        refers(tv[k], a),
{
    lemma_tree_node(tr, tv, nm, k);
    reveal(info_ok);
    lemma_node_ends(tr, tv, nm, k);
    let n = tv[k].len() as int;
    assert(tv[k].subrange(0, n) =~= tv[k]);
    assert(refers_from(tv[k], tr.infos@[k].items@, 0, a));
    lemma_refers_items(tv[k], tr.infos@[k].items@, 0, a);
}

/// A node without reference items refers to nothing.
pub proof fn lemma_noref(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, c: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= c < tv.len(),
        tr.infos@[c].ok,
        !crate::bindcache::node_refs(tr, c),
    ensures
        forall|a: Seq<u32>| !#[trigger] refers(tv[c], a),
{
    lemma_tree_node(tr, tv, nm, c);
    lemma_node_ends(tr, tv, nm, c);
    let n = tv[c].len() as int;
    assert(tv[c].subrange(0, n) =~= tv[c]);
    assert forall|a: Seq<u32>| !#[trigger] refers(tv[c], a) by {
        lemma_refers_items(tv[c], tr.infos@[c].items@, 0, a);
        if refers_from(tv[c], tr.infos@[c].items@, 0, a) {
            let z = choose|z: int| 0 <= z < tr.infos@[c].items@.len() && #[trigger] tr.infos@[c].items@[z].kind == Part::PERef && pe_name_of(tv[c], tr.infos@[c].items@[z]) == Some(a);
            assert(tr.infos@[c].items@[z].kind == Part::PERef);
        }
    }
}

/// Including `nn`, bound to the internal entity with replacement text `r`, keeps the stack's
/// names distinct and declared in `fa`, and `r`'s family is in `fa`.
pub proof fn lemma_push_ok(pre: Seq<u32>, stack: Seq<Seq<u32>>, nn: Seq<u32>, r: Seq<u32>, fa: Set<Seq<u32>>)
    requires
        good(pre, fa),
        closed(fa),
        stack_ok(stack, fa),
        !stack.contains(nn),
        ires(pre, nn) == Some(r),
    ensures
        stack_ok(stack.push(nn), fa),
        fam(r).subset_of(fa),
{
    hide(pruvo_xml_spec::params::pe_first);
    assert(stack.push(nn).no_duplicates()) by {
        assert forall|a: int, b: int| 0 <= a < stack.push(nn).len() && 0 <= b < stack.push(nn).len() && a != b implies stack.push(nn)[a]
            != stack.push(nn)[b] by {
            if a < stack.len() && b < stack.len() {
            } else if a < stack.len() {
                assert(stack.push(nn)[a] == stack[a]);
            } else if b < stack.len() {
                assert(stack.push(nn)[b] == stack[b]);
            }
        }
    }
    lemma_ires_of(pre, nn);
    reveal(pe_rt);
    assert(pruvo_xml_spec::params::pe_rt_of(pre, nn, r));
    let dd = pruvo_xml_spec::interp::fuel::lemma_binding_in(pre, nn, r, fa);
    assert(fa.contains(dd));
    assert forall|j: int| 0 <= j < stack.push(nn).len() implies pruvo_xml_spec::interp::fuel::named_in(fa, #[trigger] stack.push(nn)[j]) by {
        if j == stack.len() {
            assert(fa.contains(dd) && ipd_of(dd) && ipd_name(dd) == nn);
        } else {
            assert(stack.push(nn)[j] == stack[j]);
        }
    }
}

/// The tables after a reused output `o` between two spaces, when `o` declares nothing new.
pub proof fn lemma_hit_tables(
    tb: &Tables,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    o: Seq<u32>,
)
    requires
        tables_ok(tb, pre, own, stack, nm, tv),
        atoms(o),
        forall|n: Seq<u32>| #[trigger] declares(o, n) ==> declares(pre, n),
    ensures
        tables_ok(tb, pre + (str(" ") + o + str(" ")), own, stack, nm, tv),
        atoms(str(" ") + o + str(" ")),
{
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    assert(sp[0] == 0x20);
    lemma_tables_spaces(tb, pre, own, stack, nm, tv, sp);
    assert forall|n: Seq<u32>| #[trigger] declares(o, n) implies declares(pre + sp, n) by {
        lemma_after_spaces(pre, sp, n);
    }
    crate::bindcache::lemma_tables_known(tb, pre + sp, own, stack, nm, tv, o);
    lemma_tables_spaces(tb, pre + sp + o, own, stack, nm, tv, sp);
    assert(pre + sp + o + sp =~= pre + (sp + o + sp));
    lemma_after_spaces(pre, sp, Seq::empty());
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(sp, o);
    pruvo_xml_spec::interp::bind::lemma_atoms_cat2(sp + o, sp);
}

/// The output of a reading of `nn`'s replacement text `r` that does not fail is good, and so is
/// everything up to the space after it.
pub proof fn lemma_hit_good(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    nn: Seq<u32>,
    r: Seq<u32>,
    o: Seq<u32>,
    c1: bool,
    fa: Set<Seq<u32>>,
)
    requires
        good(pre, fa),
        closed(fa),
        stack_ok(stack, fa),
        !stack.contains(nn),
        ires(pre, nn) == Some(r),
        2 * fa.len() + 1 < f + 1 + stack.len(),
        read_text(f, sa, pre + str(" "), own, cut, stack.push(nn), r) == Read::Ok(o, c1),
    ensures
        good(pre + (str(" ") + o + str(" ")), fa),
        stack_ok(stack.push(nn), fa),
        fam(r).subset_of(fa),
{
    hide(read_text);
    hide(pruvo_xml_spec::params::pe_first);
    hide(ires);
    hide(fam);
    hide(good);
    hide(stack_ok);
    let sp = str(" ");
    reveal_strlit(" ");
    assert(sp =~= seq![0x20u32]);
    lemma_push_ok(pre, stack, nn, r, fa);
    pruvo_xml_spec::interp::fuel::lemma_good_space(fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(pre, sp, fa);
    pruvo_xml_spec::interp::fuel::lemma_text_fuel(f, sa, pre + sp, own, cut, stack.push(nn), r, fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(pre + sp, o, fa);
    pruvo_xml_spec::interp::fuel::lemma_good_cat(pre + sp + o, sp, fa);
    assert(pre + sp + o + sp =~= pre + (sp + o + sp));
}

/// The facts a cache hit at item `q` of node `k` (name number `i`, node `c`) needs.
pub proof fn lemma_hit_facts(
    tr: &Tree,
    st: &St,
    k: int,
    q: int,
    i: int,
    c: int,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        0 <= q < tr.infos@[k].items@.len(),
        tr.infos@[k].items@[q].kind == Part::PERef,
        0 <= i < nm.len(),
        pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(nm[i]),
        st_ok(tr, st, pre, own, stack, nm, tv),
        0 <= c < tv.len(),
        st.tb.pe_int@[i] == c,
    ensures
        ires(pre, nm[i]) == Some(tv[c]),
        refers(tv[k], nm[i]),
        node_name(tr, tv, c) == nm[i],
        st.epoch as nat == crate::bindcache::count_int(pre, nm),
        forall|n: Seq<u32>| #[trigger] declares(pre, n) ==> exists|j: int| 0 <= j < nm.len() && nm[j] == n,
        atoms(pre),
{
    hide(read_text);
    hide(read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(ires);
    hide(declares);
    hide(refers);
    hide(node_name);
    hide(wfc_pes_in_internal_subset);
    hide(info_ok);
    lemma_tree_node(tr, tv, nm, c);
    lemma_tables_at(&st.tb, pre, own, stack, nm, tv, i);
    assert(st.tb.pe_int@[i] != NONE);
    crate::bindcache::lemma_tables_count(&st.tb, pre, own, stack, nm, tv);
    lemma_ref_refers(tr, tv, nm, k, q, nm[i]);
}

/// **A cache hit** at the reference to `nn` (name number `i`, node `c`), item `q` of node `k`:
/// reading `c` now emits the recorded output between two spaces, the tables and the cache stay
/// right after it, and so does the chain.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_hit(
    tr: &Tree,
    st: &St,
    ca: &crate::bindcache::Cache,
    k: int,
    q: int,
    i: int,
    c: int,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        0 <= q < tr.infos@[k].items@.len(),
        tr.infos@[k].items@[q].kind == Part::PERef,
        0 <= i < nm.len(),
        pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(nm[i]),
        st_ok(tr, st, pre, own, stack, nm, tv),
        crate::bindcache::cache_ok(tr, ca, pre, st.epoch as nat, st.cut, sa, tv, nm, fa),
        crate::bindcache::chain_ok(pre, stack, tv[k]),
        0 <= c < tv.len(),
        st.tb.pe_int@[i] == c,
        f > 0,
        !stack.contains(nm[i]),
        closed(fa),
        good(pre, fa),
        stack_ok(stack, fa),
        2 * fa.len() + 1 < f + stack.len(),
        ca.ent@[c].has,
        ca.ent@[c].cut0 == st.cut,
        ca.ent@[c].strict || ca.ent@[c].epoch0 == st.epoch,
    ensures
        ({
            let o = ca.recs@[c].1;
            let c1 = ca.ent@[c].cut1;
            let w = str(" ") + o + str(" ");
            &&& read_text((f - 1) as nat, sa, pre + str(" "), own, st.cut, stack.push(nm[i]), tv[c]) == Read::Ok(o, c1)
            &&& tables_ok(&st.tb, pre + w, own, stack, nm, tv)
            &&& crate::getab::ge_ok(tr, &st.ge, pre + w, tv)
            &&& crate::bindcache::cache_ok(tr, ca, pre + w, st.epoch as nat, c1, sa, tv, nm, fa)
            &&& crate::bindcache::chain_ok(pre + w, stack, tv[k])
            &&& good(pre + w, fa)
            &&& atoms(w)
            &&& st.cut ==> c1
        }),
{
    hide(read_text);
    hide(read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    hide(clean_text);
    hide(pe_rt);
    hide(refers);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(declares);
    hide(st_ok);
    hide(node_name);
    let nn = nm[i];
    lemma_hit_facts(tr, st, k, q, i, c, pre, own, stack, tv, nm);
    crate::bindcache::lemma_cache_at(tr, ca, c, pre, st.epoch as nat, st.cut, sa, tv, nm, fa);
    pruvo_xml_spec::interp::fuel::lemma_stack_card(stack, fa);
    crate::bindcache::lemma_cache_use(tr, ca, c, pre, own, stack, tv[k], nn, (f - 1) as nat, st.epoch as nat, st.cut, sa, tv, nm, fa);
    let o = ca.recs@[c].1;
    let c1 = ca.ent@[c].cut1;
    let w = str(" ") + o + str(" ");
    assert(tables_ok(&st.tb, pre, own, stack, nm, tv)) by {
        reveal(st_ok);
    }
    lemma_hit_tables(&st.tb, pre, own, stack, nm, tv, o);
    assert(crate::getab::ge_ok(tr, &st.ge, pre, tv) && atoms(pre)) by {
        reveal(st_ok);
    }
    crate::getab::lemma_ge_hit(pre, o);
    crate::getab::lemma_ge_known(tr.gids@, tr.infos@, st.ge.gk@, st.ge.gq@, st.ge.gnm@, pre, w, tv);
    crate::bindcache::lemma_cache_step(tr, ca, pre, w, st.epoch as nat, st.epoch as nat, st.cut, c1, sa, tv, nm, fa);
    crate::bindcache::lemma_chain_grow(pre, w, stack, tv[k]);
    lemma_hit_good((f - 1) as nat, sa, pre, own, st.cut, stack, nn, tv[c], o, c1, fa);
}

/// **A fresh reading** of node `c` (name number `i`, referred to by item `q` of node `k`), taken
/// because its entry could not be used: its new entry `ne` is right after it, and the node has
/// been read once more.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_fresh(
    tr: &Tree,
    st: &St,
    ca: &crate::bindcache::Cache,
    k: int,
    q: int,
    i: int,
    c: int,
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    stack: Seq<Seq<u32>>,
    tv: Seq<Seq<u32>>,
    nm: Seq<Seq<u32>>,
    fa: Set<Seq<u32>>,
    oi: Seq<u32>,
    epoch1: nat,
    cut1: bool,
    refs: bool,
    ne: crate::bindcache::Entry,
)
    requires
        tree_ok(tr, tv, nm),
        0 <= k < tv.len(),
        0 <= q < tr.infos@[k].items@.len(),
        tr.infos@[k].items@[q].kind == Part::PERef,
        0 <= i < nm.len(),
        pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(nm[i]),
        st_ok(tr, st, pre, own, stack, nm, tv),
        crate::bindcache::cache_ok(tr, ca, pre, st.epoch as nat, st.cut, sa, tv, nm, fa),
        0 <= c < tv.len(),
        st.tb.pe_int@[i] == c,
        f > 0,
        !stack.contains(nm[i]),
        closed(fa),
        good(pre, fa),
        stack_ok(stack, fa),
        2 * fa.len() + 1 < f + stack.len(),
        !(ca.ent@[c].has && ca.ent@[c].cut0 == st.cut && (ca.ent@[c].strict || ca.ent@[c].epoch0 == st.epoch)),
        read_text((f - 1) as nat, sa, pre + str(" "), own, st.cut, stack.push(nm[i]), tv[c]) == Read::Ok(oi, cut1),
        refs == crate::bindcache::node_refs(tr, c),
        st.epoch <= epoch1,
        st.cut ==> epoch1 == st.epoch,
        ne.has,
        ne.strict == ((sa && !refs) || (!sa && !cut1)),
        ne.epoch0 == st.epoch,
        ne.cut0 == st.cut,
        ne.cut1 == cut1,
    ensures
        crate::bindcache::entry_ok(
            tr,
            ne,
            (pre + str(" "), oi, stack.push(nm[i]), (f - 1) as nat),
            ca.reads@[c] + 1,
            c,
            pre + str(" ") + oi,
            epoch1,
            cut1,
            sa,
            tv,
            nm,
            fa,
        ),
{
    hide(read_text);
    hide(read_item);
    hide(pruvo_xml_spec::params::pe_first);
    hide(clean_text);
    hide(pe_rt);
    hide(refers);
    hide(good);
    hide(stack_ok);
    hide(fam);
    hide(ires);
    hide(declares);
    hide(st_ok);
    hide(node_name);
    let nn = nm[i];
    lemma_hit_facts(tr, st, k, q, i, c, pre, own, stack, tv, nm);
    crate::bindcache::lemma_cache_at(tr, ca, c, pre, st.epoch as nat, st.cut, sa, tv, nm, fa);
    lemma_push_ok(pre, stack, nn, tv[c], fa);
    assert(stack.push(nn)[stack.len() as int] == nn);
    lemma_tree_node(tr, tv, nm, c);
    if !tr.infos@[c].ok {
        reveal(info_ok);
    }
    if !refs && tr.infos@[c].ok {
        lemma_noref(tr, tv, nm, c);
    }
    crate::bindcache::lemma_entry_new(
        tr,
        ca.ent@[c],
        ca.recs@[c],
        ca.reads@[c],
        c,
        pre,
        st.epoch as nat,
        st.cut,
        own,
        stack.push(nn),
        (f - 1) as nat,
        oi,
        epoch1,
        cut1,
        refs,
        ne,
        sa,
        tv,
        nm,
        fa,
    );
}

// --- References among the items ---------------------------------------------------------------------

/// Some item of `v` from `q` on is a reference to `a`.
pub open spec fn refers_from(t: Seq<u32>, v: Seq<Item>, q: int, a: Seq<u32>) -> bool {
    exists|z: int| q <= z < v.len() && #[trigger] v[z].kind == Part::PERef && pe_name_of(t, v[z]) == Some(a)
}

/// A run of white space at the start refers to nothing.
proof fn lemma_refers_spaces(t: Seq<u32>, p: int, e: int, a: Seq<u32>)
    requires
        0 <= p <= e <= t.len(),
        forall|z: int| p <= z < e ==> space()(#[trigger] t[z]),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        refers(t.subrange(p, t.len() as int), a) == refers(t.subrange(e, t.len() as int), a),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
    decreases e - p,
{
    if p < e {
        let n = t.len() as int;
        let u = t.subrange(p, n);
        assert(u[0] == t[p]);
        lemma_first_space(u);
        assert(u.subrange(1, u.len() as int) =~= t.subrange(p + 1, n));
        let w = u.subrange(0, 1);
        assert(w[0] == u[0]);
        lemma_space_item(w);
        lemma_refers_spaces(t, p + 1, e, a);
    }
}

/// Over the items of a node's text from item `q`, the text refers to `a` exactly when one of those
/// items is a reference to `a`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_refers_items(t: Seq<u32>, v: Seq<Item>, q: int, a: Seq<u32>)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q <= v.len(),
        wfc_pes_in_internal_subset()(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)),
    ensures
        refers(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int), a) == refers_from(t, v, q, a),
    decreases v.len() - q,
{
    let n = t.len() as int;
    if q == v.len() {
        assert(t.subrange(n, n).len() == 0);
    } else {
        let it = v[q];
        let p = it.start as int;
        let e = it.end as int;
        assert(item_ok(t, it));
        if q + 1 < v.len() {
            assert(v[q].end == v[q + 1].start);
        } else {
            assert(v.last() == v[q]);
        }
        assert(crate::dtree::pos(v, q + 1, n) == e);
        let u = t.subrange(p, n);
        let d = t.subrange(p, e);
        assert(u.subrange(0, e - p) =~= d);
        assert(u.subrange(e - p, u.len() as int) =~= t.subrange(e, n));
        if it.kind == Part::S {
            lemma_plus_class(space(), d);
            assert forall|z: int| p <= z < e implies space()(#[trigger] t[z]) by {
                assert(d[z - p] == t[z]);
            }
            lemma_refers_spaces(t, p, e, a);
        } else if it.kind == Part::Decl {
            crate::readsplit::lemma_first_decl(u, e - p);
            pruvo_xml_spec::interp::unique::lemma_markupdecl_lt(d);
            if p_pe_reference()(d) {
                pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
            }
        } else {
            crate::readsplit::lemma_first_peref(u, e - p);
            pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        }
        lemma_refers_items(t, v, q + 1, a);
        if refers_from(t, v, q + 1, a) {
            let z = choose|z: int| q + 1 <= z < v.len() && #[trigger] v[z].kind == Part::PERef && pe_name_of(t, v[z]) == Some(a);
            assert(q <= z);
        }
        if refers_from(t, v, q, a) && !refers_from(t, v, q + 1, a) {
            let z = choose|z: int| q <= z < v.len() && #[trigger] v[z].kind == Part::PERef && pe_name_of(t, v[z]) == Some(a);
            if z > q {
                assert(refers_from(t, v, q + 1, a));
            }
        }
    }
}

/// A run of white space at the start has no reference.
proof fn lemma_hpr_spaces(t: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= t.len(),
        forall|z: int| p <= z < e ==> space()(#[trigger] t[z]),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        crate::theorems::has_pe_ref(t.subrange(p, t.len() as int)) == crate::theorems::has_pe_ref(t.subrange(e, t.len() as int)),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
    decreases e - p,
{
    if p < e {
        let n = t.len() as int;
        let u = t.subrange(p, n);
        assert(u[0] == t[p]);
        lemma_first_space(u);
        assert(u.subrange(1, u.len() as int) =~= t.subrange(p + 1, n));
        let w = u.subrange(0, 1);
        assert(w[0] == u[0]);
        lemma_space_item(w);
        lemma_hpr_spaces(t, p + 1, e);
    }
}

/// A reference among the items of a node's text from item `q` gives the rest of the text a
/// reference (`theorems::has_pe_ref`).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_hpr_items(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q <= v.len(),
        wfc_pes_in_internal_subset()(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)),
        exists|z: int| q <= z < v.len() && #[trigger] v[z].kind == Part::PERef,
    ensures
        crate::theorems::has_pe_ref(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)),
    decreases v.len() - q,
{
    let n = t.len() as int;
    let it = v[q];
    let p = it.start as int;
    let e = it.end as int;
    assert(item_ok(t, it));
    if q + 1 < v.len() {
        assert(v[q].end == v[q + 1].start);
    } else {
        assert(v.last() == v[q]);
    }
    assert(crate::dtree::pos(v, q + 1, n) == e);
    let u = t.subrange(p, n);
    let d = t.subrange(p, e);
    assert(u.subrange(0, e - p) =~= d);
    assert(u.subrange(e - p, u.len() as int) =~= t.subrange(e, n));
    if it.kind == Part::PERef {
        crate::readsplit::lemma_first_peref(u, e - p);
    } else {
        let z = choose|z: int| q <= z < v.len() && #[trigger] v[z].kind == Part::PERef;
        assert(z > q);
        if it.kind == Part::S {
            lemma_plus_class(space(), d);
            assert forall|w: int| p <= w < e implies space()(#[trigger] t[w]) by {
                assert(d[w - p] == t[w]);
            }
            lemma_hpr_spaces(t, p, e);
        } else {
            crate::readsplit::lemma_first_decl(u, e - p);
        }
        assert(v[z].kind == Part::PERef);
        lemma_hpr_items(t, v, q + 1);
    }
}

/// A node with a reference item has a reference (`theorems::has_pe_ref`).
pub proof fn lemma_node_hpr(tr: &Tree, tv: Seq<Seq<u32>>, nm: Seq<Seq<u32>>, c: int)
    requires
        tree_ok(tr, tv, nm),
        0 <= c < tv.len(),
        crate::bindcache::node_refs(tr, c),
    ensures
        crate::theorems::has_pe_ref(tv[c]),
{
    lemma_tree_node(tr, tv, nm, c);
    lemma_node_ends(tr, tv, nm, c);
    let n = tv[c].len() as int;
    assert(tv[c].subrange(0, n) =~= tv[c]);
    lemma_hpr_items(tv[c], tr.infos@[c].items@, 0);
}

// --- The family of a text, over its items --------------------------------------------------------------

/// A run of white space at the start adds nothing to the family.
proof fn lemma_fam_spaces(t: Seq<u32>, p: int, e: int)
    requires
        0 <= p <= e <= t.len(),
        forall|z: int| p <= z < e ==> space()(#[trigger] t[z]),
        wfc_pes_in_internal_subset()(t.subrange(p, t.len() as int)),
    ensures
        fam(t.subrange(p, t.len() as int)) == fam(t.subrange(e, t.len() as int)),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
    decreases e - p,
{
    if p < e {
        let n = t.len() as int;
        let u = t.subrange(p, n);
        assert(u[0] == t[p]);
        lemma_first_space(u);
        assert(u.subrange(1, u.len() as int) =~= t.subrange(p + 1, n));
        pruvo_xml_spec::interp::fuel::lemma_short_not_ipd(u.subrange(0, 1));
        lemma_fam_spaces(t, p + 1, e);
    }
}

/// One item further, the family of the rest of the text can only shrink; an internal
/// parameter-entity declaration item is a member of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_fam_step(t: Seq<u32>, v: Seq<Item>, q: int)
    requires
        items_tile(t, v, 0, t.len() as int, subset_kind()),
        0 <= q < v.len(),
        wfc_pes_in_internal_subset()(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)),
    ensures
        wfc_pes_in_internal_subset()(t.subrange(crate::dtree::pos(v, q + 1, t.len() as int), t.len() as int)),
        fam(t.subrange(crate::dtree::pos(v, q + 1, t.len() as int), t.len() as int)).subset_of(
            fam(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)),
        ),
        ipd_of(sub(t, v[q])) ==> fam(t.subrange(crate::dtree::pos(v, q, t.len() as int), t.len() as int)).contains(sub(t, v[q])),
{
    let n = t.len() as int;
    let it = v[q];
    let p = it.start as int;
    let e = it.end as int;
    assert(item_ok(t, it));
    if q + 1 < v.len() {
        assert(v[q].end == v[q + 1].start);
    } else {
        assert(v.last() == v[q]);
    }
    assert(crate::dtree::pos(v, q + 1, n) == e);
    let u = t.subrange(p, n);
    let d = t.subrange(p, e);
    assert(u.subrange(0, e - p) =~= d);
    assert(u.subrange(e - p, u.len() as int) =~= t.subrange(e, n));
    if it.kind == Part::S {
        lemma_plus_class(space(), d);
        assert forall|z: int| p <= z < e implies space()(#[trigger] t[z]) by {
            assert(d[z - p] == t[z]);
        }
        lemma_fam_spaces(t, p, e);
        if ipd_of(d) {
            let (nn, r) = choose|nn: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, nn, r);
            crate::pedecl::lemma_ipd_head(d, nn, r);
        }
    } else if it.kind == Part::Decl {
        crate::readsplit::lemma_first_decl(u, e - p);
        if ipd_of(d) {
            let (nn, r) = choose|nn: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, nn, r);
            lemma_ipd_choose(d, nn, r);
        }
    } else {
        crate::readsplit::lemma_first_peref(u, e - p);
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        if ipd_of(d) {
            let (nn, r) = choose|nn: Seq<u32>, r: Seq<u32>| #[trigger] ipd(d, nn, r);
            crate::pedecl::lemma_ipd_head(d, nn, r);
        }
    }
}

/// A white-space or declaration item is a good output for a family that has it when it is an internal
/// parameter-entity declaration.
pub(crate) proof fn lemma_good_item(t: Seq<u32>, it: Item, fa: Set<Seq<u32>>)
    requires
        item_ok(t, it),
        it.kind == Part::S || it.kind == Part::Decl,
        ipd_of(sub(t, it)) ==> fa.contains(sub(t, it)),
    ensures
        good(sub(t, it), fa),
{
    let d = sub(t, it);
    if it.kind == Part::S {
        lemma_plus_class(space(), d);
        assert(pruvo_xml_spec::interp::unique::space_atom(d, 0, d.len() as int));
    }
    pruvo_xml_spec::interp::fuel::lemma_good_atom(d, fa);
}

// --- When a reading meets no hole ------------------------------------------------------------------

/// The cutoff flag never resets: a successful reading from a cut state ends cut.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cut_mono_item(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    ensures
        read_item(f, sa, pre, own, cut, st, it) matches Read::Ok(_, c) ==> (cut ==> c),
    decreases f, it.len(), 0nat,
{
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        if exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::params::pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            if f > 0 {
                lemma_cut_mono_text((f - 1) as nat, sa, pre + str(" "), own, cut, st.push(n), r);
            }
        }
    }
}

/// The cutoff flag never resets, for a text.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cut_mono_text(f: nat, sa: bool, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    ensures
        read_text(f, sa, pre, own, cut, st, t) matches Read::Ok(_, c) ==> (cut ==> c),
    decreases f, t.len(), 1nat,
{
    hide(read_item);
    hide(pruvo_xml_spec::params::item);
    hide(pruvo_xml_spec::params::item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        pruvo_xml_spec::interp::fuel::lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        pruvo_xml_spec::interp::params::lemma_text_step(f, sa, pre, own, cut, st, t, 0, i);
        lemma_cut_mono_item(f, sa, pre, own, cut, st, it);
        match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                lemma_cut_mono_text(f, sa, pre + o1, pruvo_xml_spec::interp::params::own_after(st, own, it), c1, st, rest);
            },
            _ => {},
        }
    }
}

/// Without `standalone='yes'`, a successful reading that ends uncut met no hole: a hole cuts.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_nonsa_strict_item(f: nat, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, it: Seq<u32>)
    requires
        read_item(f, false, pre, own, cut, st, it) matches Read::Ok(_, c) && !c,
    ensures
        clean_item(f, false, pre, own, cut, st, it, Set::empty(), true),
    decreases f, it.len(), 0nat,
{
    hide(pruvo_xml_spec::params::pe_first);
    hide(wfc_pes_in_internal_subset);
    if p_pe_reference()(it) && it.len() >= 2 {
        let n = it.subrange(1, it.len() - 1);
        lemma_ires_of(pre, n);
        if exists|r: Seq<u32>| #[trigger] pruvo_xml_spec::params::pe_rt_of(pre, n, r) {
            let r = pe_rt(pre, n);
            assert(declares(pre, n)) by {
                reveal(pe_rt);
            }
            if f > 0 && !st.contains(n) && wfc_pes_in_internal_subset()(r) {
                lemma_nonsa_strict_text((f - 1) as nat, pre + str(" "), own, cut, st.push(n), r);
            }
        }
    }
}

/// Without `standalone='yes'`, a successful reading of a text that ends uncut met no hole.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_nonsa_strict_text(f: nat, pre: Seq<u32>, own: Seq<u32>, cut: bool, st: Seq<Seq<u32>>, t: Seq<u32>)
    requires
        read_text(f, false, pre, own, cut, st, t) matches Read::Ok(_, c) && !c,
    ensures
        clean_text(f, false, pre, own, cut, st, t, Set::empty(), true),
    decreases f, t.len(), 1nat,
{
    hide(read_item);
    hide(pruvo_xml_spec::params::item);
    hide(pruvo_xml_spec::params::item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        pruvo_xml_spec::interp::fuel::lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(t.subrange(0, t.len() as int) =~= t);
        pruvo_xml_spec::interp::params::lemma_text_step(f, false, pre, own, cut, st, t, 0, i);
        let own2 = pruvo_xml_spec::interp::params::own_after(st, own, it);
        match read_item(f, false, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                lemma_cut_mono_text(f, false, pre + o1, own2, c1, st, rest);
                lemma_nonsa_strict_item(f, pre, own, cut, st, it);
                lemma_nonsa_strict_text(f, pre + o1, own2, c1, st, rest);
            },
            _ => {},
        }
        reveal_with_fuel(clean_text, 1);
    }
}

/// A text that refers to nothing is clean in any state: only references look names up.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_noref_clean(
    f: nat,
    sa: bool,
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    t: Seq<u32>,
    avoid: Set<Seq<u32>>,
    strict: bool,
)
    requires
        forall|a: Seq<u32>| !#[trigger] refers(t, a),
    ensures
        clean_text(f, sa, pre, own, cut, st, t, avoid, strict),
    decreases t.len(),
{
    hide(read_item);
    hide(pruvo_xml_spec::params::item);
    hide(pruvo_xml_spec::params::item_split);
    hide(p_markupdecl);
    if t.len() > 0 && wfc_pes_in_internal_subset()(t) {
        pruvo_xml_spec::interp::fuel::lemma_first_item_ok(t);
        let i = first_item(t);
        let it = t.subrange(0, i);
        let rest = t.subrange(i, t.len() as int);
        assert(1 <= i <= t.len());
        if p_pe_reference()(it) && it.len() >= 2 {
            assert(refers(t, it.subrange(1, it.len() - 1)));
        }
        assert(!(p_pe_reference()(it) && it.len() >= 2));
        assert(clean_item(f, sa, pre, own, cut, st, it, avoid, strict));
        assert forall|a: Seq<u32>| !#[trigger] refers(rest, a) by {
            if refers(rest, a) {
                assert(refers(t, a));
            }
        }
        match read_item(f, sa, pre, own, cut, st, it) {
            Read::Ok(o1, c1) => {
                lemma_noref_clean(f, sa, pre + o1, pruvo_xml_spec::interp::params::own_after(st, own, it), c1, st, rest, avoid, strict);
            },
            _ => {},
        }
        reveal_with_fuel(clean_text, 1);
    }
}

// --- The whole internal subset ---------------------------------------------------------------------

/// No entry set.
proof fn lemma_count_none(v: Seq<usize>)
    requires
        forall|i: int| 0 <= i < v.len() ==> #[trigger] v[i] == NONE,
    ensures
        count_set(v) == 0,
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_count_none(v.drop_last());
    }
}

/// The name a parameter-entity item has does not start with the character 0.
proof fn lemma_name_head(t: Seq<u32>, it: Item)
    requires
        pe_name_of(t, it) is Some,
        item_ok(t, it),
    ensures
        pe_name_of(t, it)->Some_0.len() > 0,
        pe_name_of(t, it)->Some_0[0] != 0,
{
    let d = sub(t, it);
    if it.kind == Part::PERef && d.len() >= 2 {
        pruvo_xml_spec::interp::references::lemma_pe_reference_shape(d);
        let n = d.subrange(1, d.len() - 1);
        reveal_strlit("%");
        reveal_strlit(";");
        assert(d.subrange(0, d.len() as int) =~= d);
        let z = pruvo_xml_spec::interp::entities::lemma_mid(lit(str("%")), cat(p_name_grammar(), lit(str(";"))), d, 0, d.len() as int);
        let y = pruvo_xml_spec::interp::entities::lemma_mid(p_name_grammar(), lit(str(";")), d, z, d.len() as int);
        assert(str("%") =~= seq![0x25u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        assert(d.subrange(0, z).len() == 1);
        assert(d.subrange(y, d.len() as int).len() == 1);
        assert(d.subrange(z, y) =~= n);
        pruvo_xml_spec::interp::names::lemma_name_grammar(n);
    } else {
        let n = choose|n: Seq<u32>| #[trigger] pdecl(d, n);
        pruvo_xml_spec::interp::names::lemma_name_grammar(n);
    }
}

/// The names of the tree by number (`peids`): a number's name, or for a number no item has, a
/// sequence that is no name (zeros, as long as the number plus one).
pub open spec fn names_of(tr: &Tree, tv: Seq<Seq<u32>>, count: nat) -> Seq<Seq<u32>> {
    Seq::new(
        count,
        |i: int|
            if exists|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(i as usize) {
                let (k, q) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(i as usize);
                pe_name_of(tv[k], tr.infos@[k].items@[q])->Some_0
            } else {
                Seq::new((i + 1) as nat, |j: int| 0u32)
            },
    )
}

/// `bind_read`'s bound on the internal subset `x`, read standalone as `sa`: `4 * BIND_K` steps per
/// unit of `theorems::bind_work_of`, plus the numberings' cost.
pub open spec fn bind_bound(sa: bool, x: Seq<u32>) -> nat {
    4 * (crate::bindcache::BIND_K as nat) * crate::theorems::bind_work_of(sa, x) + 2 * crate::peids::ids_bound(
        tree_sum(x, true),
        tree_sum(x, false),
    ) + 3 * tree_sum(x, true) + 5 * (crate::bindcache::BIND_K as nat) + 1
}

/// The reading's state for an empty `pre`: no name bound, declared or on the stack, with the
/// general-entity table `ge` of an empty `pre`. `5 * npe` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
#[allow(unused_variables)]
pub fn fresh_st(tr: &Tree, count: usize, ge: crate::getab::GeTab, Ghost(tv): Ghost<Seq<Seq<u32>>>, Ghost(nm): Ghost<Seq<Seq<u32>>>) -> (res: (
    St,
    Ghost<nat>,
))
    requires
        tree_ok(tr, tv, nm),
        count as nat == nm.len(),
        crate::getab::ge_ok(tr, &ge, Seq::empty(), tv),
    ensures
        st_ok(tr, &res.0, Seq::empty(), Seq::empty(), Seq::empty(), nm, tv),
        !res.0.cut,
        res.0.epoch == 0,
        res.0.ge == ge,
        res.1@ == 5 * count,
{
    let mut pe_int: Vec<usize> = Vec::new();
    let mut pe_dec: Vec<bool> = Vec::new();
    let mut own_dec: Vec<bool> = Vec::new();
    let mut on_st: Vec<bool> = Vec::new();
    let mut z: usize = 0;
    let ghost mut ci: nat = 0;
    while z < count
        invariant
            ci == 5 * z,
            z <= count,
            pe_int@.len() == z && pe_dec@.len() == z && own_dec@.len() == z && on_st@.len() == z,
            forall|i: int| 0 <= i < z ==> #[trigger] pe_int@[i] == NONE,
            forall|i: int| 0 <= i < z ==> !#[trigger] pe_dec@[i],
            forall|i: int| 0 <= i < z ==> !#[trigger] own_dec@[i],
            forall|i: int| 0 <= i < z ==> !#[trigger] on_st@[i],
        decreases count - z,
    {
        pe_int.push(NONE);
        pe_dec.push(false);
        own_dec.push(false);
        on_st.push(false);
        z += 1;
        proof {
            ci = ci + 5;
        }
    }
    let ghost e = Seq::<u32>::empty();
    proof {
        reveal(tables_ok_s);
        pruvo_xml_spec::interp::bind::lemma_atoms_empty();
        assert forall|n: Seq<u32>| true implies !declares(e, n) && ires(e, n) is None by {
            lemma_spaces_declare_nothing(e, n);
        }
        lemma_count_none(pe_int@);
        assert(count as nat == nm.len());
        assert forall|i: int| 0 <= i < nm.len() implies ((#[trigger] pe_int@[i] != NONE) == (ires(e, nm[i]) is Some)) by {
            lemma_spaces_declare_nothing(e, nm[i]);
        }
        assert forall|i: int| 0 <= i < nm.len() implies #[trigger] pe_dec@[i] == declares(e, nm[i]) by {
            lemma_spaces_declare_nothing(e, nm[i]);
        }
        assert forall|i: int| 0 <= i < nm.len() implies #[trigger] own_dec@[i] == declares(e, nm[i]) by {
            lemma_spaces_declare_nothing(e, nm[i]);
        }
        assert forall|i: int| 0 <= i < nm.len() implies #[trigger] on_st@[i] == Seq::<Seq<u32>>::empty().contains(nm[i]) by {
            assert(!Seq::<Seq<u32>>::empty().contains(nm[i]));
        }
        assert forall|n: Seq<u32>| #[trigger] declares(e, n) implies exists|i: int| 0 <= i < nm.len() && nm[i] == n by {
            lemma_spaces_declare_nothing(e, n);
        }
        assert forall|j: int, l: int| 0 <= j < nm.len() && 0 <= l < nm.len() && #[trigger] nm[j] == #[trigger] nm[l] implies j == l by {
            reveal(tree_ok);
        }
        assert(tables_ok_s(pe_int@, pe_dec@, own_dec@, on_st@, e, e, Seq::empty(), nm, tv));
    }
    let st = St { tb: Tables { pe_int, pe_dec, own_dec, on_st }, epoch: 0, cut: false, ge };
    (st, Ghost(ci))
}

/// Reads the internal subset `x` of a document whose `standalone` is `sa`, as the spec does
/// (`params::dtd_read`): its outcome, its output, and its cutoff flag.
#[verifier::spinoff_prover]
#[verifier::rlimit(500)]
pub fn bind_read(x: &[u32], sa: bool) -> (res: (RdX, Ghost<Seq<u32>>, bool, Ghost<nat>, BindOut))
    requires
        crate::dtree::size_ok(tree_sum(x@, true), tree_sum(x@, false)),
    ensures
        rd_matches(res.0, res.1@, res.2, dtd_read(sa, x@)),
        res.4.tr.texts@.len() == res.4.tv@.len(),
        forall|k: int| 0 <= k < res.4.tv@.len() ==> #[trigger] res.4.tr.texts@[k]@ == res.4.tv@[k],
        res.0 is Ok ==> crate::getab::ge_ok(&res.4.tr, &res.4.ge, res.1@, res.4.tv@),
        tree_ok(&res.4.tr, res.4.tv@, res.4.nm@),
        res.4.npe as nat == res.4.nm@.len(),
        res.4.tv@.len() > 0 && res.4.tv@[0] == x@,
        forall|k: int| 0 <= k < res.4.tv@.len() ==> info_ok(res.4.tv@[k], #[trigger] res.4.tr.infos@[k], res.4.tv@),
        crate::dtree::lens(res.4.tv@) == tree_sum(x@, true),
        res.4.tv@.len() == tree_sum(x@, false),
        !(res.0 is Fuel),
        res.3@ <= bind_bound(sa, x@),
        5 * res.4.npe <= res.3@,
{
    hide(bind_bound);
    let (texts, infos, Ghost(tv), Ghost(c0)) = build_tree(x);
    let (ids, count, Ghost(c1)) = pe_ids(&texts, &infos, Ghost(tv));
    let (gids, ge, Ghost(cg)) = crate::getab::ge_init(&texts, &infos, Ghost(tv));
    let tr = Tree { texts, infos, ids, gids };
    let ghost nm = names_of(&tr, tv, count as nat);
    proof {
        reveal(tree_ok);
        assert forall|k: int, q: int|
            0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] is Some implies tr.ids@[k]@[q]->Some_0
            < nm.len() && pe_name_of(tv[k], tr.infos@[k].items@[q]) == Some(nm[tr.ids@[k]@[q]->Some_0 as int]) by {
            let i = tr.ids@[k]@[q]->Some_0;
            assert(tr.ids@[k]@[q] == Some(i as usize));
            let (k2, q2) = choose|k2: int, q2: int|
                0 <= k2 < tv.len() && 0 <= q2 < tr.ids@[k2]@.len() && #[trigger] tr.ids@[k2]@[q2] == Some(i as usize);
            assert(tr.ids@[k2]@[q2] is Some);
        }
        assert forall|j: int, l: int| 0 <= j < nm.len() && 0 <= l < nm.len() && #[trigger] nm[j] == #[trigger] nm[l] implies j == l by {
            let uj = exists|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(j as usize);
            let ul = exists|k: int, q: int|
                0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(l as usize);
            if uj {
                let (k, q) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(j as usize);
                assert(info_ok(tv[k], tr.infos@[k], tv));
                assert(tr.ids@[k]@[q] is Some);
                lemma_name_head_at(&tr, tv, k, q);
            }
            if ul {
                let (k, q) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(l as usize);
                assert(tr.ids@[k]@[q] is Some);
                lemma_name_head_at(&tr, tv, k, q);
            }
            if uj && ul {
                let (k1, q1) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(j as usize);
                let (k2, q2) = choose|k: int, q: int|
                    0 <= k < tv.len() && 0 <= q < tr.ids@[k]@.len() && #[trigger] tr.ids@[k]@[q] == Some(l as usize);
                assert(tr.ids@[k1]@[q1] is Some && tr.ids@[k2]@[q2] is Some);
            }
            if !uj && !ul {
                assert(nm[j].len() == j + 1);
                assert(nm[l].len() == l + 1);
            }
            if uj && !ul {
                assert(nm[l][0] == 0);
            }
            if !uj && ul {
                assert(nm[j][0] == 0);
            }
        }
        assert(tree_ok(&tr, tv, nm));
    }
    proof {
        assert(count as nat == nm.len());
        assert(crate::getab::ge_ok(&tr, &ge, Seq::empty(), tv));
    }
    let (mut st, Ghost(ci0)) = fresh_st(&tr, count, ge, Ghost(tv), Ghost(nm));
    let ghost mut ci: nat = ci0;
    let ghost e = Seq::<u32>::empty();
    let f = 2 * x.len() + 2;
    proof {
        reveal(tree_ok);
        assert(tv[0] == x@);
        assert(x@.len() <= tree_sum(x@, true));
    }
    let ghost fa = fam(x@);
    proof {
        assert forall|d: Seq<u32>| #[trigger] fa.contains(d) implies fam(ipd_rt(d)).subset_of(fa) by {
            pruvo_xml_spec::interp::fuel::lemma_fam_closed(x@, d);
        }
        pruvo_xml_spec::interp::fuel::lemma_fam_card(x@);
        pruvo_xml_spec::interp::fuel::lemma_good_empty(fa);
        assert(Seq::<Seq<u32>>::empty().no_duplicates());
    }
    let nt = tr.texts.len();
    let mut ent: Vec<crate::bindcache::Entry> = Vec::new();
    let mut z2: usize = 0;
    while z2 < nt
        invariant
            ci == 5 * count + 2 * z2,
            z2 <= nt,
            ent@.len() == z2,
            forall|c: int| 0 <= c < z2 ==> !(#[trigger] ent@[c]).has,
        decreases nt - z2,
    {
        ent.push(crate::bindcache::Entry { has: false, strict: false, epoch0: 0, cut0: false, cut1: false });
        z2 += 1;
        proof {
            ci = ci + 2;
        }
    }
    let mut ca = crate::bindcache::Cache {
        ent,
        recs: Ghost(Seq::new(nt as nat, |c: int| (Seq::<u32>::empty(), Seq::<u32>::empty(), Seq::<Seq<u32>>::empty(), 0nat))),
        reads: Ghost(Seq::new(nt as nat, |c: int| 0nat)),
    };
    proof {
        reveal(tree_ok);
        crate::bindcache::lemma_cache_empty(&tr, &ca, sa, tv, nm, fa);
        assert(crate::bindcache::chain_ok(e, Seq::empty(), tv[0]));
        crate::bindcache::lemma_wsum_zero(ca.reads@, tv, tv.len() as int);
    }
    let ghost w0 = crate::bindcache::wt(&ca, tv);
    let (r, Ghost(o), Ghost(nc)) = crate::bindstack::read_all(&tr, &mut st, &mut ca, f, sa, Ghost(tv), Ghost(nm), Ghost(fa));
    proof {
        pruvo_xml_spec::interp::fuel::lemma_dtd_read_fuel(sa, x@);
        pruvo_xml_spec::interp::params::lemma_mono_text(x@.len() as nat, f as nat, sa, e, e, false, Seq::empty(), x@);
    }
    proof {
        let n = tv.len() as int;
        assert forall|c: int| 1 <= c < tv.len() && #[trigger] crate::bindcache::node_refs(&tr, c) implies crate::theorems::has_pe_ref(
            tv[c],
        ) by {
            lemma_node_hpr(&tr, tv, nm, c);
        }
        crate::bindcache::lemma_wsum_bound(ca.reads@, &tr, tv, sa, tv.len() as nat, n);
        crate::bindstack::lemma_xsum_all(tv, n);
        crate::bindcache::lemma_asum_lens(tv, n);
        assert(tv.subrange(0, n) =~= tv);
        crate::dtree::lemma_count_le(x@);
        crate::dtree::lemma_len_le(x@);
        crate::bindcache::lemma_bind_total(
            sa,
            tree_sum(x@, true),
            tree_sum(x@, false),
            x@.len() as nat,
            crate::theorems::ref_sum(x@),
            crate::bindcache::asum(tv, n),
            crate::bindcache::wt(&ca, tv),
            crate::bindstack::xsum(tv, crate::bindstack::none(), n) as nat,
            c0,
            ci,
            nc,
        );
    }
    proof {
        reveal(tree_ok);
        reveal(bind_bound);
    }
    (r, Ghost(o), st.cut, Ghost(c0 + c1 + ci + nc + cg), BindOut { tr, ge: st.ge, tv: Ghost(tv), nm: Ghost(nm), npe: count })
}

/// What Bind keeps for the checks after it: the declaration tree, its texts as sequences, and
/// the general-entity bindings of the DTD as read (`getab`).
pub struct BindOut {
    pub tr: Tree,
    pub ge: crate::getab::GeTab,
    pub tv: Ghost<Seq<Seq<u32>>>,
    pub nm: Ghost<Seq<Seq<u32>>>,
    pub npe: usize,
}

/// What Bind's reading of the internal subset `x` leaves in `out`, whatever its outcome, as
/// `bind_read` ensures it: what the budgeted reading of the same subset starts from.
#[verifier::opaque]
pub open spec fn bout_ok(out: &BindOut, sa: bool, x: Seq<u32>) -> bool {
    &&& out.tr.texts@.len() == out.tv@.len()
    &&& forall|k: int| 0 <= k < out.tv@.len() ==> #[trigger] out.tr.texts@[k]@ == out.tv@[k]
    &&& tree_ok(&out.tr, out.tv@, out.nm@)
    &&& out.npe as nat == out.nm@.len()
    &&& out.tv@.len() > 0 && out.tv@[0] == x
    &&& forall|k: int| 0 <= k < out.tv@.len() ==> info_ok(out.tv@[k], #[trigger] out.tr.infos@[k], out.tv@)
    &&& crate::dtree::lens(out.tv@) == tree_sum(x, true)
    &&& out.tv@.len() == tree_sum(x, false)
    &&& 5 * out.npe <= bind_bound(sa, x)
}

/// The name of item `q` of node `k` does not start with 0 (`lemma_name_head`).
proof fn lemma_name_head_at(tr: &Tree, tv: Seq<Seq<u32>>, k: int, q: int)
    requires
        0 <= k < tv.len(),
        info_ok(tv[k], tr.infos@[k], tv),
        0 <= q < tr.infos@[k].items@.len(),
        pe_name_of(tv[k], tr.infos@[k].items@[q]) is Some,
    ensures
        pe_name_of(tv[k], tr.infos@[k].items@[q])->Some_0.len() > 0,
        pe_name_of(tv[k], tr.infos@[k].items@[q])->Some_0[0] != 0,
{
    assert(tr.infos@[k].ok);
    assert(item_ok(tv[k], tr.infos@[k].items@[q]));
    lemma_name_head(tv[k], tr.infos@[k].items@[q]);
}

} // verus!
