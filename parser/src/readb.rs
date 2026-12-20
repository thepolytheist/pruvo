//! The budgeted reading of the internal subset (decision 0018, step 5d; decision 0008):
//! `params::dtd_read_b`, which the spec's expansion result reads (`expansion::dtd_fails`,
//! `dtd_limit`, `dtd_measure`). This module holds its steps: a run of white space, a declaration
//! and a parameter-entity reference read as `params::read_text_b` reads them, the counterparts of
//! `bind::lemma_read_spaces`, `lemma_read_decl` and `lemma_read_peref` for the reading without the
//! budget.

#[cfg(verus_only)]
use crate::bind::{decl_out, own_run};
#[cfg(verus_only)]
use crate::readsplit::lemma_first_space;
#[cfg(verus_only)]
use pruvo_spec::common::space;
#[cfg(verus_only)]
use pruvo_spec::dtd::{p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_spec::interp::bind::{declares, ires};
#[cfg(verus_only)]
use pruvo_spec::interp::params::{lemma_prepend_b, lemma_text_step_b, prepend_b};
#[cfg(verus_only)]
use pruvo_spec::params::{ReadB, first_over, measure_inc, read_item_b, read_text_b};
#[cfg(verus_only)]
use pruvo_spec::references::p_pe_reference;
#[cfg(verus_only)]
use pruvo_spec::rules::Rule;
use vstd::prelude::*;

verus! {

/// Reading a run of `e` white-space characters at the start of `u` emits them, and the budgeted
/// reading goes on after them in the same cutoff state and measure.
pub proof fn lemma_read_spaces_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    m: (nat, nat, nat),
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        0 <= e <= u.len(),
        forall|q: int| 0 <= q < e ==> space()(#[trigger] u[q]),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text_b(f, sa, lim, pre, own, cut, st, m, u) == prepend_b(
            u.subrange(0, e),
            read_text_b(f, sa, lim, pre + u.subrange(0, e), own_run(st, own, u.subrange(0, e)), cut, st, m, u.subrange(e, u.len() as int)),
        ),
    decreases e,
{
    let n = u.len() as int;
    if e == 0 {
        assert(u.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(u.subrange(0, n) =~= u);
        assert(pre + Seq::<u32>::empty() =~= pre);
        assert(own + Seq::<u32>::empty() =~= own);
        lemma_prepend_b(Seq::empty(), Seq::empty(), read_text_b(f, sa, lim, pre, own, cut, st, m, u));
    } else {
        lemma_first_space(u);
        pruvo_spec::interp::fuel::lemma_first_item_ok(u);
        assert(u.subrange(0, n) =~= u);
        lemma_text_step_b(f, sa, lim, pre, own, cut, st, m, u, 0, 1);
        let it = u.subrange(0, 1);
        assert(it[0] == u[0]);
        crate::bind::lemma_space_item(it);
        let rest = u.subrange(1, n);
        let own1 = pruvo_spec::interp::params::own_after(st, own, it);
        assert forall|q: int| 0 <= q < e - 1 implies space()(#[trigger] rest[q]) by {
            assert(rest[q] == u[q + 1]);
        }
        lemma_read_spaces_b(f, sa, lim, pre + it, own1, cut, st, m, rest, e - 1);
        let w = u.subrange(0, e);
        assert(it + rest.subrange(0, e - 1) =~= w);
        assert(rest.subrange(e - 1, rest.len() as int) =~= u.subrange(e, n));
        assert(pre + it + rest.subrange(0, e - 1) =~= pre + w);
        assert(own_run(st, own1, rest.subrange(0, e - 1)) =~= own_run(st, own, w));
        lemma_prepend_b(it, rest.subrange(0, e - 1), read_text_b(f, sa, lim, pre + w, own_run(st, own, w), cut, st, m, u.subrange(e, n)));
    }
}

/// Reading a [29] `markupdecl` ending at `e` at the start of `u` emits `decl_out`, and the
/// budgeted reading goes on after it in the same cutoff state and measure.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_read_decl_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    m: (nat, nat, nat),
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_markupdecl()(u.subrange(0, e)),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text_b(f, sa, lim, pre, own, cut, st, m, u) == prepend_b(
            decl_out(cut, u.subrange(0, e)),
            read_text_b(
                f,
                sa,
                lim,
                pre + decl_out(cut, u.subrange(0, e)),
                own_run(st, own, u.subrange(0, e)),
                cut,
                st,
                m,
                u.subrange(e, u.len() as int),
            ),
        ),
{
    hide(pruvo_spec::params::pe_first);
    hide(read_text_b);
    hide(p_markupdecl);
    hide(wfc_pes_in_internal_subset);
    let n = u.len() as int;
    crate::readsplit::lemma_first_decl(u, e);
    pruvo_spec::interp::fuel::lemma_first_item_ok(u);
    assert(u.subrange(0, n) =~= u);
    lemma_text_step_b(f, sa, lim, pre, own, cut, st, m, u, 0, e);
    let d = u.subrange(0, e);
    // A markup declaration starts with `<`, so it is no parameter-entity reference.
    assert(!p_pe_reference()(d)) by {
        pruvo_spec::interp::unique::lemma_markupdecl_lt(d);
        if p_pe_reference()(d) {
            pruvo_spec::interp::references::lemma_pe_reference_shape(d);
        }
    }
    assert(read_item_b(f, sa, lim, pre, own, cut, st, m, d) == ReadB::Ok(decl_out(cut, d), cut, m));
    assert(pruvo_spec::interp::params::own_after(st, own, d) == own_run(st, own, d));
}

/// Reading a [69] `PEReference` ending at `e` at the start of `u` reads it as
/// `params::read_item_b` does, and goes on after it; the internal subset's own declarations do not
/// change.
pub proof fn lemma_read_peref_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    st: Seq<Seq<u32>>,
    m: (nat, nat, nat),
    u: Seq<u32>,
    e: int,
)
    requires
        wfc_pes_in_internal_subset()(u),
        1 <= e <= u.len(),
        p_pe_reference()(u.subrange(0, e)),
    ensures
        wfc_pes_in_internal_subset()(u.subrange(e, u.len() as int)),
        read_text_b(f, sa, lim, pre, own, cut, st, m, u) == match read_item_b(f, sa, lim, pre, own, cut, st, m, u.subrange(0, e)) {
            ReadB::Ok(o1, c1, m1) => prepend_b(o1, read_text_b(f, sa, lim, pre + o1, own, c1, st, m1, u.subrange(e, u.len() as int))),
            other => other,
        },
{
    let n = u.len() as int;
    crate::readsplit::lemma_first_peref(u, e);
    pruvo_spec::interp::fuel::lemma_first_item_ok(u);
    assert(u.subrange(0, n) =~= u);
    lemma_text_step_b(f, sa, lim, pre, own, cut, st, m, u, 0, e);
}

/// A budgeted reading of a replacement text, between the two spaces of XML 1.0 (Fifth Edition)
/// §4.4.8.
pub open spec fn wrap_b(rd: ReadB) -> ReadB {
    match rd {
        ReadB::Ok(o, c, m) => ReadB::Ok(str(" ") + o + str(" "), c, m),
        other => other,
    }
}

/// The budgeted reading of a parameter-entity reference `d` to the name `nn`, by cases, as
/// `bind::lemma_ref_cases` for the reading without the budget: an included reference counts one
/// expansion at the depth one more than the stack, and stops at the first limit it exceeds.
pub proof fn lemma_ref_cases_b(
    f: nat,
    sa: bool,
    lim: (nat, nat, nat),
    pre: Seq<u32>,
    own: Seq<u32>,
    cut: bool,
    stack: Seq<Seq<u32>>,
    m: (nat, nat, nat),
    d: Seq<u32>,
    nn: Seq<u32>,
)
    requires
        p_pe_reference()(d),
        d.len() >= 2,
        nn == d.subrange(1, d.len() - 1),
    ensures
        sa && stack.len() == 0 && !declares(own, nn) ==> read_item_b(f, sa, lim, pre, own, cut, stack, m, d) == ReadB::Fail(
            Rule::WfcEntityDeclared,
        ),
        !(sa && stack.len() == 0 && !declares(own, nn)) && ires(pre, nn) is None ==> read_item_b(f, sa, lim, pre, own, cut, stack, m, d)
            == ReadB::Ok(Seq::empty(), cut || !sa, m),
        !(sa && stack.len() == 0 && !declares(own, nn)) && ires(pre, nn) is Some ==> read_item_b(f, sa, lim, pre, own, cut, stack, m, d)
            == (if f == 0 {
            ReadB::Fuel
        } else if stack.contains(nn) {
            ReadB::Fail(Rule::WfcNoRecursion)
        } else if !wfc_pes_in_internal_subset()(ires(pre, nn)->Some_0) {
            ReadB::Fail(Rule::WfcPeBetweenDeclarations)
        } else {
            let r = ires(pre, nn)->Some_0;
            let m1 = measure_inc(m, stack.len() + 1, r);
            match first_over(m1, lim) {
                Some(l) => ReadB::Limit(l),
                None => wrap_b(read_text_b((f - 1) as nat, sa, lim, pre + str(" "), own, cut, stack.push(nn), m1, r)),
            }
        }),
{
    crate::bind::lemma_binds_declares(own, nn);
    pruvo_spec::interp::bind::lemma_ires_of(pre, nn);
}

} // verus!
