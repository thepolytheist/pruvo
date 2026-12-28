//! How the items of the skeleton meet the spec's reading (decision 0018, step 5, for Bind).
//! `params::read_text` reads a text item by item, each time the shortest first item
//! (`params::first_item`). The skeleton's items are the same items, but a run of white space is one
//! item there and one character at a time in the reading. These lemmas say so: a declaration or a
//! parameter-entity reference at the start of a text is its first item, and white space at the
//! start is a first item one character long; the rest of the text is still
//! `wfc_pes_in_internal_subset` in each case.

#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
#[cfg(verus_only)]
use pruvo_xml_spec::dtd::{markupdecl_without_pe, p_markupdecl, wfc_pes_in_internal_subset};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::fuel::lemma_markupdecl_without_pe;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::lemma_plus_class;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::params::lemma_item_star;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::lemma_pe_reference_shape;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    anything, det, det2, lemma_markupdecl_det, lemma_markupdecl_lt, starts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::params::{first_item, item, item_split};
#[cfg(verus_only)]
use pruvo_xml_spec::references::p_pe_reference;
use vstd::prelude::*;

verus! {

/// The least split is `first_item`.
proof fn lemma_first_is(u: Seq<u32>, i: int)
    requires
        item_split(u, i),
        forall|j: int| 1 <= j < i ==> !#[trigger] item_split(u, j),
    ensures
        first_item(u) == i,
{
    let f = first_item(u);
    assert(item_split(u, f) && forall|j: int| 1 <= j < f ==> !#[trigger] item_split(u, j));
    if f < i {
        assert(!item_split(u, f));
    }
    if i < f {
        assert(!item_split(u, i));
    }
}

/// A non-empty text in `wfc_pes_in_internal_subset` starts with an item followed by a text in it.
proof fn lemma_star_first(t: Seq<u32>) -> (k: int)
    requires
        t.len() > 0,
        wfc_pes_in_internal_subset()(t),
    ensures
        1 <= k <= t.len(),
        item()(t.subrange(0, k)),
        wfc_pes_in_internal_subset()(t.subrange(k, t.len() as int)),
{
    lemma_item_star(t);
    let k = choose|i: int| 1 <= i <= t.len() && #[trigger] item()(t.subrange(0, i)) && in_star(item(), t.subrange(i, t.len() as int));
    lemma_item_star(t.subrange(k, t.len() as int));
    k
}

/// What starts an item: `<` a declaration, `%` a reference, and white space `S`.
proof fn lemma_item_head(w: Seq<u32>)
    requires
        item()(w),
    ensures
        w.len() > 0,
        w[0] == 0x3C ==> p_markupdecl()(w),
        w[0] == 0x25 ==> p_pe_reference()(w),
        space()(w[0]) ==> p_s()(w),
{
    if markupdecl_without_pe()(w) {
        lemma_markupdecl_without_pe(w);
        lemma_markupdecl_lt(w);
    } else if p_s()(w) {
        lemma_plus_class(space(), w);
    } else {
        lemma_pe_reference_shape(w);
    }
}

/// A [29] `markupdecl` ending at `e` at the start of a text in `wfc_pes_in_internal_subset` is
/// its first item, without parameter-entity references, and the rest is still in it.
pub proof fn lemma_first_decl(t: Seq<u32>, e: int)
    requires
        1 <= e <= t.len(),
        p_markupdecl()(t.subrange(0, e)),
        wfc_pes_in_internal_subset()(t),
    ensures
        first_item(t) == e,
        markupdecl_without_pe()(t.subrange(0, e)),
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
{
    lemma_markupdecl_lt(t.subrange(0, e));
    lemma_markupdecl_det(anything());
    reveal(det2);
    assert forall|j: int| 1 <= j <= t.len() && #[trigger] item()(t.subrange(0, j)) implies j == e && markupdecl_without_pe()(
        t.subrange(0, j),
    ) by {
        lemma_item_head(t.subrange(0, j));
        assert(t.subrange(0, j)[0] == t[0]);
        assert(t.subrange(0, e)[0] == t[0]);
        assert(p_markupdecl()(t.subrange(0, j)));
        assert(anything()(t.subrange(j, t.len() as int)));
        assert(anything()(t.subrange(e, t.len() as int)));
        assert(starts(anything(), t, j));
        assert(starts(anything(), t, e));
        if !markupdecl_without_pe()(t.subrange(0, j)) {
            assert(t.subrange(0, j)[0] == 0x3C);
            if p_s()(t.subrange(0, j)) {
                lemma_plus_class(space(), t.subrange(0, j));
            } else {
                lemma_pe_reference_shape(t.subrange(0, j));
            }
        }
    }
    let k = lemma_star_first(t);
    assert(item_split(t, e));
    lemma_first_is(t, e);
}

/// A [69] `PEReference` ending at `e` at the start of a text in `wfc_pes_in_internal_subset` is
/// its first item, and the rest is still in it.
pub proof fn lemma_first_peref(t: Seq<u32>, e: int)
    requires
        1 <= e <= t.len(),
        p_pe_reference()(t.subrange(0, e)),
        wfc_pes_in_internal_subset()(t),
    ensures
        first_item(t) == e,
        wfc_pes_in_internal_subset()(t.subrange(e, t.len() as int)),
{
    lemma_pe_reference_shape(t.subrange(0, e));
    assert(t.subrange(0, e)[0] == t[0]);
    assert forall|j: int| 1 <= j <= t.len() && #[trigger] item()(t.subrange(0, j)) implies j == e by {
        lemma_item_head(t.subrange(0, j));
        assert(t.subrange(0, j)[0] == t[0]);
        lemma_pe_reference_shape(t.subrange(0, j));
        if j < e {
            assert(t.subrange(0, j)[j - 1] == t[j - 1]);
            assert(t.subrange(0, e)[j - 1] == t[j - 1]);
        }
        if e < j {
            assert(t.subrange(0, j)[e - 1] == t[e - 1]);
            assert(t.subrange(0, e)[e - 1] == t[e - 1]);
        }
    }
    let k = lemma_star_first(t);
    assert(item_split(t, e));
    lemma_first_is(t, e);
}

/// White space at the start of a text in `wfc_pes_in_internal_subset` is a first item one
/// character long, and the rest is still in it.
pub proof fn lemma_first_space(t: Seq<u32>)
    requires
        t.len() > 0,
        space()(t[0]),
        wfc_pes_in_internal_subset()(t),
    ensures
        first_item(t) == 1,
        wfc_pes_in_internal_subset()(t.subrange(1, t.len() as int)),
{
    let len = t.len() as int;
    let k = lemma_star_first(t);
    lemma_item_head(t.subrange(0, k));
    assert(t.subrange(0, k)[0] == t[0]);
    lemma_plus_class(space(), t.subrange(0, k));
    if k > 1 {
        let y = t.subrange(1, len);
        let w = y.subrange(0, k - 1);
        assert(w =~= t.subrange(1, k));
        assert forall|q: int| 0 <= q < w.len() implies space()(#[trigger] w[q]) by {
            assert(w[q] == t.subrange(0, k)[q + 1]);
        }
        lemma_plus_class(space(), w);
        assert(item()(w));
        assert(y.subrange(k - 1, y.len() as int) =~= t.subrange(k, len));
        lemma_item_star(t.subrange(k, len));
        lemma_item_star(y);
        assert(in_star(item(), y));
    }
    let w1 = t.subrange(0, 1);
    assert(w1[0] == t[0]);
    lemma_plus_class(space(), w1);
    assert(item()(w1));
    assert(item_split(t, 1));
    lemma_first_is(t, 1);
}

} // verus!
