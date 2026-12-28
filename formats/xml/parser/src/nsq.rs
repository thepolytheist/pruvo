//! **Qualified names, read by their first colon** (NS §4, for the namespace constraints, NS §5):
//! where a [7] `QName` splits into prefix and local part, and which attributes among names that are
//! `QName`s declare a namespace (`namespaces::ns_decl`).

#[cfg(verus_only)]
use crate::nsptab::xp;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{
    ns_decl, ns_p_default_att_name, ns_p_nc_name, ns_p_prefixed_att_name, ns_p_qname, qname_parts,
};
use vstd::prelude::*;

verus! {

/// `c` is where the first colon of `q` is, or `q.len()` when it has none.
pub open spec fn first_colon_at(q: Seq<u32>, c: int) -> bool {
    &&& 0 <= c <= q.len()
    &&& forall|i: int| 0 <= i < c ==> #[trigger] q[i] != 0x3A
    &&& c < q.len() ==> q[c] == 0x3A
}

/// **A `QName` splits at its first colon**: unprefixed when it has none, and otherwise the
/// characters before it are the prefix and those after it the local part.
pub proof fn lemma_split(q: Seq<u32>, c: int)
    requires
        ns_p_qname()(q),
        first_colon_at(q, c),
    ensures
        c == q.len() ==> qname_parts(q, None, q),
        c < q.len() ==> qname_parts(q, Some(q.subrange(0, c)), q.subrange(c + 1, q.len() as int)),
{
    pruvo_xml_spec::interp::namespaces::lemma_qname(q);
    let (p, l) = choose|p: Option<Seq<u32>>, l: Seq<u32>| #[trigger] qname_parts(q, p, l);
    pruvo_xml_spec::interp::namespaces::lemma_qname_parts_colon(q, p, l);
    match p {
        Some(a) => {
            // The prefix has no colon, so the first is right after it.
            pruvo_xml_spec::interp::namespaces::lemma_nc_name(a);
            if c < a.len() {
                assert(a[c] == q[c]);
            }
            assert(c == a.len());
            assert(a =~= q.subrange(0, c));
            assert(l =~= q.subrange(c + 1, q.len() as int));
        },
        None => {
            pruvo_xml_spec::interp::namespaces::lemma_nc_name(q);
            if c < q.len() {
                assert(q[c] == 0x3A);
            }
        },
    }
}

/// **Which `QName`s declare a namespace**: `xmlns` the default one; a name that starts with
/// `xmlns:` the prefix after it; no other.
pub proof fn lemma_ns_decl(q: Seq<u32>)
    requires
        ns_p_qname()(q),
    ensures
        q == str("xmlns") ==> ns_decl(q) == Some(None::<Seq<u32>>),
        xp(q) ==> ns_decl(q) == Some(Some(q.subrange(6, q.len() as int))),
        q != str("xmlns") && !xp(q) ==> ns_decl(q) is None,
{
    reveal_strlit("xmlns");
    reveal_strlit("xmlns:");
    let x6 = str("xmlns:");
    if xp(q) {
        assert(q != str("xmlns")) by {
            if q == str("xmlns") {
                assert(q.len() == 5);
            }
        }
        assert(!ns_p_default_att_name()(q));
        assert(first_colon_at(q, 5));
        lemma_split(q, 5);
        let l = q.subrange(6, q.len() as int);
        assert(ns_p_nc_name()(l));
        assert(q.subrange(0, 6) =~= x6);
        assert(lit(x6)(q.subrange(0, 6)));
        assert(ns_p_prefixed_att_name()(q));
    } else if q != str("xmlns") {
        assert(!ns_p_default_att_name()(q));
        if ns_p_prefixed_att_name()(q) {
            let i = choose|i: int|
                0 <= i <= q.len() && lit(x6)(q.subrange(0, i)) && ns_p_nc_name()(q.subrange(i, q.len() as int));
            assert(q.subrange(0, i) == x6);
            assert(i == 6);
            assert(q[0] == q.subrange(0, 6)[0]);
            assert(q[1] == q.subrange(0, 6)[1]);
            assert(q[2] == q.subrange(0, 6)[2]);
            assert(q[3] == q.subrange(0, 6)[3]);
            assert(q[4] == q.subrange(0, 6)[4]);
            assert(q[5] == q.subrange(0, 6)[5]);
        }
    }
}

} // verus!
