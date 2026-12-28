//! **Start tags whose attributes cannot share an expanded name** (NS §6.3), whatever their prefixes
//! are bound to: no two names, declarations aside, are the same or have the same local part after a
//! prefix. Read off the names' ends alone. When every start tag of a document is one, Attributes
//! Unique holds at each, and the table of namespace names, which only its keys read, is not built
//! (`nsx::ns_tables`).

#[cfg(verus_only)]
use crate::nsptab::{asz, dn, esz};
use pruvo_xml_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::attrs::attxs;
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::namespaces::{
    Binding, att_expanded, lookup, ns_decl, ns_p_qname, nsc_attributes_unique_at, qname_parts,
};
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// The most attributes a tag may have for its names to be compared two by two.
pub const FEW: usize = 16;

/// Both names have a colon before their last `i` characters, and those are the same.
pub open spec fn clash_at(p: Seq<u32>, q: Seq<u32>, i: int) -> bool {
    &&& 0 <= i < p.len()
    &&& i < q.len()
    &&& p[p.len() - 1 - i] == 0x3A
    &&& q[q.len() - 1 - i] == 0x3A
    &&& p.subrange(p.len() - i, p.len() as int) == q.subrange(q.len() - i, q.len() as int)
}

/// The names could have the same expanded name, for some bindings of their prefixes.
pub open spec fn clash(p: Seq<u32>, q: Seq<u32>) -> bool {
    p == q || exists|i: int| #[trigger] clash_at(p, q, i)
}

/// No two of the attributes `a`, declarations aside, could have the same expanded name.
pub open spec fn tag_free(a: Seq<RawAttribute>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < a.len() && !dn(#[trigger] a[i].name) && !dn(#[trigger] a[j].name) ==> !clash(a[i].name, a[j].name)
}

/// Every start tag among the events `e[..i]` is `tag_free`.
pub open spec fn evs_free(e: Seq<TEvent>, i: int) -> bool {
    forall|j: int| 0 <= j < i && #[trigger] e[j] is Start ==> tag_free(e[j]->Start_1)
}

/// Names with the same expanded name clash.
proof fn lemma_same_clash(env: Seq<Binding>, p: Seq<u32>, q: Seq<u32>, x: (Option<Seq<u32>>, Seq<u32>))
    requires
        att_expanded(env, p, x),
        att_expanded(env, q, x),
    ensures
        clash(p, q),
{
    let (pp, pl) = choose|r: Option<Seq<u32>>, l: Seq<u32>|
        #[trigger] qname_parts(p, r, l) && match r {
            Some(r) => lookup(env, Some(r)) is Some && x == (lookup(env, Some(r)), l),
            None => x == (None::<Seq<u32>>, l),
        };
    let (qp, ql) = choose|r: Option<Seq<u32>>, l: Seq<u32>|
        #[trigger] qname_parts(q, r, l) && match r {
            Some(r) => lookup(env, Some(r)) is Some && x == (lookup(env, Some(r)), l),
            None => x == (None::<Seq<u32>>, l),
        };
    assert(pl == ql);
    match (pp, qp) {
        (Some(a), Some(b)) => {
            reveal_strlit(":");
            let i = pl.len() as int;
            assert(p.subrange(p.len() - i, p.len() as int) =~= pl);
            assert(q.subrange(q.len() - i, q.len() as int) =~= pl);
            assert(p[p.len() - 1 - i] == 0x3A);
            assert(q[q.len() - 1 - i] == 0x3A);
            assert(clash_at(p, q, i));
        },
        _ => {},
    }
}

/// **At a `tag_free` tag whose names are `QName`s, Attributes Unique holds**, in any scope.
pub proof fn lemma_free_unique(env: Seq<Binding>, n: Seq<u32>, a: Seq<RawAttribute>)
    requires
        tag_free(a),
        forall|k: int| 0 <= k < a.len() ==> ns_p_qname()(#[trigger] a[k].name),
    ensures
        nsc_attributes_unique_at(env, n, a),
{
    assert forall|i: int, j: int, x: (Option<Seq<u32>>, Seq<u32>)|
        0 <= i < j < a.len() && ns_decl(a[i].name) is None && ns_decl(a[j].name) is None && #[trigger] att_expanded(env, a[i].name, x)
        implies !#[trigger] att_expanded(env, a[j].name, x) by {
        if att_expanded(env, a[j].name, x) {
            lemma_same_clash(env, a[i].name, a[j].name, x);
            lemma_not_dn(a[i].name);
            lemma_not_dn(a[j].name);
        }
    }
}

/// A `QName` that declares nothing is not `xmlns` and does not start with `xmlns:`.
proof fn lemma_not_dn(q: Seq<u32>)
    requires
        ns_p_qname()(q),
        ns_decl(q) is None,
    ensures
        !dn(q),
{
    crate::nsq::lemma_ns_decl(q);
    reveal_strlit("xmlns");
    if dn(q) && !crate::nsptab::xp(q) {
        assert(q =~= pruvo_xml_spec::grammar::str("xmlns"));
    }
}

/// **Whether two names are sure not to clash**: they are read from their ends to the first
/// difference, which comes before a colon they share. A step a character of `p`, and two.
fn apart(p: &[u32], q: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 ==> !clash(p@, q@),
        r.1@ <= p@.len() + 2,
{
    let lp = p.len();
    let lq = q.len();
    let mut i: usize = 0;
    while i < lp && i < lq
        invariant
            lp == p@.len(),
            lq == q@.len(),
            i <= lp,
            i <= lq,
            forall|k: int| 0 <= k < i ==> #[trigger] p@[lp - 1 - k] == q@[lq - 1 - k] && p@[lp - 1 - k] != 0x3A,
        decreases lp - i,
    {
        let c = p[lp - 1 - i];
        let d = q[lq - 1 - i];
        if c != d {
            proof {
                assert(p@ != q@);
                assert forall|k: int| !#[trigger] clash_at(p@, q@, k) by {
                    if clash_at(p@, q@, k) {
                        if k < i {
                            assert(p@[lp - 1 - k] != 0x3A);
                        } else if k > i {
                            assert(p@.subrange(lp - k, lp as int)[k - 1 - i] == c);
                            assert(q@.subrange(lq - k, lq as int)[k - 1 - i] == d);
                        }
                    }
                }
            }
            return (true, Ghost((i + 1) as nat));
        }
        if c == 0x3A {
            return (false, Ghost((i + 1) as nat));
        }
        i += 1;
    }
    proof {
        if lp != lq {
            assert forall|k: int| !#[trigger] clash_at(p@, q@, k) by {
                if clash_at(p@, q@, k) {
                    assert(k < i);
                    assert(p@[lp - 1 - k] != 0x3A);
                }
            }
        }
    }
    (lp != lq, Ghost((i + 1) as nat))
}

/// The name declares a namespace (`nsptab::dn`).
fn is_dn(n: &[u32]) -> (r: bool)
    ensures
        r == dn(n@),
{
    n.len() >= 5 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && (n.len() == 5 || n[5] == 0x3A)
}

/// **Whether the tag's attributes are sure to be `tag_free`**: at most `FEW`, each compared with
/// those before it. At most fifty steps a character of a name and an attribute.
#[verifier::spinoff_prover]
fn tag_apart(atts: &[AttX]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 ==> tag_free(attxs(atts@)),
        r.1@ <= 50 * asz(attxs(atts@), atts@.len() as int) + 1,
{
    let ghost a = attxs(atts@);
    if atts.len() < 2 {
        return (true, Ghost(1));
    }
    if atts.len() > FEW {
        return (false, Ghost(1));
    }
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < atts.len()
        invariant
            a == attxs(atts@),
            a.len() == atts@.len(),
            i <= atts@.len() <= FEW,
            cost <= 50 * asz(a, i as int) + 1,
            forall|x: int, y: int|
                0 <= x < y < i && !dn(#[trigger] a[x].name) && !dn(#[trigger] a[y].name) ==> !clash(a[x].name, a[y].name),
        decreases atts@.len() - i,
    {
        let q = &atts[i].0;
        let ghost cs = cost;
        proof {
            assert(a[i as int] == pruvo_xml_spec::interp::attrs::attx(atts@[i as int]));
            assert(a[i as int].name == q@);
            lemma_asz_more(a, i as int, a.len() as int);
            assert(asz(a, i + 1) == asz(a, i as int) + q@.len() + 1);
        }
        let mut ok = true;
        if !is_dn(q.as_slice()) {
            let mut j: usize = 0;
            while j < i
                invariant
                    a == attxs(atts@),
                    a.len() == atts@.len(),
                    j <= i < atts@.len() <= FEW,
                    q@ == a[i as int].name,
                    cost <= cs + j * (q@.len() + 3),
                    ok ==> forall|x: int| 0 <= x < j && !dn(#[trigger] a[x].name) ==> !clash(a[x].name, q@),
                decreases i - j,
            {
                let p = &atts[j].0;
                proof {
                    assert(a[j as int] == pruvo_xml_spec::interp::attrs::attx(atts@[j as int]));
                    assert(a[j as int].name == p@);
                }
                if !is_dn(p.as_slice()) {
                    let (f, Ghost(c)) = apart(q.as_slice(), p.as_slice());
                    ok = ok && f;
                    proof {
                        if f {
                            lemma_clash_sym(p@, q@);
                        }
                        cost = cost + c;
                    }
                }
                proof {
                    cost = cost + 1;
                    assert((j + 1) * (q@.len() + 3) == j * (q@.len() + 3) + q@.len() + 3) by (nonlinear_arith);
                }
                j += 1;
            }
            proof {
                assert(j * (q@.len() + 3) <= 15 * (q@.len() + 3)) by (nonlinear_arith)
                    requires
                        j <= 15,
                ;
            }
        }
        proof {
            cost = cost + 1;
        }
        if !ok {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

/// The attributes weigh more the more there are.
proof fn lemma_asz_more(a: Seq<RawAttribute>, i: int, j: int)
    requires
        0 <= i < j,
    ensures
        asz(a, i + 1) <= asz(a, j),
    decreases j - i,
{
    if i + 1 < j {
        lemma_asz_more(a, i, j - 1);
    }
}

/// The events weigh more the more there are.
proof fn lemma_esz_more(e: Seq<TEvent>, i: int, j: int)
    requires
        0 <= i < j,
    ensures
        esz(e, i + 1) <= esz(e, j),
    decreases j - i,
{
    if i + 1 < j {
        lemma_esz_more(e, i, j - 1);
    }
}

/// Clashing goes both ways.
proof fn lemma_clash_sym(p: Seq<u32>, q: Seq<u32>)
    ensures
        clash(p, q) == clash(q, p),
{
    if clash(p, q) && p != q {
        let i = choose|i: int| #[trigger] clash_at(p, q, i);
        assert(clash_at(q, p, i));
    }
    if clash(q, p) && p != q {
        let i = choose|i: int| #[trigger] clash_at(q, p, i);
        assert(clash_at(p, q, i));
    }
}

/// **Whether every start tag among the events `v` is sure to be `tag_free`.** It stops at the first
/// that is not.
pub fn all_apart(v: &[EventX]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 ==> evs_free(evv(v@), v@.len() as int),
        r.1@ <= 50 * esz(evv(v@), v@.len() as int) + 1,
{
    let ghost e = evv(v@);
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < v.len()
        invariant
            e == evv(v@),
            e.len() == v@.len(),
            i <= v@.len(),
            evs_free(e, i as int),
            cost <= 50 * esz(e, i as int) + 1,
        decreases v@.len() - i,
    {
        proof {
            assert(e[i as int] == pruvo_xml_spec::interp::build::ev_view(v@[i as int]));
            lemma_esz_more(e, i as int, e.len() as int);
        }
        if let EventX::Start(_, a) = &v[i] {
            let (f, Ghost(c)) = tag_apart(a.as_slice());
            proof {
                assert(e[i as int]->Start_1 == attxs(a@));
                assert(attxs(a@).len() == a@.len());
                assert(esz(e, i + 1) == esz(e, i as int) + 1 + asz(attxs(a@), a@.len() as int));
                cost = cost + c + 1;
            }
            if !f {
                return (false, Ghost(cost));
            }
        } else {
            proof {
                assert(esz(e, i + 1) == esz(e, i as int) + 1);
                cost = cost + 1;
            }
        }
        i += 1;
    }
    (true, Ghost(cost))
}

} // verus!
