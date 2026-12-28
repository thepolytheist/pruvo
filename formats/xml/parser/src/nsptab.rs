//! **The prefixes the tree declares** (decision 0018, step 6: the namespace constraints, NS §5): the
//! name after `xmlns:` of every attribute of every start tag in the tree's events, as spans of one
//! text, so that a sorted table of them (`sortnames`) can give each prefix an index once.

use crate::atts::Att;
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::sortnames::{lex_le, nm, sort_bound, sorted_perm, spans_ok, w1, wrange, wsum};
use pruvo_xml_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_xml_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// The name `a` declares a prefix: it starts with `xmlns:`.
pub open spec fn xp(a: Seq<u32>) -> bool {
    &&& a.len() >= 6
    &&& a[0] == 0x78 && a[1] == 0x6D && a[2] == 0x6C && a[3] == 0x6E && a[4] == 0x73 && a[5] == 0x3A
}

/// What the attributes `a[..k]` weigh: each one step and its name's length.
pub open spec fn asz(a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        asz(a, k - 1) + a[k - 1].name.len() + 1
    }
}

/// What the events `e[..i]` weigh: each one step and its start tag's attributes.
pub open spec fn esz(e: Seq<TEvent>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        esz(e, i - 1) + 1 + match e[i - 1] {
            TEvent::Start(_, a) => asz(a, a.len() as int),
            _ => 0,
        }
    }
}

/// The prefixes the start tags among the events `e[..i]` declare are in the table `(u, sp)`.
pub open spec fn pt_has(u: Seq<u32>, sp: Seq<Att>, e: Seq<TEvent>, i: int) -> bool {
    forall|j: int, k: int|
        0 <= j < i && #[trigger] e[j] is Start && 0 <= k < e[j]->Start_1.len() && xp(#[trigger] e[j]->Start_1[k].name)
            ==> in_list(u, sp, e[j]->Start_1[k].name.subrange(6, e[j]->Start_1[k].name.len() as int))
}

/// Growing the text keeps the spans' names: what was in the table still is.
pub proof fn lemma_grow(u1: Seq<u32>, u2: Seq<u32>, sp1: Seq<Att>, sp2: Seq<Att>, n: Seq<u32>)
    requires
        spans_ok(u1, sp1, 0, sp1.len() as int),
        u1.len() <= u2.len(),
        u2.subrange(0, u1.len() as int) == u1,
        sp1.len() <= sp2.len(),
        sp2.subrange(0, sp1.len() as int) == sp1,
        in_list(u1, sp1, n),
    ensures
        in_list(u2, sp2, n),
{
    let x = choose|x: int| 0 <= x < sp1.len() && #[trigger] crate::atts::att_name(u1, sp1[x]) == n;
    assert(sp2[x] == sp1[x]);
    assert(crate::atts::att_name(u2, sp2[x]) =~= crate::atts::att_name(u1, sp1[x])) by {
        assert forall|q: int| 0 <= q < n.len() implies #[trigger] crate::atts::att_name(u2, sp2[x])[q] == n[q] by {
            assert(u2.subrange(0, u1.len() as int)[sp1[x].start + q] == u2[sp1[x].start + q]);
        }
    }
}

/// **Appends `n[a..]` to the table**: its characters to the text, and their span. Two steps a
/// character, and two.
pub fn add_tail(u: &mut Vec<u32>, sp: &mut Vec<Att>, n: &[u32], a: usize) -> (r: Ghost<nat>)
    requires
        a <= n@.len(),
        spans_ok(old(u)@, old(sp)@, 0, old(sp)@.len() as int),
    ensures
        spans_ok(final(u)@, final(sp)@, 0, final(sp)@.len() as int),
        old(u)@.len() <= final(u)@.len(),
        final(u)@.len() == old(u)@.len() + (n@.len() - a),
        final(u)@.subrange(0, old(u)@.len() as int) == old(u)@,
        final(sp)@ == old(sp)@.push(final(sp)@.last()),
        final(sp)@.last().start == old(u)@.len() && final(sp)@.last().name_end == final(u)@.len(),
        crate::atts::att_name(final(u)@, final(sp)@.last()) == n@.subrange(a as int, n@.len() as int),
        crate::sortnames::wrange(final(sp)@, 0, final(sp)@.len() as int) == crate::sortnames::wrange(old(sp)@, 0, old(sp)@.len() as int)
            + (n@.len() - a) + 2,
        r@ <= 2 * (n@.len() - a) + 2,
{
    let ghost u0 = u@;
    let st = u.len();
    crate::bulk::push_range(u, n, a, n.len());
    proof {
        assert(u@.subrange(0, st as int) =~= u0);
        assert(u@.subrange(st as int, u@.len() as int) =~= n@.subrange(a as int, n@.len() as int));
    }
    let s = Att { start: st, name_end: u.len(), end: u.len() };
    let ghost sp0 = sp@;
    sp.push(s);
    proof {
        assert(sp@ =~= sp0.push(s));
        assert(sp@.last() == s);
        assert(sp@.subrange(0, sp0.len() as int) =~= sp0);
        assert(sp0.subrange(0, sp0.len() as int) =~= sp0);
        crate::nsuniq::lemma_wrange_prefix(sp0, sp@, sp0.len() as int);
        assert(crate::atts::att_name(u@, s) == u@.subrange(st as int, u@.len() as int));
        assert forall|y: int| 0 <= y < sp@.len() implies (#[trigger] sp@[y]).start <= sp@[y].name_end <= u@.len() by {
            if y < sp0.len() {
                assert(sp@[y] == sp0[y]);
            }
        }
    }
    Ghost((2 * (n.len() - a) + 2) as nat)
}

/// **Appends the prefix the name `n` declares** to the table: its characters after `xmlns:`.
pub fn add_prefix(u: &mut Vec<u32>, sp: &mut Vec<Att>, n: &[u32]) -> (r: Ghost<nat>)
    requires
        xp(n@),
        spans_ok(old(u)@, old(sp)@, 0, old(sp)@.len() as int),
    ensures
        spans_ok(final(u)@, final(sp)@, 0, final(sp)@.len() as int),
        old(u)@.len() <= final(u)@.len(),
        final(u)@.subrange(0, old(u)@.len() as int) == old(u)@,
        final(sp)@ == old(sp)@.push(final(sp)@.last()),
        final(u)@.len() == old(u)@.len() + (n@.len() - 6),
        crate::atts::att_name(final(u)@, final(sp)@.last()) == n@.subrange(6, n@.len() as int),
        crate::sortnames::wrange(final(sp)@, 0, final(sp)@.len() as int) == crate::sortnames::wrange(old(sp)@, 0, old(sp)@.len() as int)
            + (n@.len() - 6) + 2,
        r@ <= 2 * n@.len() + 2,
{
    add_tail(u, sp, n, 6)
}

/// **Whether `n[a..]` is among the last four names of the table**, so that adding it is no use.
fn recent(u: &[u32], sp: &[Att], n: &[u32], a: usize) -> (r: (bool, Ghost<nat>))
    requires
        a <= n@.len(),
        spans_ok(u@, sp@, 0, sp@.len() as int),
    ensures
        r.0 ==> in_list(u@, sp@, n@.subrange(a as int, n@.len() as int)),
        r.1@ <= 4 * (n@.len() - a + 3) + 1,
{
    let l = sp.len();
    let ghost d = (n@.len() - a + 3) as nat;
    let ghost mut cost: nat = 1;
    let mut i: usize = 0;
    while i < 4 && i < l
        invariant
            l == sp@.len(),
            i <= 4,
            i <= l,
            a <= n@.len(),
            d == n@.len() - a + 3,
            spans_ok(u@, sp@, 0, sp@.len() as int),
            cost <= i * d + 1,
        decreases 4 - i,
    {
        let s = sp[l - 1 - i];
        let (_le, eq, Ghost(c)) = crate::sortnames::cmp2(u, s.start, s.name_end, n, a, n.len());
        proof {
            cost = cost + c + 1;
            assert((i + 1) * d == i * d + d) by (nonlinear_arith);
            assert((i + 1) * d <= 4 * d) by (nonlinear_arith)
                requires
                    i < 4,
            ;
        }
        if eq {
            proof {
                assert(crate::atts::att_name(u@, sp@[l - 1 - i]) == n@.subrange(a as int, n@.len() as int));
            }
            return (true, Ghost(cost));
        }
        i += 1;
    }
    proof {
        assert(i * d <= 4 * d) by (nonlinear_arith)
            requires
                i <= 4,
        ;
    }
    (false, Ghost(cost))
}

/// **The prefixes the events `v` declare**, as the names of the spans `r.1` of the text `r.0`,
/// without those that are among the last four before them. At most six steps per character of an attribute's name, and per attribute and per event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn prefix_spans(v: &[EventX]) -> (r: (Vec<u32>, Vec<Att>, Ghost<nat>))
    ensures
        spans_ok(r.0@, r.1@, 0, r.1@.len() as int),
        pt_has(r.0@, r.1@, evv(v@), v@.len() as int),
        r.2@ <= 6 * esz(evv(v@), v@.len() as int) + 1,
        r.0@.len() <= esz(evv(v@), v@.len() as int),
        r.1@.len() <= esz(evv(v@), v@.len() as int),
        crate::sortnames::wrange(r.1@, 0, r.1@.len() as int) == r.0@.len() + 2 * r.1@.len(),
{
    let ghost e = evv(v@);
    let mut u: Vec<u32> = Vec::new();
    let mut sp: Vec<Att> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < v.len()
        invariant
            e == evv(v@),
            e.len() == v@.len(),
            i <= v@.len(),
            spans_ok(u@, sp@, 0, sp@.len() as int),
            pt_has(u@, sp@, e, i as int),
            cost <= 6 * esz(e, i as int) + 1,
            u@.len() <= esz(e, i as int),
            sp@.len() <= esz(e, i as int),
            crate::sortnames::wrange(sp@, 0, sp@.len() as int) == u@.len() + 2 * sp@.len(),
        decreases v@.len() - i,
    {
        let ghost ei = e[i as int];
        proof {
            assert(ei == pruvo_xml_spec::interp::build::ev_view(v@[i as int]));
        }
        let ghost cs = cost;
        if let EventX::Start(_, a) = &v[i] {
            {
                let ghost ra = ei->Start_1;
                proof {
                    assert(ra == pruvo_xml_spec::interp::attrs::attxs(a@));
                }
                let mut k: usize = 0;
                while k < a.len()
                    invariant
                        e == evv(v@),
                        e.len() == v@.len(),
                        i < v@.len(),
                        ei == e[i as int],
                        ei is Start,
                        ra == ei->Start_1,
                        ra == pruvo_xml_spec::interp::attrs::attxs(a@),
                        k <= a@.len(),
                        spans_ok(u@, sp@, 0, sp@.len() as int),
                        pt_has(u@, sp@, e, i as int),
                        forall|k2: int|
                            0 <= k2 < k && xp(#[trigger] ra[k2].name) ==> in_list(u@, sp@, ra[k2].name.subrange(6, ra[k2].name.len() as int)),
                        cost <= cs + 6 * asz(ra, k as int),
                        u@.len() <= esz(e, i as int) + asz(ra, k as int),
                        sp@.len() <= esz(e, i as int) + asz(ra, k as int),
                        crate::sortnames::wrange(sp@, 0, sp@.len() as int) == u@.len() + 2 * sp@.len(),
                    decreases a@.len() - k,
                {
                    let n = &a[k].0;
                    proof {
                        assert(ra[k as int] == pruvo_xml_spec::interp::attrs::attx(a@[k as int]));
                        assert(ra[k as int].name == n@);
                    }
                    if n.len() >= 6 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5] == 0x3A {
                        let ghost u0 = u@;
                        let ghost sp0 = sp@;
                        let (old, Ghost(cr)) = recent(u.as_slice(), sp.as_slice(), n.as_slice(), 6);
                        if old {
                            proof {
                                cost = cost + cr + 1;
                            }
                        } else {
                        let Ghost(c) = add_prefix(&mut u, &mut sp, n.as_slice());
                        proof {
                            assert(sp@.subrange(0, sp0.len() as int) =~= sp0);
                            assert forall|j: int, k3: int|
                                0 <= j < i && #[trigger] e[j] is Start && 0 <= k3 < e[j]->Start_1.len() && xp(
                                    #[trigger] e[j]->Start_1[k3].name,
                                ) implies in_list(u@, sp@, e[j]->Start_1[k3].name.subrange(6, e[j]->Start_1[k3].name.len() as int)) by {
                                lemma_grow(u0, u@, sp0, sp@, e[j]->Start_1[k3].name.subrange(6, e[j]->Start_1[k3].name.len() as int));
                            }
                            assert forall|k2: int| 0 <= k2 <= k && xp(#[trigger] ra[k2].name) implies in_list(
                                u@,
                                sp@,
                                ra[k2].name.subrange(6, ra[k2].name.len() as int),
                            ) by {
                                if k2 < k {
                                    lemma_grow(u0, u@, sp0, sp@, ra[k2].name.subrange(6, ra[k2].name.len() as int));
                                } else {
                                    assert(crate::atts::att_name(u@, sp@[sp@.len() - 1]) == ra[k2].name.subrange(6, ra[k2].name.len() as int));
                                }
                            }
                            cost = cost + cr + c + 1;
                        }
                        }
                    } else {
                        proof {
                            cost = cost + 1;
                        }
                    }
                    proof {
                        assert(asz(ra, k + 1) == asz(ra, k as int) + n@.len() + 1);
                    }
                    k += 1;
                }
                proof {
                    assert(ra.len() == a@.len());
                    assert(esz(e, i + 1) == esz(e, i as int) + 1 + asz(ra, ra.len() as int));
                    assert forall|j: int, k3: int|
                        0 <= j < i + 1 && #[trigger] e[j] is Start && 0 <= k3 < e[j]->Start_1.len() && xp(
                            #[trigger] e[j]->Start_1[k3].name,
                        ) implies in_list(u@, sp@, e[j]->Start_1[k3].name.subrange(6, e[j]->Start_1[k3].name.len() as int)) by {
                        if j == i {
                            assert(e[j]->Start_1[k3] == ra[k3]);
                        }
                    }
                    cost = cost + 1;
                }
            }
        } else {
            proof {
                assert(!(e[i as int] is Start));
                assert(esz(e, i + 1) == esz(e, i as int) + 1);
                cost = cost + 1;
            }
        }
        i += 1;
    }
    (u, sp, Ghost(cost))
}


/// The name `a` declares a namespace: it is `xmlns`, or starts with `xmlns:`.
pub open spec fn dn(a: Seq<u32>) -> bool {
    ||| a.len() == 5 && a[0] == 0x78 && a[1] == 0x6D && a[2] == 0x6C && a[3] == 0x6E && a[4] == 0x73
    ||| xp(a)
}

/// What the attributes `a[..k]` weigh with their values: each one step, its name's length and its
/// value's.
pub open spec fn avsz(a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        avsz(a, k - 1) + a[k - 1].name.len() + a[k - 1].value.len() + 1
    }
}

/// What the events `e[..i]` weigh with their attributes' values.
pub open spec fn vsz(e: Seq<TEvent>, i: int) -> nat
    decreases i,
{
    if i <= 0 {
        0
    } else {
        vsz(e, i - 1) + 1 + match e[i - 1] {
            TEvent::Start(_, a) => avsz(a, a.len() as int),
            _ => 0,
        }
    }
}

/// The namespace names the start tags among the events `e[..i]` declare are in the table.
pub open spec fn vt_has(u: Seq<u32>, sp: Seq<Att>, e: Seq<TEvent>, i: int) -> bool {
    forall|j: int, k: int|
        0 <= j < i && #[trigger] e[j] is Start && 0 <= k < e[j]->Start_1.len() && dn(#[trigger] e[j]->Start_1[k].name)
            ==> in_list(u, sp, e[j]->Start_1[k].value)
}

/// **The namespace names the events `v` declare**: the values of their `xmlns` and `xmlns:`
/// attributes, as the names of the spans `r.1` of the text `r.0`. At most three steps per character
/// of an attribute's name and value, and per attribute and per event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn value_spans(v: &[EventX]) -> (r: (Vec<u32>, Vec<Att>, Ghost<nat>))
    ensures
        spans_ok(r.0@, r.1@, 0, r.1@.len() as int),
        vt_has(r.0@, r.1@, evv(v@), v@.len() as int),
        r.2@ <= 3 * vsz(evv(v@), v@.len() as int) + 1,
        r.0@.len() <= vsz(evv(v@), v@.len() as int),
        r.1@.len() <= vsz(evv(v@), v@.len() as int),
        crate::sortnames::wrange(r.1@, 0, r.1@.len() as int) == r.0@.len() + 2 * r.1@.len(),
{
    let ghost e = evv(v@);
    let mut u: Vec<u32> = Vec::new();
    let mut sp: Vec<Att> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    while i < v.len()
        invariant
            e == evv(v@),
            e.len() == v@.len(),
            i <= v@.len(),
            spans_ok(u@, sp@, 0, sp@.len() as int),
            vt_has(u@, sp@, e, i as int),
            cost <= 3 * vsz(e, i as int) + 1,
            u@.len() <= vsz(e, i as int),
            sp@.len() <= vsz(e, i as int),
            crate::sortnames::wrange(sp@, 0, sp@.len() as int) == u@.len() + 2 * sp@.len(),
        decreases v@.len() - i,
    {
        let ghost ei = e[i as int];
        proof {
            assert(ei == pruvo_xml_spec::interp::build::ev_view(v@[i as int]));
        }
        let ghost cs = cost;
        if let EventX::Start(_, a) = &v[i] {
            {
                let ghost ra = ei->Start_1;
                proof {
                    assert(ra == pruvo_xml_spec::interp::attrs::attxs(a@));
                }
                let mut k: usize = 0;
                while k < a.len()
                    invariant
                        e == evv(v@),
                        e.len() == v@.len(),
                        i < v@.len(),
                        ei == e[i as int],
                        ei is Start,
                        ra == ei->Start_1,
                        ra == pruvo_xml_spec::interp::attrs::attxs(a@),
                        k <= a@.len(),
                        spans_ok(u@, sp@, 0, sp@.len() as int),
                        vt_has(u@, sp@, e, i as int),
                        forall|k2: int|
                            0 <= k2 < k && dn(#[trigger] ra[k2].name) ==> in_list(u@, sp@, ra[k2].value),
                        cost <= cs + 3 * avsz(ra, k as int),
                        u@.len() <= vsz(e, i as int) + avsz(ra, k as int),
                        sp@.len() <= vsz(e, i as int) + avsz(ra, k as int),
                        crate::sortnames::wrange(sp@, 0, sp@.len() as int) == u@.len() + 2 * sp@.len(),
                    decreases a@.len() - k,
                {
                    let n = &a[k].0;
                    let val = &a[k].1;
                    proof {
                        assert(ra[k as int] == pruvo_xml_spec::interp::attrs::attx(a@[k as int]));
                        assert(ra[k as int].name == n@ && ra[k as int].value == val@);
                    }
                    if n.len() >= 5 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && (n.len() == 5 || n[5] == 0x3A) {
                        let ghost u0 = u@;
                        let ghost sp0 = sp@;
                        let Ghost(c) = add_tail(&mut u, &mut sp, val.as_slice(), 0);
                        proof {
                            assert(val@.subrange(0, val@.len() as int) =~= val@);
                        }
                        proof {
                            assert(sp@.subrange(0, sp0.len() as int) =~= sp0);
                            assert forall|j: int, k3: int|
                                0 <= j < i && #[trigger] e[j] is Start && 0 <= k3 < e[j]->Start_1.len() && dn(
                                    #[trigger] e[j]->Start_1[k3].name,
                                ) implies in_list(u@, sp@, e[j]->Start_1[k3].value) by {
                                lemma_grow(u0, u@, sp0, sp@, e[j]->Start_1[k3].value);
                            }
                            assert forall|k2: int| 0 <= k2 <= k && dn(#[trigger] ra[k2].name) implies in_list(u@, sp@, ra[k2].value) by {
                                if k2 < k {
                                    lemma_grow(u0, u@, sp0, sp@, ra[k2].value);
                                } else {
                                    assert(crate::atts::att_name(u@, sp@[sp@.len() - 1]) == ra[k2].value);
                                }
                            }
                            cost = cost + c + 1;
                        }
                    } else {
                        proof {
                            cost = cost + 1;
                        }
                    }
                    proof {
                        assert(avsz(ra, k + 1) == avsz(ra, k as int) + n@.len() + val@.len() + 1);
                    }
                    k += 1;
                }
                proof {
                    assert(ra.len() == a@.len());
                    assert(vsz(e, i + 1) == vsz(e, i as int) + 1 + avsz(ra, ra.len() as int));
                    assert forall|j: int, k3: int|
                        0 <= j < i + 1 && #[trigger] e[j] is Start && 0 <= k3 < e[j]->Start_1.len() && dn(
                            #[trigger] e[j]->Start_1[k3].name,
                        ) implies in_list(u@, sp@, e[j]->Start_1[k3].value) by {
                        if j == i {
                            assert(e[j]->Start_1[k3] == ra[k3]);
                        }
                    }
                    cost = cost + 1;
                }
            }
        } else {
            proof {
                assert(!(e[i as int] is Start));
                assert(vsz(e, i + 1) == vsz(e, i as int) + 1);
                cost = cost + 1;
            }
        }
        i += 1;
    }
    (u, sp, Ghost(cost))
}

/// The names of the spans `v` of `u` are in strict order: each comes before the next and differs.
pub open spec fn strict(u: Seq<u32>, v: Seq<Att>) -> bool {
    forall|p: int, q: int| 0 <= p < q < v.len() ==> lex_le(#[trigger] nm(u, v, p), #[trigger] nm(u, v, q)) && nm(u, v, p) != nm(u, v, q)
}

/// The numbers `0..m`, in order.
pub open spec fn ident(s: Seq<usize>, m: int) -> bool {
    &&& s.len() == m
    &&& forall|k: int| 0 <= k < m ==> s[k] == k
}

/// What `dedup_table` may cost on the spans `v`: their sort, a comparison of each with the one
/// before, and the copies.
pub open spec fn dt_cost(v: Seq<Att>) -> nat {
    sort_bound(wrange(v, 0, v.len() as int), v.len()) + wrange(v, 0, v.len() as int) + 5 * v.len() + 4
}

/// **The table of the names of the spans `v` of `u`, each once**: sorted, then each kept unless it
/// is the one before. A name is in it exactly when it is one of `v`'s, and in the table's order, so
/// a search (`entdecl::find_pos`) finds the one entry a name has.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn dedup_table(u: Vec<u32>, v: &[Att]) -> (r: (Names, Ghost<nat>))
    requires
        spans_ok(u@, v@, 0, v@.len() as int),
    ensures
        r.0.u@ == u@,
        spans_ok(r.0.u@, r.0.v@, 0, r.0.v@.len() as int),
        sorted_perm(r.0.u@, r.0.v@, r.0.s@, 0, r.0.v@.len() as int),
        strict(r.0.u@, r.0.v@),
        forall|n: Seq<u32>| #[trigger] in_list(u@, r.0.v@, n) == in_list(u@, v@, n),
        r.0.v@.len() <= v@.len(),
        r.1@ <= dt_cost(v@),
{
    let n = v.len();
    let ghost wr = wrange(v@, 0, n as int);
    let mut v2: Vec<Att> = Vec::new();
    if n == 0 {
        let s2: Vec<usize> = Vec::new();
        proof {
            assert forall|nn: Seq<u32>| #[trigger] in_list(u@, v2@, nn) == in_list(u@, v@, nn) by {}
        }
        return (Names { u, v: v2, s: s2, h: Vec::new() }, Ghost(1));
    }
    let (s, Ghost(c0)) = crate::sortnames::sort_atts(u.as_slice(), v, 0, n);
    let mut k: usize = 0;
    let ghost mut cost: nat = c0 + 1;
    while k < n
        invariant
            n == v@.len() == s@.len(),
            n >= 1,
            k <= n,
            spans_ok(u@, v@, 0, n as int),
            sorted_perm(u@, v@, s@, 0, n as int),
            spans_ok(u@, v2@, 0, v2@.len() as int),
            strict(u@, v2@),
            v2@.len() <= k,
            k > 0 ==> v2@.len() > 0 && nm(u@, v2@, v2@.len() - 1) == nm(u@, v@, s@[k - 1] as int),
            forall|q: int| 0 <= q < k ==> #[trigger] in_list(u@, v2@, nm(u@, v@, s@[q] as int)),
            forall|x: int| 0 <= x < v2@.len() ==> exists|q: int| 0 <= q < k && #[trigger] v2@[x] == v@[s@[q] as int],
            cost <= c0 + 1 + wsum(v@, s@.subrange(0, k as int)) + 3 * k,
        decreases n - k,
    {
        let y = s[k];
        proof {
            assert(y < n);
            crate::sortnames::lemma_wsum_prefix(v@, s@, k as int);
        }
        let keep = if k == 0 {
            true
        } else {
            let l = v2.len() - 1;
            let (_le, eq, Ghost(cc)) = crate::sortnames::cmp2(
                u.as_slice(),
                v2[l].start,
                v2[l].name_end,
                u.as_slice(),
                v[y].start,
                v[y].name_end,
            );
            proof {
                assert(cc <= w1(v@, y as int));
                cost = cost + cc;
                assert(eq == (nm(u@, v2@, l as int) == nm(u@, v@, y as int)));
            }
            !eq
        };
        let ghost v20 = v2@;
        proof {
            if k > 0 {
                assert(lex_le(nm(u@, v@, s@[k - 1] as int), nm(u@, v@, s@[k as int] as int)));
            }
            assert(keep ==> k == 0 || nm(u@, v20, v20.len() - 1) != nm(u@, v@, y as int));
            assert(!keep ==> k > 0 && nm(u@, v20, v20.len() - 1) == nm(u@, v@, y as int));
        }
        if keep {
            v2.push(v[y]);
            proof {
                let m = v20.len() as int;
                assert(v2@ =~= v20.push(v@[y as int]));
                assert forall|p: int, q: int| 0 <= p < q < v2@.len() implies lex_le(nm(u@, v2@, p), nm(u@, v2@, q)) && nm(u@, v2@, p)
                    != nm(u@, v2@, q) by {
                    if q < m {
                        assert(v2@[p] == v20[p] && v2@[q] == v20[q]);
                        assert(nm(u@, v2@, p) == nm(u@, v20, p) && nm(u@, v2@, q) == nm(u@, v20, q));
                        assert(strict(u@, v20));
                        assert(lex_le(nm(u@, v20, p), nm(u@, v20, q)) && nm(u@, v20, p) != nm(u@, v20, q));
                    } else {
                        assert(v2@[p] == v20[p]);
                        assert(nm(u@, v2@, p) == nm(u@, v20, p));
                        assert(strict(u@, v20));
                        let w = nm(u@, v@, y as int);
                        assert(nm(u@, v2@, q) == w);
                        // The last one kept is the name before `y` in sorted order.
                        let l = nm(u@, v20, m - 1);
                        assert(l == nm(u@, v@, s@[k - 1] as int));
                        assert(lex_le(l, w));
                        assert(l != w);
                        if p < m - 1 {
                            assert(lex_le(nm(u@, v20, p), l) && nm(u@, v20, p) != l);
                            crate::sortnames::lemma_lex_trans(nm(u@, v20, p), l, w);
                            if nm(u@, v20, p) == w {
                                crate::sortnames::lemma_lex_antisym(l, w);
                            }
                        }
                    }
                }
                assert forall|q: int| 0 <= q <= k implies #[trigger] in_list(u@, v2@, nm(u@, v@, s@[q] as int)) by {
                    if q < k {
                        assert(in_list(u@, v20, nm(u@, v@, s@[q] as int)));
                        let x = choose|x: int| 0 <= x < v20.len() && #[trigger] crate::atts::att_name(u@, v20[x]) == nm(u@, v@, s@[q] as int);
                        assert(v2@[x] == v20[x]);
                    } else {
                        assert(crate::atts::att_name(u@, v2@[m]) == nm(u@, v@, y as int));
                    }
                }
                assert forall|x: int| 0 <= x < v2@.len() implies exists|q: int| 0 <= q < k + 1 && #[trigger] v2@[x] == v@[s@[q] as int] by {
                    if x < m {
                        assert(v2@[x] == v20[x]);
                        let q = choose|q: int| 0 <= q < k && #[trigger] v20[x] == v@[s@[q] as int];
                        assert(v2@[x] == v@[s@[q] as int]);
                    } else {
                        assert(v2@[x] == v@[s@[k as int] as int]);
                    }
                }
            }
        } else {
            proof {
                assert(nm(u@, v2@, v2@.len() - 1) == nm(u@, v@, y as int));
                assert forall|q: int| 0 <= q <= k implies #[trigger] in_list(u@, v2@, nm(u@, v@, s@[q] as int)) by {
                    if q == k {
                        assert(crate::atts::att_name(u@, v2@[v2@.len() - 1]) == nm(u@, v@, y as int));
                    }
                }
            }
        }
        proof {
            cost = cost + 3;
        }
        k += 1;
    }
    let m = v2.len();
    let mut s2: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < m
        invariant
            m == v2@.len(),
            m <= n,
            j <= m,
            ident(s2@, j as int),
        decreases m - j,
    {
        s2.push(j);
        j += 1;
    }
    proof {
        assert(s@.subrange(0, n as int) =~= s@);
        crate::sortnames::lemma_wsum_le(v@, s@, 0, n as int);
        assert forall|nn: Seq<u32>| #[trigger] in_list(u@, v2@, nn) == in_list(u@, v@, nn) by {
            if in_list(u@, v@, nn) {
                let x = choose|x: int| 0 <= x < v@.len() && #[trigger] crate::atts::att_name(u@, v@[x]) == nn;
                assert(s@.contains(x as usize));
                let q = choose|q: int| 0 <= q < s@.len() && s@[q] == x as usize;
                assert(in_list(u@, v2@, nm(u@, v@, s@[q] as int)));
            }
            if in_list(u@, v2@, nn) {
                let x = choose|x: int| 0 <= x < v2@.len() && #[trigger] crate::atts::att_name(u@, v2@[x]) == nn;
                let q = choose|q: int| 0 <= q < n && #[trigger] v2@[x] == v@[s@[q] as int];
                assert(crate::atts::att_name(u@, v@[s@[q] as int]) == nn);
            }
        }
        assert forall|x: usize| 0 <= x < m implies #[trigger] s2@.contains(x) by {
            assert(s2@[x as int] == x);
        }
        assert forall|p: int, q: int| 0 <= p < q < s2@.len() implies lex_le(nm(u@, v2@, #[trigger] s2@[p] as int), nm(u@, v2@, #[trigger] s2@[q] as int)) by {}
    }
    (Names { u, v: v2, s: s2, h: Vec::new() }, Ghost((cost + m + 1) as nat))
}

} // verus!
