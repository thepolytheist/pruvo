//! **The prefixes the tree declares** (decision 0018, step 6: the namespace constraints, NS §5): the
//! name after `xmlns:` of every attribute of every start tag in the tree's events, as spans of one
//! text, so that a sorted table of them (`sortnames`) can give each prefix an index once.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::entdecl::in_list;
#[cfg(verus_only)]
use crate::sortnames::spans_ok;
use pruvo_spec::interp::build::EventX;
#[cfg(verus_only)]
use pruvo_spec::interp::build::evs as evv;
#[cfg(verus_only)]
use pruvo_spec::interp::content::Event as TEvent;
#[cfg(verus_only)]
use pruvo_spec::tree::RawAttribute;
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
proof fn lemma_grow(u1: Seq<u32>, u2: Seq<u32>, sp1: Seq<Att>, sp2: Seq<Att>, n: Seq<u32>)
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

/// **Appends the prefix the name `n` declares** to the table: its characters after `xmlns:` to the
/// text, and their span. Two steps a character, and two.
pub fn add_prefix(u: &mut Vec<u32>, sp: &mut Vec<Att>, n: &[u32]) -> (r: Ghost<nat>)
    requires
        xp(n@),
        spans_ok(old(u)@, old(sp)@, 0, old(sp)@.len() as int),
    ensures
        spans_ok(final(u)@, final(sp)@, 0, final(sp)@.len() as int),
        old(u)@.len() <= final(u)@.len(),
        final(u)@.subrange(0, old(u)@.len() as int) == old(u)@,
        final(sp)@ == old(sp)@.push(final(sp)@.last()),
        crate::atts::att_name(final(u)@, final(sp)@.last()) == n@.subrange(6, n@.len() as int),
        r@ <= 2 * n@.len() + 2,
{
    let ghost u0 = u@;
    let st = u.len();
    let mut x: usize = 6;
    while x < n.len()
        invariant
            6 <= x <= n@.len(),
            st == u0.len(),
            u@.len() == st + (x - 6),
            u@.subrange(0, st as int) == u0,
            u@.subrange(st as int, u@.len() as int) == n@.subrange(6, x as int),
        decreases n@.len() - x,
    {
        let ghost ub = u@;
        u.push(n[x]);
        proof {
            assert(u@.subrange(0, st as int) =~= ub.subrange(0, st as int));
            assert(u@.subrange(st as int, u@.len() as int) =~= n@.subrange(6, x + 1));
        }
        x += 1;
    }
    let a = Att { start: st, name_end: u.len(), end: u.len() };
    let ghost sp0 = sp@;
    sp.push(a);
    proof {
        assert(sp@ =~= sp0.push(a));
        assert(sp@.last() == a);
        assert(crate::atts::att_name(u@, a) == u@.subrange(st as int, u@.len() as int));
        assert forall|y: int| 0 <= y < sp@.len() implies (#[trigger] sp@[y]).start <= sp@[y].name_end <= u@.len() by {
            if y < sp0.len() {
                assert(sp@[y] == sp0[y]);
            }
        }
    }
    Ghost((2 * (n.len() - 6) + 2) as nat)
}

/// **The prefixes the events `v` declare**, as the names of the spans `r.1` of the text `r.0`. At
/// most three steps per character of an attribute's name, and per attribute and per event.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn prefix_spans(v: &[EventX]) -> (r: (Vec<u32>, Vec<Att>, Ghost<nat>))
    ensures
        spans_ok(r.0@, r.1@, 0, r.1@.len() as int),
        pt_has(r.0@, r.1@, evv(v@), v@.len() as int),
        r.2@ <= 3 * esz(evv(v@), v@.len() as int) + 1,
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
            cost <= 3 * esz(e, i as int) + 1,
        decreases v@.len() - i,
    {
        let ghost ei = e[i as int];
        proof {
            assert(ei == pruvo_spec::interp::build::ev_view(v@[i as int]));
        }
        let ghost cs = cost;
        if let EventX::Start(_, a) = &v[i] {
            {
                let ghost ra = ei->Start_1;
                proof {
                    assert(ra == pruvo_spec::interp::attrs::attxs(a@));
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
                        ra == pruvo_spec::interp::attrs::attxs(a@),
                        k <= a@.len(),
                        spans_ok(u@, sp@, 0, sp@.len() as int),
                        pt_has(u@, sp@, e, i as int),
                        forall|k2: int|
                            0 <= k2 < k && xp(#[trigger] ra[k2].name) ==> in_list(u@, sp@, ra[k2].name.subrange(6, ra[k2].name.len() as int)),
                        cost <= cs + 3 * asz(ra, k as int),
                    decreases a@.len() - k,
                {
                    let n = &a[k].0;
                    proof {
                        assert(ra[k as int] == pruvo_spec::interp::attrs::attx(a@[k as int]));
                        assert(ra[k as int].name == n@);
                    }
                    if n.len() >= 6 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && n[5] == 0x3A {
                        let ghost u0 = u@;
                        let ghost sp0 = sp@;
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
                            cost = cost + c + 1;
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

} // verus!
