//! **NSC Attributes Unique at one start tag** (NS §6.3): each attribute that is not a namespace
//! declaration and has an expanded name gets a key, one character for its namespace name (its index
//! in the table of namespace names, or none) followed by its local part. Two attributes have the
//! same expanded name exactly when their keys are equal, so sorting the keys (`sortnames`) decides
//! the constraint in `a log a` for `a` attributes.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::{att_name, names_distinct};
use crate::badnames::Names;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::nsenv::*;
#[cfg(verus_only)]
use crate::nsptab::{dn, strict};
#[cfg(verus_only)]
use crate::nstag::{atts_ok, tab_ok, uids_ok};
#[cfg(verus_only)]
use crate::sortnames::{clog, nm, spans_ok};
use pruvo_spec::interp::attrs::AttX;
#[cfg(verus_only)]
use pruvo_spec::interp::attrs::attxs;
use pruvo_spec::namespaces::Binding;
#[cfg(verus_only)]
use pruvo_spec::namespaces::{
    att_expanded, lookup, ns_decl, nsc_attributes_unique_at, qname_parts,
};
#[cfg(verus_only)]
use pruvo_spec::tree::RawAttribute;
use vstd::prelude::*;

verus! {

/// The most namespace names the keys can tell apart.
pub const UMAX: usize = 0x1000_0000;

/// The index of the namespace name `uri` in the table `(uu, uv)`.
pub open spec fn uidof(uu: Seq<u32>, uv: Seq<Att>, uri: Seq<u32>) -> int {
    choose|y: int| 0 <= y < uv.len() && nm(uu, uv, y) == uri
}

/// The key character of a namespace name: one for none, and one per name in the table.
pub open spec fn marker(uu: Seq<u32>, uv: Seq<Att>, ns: Option<Seq<u32>>) -> u32 {
    match ns {
        None => 0x110000u32,
        Some(uri) => (0x110001 + uidof(uu, uv, uri)) as u32,
    }
}

/// The key of the expanded name `x`.
pub open spec fn mk(uu: Seq<u32>, uv: Seq<Att>, x: (Option<Seq<u32>>, Seq<u32>)) -> Seq<u32> {
    seq![marker(uu, uv, x.0)] + x.1
}

/// The namespace name `ns`, if any, is in the table.
pub open spec fn ns_in(uu: Seq<u32>, uv: Seq<Att>, ns: Option<Seq<u32>>) -> bool {
    ns matches Some(uri) ==> in_list(uu, uv, uri)
}

/// An attribute has one expanded name, if any.
pub proof fn lemma_expanded_unique(env: Seq<Binding>, q: Seq<u32>, x1: (Option<Seq<u32>>, Seq<u32>), x2: (Option<Seq<u32>>, Seq<u32>))
    requires
        att_expanded(env, q, x1),
        att_expanded(env, q, x2),
    ensures
        x1 == x2,
{
    let (p1, l1) = choose|p: Option<Seq<u32>>, l: Seq<u32>|
        #[trigger] qname_parts(q, p, l) && match p {
            Some(p) => lookup(env, Some(p)) is Some && x1 == (lookup(env, Some(p)), l),
            None => x1 == (None::<Seq<u32>>, l),
        };
    let (p2, l2) = choose|p: Option<Seq<u32>>, l: Seq<u32>|
        #[trigger] qname_parts(q, p, l) && match p {
            Some(p) => lookup(env, Some(p)) is Some && x2 == (lookup(env, Some(p)), l),
            None => x2 == (None::<Seq<u32>>, l),
        };
    pruvo_spec::interp::namespaces::lemma_qname_parts_unique(q, p1, l1, p2, l2);
}

/// Equal keys are equal expanded names, for namespace names in a table of distinct names.
pub proof fn lemma_mk_inj(uu: Seq<u32>, uv: Seq<Att>, x1: (Option<Seq<u32>>, Seq<u32>), x2: (Option<Seq<u32>>, Seq<u32>))
    requires
        strict(uu, uv),
        uv.len() < UMAX,
        ns_in(uu, uv, x1.0),
        ns_in(uu, uv, x2.0),
        mk(uu, uv, x1) == mk(uu, uv, x2),
    ensures
        x1 == x2,
{
    let k1 = mk(uu, uv, x1);
    let k2 = mk(uu, uv, x2);
    assert(k1[0] == k2[0]);
    assert(x1.1 =~= k1.subrange(1, k1.len() as int));
    assert(x2.1 =~= k2.subrange(1, k2.len() as int));
    match (x1.0, x2.0) {
        (Some(a), Some(b)) => {
            let ya = choose|y: int| 0 <= y < uv.len() && #[trigger] att_name(uu, uv[y]) == a;
            let yb = choose|y: int| 0 <= y < uv.len() && #[trigger] att_name(uu, uv[y]) == b;
            assert(nm(uu, uv, ya) == a);
            assert(nm(uu, uv, yb) == b);
            let ia = uidof(uu, uv, a);
            let ib = uidof(uu, uv, b);
            assert(0 <= ia < uv.len() && nm(uu, uv, ia) == a);
            assert(0 <= ib < uv.len() && nm(uu, uv, ib) == b);
            assert(ia == ib);
        },
        (Some(a), None) => {
            let ya = choose|y: int| 0 <= y < uv.len() && #[trigger] att_name(uu, uv[y]) == a;
            assert(nm(uu, uv, ya) == a);
            assert(0 <= uidof(uu, uv, a) < uv.len());
        },
        (None, Some(b)) => {
            let yb = choose|y: int| 0 <= y < uv.len() && #[trigger] att_name(uu, uv[y]) == b;
            assert(nm(uu, uv, yb) == b);
            assert(0 <= uidof(uu, uv, b) < uv.len());
        },
        (None, None) => {},
    }
}

/// The keys `(kt, ks)` of the attributes `a[..k]` in scope `env`, the `p`-th from attribute
/// `idx[p]`: in order, of attributes that declare nothing, each the key of its attribute's expanded
/// name, and one for each such attribute that has an expanded name.
pub open spec fn keys_ok(
    uu: Seq<u32>,
    uv: Seq<Att>,
    env: Seq<Binding>,
    a: Seq<RawAttribute>,
    kt: Seq<u32>,
    ks: Seq<Att>,
    idx: Seq<int>,
    k: int,
) -> bool {
    &&& spans_ok(kt, ks, 0, ks.len() as int)
    &&& idx.len() == ks.len()
    &&& forall|p: int, q: int| 0 <= p < q < idx.len() ==> #[trigger] idx[p] < #[trigger] idx[q]
    &&& forall|p: int|
        0 <= p < idx.len() ==> 0 <= #[trigger] idx[p] < k && ns_decl(a[idx[p]].name) is None && exists|x: (Option<Seq<u32>>, Seq<u32>)|
            #[trigger] att_expanded(env, a[idx[p]].name, x) && ns_in(uu, uv, x.0) && att_name(kt, ks[p]) == mk(uu, uv, x)
    &&& forall|i: int|
        0 <= i < k && ns_decl(#[trigger] a[i].name) is None && (exists|x: (Option<Seq<u32>>, Seq<u32>)| att_expanded(env, a[i].name, x))
            ==> exists|p: int| 0 <= p < idx.len() && idx[p] == i
}

/// **Distinct keys are unique expanded names.**
pub proof fn lemma_keys_unique(
    uu: Seq<u32>,
    uv: Seq<Att>,
    env: Seq<Binding>,
    n: Seq<u32>,
    a: Seq<RawAttribute>,
    kt: Seq<u32>,
    ks: Seq<Att>,
    idx: Seq<int>,
)
    requires
        strict(uu, uv),
        uv.len() < UMAX,
        keys_ok(uu, uv, env, a, kt, ks, idx, a.len() as int),
    ensures
        names_distinct(kt, ks, 0, ks.len() as int) == nsc_attributes_unique_at(env, n, a),
{
    if names_distinct(kt, ks, 0, ks.len() as int) {
        assert forall|i: int, j: int, x: (Option<Seq<u32>>, Seq<u32>)|
            0 <= i < j < a.len() && ns_decl(a[i].name) is None && ns_decl(a[j].name) is None && #[trigger] att_expanded(
                env,
                a[i].name,
                x,
            ) implies !#[trigger] att_expanded(env, a[j].name, x) by {
            if att_expanded(env, a[j].name, x) {
                let p = choose|p: int| 0 <= p < idx.len() && idx[p] == i;
                let q = choose|q: int| 0 <= q < idx.len() && idx[q] == j;
                let xp = choose|x2: (Option<Seq<u32>>, Seq<u32>)|
                    #[trigger] att_expanded(env, a[idx[p]].name, x2) && ns_in(uu, uv, x2.0) && att_name(kt, ks[p]) == mk(uu, uv, x2);
                let xq = choose|x2: (Option<Seq<u32>>, Seq<u32>)|
                    #[trigger] att_expanded(env, a[idx[q]].name, x2) && ns_in(uu, uv, x2.0) && att_name(kt, ks[q]) == mk(uu, uv, x2);
                lemma_expanded_unique(env, a[i].name, x, xp);
                lemma_expanded_unique(env, a[j].name, x, xq);
                if p < q {
                    assert(att_name(kt, ks[p]) != att_name(kt, ks[q]));
                } else {
                    assert(q != p);
                    assert(att_name(kt, ks[q]) != att_name(kt, ks[p]));
                }
            }
        }
    } else {
        let (p, q) = choose|p: int, q: int| 0 <= p < q < ks.len() && att_name(kt, #[trigger] ks[p]) == att_name(kt, #[trigger] ks[q]);
        let i = idx[p];
        let j = idx[q];
        let xp = choose|x2: (Option<Seq<u32>>, Seq<u32>)|
            #[trigger] att_expanded(env, a[idx[p]].name, x2) && ns_in(uu, uv, x2.0) && att_name(kt, ks[p]) == mk(uu, uv, x2);
        let xq = choose|x2: (Option<Seq<u32>>, Seq<u32>)|
            #[trigger] att_expanded(env, a[idx[q]].name, x2) && ns_in(uu, uv, x2.0) && att_name(kt, ks[q]) == mk(uu, uv, x2);
        lemma_mk_inj(uu, uv, xp, xq);
        assert(i < j);
        assert(att_expanded(env, a[i].name, xp) && att_expanded(env, a[j].name, xp));
        assert(!nsc_attributes_unique_at(env, n, a));
    }
}

/// **Appends the key `mark` followed by `n[a..]`** to the keys' text, and its span. Two steps a
/// character, and four.
pub fn add_key(kt: &mut Vec<u32>, ks: &mut Vec<Att>, mark: u32, n: &[u32], a: usize) -> (r: Ghost<nat>)
    requires
        a <= n@.len(),
        spans_ok(old(kt)@, old(ks)@, 0, old(ks)@.len() as int),
    ensures
        spans_ok(final(kt)@, final(ks)@, 0, final(ks)@.len() as int),
        final(ks)@ == old(ks)@.push(final(ks)@.last()),
        final(kt)@.len() == old(kt)@.len() + 1 + (n@.len() - a),
        final(kt)@.subrange(0, old(kt)@.len() as int) == old(kt)@,
        att_name(final(kt)@, final(ks)@.last()) == seq![mark] + n@.subrange(a as int, n@.len() as int),
        r@ <= 2 * (n@.len() - a) + 4,
{
    let ghost k0 = kt@;
    let st = kt.len();
    kt.push(mark);
    let mut x: usize = a;
    while x < n.len()
        invariant
            a <= x <= n@.len(),
            st == k0.len(),
            kt@.len() == st + 1 + (x - a),
            kt@.subrange(0, st as int) == k0,
            kt@.subrange(st as int, kt@.len() as int) == seq![mark] + n@.subrange(a as int, x as int),
        decreases n@.len() - x,
    {
        let ghost kb = kt@;
        kt.push(n[x]);
        proof {
            assert(kb.subrange(st as int, kb.len() as int) == seq![mark] + n@.subrange(a as int, x as int));
        }
        proof {
            assert(kt@.subrange(0, st as int) =~= kb.subrange(0, st as int));
            assert(kt@ =~= kb.push(n@[x as int]));
            assert(kt@.subrange(st as int, kt@.len() as int) =~= kb.subrange(st as int, kb.len() as int).push(n@[x as int]));
            assert(n@.subrange(a as int, x + 1) =~= n@.subrange(a as int, x as int).push(n@[x as int]));
            assert(kt@.subrange(st as int, kt@.len() as int) =~= seq![mark] + n@.subrange(a as int, x + 1));
        }
        x += 1;
    }
    let s = Att { start: st, name_end: kt.len(), end: kt.len() };
    let ghost ks0 = ks@;
    ks.push(s);
    proof {
        assert(ks@ =~= ks0.push(s));
        assert forall|y: int| 0 <= y < ks@.len() implies (#[trigger] ks@[y]).start <= ks@[y].name_end <= kt@.len() by {
            if y < ks0.len() {
                assert(ks@[y] == ks0[y]);
            }
        }
    }
    Ghost((2 * (n.len() - a) + 4) as nat)
}

/// Growing the text and adding spans keeps the earlier spans' names.
proof fn lemma_keys_grow(k1: Seq<u32>, k2: Seq<u32>, s1: Seq<Att>, s2: Seq<Att>, p: int)
    requires
        spans_ok(k1, s1, 0, s1.len() as int),
        k1.len() <= k2.len(),
        k2.subrange(0, k1.len() as int) == k1,
        s1.len() <= s2.len(),
        s2.subrange(0, s1.len() as int) == s1,
        0 <= p < s1.len(),
    ensures
        att_name(k2, s2[p]) == att_name(k1, s1[p]),
{
    assert(s2[p] == s2.subrange(0, s1.len() as int)[p]);
    assert(att_name(k2, s2[p]) =~= att_name(k1, s1[p])) by {
        assert forall|q: int| 0 <= q < att_name(k1, s1[p]).len() implies #[trigger] att_name(k2, s2[p])[q] == att_name(k1, s1[p])[q] by {
            assert(k2.subrange(0, k1.len() as int)[s1[p].start + q] == k2[s1[p].start + q]);
        }
    }
}

/// How long the keys of the attributes `a[..k]` may be, in all: each attribute's name and one.
pub open spec fn ksz(a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        ksz(a, k - 1) + a[k - 1].name.len() + 1
    }
}

/// The comparison costs of a prefix of the spans are what they were.
pub proof fn lemma_wrange_prefix(s1: Seq<Att>, s2: Seq<Att>, k: int)
    requires
        0 <= k <= s1.len(),
        k <= s2.len(),
        s2.subrange(0, k) == s1.subrange(0, k),
    ensures
        crate::sortnames::wrange(s2, 0, k) == crate::sortnames::wrange(s1, 0, k),
    decreases k,
{
    if k > 0 {
        assert(s2[k - 1] == s2.subrange(0, k)[k - 1]);
        assert(s1[k - 1] == s1.subrange(0, k)[k - 1]);
        assert(s2.subrange(0, k - 1) == s2.subrange(0, k).subrange(0, k - 1));
        assert(s1.subrange(0, k - 1) == s1.subrange(0, k).subrange(0, k - 1));
        lemma_wrange_prefix(s1, s2, k - 1);
    }
}

/// What the keys of the attributes `a[..k]` may cost, `m` prefixes in their table: per attribute,
/// the test of its name, its colon, a search, and its key.
pub open spec fn key_cost(m: nat, a: Seq<RawAttribute>, k: int) -> nat
    decreases k,
{
    if k <= 0 {
        0
    } else {
        key_cost(m, a, k - 1) + (clog(m) + 1) * (a[k - 1].name.len() + 4) + 4 * a[k - 1].name.len() + 12
    }
}

/// **The keys of the attributes `atts`** in the scope `(env, cur)`, whose bindings stand for `e`.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
// `ut` is read only by the proof, which normal builds erase.
#[allow(unused_variables)]
pub fn att_keys(tb: &Names, ut: &Names, env: &[Bx], cur: &[usize], atts: &[AttX], Ghost(e): Ghost<Seq<Binding>>) -> (r: (
    Vec<u32>,
    Vec<Att>,
    Ghost<Seq<int>>,
    Ghost<nat>,
))
    requires
        tab_ok(tb),
        tab_ok(ut),
        ut.v@.len() < UMAX,
        env_ok(env@, cur@, tb.v@.len()),
        uids_ok(ut, env@),
        e == envv(tb.u@, tb.v@, env@),
        atts_ok(tb, attxs(atts@)),
    ensures
        keys_ok(ut.u@, ut.v@, e, attxs(atts@), r.0@, r.1@, r.2@, atts@.len() as int),
        crate::sortnames::wrange(r.1@, 0, r.1@.len() as int) == r.0@.len() + 2 * r.1@.len(),
        r.0@.len() <= ksz(attxs(atts@), atts@.len() as int),
        r.1@.len() <= atts@.len(),
        r.3@ <= key_cost(tb.v@.len() as nat, attxs(atts@), atts@.len() as int) + 1,
{
    let ghost a = attxs(atts@);
    let ghost u = tb.u@;
    let ghost v = tb.v@;
    let ghost m = v.len() as nat;
    let ghost uu = ut.u@;
    let ghost uv = ut.v@;
    let mut kt: Vec<u32> = Vec::new();
    let mut ks: Vec<Att> = Vec::new();
    let ghost mut idx: Seq<int> = Seq::empty();
    let ghost mut cost: nat = 1;
    let mut k: usize = 0;
    proof {
        assert(env@.subrange(0, env@.len() as int) =~= env@);
        lemma_lookup(u, v, env@, env@.len() as int);
    }
    while k < atts.len()
        invariant
            a == attxs(atts@),
            a.len() == atts@.len(),
            u == tb.u@,
            v == tb.v@,
            m == v.len(),
            uu == ut.u@,
            uv == ut.v@,
            tab_ok(tb),
            tab_ok(ut),
            uv.len() < UMAX,
            env_ok(env@, cur@, m),
            uids_ok(ut, env@),
            e == envv(u, v, env@),
            atts_ok(tb, a),
            k <= atts@.len(),
            keys_ok(uu, uv, e, a, kt@, ks@, idx, k as int),
            crate::sortnames::wrange(ks@, 0, ks@.len() as int) == kt@.len() + 2 * ks@.len(),
            kt@.len() <= ksz(a, k as int),
            ks@.len() <= k,
            cost <= key_cost(m, a, k as int) + 1,
            forall|id: usize|
                id < v.len() ==> #[trigger] lookup(e, Some(nm(u, v, id as int))) == if last_of(env@, id, env@.len() as int) >= 0 {
                    Some(env@[last_of(env@, id, env@.len() as int)].uri@)
                } else {
                    None
                },
            forall|p: Seq<u32>| !in_list(u, v, p) ==> #[trigger] lookup(e, Some(p)) is None,
        decreases atts@.len() - k,
    {
        let n = &atts[k].0;
        let ghost q = n@;
        let ghost kt0 = kt@;
        let ghost ks0 = ks@;
        let ghost idx0 = idx;
        proof {
            assert(a[k as int] == pruvo_spec::interp::attrs::attx(atts@[k as int]));
            assert(a[k as int].name == q);
            assert(pruvo_spec::namespaces::ns_p_qname()(q));
            crate::nsq::lemma_ns_decl(q);
            reveal_strlit("xmlns");
            assert(key_cost(m, a, k + 1) == key_cost(m, a, k as int) + (clog(m) + 1) * (q.len() + 4) + 4 * q.len() + 12);
        }
        let is_decl = n.len() >= 5 && n[0] == 0x78 && n[1] == 0x6D && n[2] == 0x6C && n[3] == 0x6E && n[4] == 0x73 && (n.len() == 5
            || n[5] == 0x3A);
        proof {
            assert(is_decl == (q == pruvo_spec::grammar::str("xmlns") || crate::nsptab::xp(q))) by {
                if n@.len() == 5 && is_decl {
                    assert(q =~= pruvo_spec::grammar::str("xmlns"));
                }
            }
            assert(is_decl == (ns_decl(q) is Some));
        }
        if !is_decl {
            let (c, Ghost(c0)) = crate::nsname::colon_from(n.as_slice(), 0, n.len());
            proof {
                assert(crate::nsq::first_colon_at(q, c as int));
                crate::nsq::lemma_split(q, c as int);
            }
            if c == n.len() {
                let Ghost(c1) = add_key(&mut kt, &mut ks, 0x110000, n.as_slice(), 0);
                proof {
                    let x = (None::<Seq<u32>>, q);
                    assert(qname_parts(q, None, q));
                    assert(att_expanded(e, q, x));
                    assert(q.subrange(0, q.len() as int) =~= q);
                    assert(att_name(kt@, ks@.last()) == mk(uu, uv, x));
                    idx = idx0.push(k as int);
                    cost = cost + c0 + c1 + 2;
                }
            } else {
                let (fp, Ghost(c2)) = crate::entdecl::find_pos(tb.u.as_slice(), tb.v.as_slice(), tb.s.as_slice(), n.as_slice(), 0, c);
                let ghost pf = q.subrange(0, c as int);
                let ghost l = q.subrange(c + 1, q.len() as int);
                proof {
                    assert(qname_parts(q, Some(pf), l));
                    assert(c2 <= (clog(m) + 1) * (q.len() + 4) + 1) by (nonlinear_arith)
                        requires
                            c2 <= (clog(m) + 1) * (c - 0 + 4) + 1,
                            c <= q.len(),
                    ;
                    assert forall|x: (Option<Seq<u32>>, Seq<u32>)| #[trigger] att_expanded(e, q, x) implies lookup(e, Some(pf)) is Some
                        && x == (lookup(e, Some(pf)), l) by {
                        let (p2, l2) = choose|p2: Option<Seq<u32>>, l2: Seq<u32>|
                            #[trigger] qname_parts(q, p2, l2) && match p2 {
                                Some(p3) => lookup(e, Some(p3)) is Some && x == (lookup(e, Some(p3)), l2),
                                None => x == (None::<Seq<u32>>, l2),
                            };
                        pruvo_spec::interp::namespaces::lemma_qname_parts_unique(q, p2, l2, Some(pf), l);
                    }
                }
                let mut added = false;
                if let Some(id) = fp {
                    {
                        let at_ = cur[id];
                        proof {
                            assert(nm(u, v, id as int) == pf);
                            assert(cur@[id as int] == at(last_of(env@, id, env@.len() as int)));
                            lemma_last_of(env@, id, env@.len() as int);
                        }
                        if at_ != NONE {
                            let b = &env[at_];
                            proof {
                                assert(uids_ok(ut, env@));
                                assert(b.uid < uv.len());
                            }
                            let mark = (0x110001 + b.uid) as u32;
                            let Ghost(c1) = add_key(&mut kt, &mut ks, mark, n.as_slice(), c + 1);
                            proof {
                                let x = (Some(b.uri@), l);
                                assert(lookup(e, Some(pf)) == Some(b.uri@));
                                assert(att_expanded(e, q, x));
                                assert(nm(uu, uv, b.uid as int) == b.uri@);
                                assert(in_list(uu, uv, b.uri@)) by {
                                    assert(att_name(uu, uv[b.uid as int]) == b.uri@);
                                }
                                let y = uidof(uu, uv, b.uri@);
                                assert(0 <= y < uv.len() && nm(uu, uv, y) == b.uri@);
                                if y != b.uid as int {
                                    assert(strict(uu, uv));
                                    if y < b.uid as int {
                                        assert(nm(uu, uv, y) != nm(uu, uv, b.uid as int));
                                    } else {
                                        assert(nm(uu, uv, b.uid as int) != nm(uu, uv, y));
                                    }
                                }
                                assert(att_name(kt@, ks@.last()) == mk(uu, uv, x));
                                idx = idx0.push(k as int);
                                cost = cost + c0 + c1 + c2 + 2;
                            }
                            added = true;
                        } else {
                            proof {
                                assert(lookup(e, Some(pf)) is None);
                            }
                        }
                    }
                } else {
                    proof {
                        assert(!in_list(u, v, pf));
                        assert(lookup(e, Some(pf)) is None);
                    }
                }
                if !added {
                    proof {
                        assert(!exists|x: (Option<Seq<u32>>, Seq<u32>)| att_expanded(e, q, x));
                        cost = cost + c0 + c2 + 2;
                    }
                }
            }
        } else {
            proof {
                cost = cost + 2;
            }
        }
        proof {
            assert(ksz(a, k + 1) == ksz(a, k as int) + q.len() + 1);
            if ks@.len() > ks0.len() {
                assert(ks@.len() == ks0.len() + 1);
                assert(ks@.subrange(0, ks0.len() as int) =~= ks0);
                assert(crate::sortnames::wrange(ks@, 0, ks@.len() as int) == crate::sortnames::wrange(ks@, 0, ks0.len() as int)
                    + crate::sortnames::w1(ks@, ks0.len() as int));
                assert(ks0.subrange(0, ks0.len() as int) =~= ks0);
                lemma_wrange_prefix(ks0, ks@, ks0.len() as int);
                assert(crate::sortnames::w1(ks@, ks0.len() as int) == att_name(kt@, ks@[ks0.len() as int]).len() + 2);
            }
            // The keys so far keep their names, and the new one, if any, is attribute `k`'s.
            assert forall|p: int| 0 <= p < idx0.len() implies att_name(kt@, ks@[p]) == att_name(kt0, ks0[p]) && idx[p] == idx0[p] by {
                if idx.len() > idx0.len() {
                    assert(ks@.subrange(0, ks0.len() as int) =~= ks0);
                    lemma_keys_grow(kt0, kt@, ks0, ks@, p);
                }
            }
            assert(keys_ok(uu, uv, e, a, kt@, ks@, idx, k + 1)) by {
                assert forall|p: int|
                    0 <= p < idx.len() implies 0 <= #[trigger] idx[p] < k + 1 && ns_decl(a[idx[p]].name) is None && exists|
                    x: (Option<Seq<u32>>, Seq<u32>),
                | #[trigger] att_expanded(e, a[idx[p]].name, x) && ns_in(uu, uv, x.0) && att_name(kt@, ks@[p]) == mk(uu, uv, x) by {
                    if p < idx0.len() {
                        let x = choose|x: (Option<Seq<u32>>, Seq<u32>)|
                            #[trigger] att_expanded(e, a[idx0[p]].name, x) && ns_in(uu, uv, x.0) && att_name(kt0, ks0[p]) == mk(uu, uv, x);
                        assert(att_expanded(e, a[idx[p]].name, x));
                    }
                }
                assert forall|i: int|
                    0 <= i < k + 1 && ns_decl(#[trigger] a[i].name) is None && (exists|x: (Option<Seq<u32>>, Seq<u32>)|
                        att_expanded(e, a[i].name, x)) implies exists|p: int| 0 <= p < idx.len() && idx[p] == i by {
                    if i < k {
                        let p = choose|p: int| 0 <= p < idx0.len() && idx0[p] == i;
                        assert(idx[p] == i);
                    } else {
                        assert(idx[idx.len() - 1] == i);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert(a.subrange(0, a.len() as int) =~= a);
    }
    (kt, ks, Ghost(idx), Ghost(cost))
}

} // verus!
