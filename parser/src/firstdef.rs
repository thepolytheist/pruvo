//! The binding definitions of the attribute-list declarations (XML 1.0 (Fifth Edition) §3.3: the
//! first definition of an attribute for an element type binds; decision 0018, step 6c), for part
//! (B) of `OUT-OF-SCOPE-UNREAD-ENTITY`: of the definitions of every declaration, the first for each
//! element type and attribute name, and of those the ones a predicate marks. The declarations are
//! sorted by element type, and each type's definitions by attribute name (`sortnames::sort_atts`);
//! a run of equal names in a sorted order holds every name equal to it (`lemma_run_out`).

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::sortnames::lemma_wsum_le;
use crate::sortnames::{cmp_text, sort_atts};
#[cfg(verus_only)]
use crate::sortnames::{
    lemma_lex_antisym, lemma_lex_refl, lemma_lex_total, lemma_lex_trans, lex_le, nm, sort_bound,
    sorted_perm, spans_ok, wrange, wsum,
};
use vstd::prelude::*;

verus! {

// --- Runs of equal names ---------------------------------------------------------------------------

/// Between two equal names in a sorted order, every name is the same.
pub proof fn lemma_run_mid(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, a: int, b: int, i: int, j: int, m: int)
    requires
        sorted_perm(t, v, s, a, b),
        0 <= i <= m <= j < s.len(),
        nm(t, v, s[i] as int) == nm(t, v, s[j] as int),
    ensures
        nm(t, v, s[m] as int) == nm(t, v, s[i] as int),
{
    if i < m && m < j {
        assert(lex_le(nm(t, v, s[i] as int), nm(t, v, s[m] as int)));
        assert(lex_le(nm(t, v, s[m] as int), nm(t, v, s[j] as int)));
        lemma_lex_antisym(nm(t, v, s[i] as int), nm(t, v, s[m] as int));
    }
}

/// A run of equal names in a sorted order, with different names on both sides, holds every name
/// equal to it.
pub proof fn lemma_run_out(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, a: int, b: int, i: int, j: int, m: int)
    requires
        sorted_perm(t, v, s, a, b),
        0 <= i < j <= s.len(),
        i > 0 ==> nm(t, v, s[i - 1] as int) != nm(t, v, s[i] as int),
        j < s.len() ==> nm(t, v, s[j] as int) != nm(t, v, s[i] as int),
        forall|x: int| i <= x < j ==> nm(t, v, #[trigger] s[x] as int) == nm(t, v, s[i] as int),
        0 <= m < s.len(),
        nm(t, v, s[m] as int) == nm(t, v, s[i] as int),
    ensures
        i <= m < j,
{
    if m < i {
        lemma_run_mid(t, v, s, a, b, m, i, i - 1);
    }
    if m >= j {
        lemma_run_mid(t, v, s, a, b, i, m, j);
    }
}

/// A name before a run in a sorted order comes strictly before it.
pub proof fn lemma_run_before(t: Seq<u32>, v: Seq<Att>, s: Seq<usize>, a: int, b: int, i: int, m: int)
    requires
        sorted_perm(t, v, s, a, b),
        0 <= m < i < s.len(),
        nm(t, v, s[i - 1] as int) != nm(t, v, s[i] as int),
    ensures
        lex_le(nm(t, v, s[m] as int), nm(t, v, s[i] as int)),
        nm(t, v, s[m] as int) != nm(t, v, s[i] as int),
{
    if nm(t, v, s[m] as int) == nm(t, v, s[i] as int) {
        lemma_run_mid(t, v, s, a, b, m, i, i - 1);
    }
}

// --- The first of each name ------------------------------------------------------------------------

/// `(k, q)` comes before `(k2, q2)`.
pub open spec fn before(x: (usize, usize), y: (usize, usize)) -> bool {
    x.0 < y.0 || (x.0 == y.0 && x.1 < y.1)
}

/// Entry `i` of the list `fl` comes first among those with its name, by `org`.
pub open spec fn emin(t: Seq<u32>, fl: Seq<Att>, org: Seq<(usize, usize)>, i: int) -> bool {
    forall|j: int| 0 <= j < fl.len() && j != i && #[trigger] att_name(t, fl[j]) == att_name(t, fl[i]) ==> before(org[i], org[j])
}

/// The names of `w` come strictly in order.
pub open spec fn strict(t: Seq<u32>, w: Seq<Att>) -> bool {
    forall|x: int, y: int| 0 <= x < y < w.len() ==> lex_le(att_name(t, #[trigger] w[x]), att_name(t, #[trigger] w[y])) && att_name(t, w[x])
        != att_name(t, w[y])
}

/// Each name of `atts` is that of an entry of `fl` that comes first among its name and that `mk`
/// marks.
pub open spec fn att_srcs(t: Seq<u32>, fl: Seq<Att>, org: Seq<(usize, usize)>, mk: Seq<bool>, atts: Seq<Att>) -> bool {
    forall|x: int|
        #![trigger atts[x]]
        0 <= x < atts.len() ==> exists|i: int|
            0 <= i < fl.len() && att_name(t, #[trigger] fl[i]) == att_name(t, atts[x]) && emin(t, fl, org, i) && mk[i]
}

/// The names `atts` holds: those of the entries of `fl` that come first among their name and that
/// `mk` marks.
pub open spec fn marked_firsts(t: Seq<u32>, fl: Seq<Att>, org: Seq<(usize, usize)>, mk: Seq<bool>, atts: Seq<Att>) -> bool {
    &&& strict(t, atts)
    &&& att_srcs(t, fl, org, mk, atts)
    &&& forall|i: int|
        #![trigger fl[i]]
        0 <= i < fl.len() && emin(t, fl, org, i) && mk[i] ==> exists|x: int|
            0 <= x < atts.len() && att_name(t, #[trigger] atts[x]) == att_name(t, fl[i])
}

/// The order of `org` is strict and total on distinct entries.
pub proof fn lemma_before_total(x: (usize, usize), y: (usize, usize))
    ensures
        !(before(x, y) && before(y, x)),
        x != y ==> before(x, y) || before(y, x),
{
}

/// The comparison costs of a longer prefix are no smaller.
proof fn lemma_wsum_mono(v: Seq<Att>, s: Seq<usize>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        wsum(v, s.subrange(0, i)) <= wsum(v, s.subrange(0, j)),
    decreases j - i,
{
    if i < j {
        lemma_wsum_mono(v, s, i, j - 1);
        crate::sortnames::lemma_wsum_prefix(v, s, j - 1);
    }
}

/// The run of names equal to `nm(s[r])` from `r`, and the entry of it that comes first by `org`.
/// At most `wsum` of the run plus four per entry, less one.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn run_first(t: &[u32], fl: &[Att], org: &[(usize, usize)], s: &[usize], r: usize) -> (res: (usize, usize, Ghost<nat>))
    requires
        spans_ok(t@, fl@, 0, fl@.len() as int),
        org@.len() == fl@.len(),
        sorted_perm(t@, fl@, s@, 0, fl@.len() as int),
        forall|i: int, j: int| 0 <= i < j < org@.len() ==> #[trigger] org@[i] != #[trigger] org@[j],
        r < s@.len(),
    ensures
        r < res.1 <= s@.len(),
        res.1 < s@.len() ==> nm(t@, fl@, s@[res.1 as int] as int) != nm(t@, fl@, s@[r as int] as int),
        forall|m: int| r <= m < res.1 ==> nm(t@, fl@, #[trigger] s@[m] as int) == nm(t@, fl@, s@[r as int] as int),
        exists|mb: int| r <= mb < res.1 && s@[mb] == res.0,
        forall|m: int| r <= m < res.1 ==> #[trigger] s@[m] == res.0 || before(org@[res.0 as int], org@[s@[m] as int]),
        0 <= res.0 < fl@.len(),
        res.2@ + 1 <= wsum(fl@, s@.subrange(0, res.1 as int)) - wsum(fl@, s@.subrange(0, r as int)) + (if res.1 < s@.len() {
            crate::sortnames::w1(fl@, s@[res.1 as int] as int)
        } else {
            0
        }) + 4 * (res.1 - r) + 4,
{
    let n = s.len();
    let mut best = s[r];
    let mut r2 = r + 1;
    let ghost mut cost: nat = 0;
    proof {
        assert(s@.subrange(0, r + 1) =~= s@.subrange(0, r as int).push(s@[r as int]));
        crate::sortnames::lemma_wsum_prefix(fl@, s@, r as int);
        assert(0 <= s@[r as int] < n);
    }
    loop
        invariant_except_break
            cost + 1 <= wsum(fl@, s@.subrange(0, r2 as int)) - wsum(fl@, s@.subrange(0, r as int)) + 4 * (r2 - r),
        invariant
            n == fl@.len() == s@.len() == org@.len(),
            spans_ok(t@, fl@, 0, n as int),
            sorted_perm(t@, fl@, s@, 0, n as int),
            forall|i: int, j: int| 0 <= i < j < org@.len() ==> #[trigger] org@[i] != #[trigger] org@[j],
            r < r2 <= n,
            forall|m: int| r <= m < r2 ==> nm(t@, fl@, #[trigger] s@[m] as int) == nm(t@, fl@, s@[r as int] as int),
            exists|mb: int| r <= mb < r2 && s@[mb] == best,
            forall|m: int| r <= m < r2 ==> #[trigger] s@[m] == best || before(org@[best as int], org@[s@[m] as int]),
            0 <= best < n,
        ensures
            r2 < n ==> nm(t@, fl@, s@[r2 as int] as int) != nm(t@, fl@, s@[r as int] as int),
            cost + 1 <= wsum(fl@, s@.subrange(0, r2 as int)) - wsum(fl@, s@.subrange(0, r as int)) + (if r2 < n {
                crate::sortnames::w1(fl@, s@[r2 as int] as int)
            } else {
                0
            }) + 4 * (r2 - r) + 4,
        decreases n - r2,
    {
        if r2 == n {
            break;
        }
        let a = s[r];
        let b = s[r2];
        proof {
            assert(0 <= b < n && 0 <= a < n);
            assert(fl@[a as int].start <= fl@[a as int].name_end <= t@.len());
            assert(fl@[b as int].start <= fl@[b as int].name_end <= t@.len());
        }
        let (_le, eq, Ghost(cc)) = cmp_text(t, fl[a].start, fl[a].name_end, fl[b].start, fl[b].name_end);
        proof {
            assert(s@.subrange(0, r2 + 1) =~= s@.subrange(0, r2 as int).push(s@[r2 as int]));
            crate::sortnames::lemma_wsum_prefix(fl@, s@, r2 as int);
            assert(crate::sortnames::w1(fl@, b as int) == fl@[b as int].name_end - fl@[b as int].start + 2);
            cost = cost + cc + 2;
            assert(nm(t@, fl@, a as int) == t@.subrange(fl@[a as int].start as int, fl@[a as int].name_end as int));
            assert(nm(t@, fl@, b as int) == t@.subrange(fl@[b as int].start as int, fl@[b as int].name_end as int));
        }
        if !eq {
            break;
        }
        let ob = org[b];
        let oc = org[best];
        proof {
            let mb = choose|mb: int| r <= mb < r2 && s@[mb] == best;
            assert(s@[mb] != s@[r2 as int]);
            if (best as int) < (b as int) {
                assert(org@[best as int] != org@[b as int]);
            } else {
                assert(org@[b as int] != org@[best as int]);
            }
        }
        if ob.0 < oc.0 || (ob.0 == oc.0 && ob.1 < oc.1) {
            proof {
                assert forall|m: int| r <= m < r2 + 1 implies #[trigger] s@[m] == b || before(org@[b as int], org@[s@[m] as int]) by {
                    if m < r2 && s@[m] != best {
                        assert(before(org@[best as int], org@[s@[m] as int]));
                    }
                }
            }
            best = b;
        }
        r2 += 1;
    }
    (best, r2, Ghost(cost))
}

/// The run's first entry is the one entry of the run that comes first among its name.
proof fn lemma_run_emin(t: Seq<u32>, fl: Seq<Att>, org: Seq<(usize, usize)>, s: Seq<usize>, r: int, r2: int, best: int)
    requires
        sorted_perm(t, fl, s, 0, fl.len() as int),
        fl.len() <= usize::MAX,
        org.len() == fl.len(),
        forall|i: int, j: int| 0 <= i < j < org.len() ==> #[trigger] org[i] != #[trigger] org[j],
        0 <= r < r2 <= s.len(),
        forall|m: int| r <= m < r2 ==> nm(t, fl, #[trigger] s[m] as int) == nm(t, fl, s[r] as int),
        forall|m: int| 0 <= m < s.len() && nm(t, fl, s[m] as int) == nm(t, fl, s[r] as int) ==> r <= m < r2,
        exists|mb: int| r <= mb < r2 && s[mb] == best,
        forall|m: int| r <= m < r2 ==> #[trigger] s[m] == best || before(org[best], org[s[m] as int]),
    ensures
        emin(t, fl, org, best),
        forall|m: int| r <= m < r2 && #[trigger] s[m] != best ==> !emin(t, fl, org, s[m] as int),
        att_name(t, fl[best]) == nm(t, fl, s[r] as int),
{
    let mb = choose|mb: int| r <= mb < r2 && s[mb] == best;
    assert(nm(t, fl, s[mb] as int) == nm(t, fl, s[r] as int));
    assert(att_name(t, fl[best]) == nm(t, fl, s[mb] as int));
    assert forall|j: int| 0 <= j < fl.len() && j != best && #[trigger] att_name(t, fl[j]) == att_name(t, fl[best]) implies before(org[best], org[j]) by {
        assert(s.contains(j as usize));
        let m = choose|m: int| 0 <= m < s.len() && s[m] == j as usize;
        assert(s[m] as int == j);
        assert(nm(t, fl, s[m] as int) == att_name(t, fl[j]));
        assert(nm(t, fl, s[m] as int) == nm(t, fl, s[r] as int));
        assert(r <= m < r2);
        assert(s[m] != best);
    }
    assert forall|m: int| r <= m < r2 && #[trigger] s[m] != best implies !emin(t, fl, org, s[m] as int) by {
        let j = s[m] as int;
        assert(before(org[best], org[j]));
        assert(att_name(t, fl[best]) == att_name(t, fl[j]));
        if emin(t, fl, org, j) {
            assert(before(org[j], org[best]));
        }
    }
}

/// **The entries of `fl` that come first among their name, by `org`, and that `mk` marks**, as
/// their names, in order: sort `fl` by name, then read each run of equal names for its first
/// entry. At most the sort and `wrange(fl) + 4 * |fl| + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn group_firsts(t: &[u32], fl: &[Att], org: &[(usize, usize)], mk: &[bool]) -> (r: (Vec<Att>, Ghost<nat>))
    requires
        spans_ok(t@, fl@, 0, fl@.len() as int),
        org@.len() == fl@.len(),
        mk@.len() == fl@.len(),
        forall|i: int, j: int| 0 <= i < j < org@.len() ==> #[trigger] org@[i] != #[trigger] org@[j],
    ensures
        marked_firsts(t@, fl@, org@, mk@, r.0@),
        r.0@.len() <= fl@.len(),
        spans_ok(t@, r.0@, 0, r.0@.len() as int),
        r.1@ <= sort_bound(wrange(fl@, 0, fl@.len() as int), fl@.len() as nat) + 2 * wrange(fl@, 0, fl@.len() as int) + 8 * fl@.len() + 2,
{
    let n = fl.len();
    let mut atts: Vec<Att> = Vec::new();
    if n == 0 {
        proof {
            assert(marked_firsts(t@, fl@, org@, mk@, atts@));
        }
        return (atts, Ghost(1));
    }
    let (s, Ghost(c0)) = sort_atts(t, fl, 0, n);
    proof {
        lemma_wsum_le(fl@, s@, 0, n as int);
    }
    let ghost mut cost: nat = c0;
    let mut r: usize = 0;
    while r < n
        invariant
            n == fl@.len() == s@.len() == org@.len() == mk@.len(),
            n > 0,
            spans_ok(t@, fl@, 0, n as int),
            sorted_perm(t@, fl@, s@, 0, n as int),
            forall|i: int, j: int| 0 <= i < j < org@.len() ==> #[trigger] org@[i] != #[trigger] org@[j],
            r <= n,
            0 < r < n ==> nm(t@, fl@, s@[r - 1] as int) != nm(t@, fl@, s@[r as int] as int),
            atts@.len() <= r,
            spans_ok(t@, atts@, 0, atts@.len() as int),
            strict(t@, atts@),
            forall|x: int|
                #![trigger atts@[x]]
                0 <= x < atts@.len() ==> exists|m: int| 0 <= m < r && att_name(t@, atts@[x]) == nm(t@, fl@, #[trigger] s@[m] as int),
            att_srcs(t@, fl@, org@, mk@, atts@),
            forall|m: int|
                #![trigger s@[m]]
                0 <= m < r && emin(t@, fl@, org@, s@[m] as int) && mk@[s@[m] as int] ==> exists|x: int|
                    0 <= x < atts@.len() && att_name(t@, #[trigger] atts@[x]) == nm(t@, fl@, s@[m] as int),
            cost <= c0 + 2 * wsum(fl@, s@.subrange(0, r as int)) + (if r < n {
                crate::sortnames::w1(fl@, s@[r as int] as int)
            } else {
                0
            }) + 8 * r,
        decreases n - r,
    {
        let (best, r2, Ghost(cr)) = run_first(t, fl, org, s.as_slice(), r);
        proof {
            assert(s@.subrange(0, r + 1) =~= s@.subrange(0, r as int).push(s@[r as int]));
            crate::sortnames::lemma_wsum_prefix(fl@, s@, r as int);
            lemma_wsum_mono(fl@, s@, r + 1, r2 as int);
            cost = cost + cr + 1;
            // Every entry with the run's name is in the run.
            assert forall|m: int| 0 <= m < n && nm(t@, fl@, s@[m] as int) == nm(t@, fl@, s@[r as int] as int) implies r <= m < r2 by {
                lemma_run_out(t@, fl@, s@, 0, n as int, r as int, r2 as int, m);
            }
            lemma_run_emin(t@, fl@, org@, s@, r as int, r2 as int, best as int);
        }
        let ghost a_old = atts@;
        if mk[best] {
            let ghost a0 = atts@;
            atts.push(fl[best]);
            proof {
                let nb = nm(t@, fl@, s@[r as int] as int);
                assert(att_name(t@, fl@[best as int]) == nb);
                assert forall|x: int| 0 <= x < a0.len() implies lex_le(att_name(t@, a0[x]), nb) && att_name(t@, a0[x]) != nb by {
                    let m = choose|m: int| 0 <= m < r && att_name(t@, a0[x]) == nm(t@, fl@, #[trigger] s@[m] as int);
                    lemma_run_before(t@, fl@, s@, 0, n as int, r as int, m);
                }
                assert(strict(t@, atts@)) by {
                    assert forall|x: int, y: int| 0 <= x < y < atts@.len() implies lex_le(att_name(t@, #[trigger] atts@[x]), att_name(t@, #[trigger] atts@[y]))
                        && att_name(t@, atts@[x]) != att_name(t@, atts@[y]) by {
                        if y < a0.len() {
                            assert(atts@[x] == a0[x] && atts@[y] == a0[y]);
                        } else {
                            assert(atts@[x] == a0[x]);
                        }
                    }
                }
            }
        }
        proof {
            let nb = nm(t@, fl@, s@[r as int] as int);
            assert forall|x: int| #![trigger atts@[x]] 0 <= x < atts@.len() implies exists|m: int| 0 <= m < r2 && att_name(t@, atts@[x]) == nm(t@, fl@, #[trigger] s@[m] as int) by {
                if x < a_old.len() {
                    assert(atts@[x] == a_old[x]);
                    let m = choose|m: int| 0 <= m < r && att_name(t@, a_old[x]) == nm(t@, fl@, #[trigger] s@[m] as int);
                } else {
                    assert(att_name(t@, atts@[x]) == nm(t@, fl@, s@[r as int] as int));
                }
            }
            assert(att_srcs(t@, fl@, org@, mk@, a_old));
            assert forall|x: int| #![trigger atts@[x]] 0 <= x < atts@.len() implies exists|i: int|
                0 <= i < fl@.len() && att_name(t@, #[trigger] fl@[i]) == att_name(t@, atts@[x]) && emin(t@, fl@, org@, i) && mk@[i] by {
                if x < a_old.len() {
                    assert(atts@[x] == a_old[x]);
                } else {
                    assert(atts@[x] == fl@[best as int]);
                }
            }
            assert forall|m: int| #![trigger s@[m]] 0 <= m < r2 && emin(t@, fl@, org@, s@[m] as int) && mk@[s@[m] as int] implies exists|x: int|
                0 <= x < atts@.len() && att_name(t@, #[trigger] atts@[x]) == nm(t@, fl@, s@[m] as int) by {
                if m >= r {
                    assert(s@[m] == best);
                    assert(att_name(t@, atts@[atts@.len() - 1]) == nm(t@, fl@, s@[m] as int));
                } else {
                    let x = choose|x: int| 0 <= x < a_old.len() && att_name(t@, #[trigger] a_old[x]) == nm(t@, fl@, s@[m] as int);
                    assert(atts@[x] == a_old[x]);
                }
            }
        }
        r = r2;
    }
    proof {
        assert forall|i: int| #![trigger fl@[i]] 0 <= i < fl@.len() && emin(t@, fl@, org@, i) && mk@[i] implies exists|x: int|
            0 <= x < atts@.len() && att_name(t@, #[trigger] atts@[x]) == att_name(t@, fl@[i]) by {
            assert(s@.contains(i as usize));
            let m = choose|m: int| 0 <= m < s@.len() && s@[m] == i as usize;
            assert(s@[m] as int == i);
            assert(0 <= m < r && emin(t@, fl@, org@, s@[m] as int) && mk@[s@[m] as int]);
            let x = choose|x: int| 0 <= x < atts@.len() && att_name(t@, #[trigger] atts@[x]) == nm(t@, fl@, s@[m] as int);
            assert(att_name(t@, atts@[x]) == att_name(t@, fl@[i]));
        }
        assert(s@.subrange(0, n as int) =~= s@);
        assert(strict(t@, atts@));
    }
    (atts, Ghost(cost + 1))
}

} // verus!
