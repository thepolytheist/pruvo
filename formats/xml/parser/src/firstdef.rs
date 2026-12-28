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
        0 <= x < atts.len() ==> exists|i: int| 0 <= i < fl.len() && #[trigger] fl[i] == atts[x] && emin(t, fl, org, i) && mk[i]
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
            // The last iteration, at the end of the slice.
            proof {
                cost = cost + 1;
            }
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
/// entry. At most the sort and `2 * wrange(fl) + 9 * |fl| + 2` steps.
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
        r.1@ <= sort_bound(wrange(fl@, 0, fl@.len() as int), fl@.len() as nat) + 2 * wrange(fl@, 0, fl@.len() as int) + 9 * fl@.len() + 2,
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
            }) + 9 * r,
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
                cost = cost + 1;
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
                0 <= i < fl@.len() && #[trigger] fl@[i] == atts@[x] && emin(t@, fl@, org@, i) && mk@[i] by {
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

// --- Sums over distinct indices -------------------------------------------------------------------

/// The sum of `f` over the indices `s`.
pub open spec fn fsum(f: Seq<nat>, s: Seq<usize>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        fsum(f, s.drop_last()) + f[s.last() as int]
    }
}

/// The sum of `f` over `0..n`.
pub open spec fn frange(f: Seq<nat>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        frange(f, n - 1) + f[n - 1]
    }
}

/// Sums over two lists side by side.
pub proof fn lemma_fsum_append(f: Seq<nat>, s1: Seq<usize>, s2: Seq<usize>)
    ensures
        fsum(f, s1 + s2) == fsum(f, s1) + fsum(f, s2),
    decreases s2.len(),
{
    if s2.len() == 0 {
        assert(s1 + s2 =~= s1);
    } else {
        lemma_fsum_append(f, s1, s2.drop_last());
        assert((s1 + s2).drop_last() =~= s1 + s2.drop_last());
        assert((s1 + s2).last() == s2.last());
    }
}

/// One index out of a sum.
proof fn lemma_fsum_remove(f: Seq<nat>, s: Seq<usize>, p: int)
    requires
        0 <= p < s.len(),
    ensures
        fsum(f, s) == fsum(f, s.subrange(0, p) + s.subrange(p + 1, s.len() as int)) + f[s[p] as int],
{
    let s1 = s.subrange(0, p);
    let s2 = s.subrange(p + 1, s.len() as int);
    assert(s =~= s1 + seq![s[p]] + s2);
    lemma_fsum_append(f, s1 + seq![s[p]], s2);
    lemma_fsum_append(f, s1, seq![s[p]]);
    lemma_fsum_append(f, s1, s2);
    assert(seq![s[p]].drop_last() =~= Seq::<usize>::empty());
    assert(fsum(f, seq![s[p]]) == f[s[p] as int]) by {
        reveal_with_fuel(fsum, 2);
    }
}

/// **A sum over distinct indices below `n` is at most the sum over all of them.**
#[verifier::spinoff_prover]
pub proof fn lemma_fsum_le(f: Seq<nat>, s: Seq<usize>, n: int)
    requires
        n <= f.len(),
        n <= usize::MAX as int,
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < n,
        forall|p: int, q: int| 0 <= p < q < s.len() ==> #[trigger] s[p] != #[trigger] s[q],
    ensures
        fsum(f, s) <= frange(f, n),
    decreases n,
{
    if n <= 0 {
        if s.len() > 0 {
            assert(s[0] < n);
        }
        assert(s.len() == 0);
    } else {
        let top = (n - 1) as usize;
        if exists|p: int| 0 <= p < s.len() && s[p] == top {
            let p = choose|p: int| 0 <= p < s.len() && s[p] == top;
            let r = s.subrange(0, p) + s.subrange(p + 1, s.len() as int);
            lemma_fsum_remove(f, s, p);
            assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k] < n - 1 by {
                if k < p {
                    assert(r[k] == s[k]);
                } else {
                    assert(r[k] == s[k + 1]);
                }
            }
            assert forall|x: int, y: int| 0 <= x < y < r.len() implies #[trigger] r[x] != #[trigger] r[y] by {
                let xs = if x < p { x } else { x + 1 };
                let ys = if y < p { y } else { y + 1 };
                assert(r[x] == s[xs] && r[y] == s[ys]);
            }
            lemma_fsum_le(f, r, n - 1);
        } else {
            assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] < n - 1 by {
                assert(s[k] != top);
            }
            lemma_fsum_le(f, s, n - 1);
        }
    }
}

// --- The declarations of one element type -----------------------------------------------------------

/// The weight of declaration `k`'s definitions: their comparison costs and their number.
pub open spec fn dweight(defs: Seq<Vec<Att>>, k: int) -> nat {
    wrange(defs[k]@, 0, defs[k]@.len() as int) + defs[k]@.len()
}

/// The weights of all the declarations.
pub open spec fn dweights(defs: Seq<Vec<Att>>) -> Seq<nat> {
    Seq::new(defs.len(), |k: int| dweight(defs, k))
}

/// One more entry in the cost of a list.
pub proof fn lemma_wrange_push(v: Seq<Att>, x: Att)
    ensures
        wrange(v.push(x), 0, v.len() as int + 1) == wrange(v, 0, v.len() as int) + crate::sortnames::w1(v.push(x), v.len() as int),
{
    lemma_wrange_same(v, v.push(x), v.len() as int);
}

/// Lists that agree below `b` cost alike.
proof fn lemma_wrange_same(v1: Seq<Att>, v2: Seq<Att>, b: int)
    requires
        b <= v1.len(),
        b <= v2.len(),
        forall|i: int| 0 <= i < b ==> v1[i] == v2[i],
    ensures
        wrange(v1, 0, b) == wrange(v2, 0, b),
    decreases b,
{
    if b > 0 {
        lemma_wrange_same(v1, v2, b - 1);
    }
}

/// Entry `i` of the list is the definition `org[i]` names, with its mark.
pub open spec fn entry_ok(defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, fl: Seq<Att>, mkf: Seq<bool>, org: Seq<(usize, usize)>, i: int) -> bool {
    let (k, q) = org[i];
    &&& (k as int) < defs.len()
    &&& (q as int) < defs[k as int]@.len()
    &&& fl[i] == defs[k as int]@[q as int]
    &&& mkf[i] == mk[k as int]@[q as int]
}

/// Appends declaration `k`'s definitions, their origins and their marks. Four steps per definition
/// (the iteration and three pushes), and one.
#[verifier::spinoff_prover]
pub fn push_defs(
    fl: &mut Vec<Att>,
    org: &mut Vec<(usize, usize)>,
    mkf: &mut Vec<bool>,
    defs: &[Vec<Att>],
    mk: &[Vec<bool>],
    k: usize,
    Ghost(t): Ghost<Seq<u32>>,
) -> (c: Ghost<nat>)
    requires
        (k as int) < defs@.len(),
        defs@.len() == mk@.len(),
        mk@[k as int]@.len() == defs@[k as int]@.len(),
        spans_ok(t, defs@[k as int]@, 0, defs@[k as int]@.len() as int),
        spans_ok(t, old(fl)@, 0, old(fl)@.len() as int),
    ensures
        defs@[k as int]@.len() <= usize::MAX,
        final(fl)@ == old(fl)@ + defs@[k as int]@,
        final(mkf)@ == old(mkf)@ + mk@[k as int]@,
        final(org)@.len() == old(org)@.len() + defs@[k as int]@.len(),
        forall|i: int| 0 <= i < old(org)@.len() ==> #[trigger] final(org)@[i] == old(org)@[i],
        forall|i: int| old(org)@.len() <= i < final(org)@.len() ==> #[trigger] final(org)@[i] == (k, (i - old(org)@.len()) as usize),
        spans_ok(t, final(fl)@, 0, final(fl)@.len() as int),
        wrange(final(fl)@, 0, final(fl)@.len() as int) == wrange(old(fl)@, 0, old(fl)@.len() as int) + wrange(defs@[k as int]@, 0, defs@[k as int]@.len() as int),
        c@ <= 4 * defs@[k as int]@.len() + 1,
{
    let dk = &defs[k];
    let mkk = &mk[k];
    let _dl = dk.len();
    let ghost fl0 = fl@;
    let ghost org0 = org@;
    let ghost mkf0 = mkf@;
    let mut q: usize = 0;
    while q < dk.len()
        invariant
            dk@ == defs@[k as int]@,
            mkk@ == mk@[k as int]@,
            mkk@.len() == dk@.len(),
            spans_ok(t, dk@, 0, dk@.len() as int),
            q <= dk@.len(),
            fl@ == fl0 + dk@.subrange(0, q as int),
            mkf@ == mkf0 + mkk@.subrange(0, q as int),
            org@.len() == org0.len() + q,
            forall|i: int| 0 <= i < org0.len() ==> #[trigger] org@[i] == org0[i],
            forall|i: int| org0.len() <= i < org@.len() ==> #[trigger] org@[i] == (k, (i - org0.len()) as usize),
            spans_ok(t, fl@, 0, fl@.len() as int),
            wrange(fl@, 0, fl@.len() as int) == wrange(fl0, 0, fl0.len() as int) + wrange(dk@, 0, q as int),
        decreases dk@.len() - q,
    {
        let ghost flp = fl@;
        fl.push(dk[q]);
        org.push((k, q));
        mkf.push(mkk[q]);
        proof {
            lemma_wrange_push(flp, dk@[q as int]);
            assert(fl@ =~= fl0 + dk@.subrange(0, q + 1));
            assert(mkf@ =~= mkf0 + mkk@.subrange(0, q + 1));
            assert(crate::sortnames::w1(fl@, flp.len() as int) == crate::sortnames::w1(dk@, q as int));
            assert forall|x: int| 0 <= x < fl@.len() implies (#[trigger] fl@[x]).start <= fl@[x].name_end <= t.len() by {
                if x < flp.len() {
                    assert(fl@[x] == flp[x]);
                }
            }
        }
        q += 1;
    }
    proof {
        assert(dk@.subrange(0, q as int) =~= dk@);
        assert(mkk@.subrange(0, q as int) =~= mkk@);
    }
    // Each definition: the iteration and three pushes.
    Ghost((4 * q + 1) as nat)
}

/// Every name weighs at least two.
pub proof fn lemma_wrange_ge(v: Seq<Att>, a: int, b: int)
    ensures
        a <= b ==> wrange(v, a, b) >= 2 * (b - a),
    decreases b - a,
{
    if a < b {
        lemma_wrange_ge(v, a, b - 1);
    }
}

/// The origins of declaration `k`'s `n` definitions.
pub open spec fn idx_seq(k: usize, n: nat) -> Seq<(usize, usize)> {
    Seq::new(n, |q: int| (k, q as usize))
}

/// Declaration `p[mm]`'s definitions, for `mm` in `r..m`, sit in `org` from `st[mm]`.
pub open spec fn cov(org: Seq<(usize, usize)>, st: Seq<int>, defs: Seq<Vec<Att>>, p: Seq<usize>, r: int, m: int) -> bool {
    forall|mm: int|
        #![trigger st[mm]]
        r <= mm < m ==> 0 <= st[mm] && st[mm] + defs[p[mm] as int]@.len() <= org.len() && org.subrange(
            st[mm],
            st[mm] + defs[p[mm] as int]@.len(),
        ) == idx_seq(p[mm], defs[p[mm] as int]@.len())
}

/// One declaration's definitions appended after the others extend `cov` by one.
proof fn lemma_cov_step(
    org0: Seq<(usize, usize)>,
    org: Seq<(usize, usize)>,
    st0: Seq<int>,
    defs: Seq<Vec<Att>>,
    p: Seq<usize>,
    r: int,
    m: int,
    k: usize,
    f0: int,
)
    requires
        cov(org0, st0, defs, p, r, m),
        st0.len() == p.len(),
        0 <= r <= m < p.len(),
        p[m] == k,
        f0 == org0.len(),
        org.len() == org0.len() + defs[k as int]@.len(),
        forall|i: int| 0 <= i < org0.len() ==> #[trigger] org[i] == org0[i],
        forall|i: int| org0.len() <= i < org.len() ==> #[trigger] org[i] == (k, (i - org0.len()) as usize),
    ensures
        cov(org, st0.update(m, f0), defs, p, r, m + 1),
{
    let st = st0.update(m, f0);
    assert forall|mm: int| #![trigger st[mm]] r <= mm < m + 1 implies 0 <= st[mm] && st[mm] + defs[p[mm] as int]@.len() <= org.len()
        && org.subrange(st[mm], st[mm] + defs[p[mm] as int]@.len()) == idx_seq(p[mm], defs[p[mm] as int]@.len()) by {
        let n = defs[p[mm] as int]@.len();
        if mm < m {
            assert(st[mm] == st0[mm]);
            assert(0 <= st0[mm] && st0[mm] + n <= org0.len() && org0.subrange(st0[mm], st0[mm] + n) == idx_seq(p[mm], n));
            assert(org.subrange(st[mm], st[mm] + n) =~= org0.subrange(st0[mm], st0[mm] + n));
        } else {
            assert(st[mm] == f0);
            assert(org.subrange(f0, f0 + n) =~= idx_seq(k, n));
        }
    }
}

/// One declaration's definitions appended keep the list's entries right and distinct.
#[verifier::spinoff_prover]
proof fn lemma_flat_step(
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    p: Seq<usize>,
    r: int,
    m: int,
    k: usize,
    fl0: Seq<Att>,
    org0: Seq<(usize, usize)>,
    mkf0: Seq<bool>,
    fl: Seq<Att>,
    org: Seq<(usize, usize)>,
    mkf: Seq<bool>,
    src: Seq<int>,
    st: Seq<int>,
    f0: int,
)
    requires
        0 <= r <= m < p.len(),
        p[m] == k,
        (k as int) < defs.len(),
        defs.len() == mk.len(),
        mk[k as int]@.len() == defs[k as int]@.len(),
        defs[k as int]@.len() <= usize::MAX,
        forall|m1: int, m2: int| 0 <= m1 < m2 < p.len() ==> #[trigger] p[m1] != #[trigger] p[m2],
        f0 == fl0.len() == org0.len() == mkf0.len() == src.len(),
        forall|i: int| #![trigger org0[i]] 0 <= i < org0.len() ==> entry_ok(defs, mk, fl0, mkf0, org0, i),
        forall|i: int| #![trigger src[i]] 0 <= i < org0.len() ==> r <= src[i] < m && p[src[i]] == org0[i].0,
        forall|i1: int, i2: int| 0 <= i1 < i2 < org0.len() ==> #[trigger] org0[i1] != #[trigger] org0[i2],
        fl == fl0 + defs[k as int]@,
        mkf == mkf0 + mk[k as int]@,
        org.len() == org0.len() + defs[k as int]@.len(),
        forall|i: int| 0 <= i < org0.len() ==> #[trigger] org[i] == org0[i],
        forall|i: int| org0.len() <= i < org.len() ==> #[trigger] org[i] == (k, (i - org0.len()) as usize),
    ensures
        forall|i: int| #![trigger org[i]] 0 <= i < org.len() ==> entry_ok(defs, mk, fl, mkf, org, i),
        forall|i1: int, i2: int| 0 <= i1 < i2 < org.len() ==> #[trigger] org[i1] != #[trigger] org[i2],
{
    assert forall|i: int| #![trigger org[i]] 0 <= i < org.len() implies entry_ok(defs, mk, fl, mkf, org, i) by {
        if i < f0 {
            assert(entry_ok(defs, mk, fl0, mkf0, org0, i));
            assert(org[i] == org0[i] && fl[i] == fl0[i] && mkf[i] == mkf0[i]);
        } else {
            let q = i - f0;
            assert(org[i] == (k, q as usize));
            assert((q as usize) as int == q);
            assert(fl[i] == defs[k as int]@[q]);
            assert(mkf[i] == mk[k as int]@[q]);
        }
    }
    assert forall|i1: int, i2: int| 0 <= i1 < i2 < org.len() implies #[trigger] org[i1] != #[trigger] org[i2] by {
        if i1 < f0 && i2 < f0 {
            assert(org[i1] == org0[i1] && org[i2] == org0[i2]);
        } else if i1 < f0 {
            assert(org[i1] == org0[i1]);
            assert(r <= src[i1] < m && p[src[i1]] == org0[i1].0);
            assert(p[src[i1]] != p[m]);
            assert(org[i2] == (k, (i2 - f0) as usize));
        } else {
            assert(org[i1] == (k, (i1 - f0) as usize));
            assert(org[i2] == (k, (i2 - f0) as usize));
            assert(((i1 - f0) as usize) as int == i1 - f0);
            assert(((i2 - f0) as usize) as int == i2 - f0);
        }
    }
}

/// **The definitions of the declarations `p[r..r2]`**, in one list, with where each came from and
/// its mark. At most twice their weight plus two per declaration, and one.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
#[allow(clippy::type_complexity)]
pub fn flat_run(defs: &[Vec<Att>], mk: &[Vec<bool>], p: &[usize], r: usize, r2: usize, Ghost(t): Ghost<Seq<u32>>) -> (res: (
    Vec<Att>,
    Vec<(usize, usize)>,
    Vec<bool>,
    Ghost<nat>,
    Ghost<Seq<int>>,
))
    requires
        r <= r2 <= p@.len(),
        defs@.len() == mk@.len(),
        forall|k: int| 0 <= k < defs@.len() ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
        forall|k: int| 0 <= k < defs@.len() ==> spans_ok(t, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
        forall|m: int| 0 <= m < p@.len() ==> (#[trigger] p@[m] as int) < defs@.len(),
        forall|m1: int, m2: int| 0 <= m1 < m2 < p@.len() ==> #[trigger] p@[m1] != #[trigger] p@[m2],
    ensures
        res.0@.len() == res.1@.len() == res.2@.len(),
        forall|i: int|
            #![trigger res.1@[i]]
            0 <= i < res.1@.len() ==> {
                let (k, q) = res.1@[i];
                &&& (k as int) < defs@.len()
                &&& (q as int) < defs@[k as int]@.len()
                &&& exists|m: int| r <= m < r2 && #[trigger] p@[m] == k
                &&& res.0@[i] == defs@[k as int]@[q as int]
                &&& res.2@[i] == mk@[k as int]@[q as int]
            },
        cov(res.1@, res.4@, defs@, p@, r as int, r2 as int),
        forall|i1: int, i2: int| 0 <= i1 < i2 < res.1@.len() ==> #[trigger] res.1@[i1] != #[trigger] res.1@[i2],
        spans_ok(t, res.0@, 0, res.0@.len() as int),
        wrange(res.0@, 0, res.0@.len() as int) + res.0@.len() == fsum(dweights(defs@), p@.subrange(r as int, r2 as int)),
        res.3@ <= 2 * fsum(dweights(defs@), p@.subrange(r as int, r2 as int)) + 2 * (r2 - r) + 1,
{
    hide(spans_ok);
    hide(fsum);
    hide(dweights);
    let mut fl: Vec<Att> = Vec::new();
    let mut org: Vec<(usize, usize)> = Vec::new();
    let mut mkf: Vec<bool> = Vec::new();
    let ghost w = dweights(defs@);
    let ghost mut st: Seq<int> = Seq::new(p@.len(), |i: int| 0int);
    let ghost mut src: Seq<int> = Seq::empty();
    let ghost mut cost: int = 0;
    let mut m = r;
    proof {
        assert(p@.subrange(r as int, r as int) =~= Seq::<usize>::empty());
        reveal(fsum);
        reveal(spans_ok);
    }
    while m < r2
        invariant
            r <= m <= r2 <= p@.len(),
            w == dweights(defs@),
            defs@.len() == mk@.len(),
            forall|k: int| 0 <= k < defs@.len() ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
            forall|k: int| 0 <= k < defs@.len() ==> spans_ok(t, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            forall|mm: int| 0 <= mm < p@.len() ==> (#[trigger] p@[mm] as int) < defs@.len(),
            forall|m1: int, m2: int| 0 <= m1 < m2 < p@.len() ==> #[trigger] p@[m1] != #[trigger] p@[m2],
            fl@.len() == org@.len() == mkf@.len() == src.len(),
            st.len() == p@.len(),
            forall|i: int| #![trigger org@[i]] 0 <= i < org@.len() ==> entry_ok(defs@, mk@, fl@, mkf@, org@, i),
            forall|i: int| #![trigger src[i]] 0 <= i < org@.len() ==> r <= src[i] < m && p@[src[i]] == org@[i].0,
            cov(org@, st, defs@, p@, r as int, m as int),
            forall|i1: int, i2: int| 0 <= i1 < i2 < org@.len() ==> #[trigger] org@[i1] != #[trigger] org@[i2],
            spans_ok(t, fl@, 0, fl@.len() as int),
            wrange(fl@, 0, fl@.len() as int) + fl@.len() == fsum(w, p@.subrange(r as int, m as int)),
            0 <= cost <= 4 * fl@.len() + 2 * (m - r),
        decreases r2 - m,
    {
        let k = p[m];
        let ghost f0 = fl@.len() as int;
        let ghost org0 = org@;
        let ghost fl0 = fl@;
        let ghost mkf0 = mkf@;
        proof {
            assert(spans_ok(t, defs@[k as int]@, 0, defs@[k as int]@.len() as int));
        }
        let Ghost(cp) = push_defs(&mut fl, &mut org, &mut mkf, defs, mk, k, Ghost(t));
        proof {
            cost = cost + cp + 1;
            let dl = defs@[k as int]@.len() as int;
            lemma_flat_step(defs@, mk@, p@, r as int, m as int, k, fl0, org0, mkf0, fl@, org@, mkf@, src, st, f0);
            let st0 = st;
            lemma_cov_step(org0, org@, st0, defs@, p@, r as int, m as int, k, f0);
            src = src + Seq::new(dl as nat, |q: int| m as int);
            st = st.update(m as int, f0);
            assert forall|i: int| #![trigger src[i]] 0 <= i < org@.len() implies r <= src[i] < m + 1 && p@[src[i]] == org@[i].0 by {
                if i < f0 {
                    assert(org@[i] == org0[i]);
                }
            }
            let s1 = p@.subrange(r as int, m as int);
            let s2 = p@.subrange(r as int, m + 1);
            assert(s2.drop_last() =~= s1);
            assert(s2.last() == k);
            reveal(fsum);
            reveal(dweights);
            assert(w[k as int] == dweight(defs@, k as int));
        }
        m += 1;
    }
    proof {
        assert forall|i: int| #![trigger org@[i]] 0 <= i < org@.len() implies {
            let (k, q) = org@[i];
            &&& (k as int) < defs@.len()
            &&& (q as int) < defs@[k as int]@.len()
            &&& exists|mm: int| r <= mm < r2 && #[trigger] p@[mm] == k
            &&& fl@[i] == defs@[k as int]@[q as int]
            &&& mkf@[i] == mk@[k as int]@[q as int]
        } by {
            assert(entry_ok(defs@, mk@, fl@, mkf@, org@, i));
            assert(r <= src[i] < r2 && p@[src[i]] == org@[i].0);
        }
        reveal(fsum);
    }
    proof {
        lemma_wrange_ge(fl@, 0, fl@.len() as int);
    }
    (fl, org, mkf, Ghost((cost + 1) as nat), Ghost(st))
}

// --- First bindings across declarations ----------------------------------------------------------

/// The element type of declaration `k`.
pub open spec fn key(t: Seq<u32>, en: Seq<Att>, k: int) -> Seq<u32> {
    att_name(t, en[k])
}

/// The name of definition `q` of declaration `k`.
pub open spec fn dnm(t: Seq<u32>, defs: Seq<Vec<Att>>, k: int, q: int) -> Seq<u32> {
    att_name(t, defs[k]@[q])
}

/// `(k, q)` is a definition.
pub open spec fn vd(defs: Seq<Vec<Att>>, k: int, q: int) -> bool {
    0 <= k < defs.len() && 0 <= q < defs[k]@.len()
}

/// **Definition `q` of declaration `k` is the first for its element type and attribute name**,
/// in the order of the declarations and, within one, of its definitions.
pub open spec fn firstkq(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, k: int, q: int) -> bool {
    &&& vd(defs, k, q)
    &&& forall|k2: int, q2: int|
        #![trigger defs[k2]@[q2]]
        vd(defs, k2, q2) && (k2 < k || (k2 == k && q2 < q)) && key(t, en, k2) == key(t, en, k) ==> dnm(t, defs, k2, q2) != dnm(t, defs, k, q)
}

/// In the list of one element type's definitions, coming first among a name is being its first
/// definition.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_emin_first(
    t: Seq<u32>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    p: Seq<usize>,
    r: int,
    r2: int,
    fl: Seq<Att>,
    org: Seq<(usize, usize)>,
    st: Seq<int>,
    i: int,
)
    requires
        0 <= r < r2 <= p.len(),
        en.len() == defs.len(),
        forall|k: int| 0 <= k < defs.len() ==> (#[trigger] defs[k])@.len() <= usize::MAX,
        fl.len() == org.len(),
        0 <= i < fl.len(),
        forall|j: int|
            #![trigger org[j]]
            0 <= j < org.len() ==> {
                let (k, q) = org[j];
                &&& (k as int) < defs.len()
                &&& (q as int) < defs[k as int]@.len()
                &&& exists|m: int| r <= m < r2 && #[trigger] p[m] == k
                &&& fl[j] == defs[k as int]@[q as int]
            },
        cov(org, st, defs, p, r, r2),
        forall|i1: int, i2: int| 0 <= i1 < i2 < org.len() ==> #[trigger] org[i1] != #[trigger] org[i2],
        forall|m: int| r <= m < r2 ==> key(t, en, #[trigger] p[m] as int) == key(t, en, p[r] as int),
        forall|k: int| 0 <= k < en.len() && #[trigger] key(t, en, k) == key(t, en, p[r] as int) ==> exists|m: int| r <= m < r2 && #[trigger] p[m] as int == k,
    ensures
        emin(t, fl, org, i) == firstkq(t, en, defs, org[i].0 as int, org[i].1 as int),
{
    let (k, q) = org[i];
    let (ki, qi) = (k as int, q as int);
    assert((k as int) < defs.len() && (q as int) < defs[k as int]@.len());
    let mk0 = choose|m: int| r <= m < r2 && #[trigger] p[m] == k;
    assert(key(t, en, ki) == key(t, en, p[r] as int));
    assert(att_name(t, fl[i]) == dnm(t, defs, ki, qi));
    if emin(t, fl, org, i) {
        assert forall|k2: int, q2: int|
            #![trigger defs[k2]@[q2]]
            vd(defs, k2, q2) && (k2 < ki || (k2 == ki && q2 < qi)) && key(t, en, k2) == key(t, en, ki) implies dnm(t, defs, k2, q2) != dnm(t, defs, ki, qi) by {
            let m = choose|m: int| r <= m < r2 && #[trigger] p[m] as int == k2;
            assert(r <= m < r2 && 0 <= q2 < defs[p[m] as int]@.len());
            assert(0 <= st[m] && st[m] + defs[p[m] as int]@.len() <= org.len());
            let n = defs[p[m] as int]@.len();
            assert(org.subrange(st[m], st[m] + n) == idx_seq(p[m], n));
            assert(org.subrange(st[m], st[m] + n)[q2] == org[st[m] + q2]);
            let j = st[m] + q2;
            assert(org[j] == (p[m], q2 as usize));
            assert(defs[k2]@.len() <= usize::MAX);
            assert(org[j].0 as int == k2 && org[j].1 as int == q2);
            assert(fl[j] == defs[k2]@[q2]);
            if dnm(t, defs, k2, q2) == dnm(t, defs, ki, qi) {
                assert(j != i);
                assert(att_name(t, fl[j]) == att_name(t, fl[i]));
                assert(before(org[i], org[j]));
            }
        }
    }
    if firstkq(t, en, defs, ki, qi) {
        assert forall|j: int| 0 <= j < fl.len() && j != i && #[trigger] att_name(t, fl[j]) == att_name(t, fl[i]) implies before(org[i], org[j]) by {
            let (k2, q2) = org[j];
            let m = choose|m: int| r <= m < r2 && #[trigger] p[m] == k2;
            assert(key(t, en, k2 as int) == key(t, en, ki));
            assert(fl[j] == defs[k2 as int]@[q2 as int]);
            assert(vd(defs, k2 as int, q2 as int));
            if i < j {
                assert(org[i] != org[j]);
            } else {
                assert(org[j] != org[i]);
            }
            if before(org[j], org[i]) {
                assert(dnm(t, defs, k2 as int, q2 as int) != dnm(t, defs, ki, qi));
            }
        }
    }
}

/// The end of the run of names equal to `nm(s[r])` from `r`, in the sorted order `s`. At most
/// the run's comparison costs, the next name's, and four per entry.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn run_end(t: &[u32], v: &[Att], s: &[usize], r: usize) -> (res: (usize, Ghost<nat>))
    requires
        spans_ok(t@, v@, 0, v@.len() as int),
        sorted_perm(t@, v@, s@, 0, v@.len() as int),
        r < s@.len(),
    ensures
        r < res.0 <= s@.len(),
        res.0 < s@.len() ==> nm(t@, v@, s@[res.0 as int] as int) != nm(t@, v@, s@[r as int] as int),
        forall|m: int| r <= m < res.0 ==> nm(t@, v@, #[trigger] s@[m] as int) == nm(t@, v@, s@[r as int] as int),
        res.1@ + 1 <= wsum(v@, s@.subrange(0, res.0 as int)) - wsum(v@, s@.subrange(0, r as int)) + (if res.0 < s@.len() {
            crate::sortnames::w1(v@, s@[res.0 as int] as int)
        } else {
            0
        }) + 4 * (res.0 - r) + 4,
{
    let n = s.len();
    let mut r2 = r + 1;
    let ghost mut cost: nat = 0;
    proof {
        assert(s@.subrange(0, r + 1) =~= s@.subrange(0, r as int).push(s@[r as int]));
        crate::sortnames::lemma_wsum_prefix(v@, s@, r as int);
        assert(0 <= s@[r as int] < n);
    }
    loop
        invariant_except_break
            cost + 1 <= wsum(v@, s@.subrange(0, r2 as int)) - wsum(v@, s@.subrange(0, r as int)) + 4 * (r2 - r),
        invariant
            n == v@.len() == s@.len(),
            spans_ok(t@, v@, 0, n as int),
            sorted_perm(t@, v@, s@, 0, n as int),
            r < r2 <= n,
            forall|m: int| r <= m < r2 ==> nm(t@, v@, #[trigger] s@[m] as int) == nm(t@, v@, s@[r as int] as int),
        ensures
            r2 < n ==> nm(t@, v@, s@[r2 as int] as int) != nm(t@, v@, s@[r as int] as int),
            cost + 1 <= wsum(v@, s@.subrange(0, r2 as int)) - wsum(v@, s@.subrange(0, r as int)) + (if r2 < n {
                crate::sortnames::w1(v@, s@[r2 as int] as int)
            } else {
                0
            }) + 4 * (r2 - r) + 4,
        decreases n - r2,
    {
        if r2 == n {
            // The last iteration, at the end of the slice.
            proof {
                cost = cost + 1;
            }
            break;
        }
        let a = s[r];
        let b = s[r2];
        proof {
            assert(0 <= b < n && 0 <= a < n);
            assert(v@[a as int].start <= v@[a as int].name_end <= t@.len());
            assert(v@[b as int].start <= v@[b as int].name_end <= t@.len());
        }
        let (_le, eq, Ghost(cc)) = cmp_text(t, v[a].start, v[a].name_end, v[b].start, v[b].name_end);
        proof {
            assert(s@.subrange(0, r2 + 1) =~= s@.subrange(0, r2 as int).push(s@[r2 as int]));
            crate::sortnames::lemma_wsum_prefix(v@, s@, r2 as int);
            assert(crate::sortnames::w1(v@, b as int) == v@[b as int].name_end - v@[b as int].start + 2);
            cost = cost + cc + 2;
            assert(nm(t@, v@, a as int) == t@.subrange(v@[a as int].start as int, v@[a as int].name_end as int));
            assert(nm(t@, v@, b as int) == t@.subrange(v@[b as int].start as int, v@[b as int].name_end as int));
        }
        if !eq {
            break;
        }
        r2 += 1;
    }
    (r2, Ghost(cost))
}

/// The first bindings of the element type `key(p[r])` that `mk` marks.
pub open spec fn mfirst(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, k: int, q: int) -> bool {
    firstkq(t, en, defs, k, q) && mk[k]@[q]
}

/// The name `a` is that of a marked first binding of the element type `e`.
pub open spec fn has_src(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, e: Seq<u32>, a: Seq<u32>) -> bool {
    exists|k: int, q: int| #[trigger] mfirst(t, en, defs, mk, k, q) && key(t, en, k) == e && dnm(t, defs, k, q) == a
}

/// **One run's names are its element type's marked first bindings.**
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_run_groups(
    t: Seq<u32>,
    en: Seq<Att>,
    defs: Seq<Vec<Att>>,
    mk: Seq<Vec<bool>>,
    p: Seq<usize>,
    r: int,
    r2: int,
    fl: Seq<Att>,
    org: Seq<(usize, usize)>,
    mkf: Seq<bool>,
    st: Seq<int>,
    atts: Seq<Att>,
)
    requires
        0 <= r < r2 <= p.len(),
        en.len() == defs.len() == mk.len(),
        forall|k: int| 0 <= k < defs.len() ==> (#[trigger] defs[k])@.len() <= usize::MAX,
        fl.len() == org.len() == mkf.len(),
        forall|j: int|
            #![trigger org[j]]
            0 <= j < org.len() ==> {
                let (k, q) = org[j];
                &&& (k as int) < defs.len()
                &&& (q as int) < defs[k as int]@.len()
                &&& exists|m: int| r <= m < r2 && #[trigger] p[m] == k
                &&& fl[j] == defs[k as int]@[q as int]
                &&& mkf[j] == mk[k as int]@[q as int]
            },
        cov(org, st, defs, p, r, r2),
        forall|i1: int, i2: int| 0 <= i1 < i2 < org.len() ==> #[trigger] org[i1] != #[trigger] org[i2],
        forall|m: int| r <= m < r2 ==> key(t, en, #[trigger] p[m] as int) == key(t, en, p[r] as int),
        forall|k: int| 0 <= k < en.len() && #[trigger] key(t, en, k) == key(t, en, p[r] as int) ==> exists|m: int| r <= m < r2 && #[trigger] p[m] as int == k,
        marked_firsts(t, fl, org, mkf, atts),
    ensures
        forall|x: int| 0 <= x < atts.len() ==> has_src(t, en, defs, mk, key(t, en, p[r] as int), att_name(t, #[trigger] atts[x])),
        forall|k: int, q: int|
            #[trigger] mfirst(t, en, defs, mk, k, q) && key(t, en, k) == key(t, en, p[r] as int) ==> exists|x: int|
                0 <= x < atts.len() && att_name(t, #[trigger] atts[x]) == dnm(t, defs, k, q),
        forall|x: int| 0 <= x < atts.len() ==> src_x(t, en, defs, mk, key(t, en, p[r] as int), #[trigger] atts[x]),
{
    assert forall|x: int| 0 <= x < atts.len() implies has_src(t, en, defs, mk, key(t, en, p[r] as int), att_name(t, #[trigger] atts[x])) by {
        assert(att_srcs(t, fl, org, mkf, atts));
        let j = choose|j: int| 0 <= j < fl.len() && #[trigger] fl[j] == atts[x] && emin(t, fl, org, j) && mkf[j];
        lemma_emin_first(t, en, defs, p, r, r2, fl, org, st, j);
        let (k, q) = org[j];
        let m = choose|m: int| r <= m < r2 && #[trigger] p[m] == k;
        assert(key(t, en, k as int) == key(t, en, p[r] as int));
        assert(mfirst(t, en, defs, mk, k as int, q as int));
    }
    assert forall|x: int| 0 <= x < atts.len() implies src_x(t, en, defs, mk, key(t, en, p[r] as int), #[trigger] atts[x]) by {
        assert(att_srcs(t, fl, org, mkf, atts));
        let j = choose|j: int| 0 <= j < fl.len() && #[trigger] fl[j] == atts[x] && emin(t, fl, org, j) && mkf[j];
        lemma_emin_first(t, en, defs, p, r, r2, fl, org, st, j);
        let (k, q) = org[j];
        let m = choose|m: int| r <= m < r2 && #[trigger] p[m] == k;
        assert(key(t, en, k as int) == key(t, en, p[r] as int));
        assert(mfirst(t, en, defs, mk, k as int, q as int));
        assert(defs[k as int]@[q as int] == atts[x]);
    }
    assert forall|k: int, q: int|
        #[trigger] mfirst(t, en, defs, mk, k, q) && key(t, en, k) == key(t, en, p[r] as int) implies exists|x: int|
            0 <= x < atts.len() && att_name(t, #[trigger] atts[x]) == dnm(t, defs, k, q) by {
        let m = choose|m: int| r <= m < r2 && #[trigger] p[m] as int == k;
        let n = defs[p[m] as int]@.len();
        assert(0 <= st[m] && st[m] + n <= org.len() && org.subrange(st[m], st[m] + n) == idx_seq(p[m], n));
        assert(org.subrange(st[m], st[m] + n)[q] == org[st[m] + q]);
        let j = st[m] + q;
        assert(defs[k]@.len() <= usize::MAX);
        assert(org[j].0 as int == k && org[j].1 as int == q);
        lemma_emin_first(t, en, defs, p, r, r2, fl, org, st, j);
        assert(emin(t, fl, org, j) && mkf[j]);
        assert(fl[j] == defs[k]@[q]);
    }
}

// --- The groups ------------------------------------------------------------------------------------

/// An element type, and the names of its marked first bindings, in order.
pub struct BGroup {
    pub e: Att,
    pub atts: Vec<Att>,
}

/// The element type of group `g`.
pub open spec fn gname(t: Seq<u32>, g: BGroup) -> Seq<u32> {
    att_name(t, g.e)
}

/// Some group is for the element type `e` and holds the name `a`.
pub open spec fn in_groups(t: Seq<u32>, gs: Seq<BGroup>, e: Seq<u32>, a: Seq<u32>) -> bool {
    exists|i: int, x: int| 0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && gname(t, gs[i]) == e && att_name(t, #[trigger] gs[i].atts@[x]) == a
}

/// Each name of each group is the very entry of a marked first binding of its element type.
pub open spec fn groups_x(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, gs: Seq<BGroup>) -> bool {
    forall|i: int, x: int| 0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() ==> src_x(t, en, defs, mk, gname(t, gs[i]), #[trigger] gs[i].atts@[x])
}

/// `y` is the entry of a marked first binding of the element type `e`.
pub open spec fn src_x(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, e: Seq<u32>, y: Att) -> bool {
    exists|k: int, q: int| #[trigger] mfirst(t, en, defs, mk, k, q) && key(t, en, k) == e && defs[k]@[q] == y
}

/// The groups' element types come strictly in order, each group's names too, and they hold the
/// names of the marked first bindings of their element types, and no other.
pub open spec fn groups_ok(t: Seq<u32>, en: Seq<Att>, defs: Seq<Vec<Att>>, mk: Seq<Vec<bool>>, gs: Seq<BGroup>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < gs.len() ==> lex_le(gname(t, #[trigger] gs[i]), gname(t, #[trigger] gs[j])) && gname(t, gs[i]) != gname(t, gs[j])
    &&& forall|i: int|
        0 <= i < gs.len() ==> strict(t, (#[trigger] gs[i]).atts@) && spans_ok(t, gs[i].atts@, 0, gs[i].atts@.len() as int) && gs[i].e.start
            <= gs[i].e.name_end <= t.len()
    &&& forall|i: int, x: int|
        0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() ==> has_src(t, en, defs, mk, gname(t, gs[i]), att_name(t, #[trigger] gs[i].atts@[x]))
    &&& forall|k: int, q: int| #[trigger] mfirst(t, en, defs, mk, k, q) ==> in_groups(t, gs, key(t, en, k), dnm(t, defs, k, q))
}

/// The element type `e` is that of one of the declarations `p[..r]`.
pub open spec fn seen_key(t: Seq<u32>, en: Seq<Att>, p: Seq<usize>, r: int, e: Seq<u32>) -> bool {
    exists|m: int| 0 <= m < r && key(t, en, #[trigger] p[m] as int) == e
}

/// A group added keeps the others' names.
proof fn lemma_in_groups_push(t: Seq<u32>, gs: Seq<BGroup>, g: BGroup, e: Seq<u32>, a: Seq<u32>)
    requires
        in_groups(t, gs, e, a),
    ensures
        in_groups(t, gs.push(g), e, a),
{
    let (i, x) = choose|i: int, x: int| 0 <= i < gs.len() && 0 <= x < gs[i].atts@.len() && gname(t, gs[i]) == e && att_name(t, #[trigger] gs[i].atts@[x]) == a;
    assert(gs.push(g)[i] == gs[i]);
}

/// The cost of `bad_groups`, with `we` the element types' comparison costs, `n` the declarations
/// and `w` their definitions' weights (`dweights`).
pub open spec fn bg_cost(we: nat, n: nat, w: nat) -> nat {
    sort_bound(we, n) + 2 * we + 20 * w * (crate::sortnames::clog(w) + 1) + 35 * w + 17 * n + 4
}

/// One run's cost fits the loop's bound.
proof fn lemma_run_cost(
    c: nat,
    base: int,
    cr: nat,
    cf: nat,
    cg: nat,
    ws_r: int,
    ws_r2: int,
    w1r: int,
    w1n: int,
    fs_r: int,
    f: int,
    wf: nat,
    nf: nat,
    w: nat,
    r: int,
    r2: int,
)
    requires
        r < r2,
        0 <= w1r <= ws_r2 - ws_r,
        w1n >= 0,
        fs_r >= 0,
        f >= 0,
        cr + 1 <= ws_r2 - ws_r + w1n + 4 * (r2 - r) + 4,
        cf <= 2 * f + 2 * (r2 - r) + 1,
        cg <= sort_bound(wf, nf) + 2 * wf + 9 * nf + 2,
        wf + nf == f,
        nf <= w,
        c <= base + 2 * ws_r + w1r + 20 * fs_r * (crate::sortnames::clog(w) + 1) + 35 * fs_r + 15 * r,
    ensures
        c + cr + cf + cg + 2 <= base + 2 * ws_r2 + w1n + 20 * (fs_r + f) * (crate::sortnames::clog(w) + 1) + 35 * (fs_r + f) + 15 * r2,
{
    let lg = crate::sortnames::clog(w);
    crate::sortnames::lemma_clog_mono(nf, w);
    let lf = crate::sortnames::clog(nf);
    assert(20 * (wf + nf) * (lf + 1) <= 20 * f * (lg + 1)) by (nonlinear_arith)
        requires
            wf + nf == f,
            lf <= lg,
            f >= 0,
    ;
    assert(20 * fs_r * (lg + 1) + 20 * f * (lg + 1) == 20 * (fs_r + f) * (lg + 1)) by (nonlinear_arith);
}

/// The groups' sizes, one group more.
pub proof fn lemma_gsize_push(g0: Seq<BGroup>, g1: Seq<BGroup>)
    requires
        g1.len() == g0.len() + 1,
        forall|i: int| 0 <= i < g0.len() ==> #[trigger] g1[i] == g0[i],
    ensures
        crate::dtag::gsize(g1, g1.len() as int) == crate::dtag::gsize(g0, g0.len() as int) + g1[g0.len() as int].atts@.len(),
{
    lemma_gsize_same(g0, g1, g0.len() as int);
}

/// The first `k` groups' sizes depend on those groups alone.
proof fn lemma_gsize_same(g0: Seq<BGroup>, g1: Seq<BGroup>, k: int)
    requires
        0 <= k <= g0.len(),
        k <= g1.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] g1[i] == g0[i],
    ensures
        crate::dtag::gsize(g1, k) == crate::dtag::gsize(g0, k),
    decreases k,
{
    if k > 0 {
        lemma_gsize_same(g0, g1, k - 1);
    }
}

/// **The groups of marked first bindings**: the declarations sorted by element type, and for each
/// run of one element type, its definitions in one list (`flat_run`) and their first of each name
/// that `mk` marks (`group_firsts`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub fn bad_groups(t: &[u32], en: &[Att], defs: &[Vec<Att>], mk: &[Vec<bool>]) -> (res: (Vec<BGroup>, Ghost<nat>))
    requires
        en@.len() == defs@.len() == mk@.len(),
        spans_ok(t@, en@, 0, en@.len() as int),
        forall|k: int| 0 <= k < defs@.len() ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
        forall|k: int| 0 <= k < defs@.len() ==> spans_ok(t@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
    ensures
        groups_ok(t@, en@, defs@, mk@, res.0@),
        groups_x(t@, en@, defs@, mk@, res.0@),
        res.0@.len() <= en@.len(),
        forall|i: int| 0 <= i < res.0@.len() ==> (#[trigger] res.0@[i]).atts@.len() <= frange(dweights(defs@), defs@.len() as int),
        crate::dtag::gsize(res.0@, res.0@.len() as int) <= frange(dweights(defs@), defs@.len() as int),
        res.1@ <= bg_cost(wrange(en@, 0, en@.len() as int), en@.len() as nat, frange(dweights(defs@), defs@.len() as int)),
{
    let n = en.len();
    let mut gs: Vec<BGroup> = Vec::new();
    // Every declaration's definitions fit a `usize`.
    let mut k0: usize = 0;
    while k0 < n
        invariant
            n == en@.len() == defs@.len(),
            k0 <= n,
            forall|k: int| 0 <= k < k0 ==> (#[trigger] defs@[k])@.len() <= usize::MAX,
        decreases n - k0,
    {
        let _l = defs[k0].len();
        k0 += 1;
    }
    if n == 0 {
        proof {
            assert forall|k: int, q: int| #[trigger] mfirst(t@, en@, defs@, mk@, k, q) implies in_groups(t@, gs@, key(t@, en@, k), dnm(t@, defs@, k, q)) by {}
        }
        return (gs, Ghost(1));
    }
    let (perm, Ghost(c0)) = sort_atts(t, en, 0, n);
    let ghost w = dweights(defs@);
    let ghost lw = frange(w, n as int);
    let ghost base: int = c0 + n + 1;
    let ghost mut cost: nat = (c0 + n + 1) as nat;
    proof {
        assert(perm@.subrange(0, 0) =~= Seq::<usize>::empty());
        assert(cost <= base + 2 * wsum(en@, perm@.subrange(0, 0)) + crate::sortnames::w1(en@, perm@[0] as int) + 20 * fsum(w, perm@.subrange(0, 0)) * (crate::sortnames::clog(lw) + 1) + 35 * fsum(w, perm@.subrange(0, 0)) + 15 * 0);
    }
    let mut r: usize = 0;
    while r < n
        invariant
            n == en@.len() == defs@.len() == mk@.len(),
            n > 0,
            spans_ok(t@, en@, 0, n as int),
            forall|k: int| 0 <= k < defs@.len() ==> (#[trigger] mk@[k])@.len() == defs@[k]@.len(),
            forall|k: int| 0 <= k < defs@.len() ==> spans_ok(t@, (#[trigger] defs@[k])@, 0, defs@[k]@.len() as int),
            forall|k: int| 0 <= k < defs@.len() ==> (#[trigger] defs@[k])@.len() <= usize::MAX,
            sorted_perm(t@, en@, perm@, 0, n as int),
            r <= n,
            gs@.len() <= r,
            forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i]).atts@.len() <= lw,
            crate::dtag::gsize(gs@, gs@.len() as int) <= fsum(w, perm@.subrange(0, r as int)),
            0 < r < n ==> key(t@, en@, perm@[r - 1] as int) != key(t@, en@, perm@[r as int] as int),
            forall|i: int, j: int|
                0 <= i < j < gs@.len() ==> lex_le(gname(t@, #[trigger] gs@[i]), gname(t@, #[trigger] gs@[j])) && gname(t@, gs@[i]) != gname(t@, gs@[j]),
            forall|i: int|
                0 <= i < gs@.len() ==> strict(t@, (#[trigger] gs@[i]).atts@) && spans_ok(t@, gs@[i].atts@, 0, gs@[i].atts@.len() as int)
                    && gs@[i].e.start <= gs@[i].e.name_end <= t@.len(),
            forall|i: int, x: int|
                0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() ==> has_src(t@, en@, defs@, mk@, gname(t@, gs@[i]), att_name(t@, #[trigger] gs@[i].atts@[x])),
            forall|i: int| 0 <= i < gs@.len() ==> seen_key(t@, en@, perm@, r as int, gname(t@, #[trigger] gs@[i])),
            groups_x(t@, en@, defs@, mk@, gs@),
            forall|k: int, q: int|
                #[trigger] mfirst(t@, en@, defs@, mk@, k, q) && seen_key(t@, en@, perm@, r as int, key(t@, en@, k)) ==> in_groups(
                    t@,
                    gs@,
                    key(t@, en@, k),
                    dnm(t@, defs@, k, q),
                ),
            w == dweights(defs@),
            lw == frange(w, n as int),
            cost <= base + 2 * wsum(en@, perm@.subrange(0, r as int)) + (if r < n {
                crate::sortnames::w1(en@, perm@[r as int] as int)
            } else {
                0
            }) + 20 * fsum(w, perm@.subrange(0, r as int)) * (crate::sortnames::clog(lw) + 1) + 35 * fsum(w, perm@.subrange(0, r as int)) + 15 * r,
        decreases n - r,
    {
        let (r2, Ghost(cr)) = run_end(t, en, perm.as_slice(), r);
        proof {
            assert forall|m: int| r <= m < r2 implies key(t@, en@, #[trigger] perm@[m] as int) == key(t@, en@, perm@[r as int] as int) by {
                assert(nm(t@, en@, perm@[m] as int) == nm(t@, en@, perm@[r as int] as int));
            }
            assert forall|k: int| 0 <= k < en@.len() && #[trigger] key(t@, en@, k) == key(t@, en@, perm@[r as int] as int) implies exists|m: int|
                r <= m < r2 && #[trigger] perm@[m] as int == k by {
                assert(perm@.contains(k as usize));
                let m = choose|m: int| 0 <= m < perm@.len() && perm@[m] == k as usize;
                assert(nm(t@, en@, perm@[m] as int) == nm(t@, en@, perm@[r as int] as int));
                lemma_run_out(t@, en@, perm@, 0, n as int, r as int, r2 as int, m);
            }
            assert forall|m: int| 0 <= m < perm@.len() implies (#[trigger] perm@[m] as int) < defs@.len() by {}
        }
        let (fl, org, mkf, Ghost(cf), Ghost(st)) = flat_run(defs, mk, perm.as_slice(), r, r2, Ghost(t@));
        let (atts, Ghost(cg)) = group_firsts(t, fl.as_slice(), org.as_slice(), mkf.as_slice());
        proof {
            let f = fsum(w, perm@.subrange(r as int, r2 as int));
            assert(perm@.subrange(0, r2 as int) =~= perm@.subrange(0, r as int) + perm@.subrange(r as int, r2 as int));
            lemma_fsum_append(w, perm@.subrange(0, r as int), perm@.subrange(r as int, r2 as int));
            lemma_fsum_le(w, perm@.subrange(r as int, r2 as int), n as int);
            assert(frange(w, n as int) == lw);
            assert(perm@.subrange(0, r + 1) =~= perm@.subrange(0, r as int).push(perm@[r as int]));
            crate::sortnames::lemma_wsum_prefix(en@, perm@, r as int);
            lemma_wsum_mono(en@, perm@, r + 1, r2 as int);
            lemma_run_cost(
                cost,
                base,
                cr,
                cf,
                cg,
                wsum(en@, perm@.subrange(0, r as int)) as int,
                wsum(en@, perm@.subrange(0, r2 as int)) as int,
                crate::sortnames::w1(en@, perm@[r as int] as int) as int,
                (if r2 < n {
                    crate::sortnames::w1(en@, perm@[r2 as int] as int)
                } else {
                    0
                }) as int,
                fsum(w, perm@.subrange(0, r as int)) as int,
                f as int,
                wrange(fl@, 0, fl@.len() as int),
                fl@.len(),
                lw,
                r as int,
                r2 as int,
            );
            cost = cost + cr + cf + cg + 2;
        }
        let e = en[perm[r]];
        proof {
            lemma_run_groups(t@, en@, defs@, mk@, perm@, r as int, r2 as int, fl@, org@, mkf@, st, atts@);
            assert(att_name(t@, e) == key(t@, en@, perm@[r as int] as int));
        }
        let ghost g0 = gs@;
        proof {
            let f = fsum(w, perm@.subrange(r as int, r2 as int));
            lemma_fsum_le(w, perm@.subrange(r as int, r2 as int), n as int);
            assert(atts@.len() <= fl@.len());
            assert(fl@.len() <= f);
            assert(atts@.len() <= lw);
        }
        gs.push(BGroup { e, atts });
        proof {
            lemma_gsize_push(g0, gs@);
            assert(fsum(w, perm@.subrange(0, r2 as int)) == fsum(w, perm@.subrange(0, r as int)) + fsum(w, perm@.subrange(r as int, r2 as int)));
            assert forall|i: int| 0 <= i < gs@.len() implies (#[trigger] gs@[i]).atts@.len() <= lw by {
                if i < g0.len() {
                    assert(gs@[i] == g0[i]);
                }
            }
        }
        proof {
            let ke = key(t@, en@, perm@[r as int] as int);
            assert(gname(t@, gs@[g0.len() as int]) == ke);
            assert forall|i: int| 0 <= i < g0.len() implies lex_le(gname(t@, g0[i]), ke) && gname(t@, g0[i]) != ke by {
                let m = choose|m: int| 0 <= m < r && key(t@, en@, #[trigger] perm@[m] as int) == gname(t@, g0[i]);
                lemma_run_before(t@, en@, perm@, 0, n as int, r as int, m);
            }
            assert forall|i: int, j: int|
                0 <= i < j < gs@.len() implies lex_le(gname(t@, #[trigger] gs@[i]), gname(t@, #[trigger] gs@[j])) && gname(t@, gs@[i]) != gname(t@, gs@[j]) by {
                assert(gs@[i] == g0[i]);
                if j < g0.len() {
                    assert(gs@[j] == g0[j]);
                }
            }
            assert forall|i: int|
                0 <= i < gs@.len() implies strict(t@, (#[trigger] gs@[i]).atts@) && spans_ok(t@, gs@[i].atts@, 0, gs@[i].atts@.len() as int)
                    && gs@[i].e.start <= gs@[i].e.name_end <= t@.len() by {
                if i < g0.len() {
                    assert(gs@[i] == g0[i]);
                } else {
                    assert(0 <= perm@[r as int] < n);
                }
            }
            assert forall|i: int, x: int|
                0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() implies has_src(t@, en@, defs@, mk@, gname(t@, gs@[i]), att_name(t@, #[trigger] gs@[i].atts@[x])) by {
                if i < g0.len() {
                    assert(gs@[i] == g0[i]);
                }
            }
            assert forall|i: int, x: int| 0 <= i < gs@.len() && 0 <= x < gs@[i].atts@.len() implies src_x(
                t@,
                en@,
                defs@,
                mk@,
                gname(t@, gs@[i]),
                #[trigger] gs@[i].atts@[x],
            ) by {
                if i < g0.len() {
                    assert(gs@[i] == g0[i]);
                } else {
                    assert(gs@[i].atts@[x] == atts@[x]);
                }
            }
            assert forall|i: int| 0 <= i < gs@.len() implies seen_key(t@, en@, perm@, r2 as int, gname(t@, #[trigger] gs@[i])) by {
                if i < g0.len() {
                    assert(gs@[i] == g0[i]);
                    let m = choose|m: int| 0 <= m < r && key(t@, en@, #[trigger] perm@[m] as int) == gname(t@, g0[i]);
                } else {
                    assert(key(t@, en@, perm@[r as int] as int) == gname(t@, gs@[i]));
                }
            }
            assert forall|k: int, q: int|
                #[trigger] mfirst(t@, en@, defs@, mk@, k, q) && seen_key(t@, en@, perm@, r2 as int, key(t@, en@, k)) implies in_groups(
                    t@,
                    gs@,
                    key(t@, en@, k),
                    dnm(t@, defs@, k, q),
                ) by {
                let m = choose|m: int| 0 <= m < r2 && key(t@, en@, #[trigger] perm@[m] as int) == key(t@, en@, k);
                if m < r {
                    assert(seen_key(t@, en@, perm@, r as int, key(t@, en@, k)));
                    lemma_in_groups_push(t@, g0, BGroup { e, atts }, key(t@, en@, k), dnm(t@, defs@, k, q));
                } else {
                    assert(key(t@, en@, k) == ke);
                    let x = choose|x: int| 0 <= x < atts@.len() && att_name(t@, #[trigger] atts@[x]) == dnm(t@, defs@, k, q);
                    let li = g0.len() as int;
                    assert(gs@[li].atts@[x] == atts@[x]);
                }
            }
        }
        r = r2;
    }
    proof {
        assert forall|k: int, q: int| #[trigger] mfirst(t@, en@, defs@, mk@, k, q) implies in_groups(t@, gs@, key(t@, en@, k), dnm(t@, defs@, k, q)) by {
            assert(perm@.contains(k as usize));
            let m = choose|m: int| 0 <= m < perm@.len() && perm@[m] == k as usize;
            assert(key(t@, en@, perm@[m] as int) == key(t@, en@, k));
        }
        assert(perm@.subrange(0, n as int) =~= perm@);
        lemma_wsum_le(en@, perm@, 0, n as int);
        lemma_fsum_le(w, perm@, n as int);
        let lg = crate::sortnames::clog(lw);
        let fs = fsum(w, perm@);
        assert(20 * fs * (lg + 1) <= 20 * lw * (lg + 1)) by (nonlinear_arith)
            requires
                fs <= lw,
                lg >= 0,
        ;
    }
    (gs, Ghost(cost))
}

} // verus!
