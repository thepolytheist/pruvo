//! Whether a start tag receives a default value that reads an unread reference (part (B) of
//! `OUT-OF-SCOPE-UNREAD-ENTITY`, `interp::unread::tag_bad`; decision 0018, step 6c): the group of
//! its element type (`oosbtab::oosb_table`), found by a binary search, holds a name the tag does
//! not specify. The tag's attribute names are distinct (Unique Att Spec), so that is when fewer of
//! them are in the group than the group holds.

use crate::atts::Att;
#[cfg(verus_only)]
use crate::atts::att_name;
#[cfg(verus_only)]
use crate::firstdef::strict;
use crate::sortnames::cmp2;
#[cfg(verus_only)]
use crate::sortnames::{
    clog, lemma_clog_mono, lemma_lex_antisym, lemma_lex_total, lemma_lex_trans, lex_le, spans_ok,
};
use vstd::prelude::*;

verus! {

/// `a` comes strictly before `b`.
pub open spec fn lex_lt(a: Seq<u32>, b: Seq<u32>) -> bool {
    lex_le(a, b) && a != b
}

/// Halving a range of at least two takes a step off `clog`.
proof fn lemma_clog_half(m: nat)
    requires
        m >= 2,
    ensures
        clog(m / 2) + 1 <= clog(m),
{
    assert(clog(m) == 1 + clog(((m + 1) / 2) as nat));
    lemma_clog_mono(m / 2, ((m + 1) / 2) as nat);
}

/// **Where the name `t[a..b]` is among the strictly ordered names of `v`** (spans in `o`), if it is
/// there: a binary search. At most `(clog(|v|) + 1) * (b - a + 3) + 1` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub fn find_att(o: &[u32], v: &[Att], t: &[u32], a: usize, b: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        strict(o@, v@),
        spans_ok(o@, v@, 0, v@.len() as int),
        a <= b <= t@.len(),
    ensures
        match r.0 {
            Some(i) => i < v@.len() && att_name(o@, v@[i as int]) == t@.subrange(a as int, b as int),
            None => forall|i: int| 0 <= i < v@.len() ==> att_name(o@, #[trigger] v@[i]) != t@.subrange(a as int, b as int),
        },
        r.1@ <= (clog(v@.len() as nat) + 1) * (b - a + 3) + 1,
{
    let ghost key = t@.subrange(a as int, b as int);
    let n = v.len();
    let mut lo: usize = 0;
    let mut hi: usize = n;
    let ghost mut it: nat = 0;
    let ghost mut cost: nat = 0;
    let ghost lg = clog(n as nat);
    while lo < hi
        invariant
            n == v@.len(),
            strict(o@, v@),
            spans_ok(o@, v@, 0, n as int),
            a <= b <= t@.len(),
            key == t@.subrange(a as int, b as int),
            lg == clog(n as nat),
            lo <= hi <= n,
            forall|x: int| 0 <= x < lo ==> lex_lt(att_name(o@, #[trigger] v@[x]), key),
            forall|x: int| hi <= x < n ==> lex_lt(key, att_name(o@, #[trigger] v@[x])),
            hi > lo ==> it + clog((hi - lo) as nat) <= lg,
            hi == lo ==> it <= lg + 1,
            cost <= it * (b - a + 3),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        proof {
            assert(v@[mid as int].start <= v@[mid as int].name_end <= o@.len());
        }
        let (le, eq, Ghost(cc)) = cmp2(o, v[mid].start, v[mid].name_end, t, a, b);
        let ghost m0 = (hi - lo) as nat;
        proof {
            assert(cc <= b - a + 2);
            assert(it * (b - a + 3) + (b - a + 3) == (it + 1) * (b - a + 3)) by (nonlinear_arith);
        }
        if eq {
            proof {
                assert(it + 1 <= lg + 1);
                assert((it + 1) * (b - a + 3) <= (lg + 1) * (b - a + 3)) by (nonlinear_arith)
                    requires
                        it + 1 <= lg + 1,
                        b - a + 3 >= 0,
                ;
            }
            return (Some(mid), Ghost(cost + cc + 2));
        }
        let ghost nm_mid = att_name(o@, v@[mid as int]);
        if le {
            proof {
                assert forall|x: int| 0 <= x < mid + 1 implies lex_lt(att_name(o@, #[trigger] v@[x]), key) by {
                    if x < lo {
                    } else if x < mid {
                        assert(lex_le(att_name(o@, v@[x]), nm_mid) && att_name(o@, v@[x]) != nm_mid);
                        lemma_lex_trans(att_name(o@, v@[x]), nm_mid, key);
                        if att_name(o@, v@[x]) == key {
                            lemma_lex_antisym(nm_mid, key);
                        }
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                lemma_lex_total(nm_mid, key);
                assert forall|x: int| mid <= x < n implies lex_lt(key, att_name(o@, #[trigger] v@[x])) by {
                    if x >= hi {
                    } else if x > mid {
                        assert(lex_le(nm_mid, att_name(o@, v@[x])) && nm_mid != att_name(o@, v@[x]));
                        lemma_lex_trans(key, nm_mid, att_name(o@, v@[x]));
                        if att_name(o@, v@[x]) == key {
                            lemma_lex_antisym(nm_mid, key);
                        }
                    }
                }
            }
            hi = mid;
        }
        proof {
            let m1 = (hi - lo) as nat;
            assert(m1 <= m0 / 2);
            if m0 >= 2 {
                lemma_clog_half(m0);
                lemma_clog_mono(m1, m0 / 2);
            }
            it = it + 1;
            cost = cost + cc + 1;
        }
    }
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies att_name(o@, #[trigger] v@[i]) != key by {}
        assert(it * (b - a + 3) <= (lg + 1) * (b - a + 3)) by (nonlinear_arith)
            requires
                it <= lg + 1,
                b - a + 3 >= 0,
        ;
    }
    (None, Ghost(cost + 1))
}

} // verus!
