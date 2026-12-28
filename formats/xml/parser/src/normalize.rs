//! The normalize stage (decision 0018, section 1): the decoded characters with their line ends
//! normalized, XML 1.0 (Fifth Edition) §2.11, proven equal to the spec's `normalize::le_norm`.
//!
//! The work is done in place, in the buffer the decode stage returned: normalization never
//! lengthens the text, so each character is written at or before the place it is read from, and
//! the buffer is cut to the new length at the end. Nothing is allocated.

#[cfg(verus_only)]
use crate::decode::no_cr;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::normalize::lemma_le_norm_step;
#[cfg(verus_only)]
use pruvo_xml_spec::normalize::le_norm;
use vstd::prelude::*;

verus! {

/// A text with no carriage return is its own normal form.
proof fn lemma_no_cr(s: Seq<u32>)
    requires
        forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] != 0x0D,
    ensures
        le_norm(s) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.subrange(1, s.len() as int);
        assert forall|k: int| 0 <= k < r.len() implies #[trigger] r[k] != 0x0D by {
            assert(r[k] == s[k + 1]);
        }
        lemma_no_cr(r);
        assert(s[0] != 0x0D);
        assert(le_norm(s) =~= s);
    } else {
        assert(le_norm(s) =~= s);
    }
}

/// The text `s` with its line ends normalized: `le_norm(s)`, computed in place. Each character of
/// `s` is read once, and each iteration reads one or two, writes one and costs two steps (the
/// iteration and the write); cutting the buffer at the end costs one. A text with no carriage
/// return, the usual case, is its own normal form and is not read: `cr` says whether it may have
/// one, which the decode stage found.
pub fn le_norm_in_place(s: Vec<u32>, cr: bool) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        !cr ==> no_cr(s@),
    ensures
        r.0@ == le_norm(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    let ghost s0 = s@;
    let n = s.len();
    if !cr {
        proof {
            lemma_no_cr(s0);
        }
        return (s, Ghost(1));
    }
    let mut v = s;
    let mut i: usize = 0;
    let mut w: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(s0.subrange(0, n as int) =~= s0);
        assert(v@.subrange(0, 0) + le_norm(s0.subrange(0, n as int)) =~= le_norm(s0));
    }
    while i < n
        invariant
            n == s0.len(),
            v@.len() == n,
            w <= i <= n,
            // The part not yet read is untouched.
            v@.subrange(i as int, n as int) == s0.subrange(i as int, n as int),
            // The part written, then the rest normalized, is the whole text normalized.
            v@.subrange(0, w as int) + le_norm(s0.subrange(i as int, n as int)) == le_norm(s0),
            cost <= 2 * i,
        decreases n - i,
    {
        proof {
            lemma_le_norm_step(s0, i as int);
            assert(v@[i as int] == s0[i as int]) by {
                assert(v@.subrange(i as int, n as int)[0] == s0.subrange(i as int, n as int)[0]);
            }
            if i + 1 < n {
                assert(v@[i + 1] == s0[i + 1]) by {
                    assert(v@.subrange(i as int, n as int)[1] == s0.subrange(i as int, n as int)[1]);
                }
            }
        }
        let ghost v0 = v@;
        let c = v[i];
        let (out, step) = if c == 0x0D {
            if i + 1 < n && v[i + 1] == 0x0A {
                (0x0Au32, 2usize)
            } else {
                (0x0Au32, 1usize)
            }
        } else {
            (c, 1usize)
        };
        v.set(w, out);
        proof {
            cost = cost + 2;
            assert(v@ == v0.update(w as int, out));
            assert(v@.subrange(0, w + 1) =~= v0.subrange(0, w as int) + seq![out]);
            assert(v@.subrange((i + step) as int, n as int) =~= v0.subrange(
                (i + step) as int,
                n as int,
            ));
            assert(v0.subrange((i + step) as int, n as int) =~= v0.subrange(
                i as int,
                n as int,
            ).subrange(step as int, (n - i) as int));
            assert(s0.subrange((i + step) as int, n as int) =~= s0.subrange(
                i as int,
                n as int,
            ).subrange(step as int, (n - i) as int));
            assert(v@.subrange(0, w + 1) + le_norm(s0.subrange((i + step) as int, n as int))
                =~= v0.subrange(0, w as int) + le_norm(s0.subrange(i as int, n as int)));
        }
        w += 1;
        i += step;
    }
    v.truncate(w);
    proof {
        cost = cost + 1;
        assert(s0.subrange(n as int, n as int) =~= Seq::<u32>::empty());
        assert(v@ =~= v@ + le_norm(Seq::<u32>::empty()));
    }
    (v, Ghost(cost))
}

} // verus!
