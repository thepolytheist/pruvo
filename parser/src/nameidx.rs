//! An index over a sorted list of names (`badnames::Names`), so that a document that refers to the
//! same entities again and again finds each in one comparison instead of a binary search. An entry
//! is only a guess, compared with the name before it is used, so nothing about the index has to
//! be proven: a wrong or missing one costs a search.

#[cfg(verus_only)]
use crate::atts::att_name;
use crate::badnames::Names;
use crate::entdecl::find_pos;
#[cfg(verus_only)]
use crate::entdecl::in_list;
use crate::sortnames::cmp2;
#[cfg(verus_only)]
use crate::sortnames::{clog, sorted_perm, spans_ok};
use vstd::prelude::*;

verus! {

/// How many places an index has.
const PLACES: usize = 512;

/// The fewest names an index is made for, which pay for its places.
const MIN_NAMES: usize = 16;

/// The place of the name `t[a0..a1]`, from its last three characters: most documents' entity names
/// differ there.
#[inline(always)]
fn place(t: &[u32], a0: usize, a1: usize) -> (r: usize)
    requires
        a0 <= a1 <= t@.len(),
    ensures
        r < PLACES,
{
    let c1 = if a1 - a0 >= 1 { t[a1 - 1] } else { 0 };
    let c2 = if a1 - a0 >= 2 { t[a1 - 2] } else { 0 };
    let c3 = if a1 - a0 >= 3 { t[a1 - 3] } else { 0 };
    // By 11, two digits after a letter never share a place.
    c1.wrapping_add(c2.wrapping_mul(11)).wrapping_add(c3.wrapping_mul(121)) as usize % PLACES
}

/// An index of the names `nl`: the position in `nl.v` of one of the names with each place. Empty
/// for fewer than `MIN_NAMES`. A step per place and two per name.
pub fn index_of(nl: &Names) -> (r: (Vec<usize>, Ghost<nat>))
    requires
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
    ensures
        r.1@ <= 34 * nl.v@.len() + 1,
{
    if nl.v.len() < MIN_NAMES {
        return (Vec::new(), Ghost(1));
    }
    let mut h: Vec<usize> = vec![0; PLACES];
    let mut k: usize = 0;
    while k < nl.v.len()
        invariant
            k <= nl.v@.len(),
            h@.len() == PLACES,
            spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        decreases nl.v@.len() - k,
    {
        let a = nl.v[k];
        let p = place(nl.u.as_slice(), a.start, a.name_end);
        h.set(p, k);
        k += 1;
    }
    (h, Ghost((PLACES + 2 * nl.v@.len()) as nat))
}

/// `entdecl::find_pos` in `nl`, looking first where its index says: a comparison more.
#[inline]
pub fn find_name(nl: &Names, t: &[u32], a0: usize, a1: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        sorted_perm(nl.u@, nl.v@, nl.s@, 0, nl.v@.len() as int),
        spans_ok(nl.u@, nl.v@, 0, nl.v@.len() as int),
        a0 <= a1 <= t@.len(),
    ensures
        match r.0 {
            Some(x) => x < nl.v@.len() && att_name(nl.u@, nl.v@[x as int]) == t@.subrange(a0 as int, a1 as int),
            None => !in_list(nl.u@, nl.v@, t@.subrange(a0 as int, a1 as int)),
        },
        r.1@ <= (clog(nl.v@.len() as nat) + 1) * (a1 - a0 + 4) + 1 + (a1 - a0 + 3),
{
    let ghost mut cost: nat = 0;
    if nl.h.len() == PLACES {
        let p = place(t, a0, a1);
        let x = nl.h[p];
        if x < nl.v.len() {
            let v = nl.v[x];
            let (_, same, Ghost(c)) = cmp2(nl.u.as_slice(), v.start, v.name_end, t, a0, a1);
            proof {
                cost = c;
            }
            if same {
                proof {
                    assert((clog(nl.v@.len() as nat) + 1) * (a1 - a0 + 4) >= 0) by (nonlinear_arith)
                        requires
                            a0 <= a1,
                    ;
                }
                return (Some(x), Ghost(cost));
            }
        }
    }
    let (p, Ghost(c)) = find_pos(nl.u.as_slice(), nl.v.as_slice(), nl.s.as_slice(), t, a0, a1);
    (p, Ghost(cost + c))
}

} // verus!
