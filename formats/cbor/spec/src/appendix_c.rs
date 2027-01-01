//! RFC 8949, Appendix C, Figure 1: the RFC's pseudocode for checking that an item is well-formed.
//!
//! It is transcribed on its own, step for step, and `interp::appendix_c` proves that it accepts the same
//! bytes as `item::write` (`outcome::well_formed`). Nothing else uses it: two accounts of one format
//! that must agree are the check.
//!
//! The pseudocode takes bytes off the front of the input. Here `i` is how many are gone. A function
//! gives `None` where the pseudocode fails, and else its result and the new `i`. The pseudocode takes at
//! least one byte in every call, and the tests `i < j <= x.len()` say so again only to show that it ends.

#[cfg(verus_only)]
use crate::read::number;
use vstd::prelude::*;

verus! {

/// `take(n)`, when `n` bytes are available at `i`.
pub open spec fn can_take(x: Seq<u8>, i: int, n: int) -> bool {
    i + n <= x.len()
}

/// `uint(take(n))`.
pub open spec fn uint(x: Seq<u8>, i: int, n: int) -> int {
    number(x.subrange(i, i + n)) as int
}

/// How many bytes `switch (ai)` takes: 1, 2, 4 or 8 for 24 to 27, and none below 24.
pub open spec fn ai_bytes(ai: int) -> int {
    if ai == 24 {
        1
    } else if ai == 25 {
        2
    } else if ai == 26 {
        4
    } else if ai == 27 {
        8
    } else {
        0
    }
}

/// `well_formed(breakable)`: the major type of a definite-length item, 99 for an indefinite-length one,
/// and -1 for a "break" when `breakable` is set.
pub open spec fn well_formed_c(x: Seq<u8>, i: int, breakable: bool) -> Option<(int, int)>
    decreases x.len() - i, 0nat,
{
    if !can_take(x, i, 1) {
        None
    } else {
        // process initial bytes
        let ib = x[i] as int;
        let mt = ib / 32;
        let ai = ib % 32;
        if ai == 28 || ai == 29 || ai == 30 {
            None
        } else if ai == 31 {
            well_formed_indefinite(x, i + 1, mt, breakable)
        } else if !can_take(x, i + 1, ai_bytes(ai)) {
            None
        } else {
            let j = i + 1 + ai_bytes(ai);
            let val = if ai < 24 {
                ai
            } else {
                uint(x, i + 1, ai_bytes(ai))
            };
            // process content
            if mt == 2 || mt == 3 {
                if can_take(x, j, val) {
                    Some((mt, j + val))
                } else {
                    None
                }
            } else if mt == 4 {
                match repeat(x, j, val as nat) {
                    Some(k) => Some((mt, k)),
                    None => None,
                }
            } else if mt == 5 {
                match repeat(x, j, (val * 2) as nat) {
                    Some(k) => Some((mt, k)),
                    None => None,
                }
            } else if mt == 6 {
                match well_formed_c(x, j, false) {
                    Some((_, k)) => Some((mt, k)),
                    None => None,
                }
            } else if mt == 7 && ai == 24 && val < 32 {
                None
            } else {
                Some((mt, j))
            }
        }
    }
}

/// `for (i = 0; i < n; i++) well_formed();`
pub open spec fn repeat(x: Seq<u8>, i: int, n: nat) -> Option<int>
    decreases x.len() - i, 1nat,
{
    if n == 0 {
        Some(i)
    } else {
        match well_formed_c(x, i, false) {
            Some((_, j)) => if i < j <= x.len() {
                repeat(x, j, (n - 1) as nat)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `well_formed_indefinite(mt, breakable)`.
pub open spec fn well_formed_indefinite(x: Seq<u8>, i: int, mt: int, breakable: bool) -> Option<(int, int)>
    decreases x.len() - i, 3nat,
{
    if mt == 2 || mt == 3 {
        match while_chunks(x, i, mt) {
            Some(j) => Some((99, j)),
            None => None,
        }
    } else if mt == 4 {
        match while_items(x, i) {
            Some(j) => Some((99, j)),
            None => None,
        }
    } else if mt == 5 {
        match while_pairs(x, i) {
            Some(j) => Some((99, j)),
            None => None,
        }
    } else if mt == 7 && breakable {
        Some((-1, i))
    } else {
        None
    }
}

/// `while ((it = well_formed(true)) != -1) if (it != mt) fail();`
pub open spec fn while_chunks(x: Seq<u8>, i: int, mt: int) -> Option<int>
    decreases x.len() - i, 1nat,
{
    match well_formed_c(x, i, true) {
        Some((it, j)) => if it == -1 {
            Some(j)
        } else if it != mt {
            None
        } else if i < j <= x.len() {
            while_chunks(x, j, mt)
        } else {
            None
        },
        None => None,
    }
}

/// `while (well_formed(true) != -1);`
pub open spec fn while_items(x: Seq<u8>, i: int) -> Option<int>
    decreases x.len() - i, 1nat,
{
    match well_formed_c(x, i, true) {
        Some((it, j)) => if it == -1 {
            Some(j)
        } else if i < j <= x.len() {
            while_items(x, j)
        } else {
            None
        },
        None => None,
    }
}

/// `while (well_formed(true) != -1) well_formed();`
pub open spec fn while_pairs(x: Seq<u8>, i: int) -> Option<int>
    decreases x.len() - i, 1nat,
{
    match well_formed_c(x, i, true) {
        Some((it, j)) => if it == -1 {
            Some(j)
        } else if i < j <= x.len() {
            match well_formed_c(x, j, false) {
                Some((_, k)) => if j < k <= x.len() {
                    while_pairs(x, k)
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// "The data is well-formed if and only if" the pseudocode does not fail and "no bytes are left in the
/// input".
pub open spec fn accepts(x: Seq<u8>) -> bool {
    match well_formed_c(x, 0, false) {
        Some((_, j)) => j == x.len(),
        None => false,
    }
}

} // verus!
