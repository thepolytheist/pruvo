//! Numbers, heads and sequences at a position: the lemmas the other proofs share.

#[cfg(verus_only)]
use crate::item::*;
#[cfg(verus_only)]
use crate::read::*;
use vstd::prelude::*;

verus! {

/// `s` is in `x` at position `i`.
pub open spec fn at(x: Seq<u8>, i: int, s: Seq<u8>) -> bool {
    0 <= i && i + s.len() <= x.len() && x.subrange(i, i + s.len()) =~= s
}

pub proof fn lemma_at_add(x: Seq<u8>, i: int, a: Seq<u8>, b: Seq<u8>)
    ensures
        at(x, i, a + b) <==> at(x, i, a) && at(x, i + a.len(), b),
{
    if at(x, i, a + b) {
        assert forall|k: int| 0 <= k < a.len() implies x[i + k] == a[k] by {
            assert(x.subrange(i, i + (a + b).len())[k] == (a + b)[k]);
        }
        assert forall|k: int| 0 <= k < b.len() implies x[i + a.len() + k] == b[k] by {
            assert(x.subrange(i, i + (a + b).len())[a.len() + k] == (a + b)[a.len() + k]);
        }
    }
    if at(x, i, a) && at(x, i + a.len(), b) {
        assert forall|k: int| 0 <= k < (a + b).len() implies x[i + k] == (a + b)[k] by {
            if k < a.len() {
                assert(x.subrange(i, i + a.len())[k] == a[k]);
            } else {
                assert(x.subrange(i + a.len(), i + a.len() + b.len())[k - a.len()] == b[k - a.len()]);
            }
        }
    }
}

pub proof fn lemma_at_one(x: Seq<u8>, i: int, b: u8)
    ensures
        at(x, i, seq![b]) <==> 0 <= i < x.len() && x[i] == b,
{
    if at(x, i, seq![b]) {
        assert(x.subrange(i, i + 1)[0] == seq![b][0]);
    }
}

/// `256^k`.
pub open spec fn pow256(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        256 * pow256((k - 1) as nat)
    }
}

pub proof fn lemma_pow256()
    ensures
        pow256(1) == 0x100,
        pow256(2) == 0x1_0000,
        pow256(4) == 0x1_0000_0000,
        pow256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(pow256, 9);
}

pub proof fn lemma_big_endian(n: nat, k: nat)
    requires
        n < pow256(k),
    ensures
        big_endian(n, k).len() == k,
        number(big_endian(n, k)) == n,
    decreases k,
{
    if k > 0 {
        let p = pow256((k - 1) as nat);
        assert(n / 256 < p) by (nonlinear_arith)
            requires
                n < 256 * p,
        ;
        lemma_big_endian(n / 256, (k - 1) as nat);
        let s = big_endian(n / 256, (k - 1) as nat);
        assert(s.push((n % 256) as u8).drop_last() =~= s);
    }
}

pub proof fn lemma_number(s: Seq<u8>)
    ensures
        number(s) < pow256(s.len()),
        big_endian(number(s), s.len()) =~= s,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_number(s.drop_last());
        let m = number(s.drop_last());
        let d = s.last() as nat;
        assert((m * 256 + d) / 256 == m && (m * 256 + d) % 256 == d) by (nonlinear_arith)
            requires
                d < 256,
        ;
    }
}

/// The two parts of an initial byte.
pub proof fn lemma_initial(m: int, ai: int)
    requires
        0 <= m < 8,
        0 <= ai < 32,
    ensures
        major(initial_byte(m, ai)) == m,
        info(initial_byte(m, ai)) == ai,
{
}

pub proof fn lemma_initial_back(b: u8)
    ensures
        0 <= major(b) < 8,
        0 <= info(b) < 32,
        initial_byte(major(b), info(b)) == b,
        b == 0xFF <==> major(b) == 7 && info(b) == 31,
{
}

pub proof fn lemma_head_len(m: int, w: Width, n: nat)
    requires
        fits(w, n),
    ensures
        head(m, w, n).len() == 1 + width_bytes(w),
        head(m, w, n)[0] == initial_byte(m, width_info(w, n)),
{
    lemma_pow256();
    if !(w is Direct) {
        lemma_big_endian(n, width_bytes(w));
    }
}

/// The head of `n` in this width is at `i` exactly when reading one there gives `n` in this width.
pub proof fn lemma_argument_of_head(x: Seq<u8>, i: int, m: int, w: Width, n: nat)
    requires
        0 <= m < 8,
        fits(w, n),
        at(x, i, head(m, w, n)),
    ensures
        0 <= i < x.len(),
        major(x[i]) == m,
        info(x[i]) == width_info(w, n),
        info(x[i]) < 28,
        read_argument(x, i) == Ok::<Argument, crate::rules::Rule>(
            Argument { width: w, value: n, end: i + head(m, w, n).len() },
        ),
{
    let b = initial_byte(m, width_info(w, n));
    let rest = big_endian(n, width_bytes(w));
    lemma_head_len(m, w, n);
    lemma_initial(m, width_info(w, n));
    lemma_at_add(x, i, seq![b], rest);
    lemma_at_one(x, i, b);
    lemma_pow256();
    if !(w is Direct) {
        lemma_big_endian(n, width_bytes(w));
        assert(x.subrange(i + 1, i + 1 + width_bytes(w)) =~= rest);
    }
}

pub proof fn lemma_head_of_argument(x: Seq<u8>, i: int)
    requires
        0 <= i < x.len(),
        info(x[i]) < 28,
        read_argument(x, i) is Ok,
    ensures
        ({
            let a = read_argument(x, i)->Ok_0;
            &&& fits(a.width, a.value)
            &&& i < a.end <= x.len()
            &&& at(x, i, head(major(x[i]), a.width, a.value))
            &&& head(major(x[i]), a.width, a.value).len() == a.end - i
        }),
{
    let a = read_argument(x, i)->Ok_0;
    lemma_initial_back(x[i]);
    lemma_pow256();
    let rest = x.subrange(i + 1, a.end);
    lemma_number(rest);
    lemma_at_one(x, i, x[i]);
    if a.width is Direct {
        assert(big_endian(a.value, 0) =~= rest);
    }
    lemma_at_add(x, i, seq![x[i]], big_endian(a.value, width_bytes(a.width)));
    lemma_head_len(major(x[i]), a.width, a.value);
}

} // verus!
