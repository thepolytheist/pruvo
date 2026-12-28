//! One form for equal numbers: decimal digits from the last to the first, without zeros that say nothing.
//!
//! An integer has its sign and digits, whatever the base it is written in. A float has its sign, the digits of its
//! mantissa from the last that is not 0, and the power of ten that they are multiplied by, which is an integer of
//! any size. So `1.50e3` and `15e2` have the same form.

#[cfg(verus_only)]
use crate::blank::lemma_cend;
use crate::chars::hex;
use crate::types::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::hex_digit;
#[cfg(verus_only)]
use pruvo_yaml_spec::value::*;
use vstd::prelude::*;

verus! {

// --- Digits ---------------------------------------------------------------------------------------

/// The number whose decimal digits are `ds`, the last one first.
pub open spec fn le(ds: Seq<u32>) -> int
    decreases ds.len(),
{
    if ds.len() == 0 {
        0
    } else {
        le(ds.drop_last()) + ds.last() * ten_to((ds.len() - 1) as nat)
    }
}

pub open spec fn decimal_digits(ds: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < ds.len() ==> #[trigger] ds[i] < 10
}

/// The first digit of the number is not 0.
pub open spec fn trimmed(ds: Seq<u32>) -> bool {
    decimal_digits(ds) && (ds.len() > 0 ==> ds.last() != 0)
}

/// The digits of `n`.
pub open spec fn digits_of(n: int) -> Seq<u32>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        seq![(n % 10) as u32] + digits_of(n / 10)
    }
}

pub proof fn lemma_ten(n: nat)
    ensures
        ten_to(n) >= 1,
        ten_to(n + 1) == 10 * ten_to(n),
        ten_to(0) == 1,
    decreases n,
{
    if n > 0 {
        lemma_ten((n - 1) as nat);
    }
}

pub proof fn lemma_ten_add(a: nat, b: nat)
    ensures
        ten_to(a + b) == ten_to(a) * ten_to(b),
    decreases a,
{
    if a > 0 {
        lemma_ten_add((a - 1) as nat, b);
        lemma_ten((a - 1) as nat);
        lemma_ten((a + b - 1) as nat);
        assert(((a - 1) as nat) + b == (a + b - 1) as nat);
        assert(ten_to(a) * ten_to(b) == 10 * (ten_to((a - 1) as nat) * ten_to(b))) by (nonlinear_arith)
            requires
                ten_to(a) == 10 * ten_to((a - 1) as nat),
        ;
    } else {
        lemma_ten(0);
        assert(1 * ten_to(b) == ten_to(b));
    }
}

pub proof fn lemma_le_push(ds: Seq<u32>, d: u32)
    ensures
        le(ds.push(d)) == le(ds) + d * ten_to(ds.len()),
{
    assert(ds.push(d).drop_last() =~= ds);
}

/// The last digit of the number, and the number without it.
pub proof fn lemma_le_front(ds: Seq<u32>)
    requires
        ds.len() > 0,
    ensures
        le(ds) == ds[0] + 10 * le(ds.drop_first()),
    decreases ds.len(),
{
    let r = ds.drop_first();
    if ds.len() == 1 {
        assert(le(ds.drop_last()) == 0);
        assert(ds.last() * ten_to(0) == ds.last());
        assert(le(r) == 0);
    } else {
        let n = (ds.len() - 1) as nat;
        lemma_le_front(ds.drop_last());
        assert(ds.drop_last().drop_first() =~= r.drop_last());
        lemma_ten((n - 1) as nat);
        assert(ds.last() * ten_to(n) == 10 * (ds.last() * ten_to((n - 1) as nat))) by (nonlinear_arith)
            requires
                ten_to(n) == 10 * ten_to((n - 1) as nat),
        ;
    }
}

pub proof fn lemma_le_range(ds: Seq<u32>)
    requires
        decimal_digits(ds),
    ensures
        0 <= le(ds) < ten_to(ds.len()),
    decreases ds.len(),
{
    if ds.len() > 0 {
        let n = (ds.len() - 1) as nat;
        lemma_le_range(ds.drop_last());
        lemma_ten(n);
        let d = ds.last() as int;
        assert(0 <= d * ten_to(n) <= 9 * ten_to(n)) by (nonlinear_arith)
            requires
                0 <= d <= 9,
                ten_to(n) >= 1,
        ;
    }
}

/// Digits without zeros before them are the digits of their number.
pub proof fn lemma_trimmed(ds: Seq<u32>)
    requires
        trimmed(ds),
    ensures
        ds == digits_of(le(ds)),
        ds.len() > 0 ==> le(ds) > 0,
    decreases ds.len(),
{
    if ds.len() > 0 {
        let r = ds.drop_first();
        lemma_le_front(ds);
        lemma_le_range(r);
        if r.len() > 0 {
            assert(r.last() == ds.last());
        }
        assert(trimmed(r));
        lemma_trimmed(r);
        let n = le(ds);
        assert(n % 10 == ds[0] && n / 10 == le(r));
        assert(n > 0);
        assert(ds =~= seq![ds[0]] + r);
    } else {
        assert(ds =~= Seq::empty());
    }
}

pub proof fn lemma_digits_same(a: int, b: int)
    requires
        a >= 0,
        b >= 0,
    ensures
        digits_of(a) == digits_of(b) <==> a == b,
        decimal_digits(digits_of(a)),
        a > 0 <==> digits_of(a).len() > 0,
    decreases a,
{
    if a > 0 {
        let x = digits_of(a);
        lemma_digits_same(a / 10, b / 10);
        assert(x.drop_first() =~= digits_of(a / 10));
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] < 10 by {
            if i > 0 {
                assert(x[i] == x.drop_first()[i - 1]);
            }
        }
        if b > 0 {
            let y = digits_of(b);
            assert(y.drop_first() =~= digits_of(b / 10));
            assert(x[0] == a % 10 && y[0] == b % 10);
        }
    }
}

// --- Arithmetic -----------------------------------------------------------------------------------

/// The number `ds` times `base`, and `c` more.
pub fn mul_add(ds: Vec<u32>, base: usize, c: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        trimmed(ds@),
        1 <= base <= 16,
        c <= usize::MAX / 2,
    ensures
        trimmed(r.0@),
        le(r.0@) == le(ds@) * base + c,
        c <= 15 ==> r.0@.len() <= ds@.len() + 2,
        base == 1 ==> r.0@.len() <= ds@.len() + c,
        r.1@ == r.0@.len(),
{
    let ghost all = ds@;
    let mut ds = ds;
    let n = ds.len();
    let mut carry = c;
    let mut i: usize = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        lemma_ten(0);
        assert(carry * ten_to(0) == carry);
    }
    while i < n
        invariant
            i <= n,
            n == all.len(),
            ds@.len() == n,
            trimmed(all),
            1 <= base <= 16,
            c <= usize::MAX / 2,
            carry <= usize::MAX / 2,
            c <= 15 ==> carry <= 15,
            base == 1 ==> carry <= c,
            forall|k: int| i <= k < n ==> #[trigger] ds@[k] == all[k],
            forall|k: int| 0 <= k < i ==> #[trigger] ds@[k] < 10,
            le(ds@.take(i as int)) + carry * ten_to(i as nat) == le(all.take(i as int)) * base + c,
            i > 0 ==> carry > 0 || ds@[i - 1] != 0 || all[i - 1] == 0,
        decreases n - i,
    {
        let ghost before = ds@;
        let d = ds[i];
        assert(d == all[i as int] && d < 10);
        assert(d as int * base as int <= 9 * 16) by (nonlinear_arith)
            requires
                0 <= d <= 9,
                0 <= base <= 16,
        ;
        assert(0 <= d as int * base as int);
        let s = d as usize * base + carry;
        ds.set(i, (s % 10) as u32);
        proof {
            let p = ten_to(i as nat);
            let x = (s % 10) as int;
            let y = (s / 10) as int;
            lemma_ten(i as nat);
            assert(ds@.take(i + 1) =~= before.take(i as int).push((s % 10) as u32));
            assert(all.take(i + 1) =~= all.take(i as int).push(d));
            lemma_le_push(before.take(i as int), (s % 10) as u32);
            lemma_le_push(all.take(i as int), d);
            assert(x + 10 * y == d * base + carry);
            assert(x * p + y * (10 * p) == (d * p) * base + carry * p) by (nonlinear_arith)
                requires
                    x + 10 * y == d * base + carry,
            ;
            assert((le(all.take(i as int)) + d * p) * base == le(all.take(i as int)) * base + (d * p) * base) by (nonlinear_arith);
            if carry == 0 && base == 1 {
                assert(s == d);
            }
            if d != 0 {
                assert(d * base >= 1) by (nonlinear_arith)
                    requires
                        d >= 1,
                        base >= 1,
                ;
            }
        }
        carry = s / 10;
        i += 1;
    }
    proof {
        assert(ds@.take(n as int) =~= ds@);
        assert(all.take(n as int) =~= all);
    }
    while carry > 0
        invariant
            c <= usize::MAX / 2,
            carry <= usize::MAX / 2,
            decimal_digits(ds@),
            le(ds@) + carry * ten_to(ds@.len()) == le(all) * base + c,
            ds@.len() > 0 ==> carry > 0 || ds@.last() != 0,
            c <= 15 ==> carry <= 15 && ds@.len() <= n + 2 && (carry > 0 ==> ds@.len() == n || (ds@.len() == n + 1 && carry <= 1)),
            base == 1 ==> ds@.len() + carry <= n + c,
        decreases carry,
    {
        let ghost before = ds@;
        let d = (carry % 10) as u32;
        ds.push(d);
        proof {
            let p = ten_to(before.len());
            let y = (carry / 10) as int;
            lemma_ten(before.len());
            lemma_le_push(before, d);
            assert(d * p + y * (10 * p) == carry * p) by (nonlinear_arith)
                requires
                    d + 10 * y == carry,
            ;
        }
        carry /= 10;
    }
    let ghost g = ds@.len();
    (ds, Ghost(g))
}

/// Takes zeros off the start of a number.
fn trim(ds: Vec<u32>) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        decimal_digits(ds@),
    ensures
        trimmed(r.0@),
        le(r.0@) == le(ds@),
        r.0@.len() <= ds@.len(),
        r.1@ <= ds@.len(),
{
    let ghost n = ds@.len();
    let mut ds = ds;
    let ghost all = le(ds@);
    let ghost mut cost: nat = 0;
    while !ds.is_empty() && ds[ds.len() - 1] == 0
        invariant
            decimal_digits(ds@),
            le(ds@) == all,
            cost + ds@.len() == n,
        decreases ds@.len(),
    {
        proof {
            assert(le(ds@) == le(ds@.drop_last()) + 0 * ten_to((ds@.len() - 1) as nat));
            assert(0 * ten_to((ds@.len() - 1) as nat) == 0);
            cost = cost + 1;
        }
        let _ = ds.pop();
    }
    (ds, Ghost(cost))
}

/// The number `ds` less `k`.
#[allow(clippy::manual_div_ceil)]
fn less(ds: Vec<u32>, k: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        trimmed(ds@),
        k <= usize::MAX / 2,
        le(ds@) >= k,
    ensures
        trimmed(r.0@),
        le(r.0@) == le(ds@) - k,
        r.0@.len() <= ds@.len(),
        r.1@ <= 2 * ds@.len(),
{
    let ghost all = ds@;
    let mut ds = ds;
    let n = ds.len();
    let mut b = k;
    let mut i: usize = 0;
    proof {
        assert(all.take(0) =~= Seq::empty());
        lemma_ten(0);
        assert(b * ten_to(0) == b);
    }
    while i < n
        invariant
            i <= n,
            n == all.len(),
            ds@.len() == n,
            trimmed(all),
            k <= usize::MAX / 2,
            b <= usize::MAX / 2,
            forall|j: int| i <= j < n ==> #[trigger] ds@[j] == all[j],
            forall|j: int| 0 <= j < i ==> #[trigger] ds@[j] < 10,
            le(ds@.take(i as int)) - b * ten_to(i as nat) == le(all.take(i as int)) - k,
        decreases n - i,
    {
        let ghost before = ds@;
        let d = ds[i] as usize;
        assert(d == all[i as int] && d < 10);
        let (x, y) = if d >= b {
            (d - b, 0)
        } else {
            let q = (b - d + 9) / 10;
            (d + 10 * q - b, q)
        };
        ds.set(i, x as u32);
        proof {
            let p = ten_to(i as nat);
            lemma_ten(i as nat);
            assert(ds@.take(i + 1) =~= before.take(i as int).push(x as u32));
            assert(all.take(i + 1) =~= all.take(i as int).push(d as u32));
            lemma_le_push(before.take(i as int), x as u32);
            lemma_le_push(all.take(i as int), d as u32);
            assert(x - 10 * y == d - b);
            assert(x * p - y * (10 * p) == d * p - b * p) by (nonlinear_arith)
                requires
                    x - 10 * y == d - b,
            ;
        }
        b = y;
        i += 1;
    }
    proof {
        assert(ds@.take(n as int) =~= ds@);
        assert(all.take(n as int) =~= all);
        lemma_le_range(ds@);
        let p = ten_to(n as nat);
        assert(b == 0) by (nonlinear_arith)
            requires
                le(ds@) < p,
                le(ds@) - b * p >= 0,
                b >= 0,
                p >= 1,
        ;
        assert(b * p == 0);
    }
    let (r, Ghost(g)) = trim(ds);
    (r, Ghost(n as nat + g))
}

/// The number `ds`, if it is at most `k`.
#[allow(clippy::ptr_arg)]
fn at_most(ds: &Vec<u32>, k: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        trimmed(ds@),
    ensures
        match r.0 {
            Some(v) => v == le(ds@) && v <= k,
            None => le(ds@) > k,
        },
        r.1@ <= ds@.len(),
{
    let mut v: usize = 0;
    let mut i = ds.len();
    proof {
        assert(ds@.skip(i as int) =~= Seq::empty());
    }
    while i > 0
        invariant
            i <= ds@.len(),
            trimmed(ds@),
            v == le(ds@.skip(i as int)),
            v <= k,
        decreases i,
    {
        i -= 1;
        proof {
            let s = ds@.skip(i as int);
            assert(s.drop_first() =~= ds@.skip(i + 1));
            assert(s[0] == ds@[i as int]);
            lemma_le_front(s);
            lemma_le_skip(ds@, i as int);
        }
        let d = ds[i] as usize;
        assert(d < 10);
        if v > k / 10 || d > k - v * 10 {
            return (None, Ghost((ds@.len() - i) as nat));
        }
        v = v * 10 + d;
    }
    proof {
        assert(ds@.skip(0) =~= ds@);
    }
    (Some(v), Ghost(ds@.len()))
}

proof fn lemma_le_skip(ds: Seq<u32>, i: int)
    requires
        0 <= i <= ds.len(),
        decimal_digits(ds),
    ensures
        le(ds.skip(i)) <= le(ds),
    decreases i,
{
    if i > 0 {
        let s = ds.skip(i - 1);
        assert(s.drop_first() =~= ds.skip(i));
        lemma_le_front(s);
        lemma_le_range(s.drop_first());
        lemma_le_skip(ds, i - 1);
    } else {
        assert(ds.skip(0) =~= ds);
    }
}

// --- Signed numbers -------------------------------------------------------------------------------

/// An integer: its sign, and its digits from the last to the first. 0 has no sign and no digits.
pub struct Num {
    pub neg: bool,
    pub ds: Vec<u32>,
}

impl Num {
    pub open spec fn wf(&self) -> bool {
        trimmed(self.ds@) && (self.neg ==> self.ds@.len() > 0)
    }

    pub open spec fn value(&self) -> int {
        if self.neg {
            -le(self.ds@)
        } else {
            le(self.ds@)
        }
    }

    fn new(neg: bool, ds: Vec<u32>) -> (r: Num)
        requires
            trimmed(ds@),
        ensures
            r.wf(),
            r.ds == ds,
            r.value() == if neg {
                -le(ds@)
            } else {
                le(ds@)
            },
    {
        let empty = ds.is_empty();
        Num { neg: neg && !empty, ds }
    }
}

/// The sign and the digits of `v`.
pub open spec fn is_num(v: int, neg: bool, ds: Seq<u32>) -> bool {
    neg == (v < 0) && ds == digits_of(if v < 0 {
        -v
    } else {
        v
    })
}

pub proof fn lemma_num(x: Num)
    requires
        x.wf(),
    ensures
        is_num(x.value(), x.neg, x.ds@),
{
    lemma_trimmed(x.ds@);
}

pub proof fn lemma_num_same(v: int, w: int, a: bool, x: Seq<u32>, b: bool, y: Seq<u32>)
    requires
        is_num(v, a, x),
        is_num(w, b, y),
    ensures
        v == w <==> a == b && x == y,
{
    let p = if v < 0 {
        -v
    } else {
        v
    };
    let q = if w < 0 {
        -w
    } else {
        w
    };
    lemma_digits_same(p, q);
}

/// The number `ds`, negative if `neg`, and `up` more and `down` less.
fn shift(neg: bool, ds: Vec<u32>, up: usize, down: usize) -> (r: (Num, Ghost<nat>))
    requires
        trimmed(ds@),
        up <= usize::MAX / 2,
        down <= usize::MAX / 2,
    ensures
        r.0.wf(),
        r.0.value() == (if neg {
            -le(ds@)
        } else {
            le(ds@)
        }) + up - down,
        r.0.ds@.len() <= ds@.len() + up + down,
        r.1@ <= 3 * ds@.len() + up + down,
{
    let (kneg, k) = if up >= down {
        (false, up - down)
    } else {
        (true, down - up)
    };
    if neg == kneg {
        let (r, g) = mul_add(ds, 1, k);
        return (Num::new(neg, r), g);
    }
    let (v, Ghost(g)) = at_most(&ds, k);
    match v {
        Some(v) => {
            let (r, Ghost(g1)) = mul_add(Vec::new(), 1, k - v);
            (Num::new(kneg, r), Ghost(g + g1))
        },
        None => {
            let (r, Ghost(g1)) = less(ds, k);
            (Num::new(neg, r), Ghost(g + g1))
        },
    }
}

// --- Integers -------------------------------------------------------------------------------------

/// The characters from `i` to `j` that count as digits are decimal ones.
pub open spec fn only_decimal(t: Seq<u32>, i: int, j: int) -> bool {
    forall|k: int| i <= k < j && is_ns_hex_digit(#[trigger] t[k]) ==> is_ns_dec_digit(t[k])
}

/// The number that the decimal digits from `lo` to `hi` stand for. What is between them is passed over.
fn decimal(t: &[u32], lo: usize, hi: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        lo <= hi <= t@.len(),
        only_decimal(t@, lo as int, hi as int),
    ensures
        trimmed(r.0@),
        le(r.0@) == digits_value(t@.subrange(lo as int, hi as int), 10),
        r.0@.len() <= hi - lo,
        r.1@ <= 2 * (hi - lo),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i = hi;
    let ghost all = digits_value(t@.subrange(lo as int, hi as int), 10);
    proof {
        lemma_ten(0);
        assert(all * ten_to(0) == all);
    }
    while i > lo
        invariant
            lo <= i <= hi,
            hi <= t@.len(),
            only_decimal(t@, lo as int, hi as int),
            decimal_digits(out@),
            out@.len() <= hi - i,
            digits_value(t@.subrange(lo as int, i as int), 10) * ten_to(out@.len()) + le(out@) == all,
        decreases i,
    {
        i -= 1;
        let c = t[i];
        proof {
            let s = t@.subrange(lo as int, i + 1);
            assert(s.drop_last() =~= t@.subrange(lo as int, i as int));
            assert(s.last() == c);
            assert(is_ns_hex_digit(t@[i as int]) ==> is_ns_dec_digit(t@[i as int]));
        }
        if 0x30 <= c && c <= 0x39 {
            let ghost before = out@;
            out.push(c - 0x30);
            proof {
                let v = digits_value(t@.subrange(lo as int, i as int), 10);
                let p = ten_to(before.len());
                let d = (c - 0x30) as int;
                lemma_ten(before.len());
                lemma_le_push(before, (c - 0x30) as u32);
                assert((v * 10 + d) * p == v * (10 * p) + d * p) by (nonlinear_arith);
            }
        }
    }
    proof {
        assert(t@.subrange(lo as int, i as int) =~= Seq::empty());
        assert(0 * ten_to(out@.len()) == 0);
    }
    let (r, Ghost(g)) = trim(out);
    (r, Ghost((hi - lo) as nat + g))
}

/// The number that the digits of `t` from 2 on stand for in base `base`.
#[allow(clippy::manual_unwrap_or, clippy::manual_unwrap_or_default)]
fn converted(t: &[u32], base: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        base == 8 || base == 16,
        t@.len() >= 2,
        forall|k: int| 2 <= k < t@.len() ==> is_ns_hex_digit(#[trigger] t@[k]) && hex_digit(t@[k]) < base,
    ensures
        trimmed(r.0@),
        le(r.0@) == digits_value(t@.subrange(2, t@.len() as int), base as int),
        r.0@.len() <= 2 * (t@.len() - 2),
        r.1@ <= 3 * (t@.len() - 2) * (t@.len() - 2),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 2;
    let ghost mut cost: nat = 0;
    let ghost n = t@.len() - 2;
    let ghost ds = t@.subrange(2, t@.len() as int);
    proof {
        assert(ds.take(0) =~= Seq::empty());
    }
    while i < t.len()
        invariant
            base == 8 || base == 16,
            2 <= i <= t@.len(),
            n == t@.len() - 2,
            ds == t@.subrange(2, t@.len() as int),
            forall|k: int| 2 <= k < t@.len() ==> is_ns_hex_digit(#[trigger] t@[k]) && hex_digit(t@[k]) < base,
            trimmed(out@),
            le(out@) == digits_value(ds.take(i - 2), base as int),
            out@.len() <= 2 * (i - 2),
            cost <= 3 * n * (i - 2),
        decreases t@.len() - i,
    {
        let d = match hex(t[i]) {
            Some(d) => d,
            None => 0,
        };
        let (r, Ghost(g)) = mul_add(out, base, d as usize);
        out = r;
        proof {
            let s = ds.take(i - 1);
            assert(s.drop_last() =~= ds.take(i - 2));
            assert(s.last() == t@[i as int]);
            cost = cost + g + 1;
            assert(3 * n * (i - 2) + 3 * n == 3 * n * (i - 1)) by (nonlinear_arith);
        }
        i += 1;
    }
    proof {
        assert(ds.take(i - 2) =~= ds);
    }
    (out, Ghost(cost))
}

/// `int_value`.
pub fn int_num(t: &[u32]) -> (r: (Num, Ghost<nat>))
    requires
        is_int(t@),
    ensures
        r.0.wf(),
        r.0.value() == int_value(t@),
        r.0.ds@.len() <= 2 * t@.len(),
        r.1@ <= 2 * t@.len() + if has_prefix(t@) {
            3 * (t@.len() - 2) * (t@.len() - 2)
        } else {
            0
        },
{
    proof {
        lemma_int_10(t@);
        lemma_int_8(t@);
        lemma_int_16(t@);
        lemma_cend(dig(), t@, sign_at(t@, 0));
    }
    let n = t.len();
    if n >= 2 && (t[1] == 0x6F || t[1] == 0x78) {
        proof {
            // It is not decimal.
            if digits_from(t@, sign_at(t@, 0)) {
                assert(dig()(t@[1]));
            }
            if t@[1] == 0x6F {
                assert forall|k: int| 2 <= k < t@.len() implies is_ns_hex_digit(#[trigger] t@[k]) && hex_digit(t@[k]) < 8 by {
                    assert(oct()(t@[k]));
                }
            } else {
                assert forall|k: int| 2 <= k < t@.len() implies is_ns_hex_digit(#[trigger] t@[k]) && hex_digit(t@[k]) < 16 by {
                    assert(hexa()(t@[k]));
                }
            }
        }
        let base: usize = if t[1] == 0x6F {
            8
        } else {
            16
        };
        let (r, Ghost(g)) = converted(t, base);
        return (Num::new(false, r), Ghost(g));
    }
    proof {
        assert(digits_from(t@, sign_at(t@, 0)));
        assert forall|k: int| 0 <= k < n && is_ns_hex_digit(#[trigger] t@[k]) implies is_ns_dec_digit(t@[k]) by {
            if k >= sign_at(t@, 0) {
                assert(dig()(t@[k]));
            }
        }
        assert(t@.subrange(0, n as int) =~= t@);
    }
    let (r, Ghost(g)) = decimal(t, 0, n);
    (Num::new(n > 0 && t[0] == 0x2D, r), Ghost(g))
}

// --- Floats ---------------------------------------------------------------------------------------

/// A float's form: a sign, digits, and the power of ten that they are multiplied by. 0 has no sign, no digits
/// and the power 0.
pub struct Scaled {
    pub neg: bool,
    pub ds: Vec<u32>,
    pub power: Num,
}

impl Scaled {
    pub open spec fn wf(&self) -> bool {
        &&& trimmed(self.ds@)
        &&& self.power.wf()
        &&& self.ds@.len() > 0 ==> self.ds@[0] != 0
        &&& self.ds@.len() == 0 ==> !self.neg && self.power.value() == 0
    }

    /// The number is `a` times ten to the power `i`.
    pub open spec fn stands_for(&self, a: int, i: int) -> bool {
        &&& self.wf()
        &&& self.power.value() >= i || self.ds@.len() == 0
        &&& self.ds@.len() == 0 ==> a == 0
        &&& self.ds@.len() > 0 ==> a == signed(self.neg, le(self.ds@)) * ten_to((self.power.value() - i) as nat)
    }

    pub open spec fn same(&self, b: &Scaled) -> bool {
        self.neg == b.neg && self.ds@ == b.ds@ && self.power.neg == b.power.neg && self.power.ds@ == b.power.ds@
    }
}

pub open spec fn signed(neg: bool, v: int) -> int {
    if neg {
        -v
    } else {
        v
    }
}

/// Two numbers whose last digits are not 0, each with zeros after it, are the same only if the zeros are as many.
proof fn lemma_tens(a: int, i: nat, b: int, j: nat)
    requires
        a % 10 != 0,
        b % 10 != 0,
    ensures
        a * ten_to(i) == b * ten_to(j) <==> a == b && i == j,
    decreases i,
{
    lemma_ten(0);
    assert(a * 1 == a && b * 1 == b);
    if i > 0 && j > 0 {
        let p = ten_to((i - 1) as nat);
        let q = ten_to((j - 1) as nat);
        lemma_ten((i - 1) as nat);
        lemma_ten((j - 1) as nat);
        lemma_tens(a, (i - 1) as nat, b, (j - 1) as nat);
        assert(a * (10 * p) == 10 * (a * p)) by (nonlinear_arith);
        assert(b * (10 * q) == 10 * (b * q)) by (nonlinear_arith);
    } else if i > 0 {
        let p = ten_to((i - 1) as nat);
        lemma_ten((i - 1) as nat);
        assert(a * (10 * p) == 10 * (a * p)) by (nonlinear_arith);
    } else if j > 0 {
        let q = ten_to((j - 1) as nat);
        lemma_ten((j - 1) as nat);
        assert(b * (10 * q) == 10 * (b * q)) by (nonlinear_arith);
    }
}

proof fn lemma_last(x: Scaled)
    requires
        x.wf(),
        x.ds@.len() > 0,
    ensures
        signed(x.neg, le(x.ds@)) % 10 != 0,
        le(x.ds@) > 0,
{
    lemma_le_front(x.ds@);
    lemma_trimmed(x.ds@);
    let r = le(x.ds@.drop_first());
    let d = x.ds@[0] as int;
    assert((d + 10 * r) % 10 == d);
    assert((-(d + 10 * r)) % 10 != 0);
}

/// Two floats are the same number exactly if they have the same form.
pub proof fn lemma_scaled(x: Scaled, a: int, i: int, y: Scaled, b: int, j: int)
    requires
        x.stands_for(a, i),
        y.stands_for(b, j),
    ensures
        same_scaled(a, i, b, j) <==> x.same(&y),
{
    lemma_num(x.power);
    lemma_num(y.power);
    let p = x.power.value();
    let q = y.power.value();
    lemma_num_same(p, q, x.power.neg, x.power.ds@, y.power.neg, y.power.ds@);
    let m = signed(x.neg, le(x.ds@));
    let n = signed(y.neg, le(y.ds@));
    let up = if i >= j {
        (i - j) as nat
    } else {
        0
    };
    let down = if i >= j {
        0
    } else {
        (j - i) as nat
    };
    lemma_ten(up);
    lemma_ten(down);
    lemma_ten(0);
    assert(a * 1 == a && b * 1 == b);
    assert(same_scaled(a, i, b, j) <==> a * ten_to(up) == b * ten_to(down));
    if x.ds@.len() == 0 || y.ds@.len() == 0 {
        if x.ds@.len() == 0 && y.ds@.len() == 0 {
            assert(x.ds@ =~= y.ds@);
            assert(0 * ten_to(up) == 0 * ten_to(down));
        } else if x.ds@.len() == 0 {
            lemma_last(y);
            lemma_ten((q - j) as nat);
            assert(n * ten_to((q - j) as nat) * ten_to(down) != 0) by (nonlinear_arith)
                requires
                    n != 0,
                    ten_to((q - j) as nat) >= 1,
                    ten_to(down) >= 1,
            ;
            assert(0 * ten_to(up) == 0);
        } else {
            lemma_last(x);
            lemma_ten((p - i) as nat);
            assert(m * ten_to((p - i) as nat) * ten_to(up) != 0) by (nonlinear_arith)
                requires
                    m != 0,
                    ten_to((p - i) as nat) >= 1,
                    ten_to(up) >= 1,
            ;
            assert(0 * ten_to(down) == 0);
        }
        return;
    }
    lemma_last(x);
    lemma_last(y);
    let u = (p - i) as nat;
    let v = (q - j) as nat;
    lemma_ten_add(u, up);
    lemma_ten_add(v, down);
    assert(m * ten_to(u) * ten_to(up) == m * (ten_to(u) * ten_to(up))) by (nonlinear_arith);
    assert(n * ten_to(v) * ten_to(down) == n * (ten_to(v) * ten_to(down))) by (nonlinear_arith);
    lemma_tens(m, u + up, n, v + down);
    assert(u + up == v + down <==> p == q);
    lemma_trimmed(x.ds@);
    lemma_trimmed(y.ds@);
    lemma_digits_same(le(x.ds@), le(y.ds@));
}

proof fn lemma_position(c: Seq<u32>, p: spec_fn(u32) -> bool, j: int)
    requires
        0 <= j <= c.len(),
        forall|k: int| 0 <= k < j ==> !p(#[trigger] c[k]),
        j < c.len() ==> p(c[j]),
    ensures
        position(c, p) == j,
    decreases c.len(),
{
    if j > 0 {
        let r = c.drop_first();
        assert forall|k: int| 0 <= k < j - 1 implies !p(#[trigger] r[k]) by {
            assert(r[k] == c[k + 1]);
        }
        lemma_position(r, p, j - 1);
        assert(!p(c[0]));
    }
}

/// The parts of a number of row 7.
proof fn lemma_parts(t: Seq<u32>)
    requires
        number_ok(t),
    ensures
        ({
            let a = sign_at(t, 0);
            let e = dec_end(t, a);
            let b = run(t, a);
            let after = if point_at(t, b) {
                e - b - 1
            } else {
                0
            };
            &&& 0 <= a <= b <= e <= t.len()
            &&& after >= 0
            &&& mantissa(t) == t.subrange(0, e)
            &&& is_negative(mantissa(t)) == is_negative(t)
            &&& only_decimal(t, 0, e)
            &&& power_of_ten(t) == (if e < t.len() {
                signed_value(t.subrange(e + 1, t.len() as int))
            } else {
                0
            }) - after
            &&& e < t.len() ==> only_decimal(t, e + 1, t.len() as int)
        }),
{
    let n = t.len() as int;
    let a = sign_at(t, 0);
    let e = dec_end(t, a);
    let b = run(t, a);
    let mark = |c: u32| is_exponent_mark(c);
    let dot = |c: u32| c == '.' as u32;
    lemma_cend(dig(), t, a);
    if point_at(t, b) {
        lemma_cend(dig(), t, b + 1);
    }
    assert forall|k: int| 0 <= k < e implies (is_ns_dec_digit(#[trigger] t[k]) || (k == 0 && a == 1) || (k == b && t[k]
        == 0x2E)) by {
        if a <= k < b || b < k {
            assert(dig()(t[k]));
        }
    }
    lemma_position(t, mark, e);
    let m = t.subrange(0, e);
    assert(mantissa(t) == m);
    assert(e > 0);
    assert(m[0] == t[0]);
    if point_at(t, b) {
        assert forall|k: int| 0 <= k < b implies !dot(#[trigger] m[k]) by {
            assert(m[k] == t[k]);
        }
        assert(m[b] == t[b]);
        lemma_position(m, dot, b);
    } else {
        assert(b == e);
        assert forall|k: int| 0 <= k < e implies !dot(#[trigger] m[k]) by {
            assert(m[k] == t[k]);
        }
        lemma_position(m, dot, e);
    }
    if e < n {
        let f = e + 1 + sign_at(t, e + 1);
        lemma_cend(dig(), t, f);
        assert forall|k: int| e + 1 <= k < n && is_ns_hex_digit(#[trigger] t[k]) implies is_ns_dec_digit(t[k]) by {
            if k >= f {
                assert(dig()(t[k]));
            }
        }
    }
}

/// Splits the zeros at the end of a number off: how many there are, and the digits before them.
#[allow(clippy::ptr_arg)]
fn whole(ds: &Vec<u32>) -> (r: (usize, Vec<u32>, Ghost<nat>))
    requires
        trimmed(ds@),
        ds@.len() > 0,
    ensures
        trimmed(r.1@),
        r.1@.len() > 0,
        r.1@[0] != 0,
        le(ds@) == le(r.1@) * ten_to(r.0 as nat),
        r.0 + r.1@.len() == ds@.len(),
        r.2@ == ds@.len(),
{
    let mut z: usize = 0;
    let n = ds.len();
    proof {
        assert(ds@.skip(0) =~= ds@);
        lemma_ten(0);
        assert(le(ds@) * 1 == le(ds@));
    }
    while ds[z] == 0
        invariant
            z < n,
            n == ds@.len(),
            trimmed(ds@),
            le(ds@) == le(ds@.skip(z as int)) * ten_to(z as nat),
        decreases n - z,
    {
        proof {
            let s = ds@.skip(z as int);
            assert(s[0] == ds@[z as int]);
            assert(s.drop_first() =~= ds@.skip(z + 1));
            lemma_le_front(s);
            lemma_ten(z as nat);
            let v = le(s.drop_first());
            let p = ten_to(z as nat);
            assert(10 * v * p == v * (10 * p)) by (nonlinear_arith);
        }
        z += 1;
    }
    let mut out: Vec<u32> = Vec::new();
    let mut i = z;
    while i < n
        invariant
            z <= i <= n,
            n == ds@.len(),
            out@ == ds@.subrange(z as int, i as int),
        decreases n - i,
    {
        out.push(ds[i]);
        i += 1;
        proof {
            assert(out@ =~= ds@.subrange(z as int, i as int));
        }
    }
    proof {
        assert(out@ =~= ds@.skip(z as int));
    }
    (z, out, Ghost(n as nat))
}

/// The sign and the digits of the exponent of `t`, whose mark is at `e`, and nothing if it has none.
fn exponent_of(t: &[u32], e: usize) -> (r: (bool, Vec<u32>, Ghost<nat>))
    requires
        e <= t@.len(),
        e < t@.len() ==> only_decimal(t@, e + 1, t@.len() as int),
    ensures
        trimmed(r.1@),
        signed(r.0, le(r.1@)) == if e < t@.len() {
            signed_value(t@.subrange(e + 1, t@.len() as int))
        } else {
            0
        },
        r.1@.len() <= t@.len() - e,
        r.2@ <= 2 * (t@.len() - e),
{
    let n = t.len();
    if e == n {
        return (false, Vec::new(), Ghost(0));
    }
    let (xs, Ghost(g)) = decimal(t, e + 1, n);
    proof {
        let y = t@.subrange(e + 1, n as int);
        if y.len() > 0 {
            assert(y[0] == t@[e + 1]);
        }
    }
    (e + 1 < n && t[e + 1] == 0x2D, xs, Ghost(g))
}

proof fn lemma_stands(r: Scaled, all: int, a: int, i: int, z: nat)
    requires
        r.wf(),
        r.ds@.len() > 0,
        all == le(r.ds@) * ten_to(z),
        a == signed(r.neg, all),
        r.power.value() == i + z,
    ensures
        r.stands_for(a, i),
{
    let v = le(r.ds@);
    let p = ten_to(z);
    assert(-(v * p) == (-v) * p) by (nonlinear_arith);
}

/// The form of a number of row 7.
pub fn scaled(t: &[u32]) -> (r: (Option<Scaled>, Ghost<nat>))
    requires
        t@.len() <= usize::MAX / 2,
    ensures
        match r.0 {
            Some(x) => {
                &&& core_float_number()(t@)
                &&& x.stands_for(signed_value(mantissa(t@)), power_of_ten(t@))
                &&& x.ds@.len() <= t@.len()
                &&& x.power.ds@.len() <= 3 * t@.len()
            },
            None => !core_float_number()(t@),
        },
        r.1@ <= 11 * t@.len() + 1,
{
    let (e, Ghost(c0)) = number_text(t);
    let e = match e {
        Some(e) => e,
        None => {
            return (None, Ghost(c0));
        },
    };
    let n = t.len();
    proof {
        lemma_parts(t@);
    }
    let neg = n > 0 && t[0] == 0x2D;
    let (ds, Ghost(c1)) = decimal(t, 0, e);
    proof {
        lemma_trimmed(ds@);
        assert(t@.subrange(0, n as int) =~= t@);
    }
    if ds.is_empty() {
        let power = Num { neg: false, ds: Vec::new() };
        return (Some(Scaled { neg: false, ds, power }), Ghost(c0 + c1));
    }
    let ghost all = le(ds@);
    let (z, ds, Ghost(c2)) = whole(&ds);
    let (b, Ghost(c3)) = run_of(t, sign_of(t, 0));
    let after = if b < n && t[b] == 0x2E {
        e - b - 1
    } else {
        0
    };
    let (xneg, xs, Ghost(c4)) = exponent_of(t, e);
    let (power, Ghost(c5)) = shift(xneg, xs, z, after);
    let r = Scaled { neg, ds, power };
    proof {
        lemma_stands(r, all, signed_value(mantissa(t@)), power_of_ten(t@), z as nat);
    }
    (Some(r), Ghost(c0 + c1 + c2 + c3 + c4 + c5))
}

} // verus!
