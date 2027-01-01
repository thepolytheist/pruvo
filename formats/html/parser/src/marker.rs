//! The name of a marker for patching: `pruvo_html_spec::marker`, function by function, for the data of one
//! processing instruction.
//!
//! Each function returns the steps that it took. To see that no name is there twice, each is compared with
//! those before it, so [`find_name`] takes up to quadratically many.

use crate::chars::same;
use crate::words::is;
#[cfg(verus_only)]
use pruvo_core::grammar::str;
#[cfg(verus_only)]
use pruvo_html_spec::marker::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

fn is_xml_space(c: u32) -> (r: bool)
    ensures
        r == xml_space(c),
{
    c == 0x20 || c == 0x9 || c == 0xD || c == 0xA
}

fn is_xml_char(c: u32) -> (r: bool)
    ensures
        r == xml_char(c as int),
{
    c == 0x9 || c == 0xA || c == 0xD || (0x20 <= c && c <= 0xD7FF) || (0xE000 <= c && c <= 0xFFFD)
        || (0x10000 <= c && c <= 0x10FFFF)
}

fn is_name_start(c: u32) -> (r: bool)
    ensures
        r == name_start(c),
{
    c == 0x3A || c == 0x5F || (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A) || (0xC0 <= c && c <= 0xD6)
        || (0xD8 <= c && c <= 0xF6) || (0xF8 <= c && c <= 0x2FF) || (0x370 <= c && c <= 0x37D) || (0x37F <= c
        && c <= 0x1FFF) || (0x200C <= c && c <= 0x200D) || (0x2070 <= c && c <= 0x218F) || (0x2C00 <= c && c
        <= 0x2FEF) || (0x3001 <= c && c <= 0xD7FF) || (0xF900 <= c && c <= 0xFDCF) || (0xFDF0 <= c && c
        <= 0xFFFD) || (0x10000 <= c && c <= 0xEFFFF)
}

fn is_name_char(c: u32) -> (r: bool)
    ensures
        r == name_char(c),
{
    is_name_start(c) || c == 0x2D || c == 0x2E || (0x30 <= c && c <= 0x39) || c == 0xB7 || (0x300 <= c && c
        <= 0x36F) || (0x203F <= c && c <= 0x2040)
}

/// The spec's `skip_space`.
fn after_space(d: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    ensures
        r.0 as nat == skip_space(d@, i as nat),
        i <= r.0,
        i <= d@.len() ==> r.0 <= d@.len(),
        r.1@ <= 2 * (r.0 - i) + 2,
{
    let mut j = i;
    while j < d.len() && is_xml_space(d[j])
        invariant
            i <= j,
            i <= d@.len() ==> j <= d@.len(),
            skip_space(d@, i as nat) == skip_space(d@, j as nat),
        decreases d@.len() - j,
    {
        j += 1;
    }
    (j, Ghost((2 * (j - i) + 2) as nat))
}

/// The spec's `name_end`.
fn after_name(d: &[u32], i: usize) -> (r: (usize, Ghost<nat>))
    requires
        i <= d@.len(),
    ensures
        r.0 as nat == name_end(d@, i as nat),
        i <= r.0 <= d@.len(),
        r.1@ <= 2 * (r.0 - i) + 2,
{
    let mut j = i;
    while j < d.len() && is_name_char(d[j])
        invariant
            i <= j <= d@.len(),
            name_end(d@, i as nat) == name_end(d@, j as nat),
        decreases d@.len() - j,
    {
        j += 1;
    }
    (j, Ghost((2 * (j - i) + 2) as nat))
}

/// The spec's `find`.
fn find_from(d: &[u32], i: usize, c: u32) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= d@.len(),
    ensures
        match r.0 {
            Some(j) => find(d@, i as nat, c) == Some(j as nat) && i <= j < d@.len() && d@[j as int] == c && r.1@ <= j - i
                + 1,
            None => find(d@, i as nat, c) is None,
        },
        r.1@ <= d@.len() - i + 1,
{
    let mut j = i;
    while j < d.len()
        invariant
            i <= j <= d@.len(),
            find(d@, i as nat, c) == find(d@, j as nat, c),
        decreases d@.len() - j,
    {
        if d[j] == c {
            return (Some(j), Ghost((j - i + 1) as nat));
        }
        j += 1;
    }
    (None, Ghost((j - i + 1) as nat))
}

fn to_digit(c: u32, hex: bool) -> (r: Option<u32>)
    ensures
        match r {
            Some(x) => digit_value(c, if hex { 16 } else { 10 }) == Some(x as int) && x < 16,
            None => digit_value(c, if hex { 16 } else { 10 }) is None,
        },
{
    if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30)
    } else if hex && 0x41 <= c && c <= 0x46 {
        Some(c - 0x41 + 10)
    } else if hex && 0x61 <= c && c <= 0x66 {
        Some(c - 0x61 + 10)
    } else {
        None
    }
}

/// More digits do not make a number smaller, and do not make a text a number that was none.
proof fn lemma_number(s: Seq<u32>, k: nat, n: nat, base: int)
    requires
        k <= n <= s.len(),
        base == 10 || base == 16,
    ensures
        match (number(s, k, base), number(s, n, base)) {
            (Some(a), Some(b)) => 0 <= a <= b,
            (None, r) => r is None,
            _ => true,
        },
    decreases n,
{
    if n > 0 {
        lemma_number(s, if k < n { k } else { (n - 1) as nat }, (n - 1) as nat, base);
        if let (Some(a), Some(x)) = (number(s, (n - 1) as nat, base), digit_value(s[n - 1], base)) {
            assert(a <= a * base + x) by (nonlinear_arith)
                requires
                    0 <= a,
                    0 <= x,
                    base >= 1,
            ;
        }
    }
}

/// The spec's `character`, of `s` from the place `i` on.
fn read_character(s: &[u32], i: usize, hex: bool) -> (r: (Option<u32>, Ghost<nat>))
    requires
        i <= s@.len(),
    ensures
        r.0 == character(s@.subrange(i as int, s@.len() as int), if hex { 16 } else { 10 }),
        r.1@ <= 2 * (s@.len() - i) + 2,
{
    let ghost t = s@.subrange(i as int, s@.len() as int);
    let ghost base: int = if hex { 16 } else { 10 };
    let b: u32 = if hex { 16 } else { 10 };
    let mut j = i;
    let mut v: u32 = 0;
    while j < s.len()
        invariant
            i <= j <= s@.len(),
            t == s@.subrange(i as int, s@.len() as int),
            b == base,
            base == if hex { 16int } else { 10 },
            number(t, (j - i) as nat, base) == Some(v as int),
            v <= 0x10FFFF,
        decreases s@.len() - j,
    {
        let d = to_digit(s[j], hex);
        proof {
            assert(t[j - i] == s@[j as int]);
            lemma_number(t, (j - i + 1) as nat, t.len(), base);
        }
        match d {
            None => {
                return (None, Ghost((2 * (j - i) + 2) as nat));
            },
            Some(x) => {
                assert(v * b <= 0x10FFFF * 16) by (nonlinear_arith)
                    requires
                        v <= 0x10FFFF,
                        b <= 16,
                ;
                v = v * b + x;
                if v > 0x10FFFF {
                    return (None, Ghost((2 * (j - i) + 2) as nat));
                }
            },
        }
        j += 1;
    }
    if s.len() > i && is_xml_char(v) {
        (Some(v), Ghost((2 * (j - i) + 2) as nat))
    } else {
        (None, Ghost((2 * (j - i) + 2) as nat))
    }
}

/// The spec's `reference`.
fn read_reference(s: &[u32]) -> (r: (Option<u32>, Ghost<nat>))
    ensures
        r.0 == reference(s@),
        r.1@ <= 2 * s@.len() + 30,
{
    proof {
        reveal_strlit("amp");
        reveal_strlit("lt");
        reveal_strlit("gt");
        reveal_strlit("quot");
        reveal_strlit("apos");
    }
    let (a, Ghost(c1)) = is(s, "amp");
    if a {
        return (Some(0x26), Ghost(c1));
    }
    let (a, Ghost(c2)) = is(s, "lt");
    if a {
        return (Some(0x3C), Ghost(c1 + c2));
    }
    let (a, Ghost(c3)) = is(s, "gt");
    if a {
        return (Some(0x3E), Ghost(c1 + c2 + c3));
    }
    let (a, Ghost(c4)) = is(s, "quot");
    if a {
        return (Some(0x22), Ghost(c1 + c2 + c3 + c4));
    }
    let (a, Ghost(c5)) = is(s, "apos");
    let ghost c = c1 + c2 + c3 + c4 + c5;
    if a {
        return (Some(0x27), Ghost(c));
    }
    if s.len() >= 2 && s[0] == 0x23 && s[1] == 0x78 {
        let (r, Ghost(d)) = read_character(s, 2, true);
        (r, Ghost(c + d))
    } else if !s.is_empty() && s[0] == 0x23 {
        let (r, Ghost(d)) = read_character(s, 1, false);
        (r, Ghost(c + d))
    } else {
        (None, Ghost(c))
    }
}

/// What the text `v` stands for: the spec's `replaced`, from its start.
fn replace(v: &[u32]) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        match r.0 {
            Some(s) => replaced(v@, 0, Seq::empty()) == Some(s@) && s@.len() <= v@.len(),
            None => replaced(v@, 0, Seq::empty()) is None,
        },
        r.1@ <= 40 * (v@.len() + 1),
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    assert(out@ =~= Seq::empty());
    while i < v.len()
        invariant
            i <= v@.len(),
            out@.len() <= i,
            replaced(v@, 0, Seq::empty()) == replaced(v@, i as nat, out@),
            cost <= 40 * i + 1,
        decreases v@.len() - i,
    {
        let c = v[i];
        if c == 0x26 {
            let (j, Ghost(a)) = find_from(v, i, 0x3B);
            let j = match j {
                Some(j) => j,
                None => {
                    return (None, Ghost(cost + a + 1));
                },
            };
            if j <= i {
                return (None, Ghost(cost + a + 1));
            }
            let (x, Ghost(b)) = read_reference(slice_subrange(v, i + 1, j));
            match x {
                Some(x) => out.push(x),
                None => {
                    return (None, Ghost(cost + a + b + 1));
                },
            }
            proof {
                cost = cost + a + b + 2;
            }
            i = j + 1;
        } else {
            if c == 0x3C || !is_xml_char(c) {
                return (None, Ghost(cost + 2));
            }
            out.push(c);
            proof {
                cost = cost + 3;
            }
            i += 1;
        }
    }
    (Some(out), Ghost(cost))
}

pub struct PseudoAttributeX {
    pub name: Vec<u32>,
    pub value: Vec<u32>,
}

pub open spec fn pseudo_view(a: PseudoAttributeX) -> PseudoAttribute {
    PseudoAttribute { name: a.name@, value: a.value@ }
}

pub open spec fn pseudos_view(a: Seq<PseudoAttributeX>) -> Seq<PseudoAttribute> {
    a.map_values(|x: PseudoAttributeX| pseudo_view(x))
}

/// The spec's `pseudo_attribute`.
fn read_attribute(d: &[u32], i: usize) -> (r: (Option<(PseudoAttributeX, usize)>, Ghost<nat>))
    requires
        i <= d@.len(),
    ensures
        match r.0 {
            Some((a, end)) => {
                &&& pseudo_attribute(d@, i as nat) == Some((pseudo_view(a), end as nat))
                &&& i < end <= d@.len()
                &&& a.name@.len() + 1 <= end - i
                &&& a.value@.len() <= d@.len()
                &&& r.1@ <= 100 * (end - i)
            },
            None => pseudo_attribute(d@, i as nat) is None && r.1@ <= 100 * (d@.len() - i + 1),
        },
{
    if i >= d.len() || !is_name_start(d[i]) {
        return (None, Ghost(1));
    }
    let (e, Ghost(c1)) = after_name(d, i);
    let (equals, Ghost(c2)) = after_space(d, e);
    if equals >= d.len() || d[equals] != 0x3D {
        return (None, Ghost(1 + c1 + c2));
    }
    let (open, Ghost(c3)) = after_space(d, equals + 1);
    if open >= d.len() || (d[open] != 0x22 && d[open] != 0x27) {
        return (None, Ghost(1 + c1 + c2 + c3));
    }
    let (close, Ghost(c4)) = find_from(d, open + 1, d[open]);
    let close = match close {
        Some(x) => x,
        None => {
            return (None, Ghost(1 + c1 + c2 + c3 + c4));
        },
    };
    let (value, Ghost(c5)) = replace(slice_subrange(d, open + 1, close));
    match value {
        Some(value) => {
            let (name, Ghost(c6)) = crate::words::copy(slice_subrange(d, i, e));
            (Some((PseudoAttributeX { name, value }, close + 1)), Ghost(1 + c1 + c2 + c3 + c4 + c5 + c6))
        },
        None => (None, Ghost(1 + c1 + c2 + c3 + c4 + c5)),
    }
}

/// Which of `a` has the name `name`: the spec's `value_among`.
#[allow(clippy::ptr_arg)]
fn find_among(a: &Vec<PseudoAttributeX>, name: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(i) => i < a@.len() && value_among(pseudos_view(a@), a@.len(), name@) == Some(a@[i as int].value@),
            None => value_among(pseudos_view(a@), a@.len(), name@) is None,
        },
        r.1@ <= a@.len() * (name@.len() + 2) + 1,
{
    let ghost v = pseudos_view(a@);
    let ghost z = (name@.len() + 2) as int;
    let mut i = a.len();
    let ghost mut cost: nat = 1;
    while i > 0
        invariant
            i <= a@.len(),
            v == pseudos_view(a@),
            z == name@.len() + 2,
            value_among(v, a@.len(), name@) == value_among(v, i as nat, name@),
            cost <= (a@.len() - i) * z + 1,
        decreases i,
    {
        let (b, Ghost(c)) = same(&a[i - 1].name, name);
        proof {
            let n = a@.len() as int;
            cost = cost + c + 1;
            assert((n - i + 1) * z == (n - i) * z + z) by (nonlinear_arith);
            assert((n - i + 1) * z <= n * z) by (nonlinear_arith)
                requires
                    i >= 1,
                    z >= 0,
            ;
            assert(v[i - 1] == pseudo_view(a@[i - 1]));
        }
        if b {
            return (Some(i - 1), Ghost(cost));
        }
        i -= 1;
    }
    (None, Ghost(cost))
}

/// The spec's `marker_name`.
pub fn find_name(d: &[u32]) -> (r: (Option<Vec<u32>>, Ghost<nat>))
    ensures
        match r.0 {
            Some(s) => marker_name(d@) == Some(s@) && s@.len() <= d@.len(),
            None => marker_name(d@) is None,
        },
        r.1@ <= 200 * ((d@.len() + 1) * (d@.len() + 1)),
{
    let mut a: Vec<PseudoAttributeX> = Vec::new();
    let mut i: usize = 0;
    let ghost mut cost: nat = 1;
    let ghost n = (d@.len() + 1) as int;
    let ghost w = pseudo_attributes_from(d@, 0, Seq::empty());
    proof {
        assert(pseudos_view(a@) =~= Seq::empty());
        reveal_strlit("name");
        assert(n <= n * n) by (nonlinear_arith)
            requires
                n >= 1,
        ;
    }
    loop
        invariant_except_break
            w == pseudo_attributes_from(d@, i as nat, pseudos_view(a@)),
            i < n,
            cost <= 110 * (n * i) + 1,
        invariant
            w == pseudo_attributes_from(d@, 0, Seq::empty()),
            n == d@.len() + 1,
            n <= n * n,
            a@.len() <= i <= d@.len(),
            forall|k: int| 0 <= k < a@.len() ==> (#[trigger] a@[k]).value@.len() <= d@.len(),
        ensures
            w == Some(pseudos_view(a@)),
            cost <= 110 * (n * n) + 2 * n,
        decreases d@.len() - i,
    {
        let (start, Ghost(c1)) = after_space(d, i);
        proof {
            assert(n * i + n <= n * n) by (nonlinear_arith)
                requires
                    0 <= i < n,
            ;
        }
        if start >= d.len() {
            proof {
                cost = cost + c1 + 1;
            }
            break;
        }
        if start == i && i > 0 {
            return (None, Ghost(cost + c1 + 1));
        }
        let (x, Ghost(c2)) = read_attribute(d, start);
        let (x, end) = match x {
            Some(x) => x,
            None => {
                return (None, Ghost(cost + c1 + c2 + 1));
            },
        };
        let (there, Ghost(c3)) = find_among(&a, &x.name);
        proof {
            let (m, k, e) = (a@.len() as int, x.name@.len() as int, (end - i) as int);
            assert(m * (k + 2) <= 2 * (n * e)) by (nonlinear_arith)
                requires
                    0 <= m <= n,
                    0 <= k,
                    k + 1 <= e,
            ;
            assert(e <= n * e) by (nonlinear_arith)
                requires
                    1 <= n,
                    0 <= e,
            ;
            assert(n * i + n * e == n * (i + e)) by (nonlinear_arith);
            assert(n * (i + e) <= n * n) by (nonlinear_arith)
                requires
                    0 <= i + e <= n,
            ;
        }
        if there.is_some() {
            return (None, Ghost(cost + c1 + c2 + c3 + 1));
        }
        proof {
            assert(pseudos_view(a@.push(x)) =~= pseudos_view(a@).push(pseudo_view(x)));
            cost = cost + c1 + c2 + c3 + 2;
        }
        let ghost b = a@;
        a.push(x);
        assert forall|k: int| 0 <= k < a@.len() implies (#[trigger] a@[k]).value@.len() <= d@.len() by {
            if k < b.len() {
                assert(a@[k] == b[k]);
            }
        }
        i = end;
    }
    let name: [u32; 4] = [0x6E, 0x61, 0x6D, 0x65];
    assert(name@ =~= str("name"));
    let (r, Ghost(c)) = find_among(&a, &name);
    proof {
        let m = a@.len() as int;
        assert(m * (name@.len() + 2) == 6 * m) by (nonlinear_arith)
            requires
                name@.len() == 4,
        ;
    }
    match r {
        Some(k) => {
            let (v, Ghost(e)) = crate::words::copy(&a[k].value);
            (Some(v), Ghost(cost + c + e))
        },
        None => (None, Ghost(cost + c)),
    }
}

} // verus!
