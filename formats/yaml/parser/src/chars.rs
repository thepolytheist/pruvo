//! Reading the text of plain and quoted scalars: characters, escapes, and lines folded together.

#[cfg(verus_only)]
use crate::after::lemma_prop_ends;
#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::plain::*;
#[cfg(verus_only)]
use crate::quoted::*;
use crate::run::K;
#[cfg(verus_only)]
use crate::run::*;
use crate::table::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::tree::*;
use vstd::prelude::*;

verus! {

broadcast use sets;

// --- Copying --------------------------------------------------------------------------------------

/// Adds the characters from `i` up to `j`.
pub fn copy(x: &Text, i: usize, j: usize, out: &mut Vec<u32>) -> (r: Ghost<nat>)
    requires
        x.wf(),
        i <= j <= x.s().len(),
    ensures
        final(out)@ == old(out)@ + x.s().subrange(i as int, j as int),
        r@ == j - i,
{
    let mut k = i;
    proof {
        assert(out@ + x.s().subrange(i as int, i as int) =~= out@);
    }
    while k < j
        invariant
            x.wf(),
            i <= k <= j <= x.s().len(),
            out@ == old(out)@ + x.s().subrange(i as int, k as int),
        decreases j - k,
    {
        out.push(x.at(k));
        k += 1;
        proof {
            assert(out@ =~= old(out)@ + x.s().subrange(i as int, k as int));
        }
    }
    Ghost((j - i) as nat)
}

/// The characters from `i` up to `j`.
pub fn part(x: &Text, i: usize, j: usize) -> (r: (Vec<u32>, Ghost<nat>))
    requires
        x.wf(),
        i <= j <= x.s().len(),
    ensures
        r.0@ == x.s().subrange(i as int, j as int),
        r.1@ == j - i,
{
    let mut out: Vec<u32> = Vec::new();
    let c = copy(x, i, j, &mut out);
    proof {
        assert(out@ =~= x.s().subrange(i as int, j as int));
    }
    (out, c)
}

/// Adds `c` line feeds.
pub fn feeds(c: usize, out: &mut Vec<u32>) -> (r: Ghost<nat>)
    ensures
        final(out)@ == old(out)@ + lfs(c as nat),
        r@ == c,
{
    let mut k: usize = 0;
    proof {
        assert(out@ + lfs(0) =~= out@);
    }
    while k < c
        invariant
            k <= c,
            out@ == old(out)@ + lfs(k as nat),
        decreases c - k,
    {
        out.push(0x0A);
        k += 1;
        proof {
            assert(out@ =~= old(out)@ + lfs(k as nat));
        }
    }
    Ghost(c as nat)
}

// --- Empty lines ----------------------------------------------------------------------------------

/// `after_empties` and `empties`.
pub fn empty_lines(x: &Text, flow: bool, n: usize, p: usize) -> (r: (usize, usize, Ghost<nat>))
    requires
        x.wf(),
        p <= x.s().len(),
        line_or_end(x.s(), p as int),
    ensures
        r.0 == after_empties(flow, n as int, x.s(), p as int),
        r.1 == empties(flow, n as int, x.s(), p as int),
        p + r.1 <= r.0 <= x.s().len(),
        line_or_end(x.s(), r.0 as int),
        r.2@ <= r.1,
{
    let ghost s = x.s();
    let mut q = p;
    let mut c: usize = 0;
    proof {
        lemma_after_empties(flow, n as int, s, p as int);
    }
    loop
        invariant
            x.wf(),
            s == x.s(),
            p + c <= q <= s.len(),
            line_or_end(s, q as int),
            after_empties(flow, n as int, s, q as int) == after_empties(flow, n as int, s, p as int),
            c + empties(flow, n as int, s, q as int) == empties(flow, n as int, s, p as int),
        decreases s.len() - q,
    {
        let k = x.spaces(q);
        let w = if flow && k >= n {
            x.wend(q)
        } else {
            q + k
        };
        let b = x.brk(w);
        proof {
            lemma_empty_line(flow, n as int, s, q as int);
        }
        if b > 0 && (flow || k <= n) {
            q = w + b;
            c += 1;
        } else {
            return (q, c, Ghost(c as nat));
        }
    }
}

/// How far the blank lines after `j` go, if its line has nothing more: no reader looks past that.
pub open spec fn past(t: Seq<u32>, j: int) -> int {
    match after_comments(t, j) {
        Some(p) => p,
        None => j,
    }
}

/// Empty lines are lines without text.
pub proof fn lemma_empties_blank(n: int, t: Seq<u32>, p: int)
    requires
        line_or_end(t, p),
    ensures
        after_empties(true, n, t, p) <= skip_lines(t, p),
        empty_line(true, n, t, p) is Some ==> rest_of_line(t, p) == empty_line(true, n, t, p),
    decreases t.len() - p,
{
    lemma_skip_lines(t, p);
    lemma_empty_line(true, n, t, p);
    lemma_cend(whites(), t, p);
    lemma_spaces(t, p);
    lemma_before_break(t, p);
    if empty_line(true, n, t, p) is Some {
        let q = empty_line(true, n, t, p)->0;
        let m = p + spaces(t, p);
        if brk(t, m) > 0 {
            assert forall|k: int| p <= k < m implies whites()(#[trigger] t[k]) by {}
            lemma_cend_is(whites(), t, p, m);
        }
        lemma_empties_blank(n, t, q);
    }
}

pub proof fn lemma_past(t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
    ensures
        j <= past(t, j) <= t.len(),
{
    lemma_before_break(t, j);
    if starts_line(t, j) {
        lemma_skip_lines(t, j);
    } else if rest_of_line(t, j) is Some {
        lemma_skip_lines(t, rest_of_line(t, j)->0);
    }
}

/// The next word is not before `past`.
pub proof fn lemma_past_solid(n: int, t: Seq<u32>, j: int)
    requires
        0 <= j <= t.len(),
        !starts_line(t, j),
    ensures
        next_solid(n, t, j) is Some ==> past(t, j) <= next_solid(n, t, j)->0,
{
    lemma_past(t, j);
    lemma_cend(whites(), t, j);
    lemma_before_break(t, j);
    if solid(t, j) {
        assert(wend(t, j) == j);
    }
    if after_comments(t, j) is Some {
        lemma_cend(whites(), t, after_comments(t, j)->0);
    }
}

/// What `folded` says, if it says something; `lines` is then added to what the text has.
pub fn fold_at(x: &Text, n: usize, i: usize) -> (r: (Option<(usize, usize)>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((j, c)) => folded(n as int, x.s(), i as int) == Some(
                (
                    j as int,
                    if c == 0 {
                        seq![0x20u32]
                    } else {
                        lfs(c as nat)
                    },
                ),
            ) && i + c < j <= x.s().len(),
            None => folded(n as int, x.s(), i as int) is None,
        },
        r.0 is Some ==> r.1@ <= (r.0->0).1,
        !starts_line(x.s(), i as int) ==> r.1@ <= past(x.s(), i as int) - i,
        r.1@ <= x.s().len() - i,
{
    let w = x.wend(i);
    let b = x.brk(w);
    proof {
        lemma_past(x.s(), i as int);
    }
    if b == 0 {
        return (None, Ghost(0));
    }
    proof {
        lemma_brk_starts(x.s(), w as int);
        lemma_empties_blank(n as int, x.s(), w + b);
        lemma_before_break(x.s(), i as int);
    }
    let (p, c, g) = empty_lines(x, true, n, w + b);
    if x.spaces(p) >= n {
        (Some((x.wend(p), c)), g)
    } else {
        (None, g)
    }
}

/// Adds what a folded line break stands for.
pub fn add_fold(c: usize, out: &mut Vec<u32>) -> (r: Ghost<nat>)
    ensures
        final(out)@ == old(out)@ + (if c == 0 {
            seq![0x20u32]
        } else {
            lfs(c as nat)
        }),
        r@ <= c + 1,
{
    if c == 0 {
        out.push(0x20);
        proof {
            assert(out@ =~= old(out)@ + seq![0x20u32]);
        }
        Ghost(1)
    } else {
        feeds(c, out)
    }
}

// --- Plain scalars --------------------------------------------------------------------------------

pub fn safe_char(inner: bool, c: u32) -> (r: bool)
    ensures
        r == safe(inner, c),
{
    solid_char(c) && !(inner && (c == 0x2C || c == 0x5B || c == 0x5D || c == 0x7B || c == 0x7D))
}

pub fn is_plain_at(x: &Text, inner: bool, w: usize) -> (r: bool)
    requires
        x.wf(),
        w <= x.s().len(),
    ensures
        r == plain_at(inner, x.s(), w as int),
{
    if w >= x.len() {
        false
    } else if x.at(w) == 0x3A {
        w + 1 < x.len() && safe_char(inner, x.at(w + 1))
    } else if x.at(w) == 0x23 {
        w > 0 && solid_char(x.at(w - 1))
    } else {
        safe_char(inner, x.at(w))
    }
}

pub fn indicator(c: u32) -> (r: bool)
    ensures
        r == is_c_indicator(c),
{
    c == 0x2D || c == 0x3F || c == 0x3A || c == 0x2C || c == 0x5B || c == 0x5D || c == 0x7B || c == 0x7D
        || c == 0x23 || c == 0x26 || c == 0x2A || c == 0x21 || c == 0x7C || c == 0x3E || c == 0x27 || c
        == 0x22 || c == 0x25 || c == 0x40 || c == 0x60
}

pub fn is_plain_first(x: &Text, inner: bool, i: usize) -> (r: bool)
    requires
        x.wf(),
    ensures
        r == plain_first(inner, x.s(), i as int),
{
    if i >= x.len() || !solid_char(x.at(i)) {
        false
    } else {
        let c = x.at(i);
        if c == 0x3F || c == 0x3A || c == 0x2D {
            i + 1 < x.len() && safe_char(inner, x.at(i + 1))
        } else {
            !indicator(c)
        }
    }
}

/// `chars`, over a sum.
pub proof fn lemma_chars_add(a: Seq<u32>, b: Seq<u32>)
    ensures
        chars(a + b) == chars(a) + chars(b),
{
    assert(chars(a + b) =~= chars(a) + chars(b));
}

/// A plain scalar whose first character is at `i`.
pub fn plain(x: &Text, inner: bool, n: usize, i: usize, Ghost(k): Ghost<K>) -> (r: (
    usize,
    Vec<u32>,
    Ghost<nat>,
))
    requires
        x.wf(),
        plain_first(inner, x.s(), i as int),
        plain_over(inner, n as int, x.s(), k),
        forall|o: Seq<Item>| #[trigger] plain_over(inner, n as int, x.s(), pre(o, k)),
    ensures
        run(
            plain_rest(inner, n as int),
            x.s(),
            i + 1,
            pre(seq![Item::Char(x.s()[i as int])], k),
        ) == k(r.0 as int, chars(r.1@)),
        i < r.0 <= x.s().len(),
        inside(x.s(), r.0 as int),
        r.1@.len() <= r.0 - i,
        r.2@ <= 4 * (past(x.s(), r.0 as int) - i),
{
    let ghost s = x.s();
    let ghost part = plain_rest(inner, n as int);
    let mut out: Vec<u32> = Vec::new();
    out.push(x.at(i));
    let mut j = i + 1;
    let ghost mut cost: nat = 1;
    proof {
        assert(chars(out@) =~= seq![Item::Char(s[i as int])]);
    }
    let ghost goal = run(part, s, i + 1, pre(chars(out@), k));
    loop
        invariant_except_break
            cost <= 4 * (j - i),
        invariant
            x.wf(),
            s == x.s(),
            part == plain_rest(inner, n as int),
            i < j <= s.len(),
            inside(s, j as int),
            goal == run(part, s, j as int, pre(chars(out@), k)),
            forall|o: Seq<Item>| #[trigger] plain_over(inner, n as int, s, pre(o, k)),
            out@.len() <= j - i,
        ensures
            goal == k(j as int, chars(out@)),
            i < j <= s.len(),
            inside(s, j as int),
            out@.len() <= j - i,
            cost <= 4 * (past(s, j as int) - i),
        decreases s.len() - j,
    {
        let ghost l = pre(chars(out@), k);
        let ghost before = out@;
        proof {
            assert(plain_over(inner, n as int, s, l));
            run_plain_step(inner, n as int, s, j as int, l);
            lemma_past(s, j as int);
            assert(!starts_line(s, j as int)) by {
                lemma_prop_ends(0, s, j as int);
            }
        }
        let w = x.wend(j);
        if is_plain_at(x, inner, w) {
            let Ghost(c) = copy(x, j, w, &mut out);
            out.push(x.at(w));
            proof {
                let y = s.subrange(j as int, w as int).push(s[w as int]);
                assert(out@ =~= before + y);
                lemma_chars_add(before, y);
                pre_pre(chars(before), chars(y), k);
                cost = cost + c + 2;
            }
            j = w + 1;
        } else {
            let (f, Ghost(g)) = fold_at(x, n, j);
            match f {
                Some((q, c)) if is_plain_at(x, inner, q) => {
                    let Ghost(g2) = add_fold(c, &mut out);
                    out.push(x.at(q));
                    proof {
                        let y = (folded(n as int, s, j as int)->0).1.push(s[q as int]);
                        assert(out@ =~= before + y);
                        lemma_chars_add(before, y);
                        pre_pre(chars(before), chars(y), k);
                        cost = cost + g + g2 + 2;
                    }
                    j = q + 1;
                },
                _ => {
                    proof {
                        cost = cost + g;
                    }
                    break ;
                },
            }
        }
    }
    (j, out, Ghost(cost))
}

// --- Quoted scalars -------------------------------------------------------------------------------

pub fn hex(c: u32) -> (r: Option<u32>)
    ensures
        match r {
            Some(v) => is_ns_hex_digit(c) && v == hex_digit(c) && v < 16,
            None => !is_ns_hex_digit(c),
        },
{
    if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30)
    } else if 0x41 <= c && c <= 0x46 {
        Some(c - 0x41 + 10)
    } else if 0x61 <= c && c <= 0x66 {
        Some(c - 0x61 + 10)
    } else {
        None
    }
}

fn short(c: u32) -> (r: Option<u32>)
    ensures
        r == short_escape(c),
{
    if c == 0x30 {
        Some(0x00)
    } else if c == 0x61 {
        Some(0x07)
    } else if c == 0x62 {
        Some(0x08)
    } else if c == 0x74 || c == 0x09 {
        Some(0x09)
    } else if c == 0x6E {
        Some(0x0A)
    } else if c == 0x76 {
        Some(0x0B)
    } else if c == 0x66 {
        Some(0x0C)
    } else if c == 0x72 {
        Some(0x0D)
    } else if c == 0x65 {
        Some(0x1B)
    } else if c == 0x20 {
        Some(0x20)
    } else if c == 0x22 {
        Some(0x22)
    } else if c == 0x2F {
        Some(0x2F)
    } else if c == 0x5C {
        Some(0x5C)
    } else if c == 0x4E {
        Some(0x85)
    } else if c == 0x5F {
        Some(0xA0)
    } else if c == 0x4C {
        Some(0x2028)
    } else if c == 0x50 {
        Some(0x2029)
    } else {
        None
    }
}

/// The value of the `m` digits from `i` on.
fn hex_run(x: &Text, i: usize, m: usize) -> (r: Option<u32>)
    requires
        x.wf(),
        i <= x.s().len(),
        m <= 8,
    ensures
        match r {
            Some(v) => hexes(x.s(), i as int, m as int) && v == hex_value(
                x.s().subrange(i as int, i + m),
            ),
            None => !hexes(x.s(), i as int, m as int),
        },
{
    if m > x.len() - i {
        return None;
    }
    let mut v: u64 = 0;
    let mut k: usize = 0;
    let ghost mut top: int = 1;
    while k < m
        invariant
            x.wf(),
            m <= 8,
            k <= m,
            i + m <= x.s().len(),
            v == hex_value(x.s().subrange(i as int, i + k)),
            v < top,
            top == pow16(k as nat),
            forall|q: int| i <= q < i + k ==> is_ns_hex_digit(#[trigger] x.s()[q]),
        decreases m - k,
    {
        proof {
            lemma_pow16(k as nat);
            let a = x.s().subrange(i as int, i + k + 1);
            assert(a.drop_last() =~= x.s().subrange(i as int, i + k));
            assert(a.last() == x.s()[i + k]);
        }
        match hex(x.at(i + k)) {
            Some(d) => {
                v = v * 16 + d as u64;
                proof {
                    top = top * 16;
                }
            },
            None => {
                return None;
            },
        }
        k += 1;
    }
    proof {
        lemma_pow16(m as nat);
    }
    Some(v as u32)
}

spec fn pow16(k: nat) -> int
    decreases k,
{
    if k == 0 {
        1
    } else {
        16 * pow16((k - 1) as nat)
    }
}

proof fn lemma_pow16(k: nat)
    requires
        k <= 8,
    ensures
        1 <= pow16(k) <= 0x1_0000_0000,
        k < 8 ==> pow16(k) <= 0x1000_0000,
{
    reveal_with_fuel(pow16, 9);
}

/// The character at `i`, `quoted_at`. It costs as much as it has characters, which is at most 10.
fn quoted_char(x: &Text, dq: bool, i: usize) -> (r: (Option<(usize, u32)>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((m, c)) => quoted_at(dq, x.s(), i as int) == Some((m as int, c)) && i < m <= x.s().len(),
            None => quoted_at(dq, x.s(), i as int) is None,
        },
        r.1@ <= 8,
{
    if i >= x.len() {
        return (None, Ghost(0));
    }
    let c = x.at(i);
    if dq && c == 0x5C {
        if i + 1 >= x.len() {
            return (None, Ghost(0));
        }
        let d = x.at(i + 1);
        if let Some(v) = short(d) {
            return (Some((i + 2, v)), Ghost(0));
        }
        let m: usize = if d == 0x78 {
            2
        } else if d == 0x75 {
            4
        } else if d == 0x55 {
            8
        } else {
            0
        };
        if m == 0 {
            return (None, Ghost(0));
        }
        match hex_run(x, i + 2, m) {
            Some(v) => (Some((i + 2 + m, v)), Ghost(8)),
            None => (None, Ghost(8)),
        }
    } else if c == (if dq {
        0x22
    } else {
        0x27
    }) {
        if !dq && x.is(i + 1, 0x27) {
            (Some((i + 2, 0x27)), Ghost(0))
        } else {
            (None, Ghost(0))
        }
    } else if c == 0x09 || (0x20 <= c && c <= 0x10FFFF) {
        (Some((i + 1, c)), Ghost(0))
    } else {
        (None, Ghost(0))
    }
}

/// `escaped_break`.
fn escaped(x: &Text, n: usize, w: usize) -> (r: (Option<(usize, usize)>, Ghost<nat>))
    requires
        x.wf(),
        w <= x.s().len(),
    ensures
        match r.0 {
            Some((j, c)) => escaped_break(n as int, x.s(), w as int) == Some((j as int, c as nat)) && w + c
                < j <= x.s().len(),
            None => escaped_break(n as int, x.s(), w as int) is None,
        },
        r.1@ <= x.s().len() - w,
        r.1@ > 0 ==> w < x.s().len() && x.s()[w as int] == 0x5C,
        r.0 is Some ==> r.1@ <= (r.0->0).1,
{
    if !x.is(w, 0x5C) {
        return (None, Ghost(0));
    }
    let b = x.brk(w + 1);
    if b == 0 {
        return (None, Ghost(0));
    }
    proof {
        lemma_brk_starts(x.s(), w + 1);
        lemma_escaped_break(n as int, x.s(), w as int);
    }
    let (p, c, g) = empty_lines(x, true, n, w + 1 + b);
    if x.spaces(p) >= n {
        (Some((x.wend(p), c)), g)
    } else {
        (None, g)
    }
}

pub open spec fn quoted_part(fresh: bool, dq: bool, n: int) -> P {
    if fresh {
        at_line(dq, n)
    } else {
        in_quotes(dq, n)
    }
}

/// The rest of a quoted scalar, after its opening quote, with its closing one.
pub fn quoted(x: &Text, dq: bool, n: usize, i: usize, Ghost(k): Ghost<K>) -> (r: (
    Option<(usize, Vec<u32>)>,
    Ghost<nat>,
))
    requires
        x.wf(),
        i <= x.s().len(),
        unquoted(dq, x.s(), k),
    ensures
        match r.0 {
            Some((j, c)) => run(in_quotes(dq, n as int), x.s(), i as int, k) == k(j as int, chars(c@)) && i
                < j <= x.s().len() && x.s()[j - 1] == quote(dq) && c@.len() <= j - i && r.1@ <= 24 * (j
                - i),
            None => run(in_quotes(dq, n as int), x.s(), i as int, k) == none() && r.1@ <= 24 * (
            x.s().len() - i) + 24,
        },
{
    let ghost s = x.s();
    let mut out: Vec<u32> = Vec::new();
    let mut j = i;
    let mut fresh = false;
    let ghost mut cost: nat = 0;
    let ghost goal = run(in_quotes(dq, n as int), s, i as int, k);
    proof {
        assert(chars(out@) =~= e());
    }
    loop
        invariant
            x.wf(),
            s == x.s(),
            i <= j <= s.len(),
            unquoted(dq, s, k),
            goal == run(in_quotes(dq, n as int), s, i as int, k),
            goal == run(quoted_part(fresh, dq, n as int), s, j as int, pre(chars(out@), k)),
            out@.len() <= j - i,
            cost + (if fresh {
                9int
            } else {
                0
            }) <= 24 * (j - i),
        decreases s.len() - j,
    {
        let ghost l = pre(chars(out@), k);
        let ghost before = out@;
        proof {
            lemma_unquoted_pre(dq, s, k, chars(out@));
            if fresh {
                run_at_line(dq, n as int, s, j as int, l);
            } else {
                run_in_quotes(dq, n as int, s, j as int, l);
            }
        }
        let w = if fresh {
            j
        } else {
            x.wend(j)
        };
        let (q, Ghost(g)) = quoted_char(x, dq, w);
        match q {
            Some((m, c)) => {
                if fresh && (x.at(w) == 0x20 || x.at(w) == 0x09) {
                    return (None, Ghost(cost + g));
                }
                let Ghost(g2) = copy(x, j, w, &mut out);
                out.push(c);
                proof {
                    let y = s.subrange(j as int, w as int).push(c);
                    assert(out@ =~= before + y);
                    lemma_chars_add(before, y);
                    assert(chars(y) =~= cs(s, j as int, w as int).push(Item::Char(c)));
                    assert(fresh ==> chars(y) =~= seq![Item::Char(c)]);
                    pre_pre(chars(before), chars(y), k);
                    cost = cost + g + g2 + 2;
                }
                j = m;
                fresh = false;
            },
            None => {
                if x.is(w, if dq {
                    0x22
                } else {
                    0x27
                }) {
                    let Ghost(g2) = copy(x, j, w, &mut out);
                    proof {
                        let y = s.subrange(j as int, w as int);
                        lemma_chars_add(before, y);
                        assert(fresh ==> chars(y) =~= e());
                    }
                    return (Some((w + 1, out)), Ghost(cost + g + g2 + 1));
                }
                if fresh {
                    return (None, Ghost(cost + g));
                }
                let (b, Ghost(g1)) = if dq {
                    escaped(x, n, w)
                } else {
                    (None, Ghost(0))
                };
                match b {
                    Some((p, c)) => {
                        let Ghost(g2) = copy(x, j, w, &mut out);
                        let Ghost(g3) = feeds(c, &mut out);
                        proof {
                            let y = s.subrange(j as int, w as int);
                            assert(out@ =~= before + (y + lfs(c as nat)));
                            lemma_chars_add(y, lfs(c as nat));
                            assert(chars(y) =~= cs(s, j as int, w as int));
                            lemma_chars_add(before, y + lfs(c as nat));
                            pre_pre(chars(before), chars(y + lfs(c as nat)), k);
                            cost = cost + g + g1 + g2 + g3 + 1;
                        }
                        j = p;
                        fresh = true;
                    },
                    None => {
                        let (f, Ghost(g2)) = fold_at(x, n, j);
                        match f {
                            Some((p, c)) => {
                                let Ghost(g3) = add_fold(c, &mut out);
                                proof {
                                    let y = (folded(n as int, s, j as int)->0).1;
                                    lemma_chars_add(before, y);
                                    pre_pre(chars(before), chars(y), k);
                                    cost = cost + g + g1 + g2 + g3 + 1;
                                }
                                j = p;
                                fresh = true;
                            },
                            None => {
                                return (None, Ghost(cost + g + g1 + g2));
                            },
                        }
                    },
                }
            },
        }
    }
}

// --- Surrogates -----------------------------------------------------------------------------------

/// `joined`, in place of the characters given.
pub fn join(c: Vec<u32>) -> (r: (Vec<u32>, Ghost<nat>))
    ensures
        r.0@ == joined(c@),
        r.1@ <= c@.len(),
        r.0@.len() <= r.1@,
{
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    let n = c.len();
    proof {
        assert(c@.subrange(0, n as int) =~= c@);
        assert(out@ + joined(c@) =~= joined(c@));
    }
    while i < n
        invariant
            n == c@.len(),
            i <= n,
            out@.len() <= i,
            out@ + joined(c@.subrange(i as int, n as int)) == joined(c@),
        decreases n - i,
    {
        let ghost d = c@.subrange(i as int, n as int);
        let ghost before = out@;
        let a = c[i];
        if 0xD800 <= a && a <= 0xDBFF && i + 1 < n && 0xDC00 <= c[i + 1] && c[i + 1] <= 0xDFFF {
            let v = 0x10000 + (a - 0xD800) * 0x400 + (c[i + 1] - 0xDC00);
            out.push(v);
            proof {
                assert(d.subrange(2, d.len() as int) =~= c@.subrange(i + 2, n as int));
                assert(out@ + joined(c@.subrange(i + 2, n as int)) =~= before + joined(d));
            }
            i += 2;
        } else {
            out.push(a);
            proof {
                assert(d.subrange(1, d.len() as int) =~= c@.subrange(i + 1, n as int));
                assert(out@ + joined(c@.subrange(i + 1, n as int)) =~= before + joined(d));
            }
            i += 1;
        }
    }
    proof {
        assert(c@.subrange(n as int, n as int) =~= Seq::empty());
        assert(out@ + joined(Seq::empty()) =~= out@);
    }
    (out, Ghost(n as nat))
}

} // verus!
