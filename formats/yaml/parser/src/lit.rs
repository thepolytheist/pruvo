//! Reading block scalars: the header, the indentation, and the lines of text, folded or not.

#[cfg(verus_only)]
use crate::again::*;
#[cfg(verus_only)]
use crate::blank::*;
use crate::chars::*;
#[cfg(verus_only)]
use crate::content::*;
#[cfg(verus_only)]
use crate::fold::*;
#[cfg(verus_only)]
use crate::folded::*;
#[cfg(verus_only)]
use crate::gap::*;
#[cfg(verus_only)]
use crate::lines::*;
#[cfg(verus_only)]
use crate::scalars::*;
use crate::table::*;
use pruvo_yaml_spec::block::Chomp;
#[cfg(verus_only)]
use pruvo_yaml_spec::block::*;
#[cfg(verus_only)]
use pruvo_yaml_spec::chars::*;
use vstd::prelude::*;

verus! {

// --- The header -----------------------------------------------------------------------------------

fn width(x: &Text, i: usize) -> (r: Option<usize>)
    requires
        x.wf(),
    ensures
        match r {
            Some(k) => width_at(x.s(), i as int) == Some(k as nat) && 1 <= k <= 9,
            None => width_at(x.s(), i as int) is None,
        },
{
    if i < x.len() && 0x31 <= x.at(i) && x.at(i) <= 0x39 {
        Some((x.at(i) - 0x30) as usize)
    } else {
        None
    }
}

fn chomp(x: &Text, i: usize) -> (r: Option<Chomp>)
    requires
        x.wf(),
    ensures
        r == chomp_at(x.s(), i as int),
{
    if x.is(i, 0x2D) {
        Some(Chomp::Strip)
    } else if x.is(i, 0x2B) {
        Some(Chomp::Keep)
    } else {
        None
    }
}

fn head(x: &Text, i: usize) -> (r: (usize, Chomp, usize))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        header(x.s(), i as int) == (r.0 as nat, r.1, r.2 as int),
        r.0 <= 9,
        i <= r.2 <= x.s().len(),
{
    match width(x, i) {
        Some(k) => match chomp(x, i + 1) {
            Some(c) => (k, c, i + 2),
            None => (k, Chomp::Clip, i + 1),
        },
        None => match chomp(x, i) {
            Some(c) => match width(x, i + 1) {
                Some(k) => (k, c, i + 2),
                None => (0, c, i + 1),
            },
            None => (0, Chomp::Clip, i),
        },
    }
}

// --- The indentation ------------------------------------------------------------------------------

/// How many lines `detected_indent` passes over: those with no more than spaces.
spec fn passed(t: Seq<u32>, i: int) -> nat
    decreases t.len() - i,
{
    let e = i + spaces(t, i);
    if 0 <= i < t.len() && e < t.len() && brk(t, e) > 0 {
        1 + passed(t, e + brk(t, e))
    } else {
        0
    }
}

/// They are empty lines of the scalar.
proof fn lemma_passed(t: Seq<u32>, i: int, n: int, most: int)
    requires
        0 <= i <= t.len(),
    ensures
        detected_indent(t, i, n, most) is Some ==> {
            let w = detected_indent(t, i, n, most)->0;
            w >= most && passed(t, i) <= empties(false, w, t, i)
        },
        passed(t, i) <= t.len() - i,
    decreases t.len() - i,
{
    lemma_spaces(t, i);
    let e = i + spaces(t, i);
    if i < t.len() && e < t.len() && brk(t, e) > 0 {
        let longest = if spaces(t, i) > most {
            spaces(t, i) as int
        } else {
            most
        };
        lemma_passed(t, e + brk(t, e), n, longest);
    }
}

/// `detected_indent`, in a node at the indentation `m - 1`.
fn detect(x: &Text, m: usize, i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        x.wf(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some(w) => detected_indent(x.s(), i as int, m - 1, 0) == Some(w as int),
            None => detected_indent(x.s(), i as int, m - 1, 0) is None,
        },
        r.1@ == passed(x.s(), i as int),
{
    let mut most: usize = 0;
    let mut p = i;
    let ghost mut cost: nat = 0;
    let ghost s = x.s();
    loop
        invariant
            x.wf(),
            s == x.s(),
            i <= p <= s.len(),
            detected_indent(s, i as int, m - 1, 0) == detected_indent(s, p as int, m - 1, most as int),
            cost + passed(s, p as int) == passed(s, i as int),
        decreases s.len() - p,
    {
        let k = x.spaces(p);
        let e = p + k;
        let longest = if k > most {
            k
        } else {
            most
        };
        if e >= x.len() {
            return (
                Some(
                    if longest > m {
                        longest
                    } else {
                        m
                    },
                ),
                Ghost(cost),
            );
        }
        let b = x.brk(e);
        if b > 0 {
            p = e + b;
            most = longest;
            proof {
                cost = cost + 1;
            }
        } else if k < m {
            return (
                Some(
                    if most > m {
                        most
                    } else {
                        m
                    },
                ),
                Ghost(cost),
            );
        } else if most <= k {
            return (Some(k), Ghost(cost));
        } else {
            return (None, Ghost(cost));
        }
    }
}

// --- The lines ------------------------------------------------------------------------------------

/// `text_line`.
fn next_line(x: &Text, n: usize, p: usize) -> (r: (Option<(usize, usize, usize)>, Ghost<nat>))
    requires
        x.wf(),
        p <= x.s().len(),
        line_or_end(x.s(), p as int),
    ensures
        match r.0 {
            Some((c, s, j)) => text_line(n as int, x.s(), p as int) == Some((c as nat, s as int, j as int))
                && p + c <= s < j <= x.s().len() && outside(x.s(), j as int),
            None => text_line(n as int, x.s(), p as int) is None,
        },
        r.1@ <= empties(false, n as int, x.s(), p as int),
        r.0 is Some ==> r.1@ <= (r.0->0).0,
{
    proof {
        lemma_text_line(n as int, x.s(), p as int);
    }
    let (m, c, g) = empty_lines(x, false, n, p);
    if x.spaces(m) >= n {
        let s = m + n;
        if s < x.len() && nb(x.at(s)) {
            return (Some((c, s, x.line_end(s))), g);
        }
    }
    (None, g)
}

/// The lines after one that ends at `i`, literal or folded.
spec fn more_of(lit: bool, w: bool, n: int, t: Seq<u32>, i: int) -> (int, Seq<u32>) {
    if lit {
        more(next_text(n, t), t, i)
    } else {
        fold_more(w, n, t, i)
    }
}

proof fn lemma_more_of(lit: bool, w: bool, n: int, t: Seq<u32>, i: int)
    requires
        n >= 0,
        0 <= i <= t.len(),
    ensures
        more_of(lit, w, n, t, i) == if brk(t, i) > 0 {
            match text_line(n, t, i + brk(t, i)) {
                Some((c, s, j)) => {
                    let v = is_s_white(t[s]);
                    let m = more_of(lit, v, n, t, j);
                    let b = if lit || w || v {
                        lfs(1 + c)
                    } else {
                        bend(c)
                    };
                    (m.0, b + t.subrange(s, j) + m.1)
                },
                None => (i, Seq::empty()),
            }
        } else {
            (i, Seq::empty())
        },
{
    if brk(t, i) > 0 {
        lemma_brk_starts(t, i);
        lemma_text_line(n, t, i + brk(t, i));
    }
    let nx = next_text(n, t);
    assert(nx(i) == if brk(t, i) > 0 {
        match text_line(n, t, i + brk(t, i)) {
            Some((c, s, j)) => Some((j, lfs(1 + c) + t.subrange(s, j))),
            None => None,
        }
    } else {
        None
    });
    reveal_with_fuel(more, 2);
    reveal_with_fuel(fold_more, 2);
}

/// How many empty lines are after the line that ends at `j`.
spec fn trail(n: int, t: Seq<u32>, j: int) -> nat {
    empties(false, n, t, j + brk(t, j))
}

fn more_lines(x: &Text, lit: bool, white: bool, n: usize, i: usize, out: &mut Vec<u32>) -> (r: (
    usize,
    Ghost<nat>,
))
    requires
        x.wf(),
        outside(x.s(), i as int),
    ensures
        more_of(lit, white, n as int, x.s(), i as int).0 == r.0,
        final(out)@ == old(out)@ + more_of(lit, white, n as int, x.s(), i as int).1,
        outside(x.s(), r.0 as int),
        i <= r.0,
        final(out)@.len() <= old(out)@.len() + (r.0 - i),
        r.1@ <= 4 * (r.0 - i) + trail(n as int, x.s(), r.0 as int),
{
    let ghost s = x.s();
    let ghost n0 = n as int;
    let ghost all = more_of(lit, white, n0, s, i as int);
    let mut j = i;
    let mut w = white;
    let ghost mut cost: nat = 0;
    proof {
        assert(old(out)@ + all.1 == out@ + more_of(lit, w, n0, s, j as int).1);
    }
    loop
        invariant
            x.wf(),
            s == x.s(),
            n0 == n,
            i <= j,
            outside(s, j as int),
            all == more_of(lit, white, n0, s, i as int),
            all.0 == more_of(lit, w, n0, s, j as int).0,
            old(out)@ + all.1 == out@ + more_of(lit, w, n0, s, j as int).1,
            out@.len() <= old(out)@.len() + (j - i),
            cost <= 4 * (j - i),
        decreases s.len() - j,
    {
        let b = x.brk(j);
        proof {
            lemma_more_of(lit, w, n0, s, j as int);
        }
        if b == 0 {
            proof {
                assert(out@ + Seq::<u32>::empty() =~= out@);
            }
            return (j, Ghost(cost));
        }
        proof {
            lemma_brk_starts(s, j as int);
        }
        let (l, Ghost(g)) = next_line(x, n, j + b);
        match l {
            None => {
                proof {
                    assert(out@ + Seq::<u32>::empty() =~= out@);
                }
                return (j, Ghost(cost + g));
            },
            Some((c, a, z)) => {
                let ghost before = out@;
                let v = x.at(a) == 0x20 || x.at(a) == 0x09;
                let ghost rest = more_of(lit, v, n0, s, z as int).1;
                let Ghost(g2) = if lit || w || v {
                    feeds(c + 1, out)
                } else {
                    add_fold(c, out)
                };
                let ghost mid = out@.skip(before.len() as int);
                let Ghost(g3) = copy(x, a, z, out);
                proof {
                    let y = s.subrange(a as int, z as int);
                    assert(mid =~= if lit || w || v {
                        lfs(1 + c as nat)
                    } else {
                        bend(c as nat)
                    });
                    assert(more_of(lit, w, n0, s, j as int).1 =~= mid + y + rest);
                    assert(out@ =~= before + (mid + y));
                    assert(before + (mid + y + rest) =~= out@ + rest);
                    cost = cost + g + g2 + g3 + 1;
                }
                j = z;
                w = v;
            },
        }
    }
}

// --- The whole scalar -----------------------------------------------------------------------------

/// All the lines of text of a scalar.
#[verifier::opaque]
pub open spec fn lines_of(lit: bool, n: int, t: Seq<u32>, q: int) -> Read {
    if lit {
        literal_lines(n, t, q)
    } else {
        folded_lines(n, t, q)
    }
}

/// The lines of text from `q` on, up to the end of the last, if there are any.
fn body(x: &Text, lit: bool, n: usize, q: usize) -> (r: (Option<usize>, Vec<u32>, Ghost<nat>))
    requires
        x.wf(),
        q <= x.s().len(),
        line_or_end(x.s(), q as int),
    ensures
        match r.0 {
            Some(j) => lines_of(lit, n as int, x.s(), q as int) == Some((j as int, r.1@)) && q < j && outside(
                x.s(),
                j as int,
            ) && r.1@.len() <= j - q && r.2@ <= 4 * (j - q) + trail(n as int, x.s(), j as int),
            None => lines_of(lit, n as int, x.s(), q as int) is None && r.1@ == Seq::<u32>::empty() && r.2@
                <= empties(false, n as int, x.s(), q as int),
        },
{
    reveal(lines_of);
    let ghost s = x.s();
    let mut out: Vec<u32> = Vec::new();
    let (l, Ghost(g)) = next_line(x, n, q);
    match l {
        Some((e, a, z)) => {
            let Ghost(g1) = feeds(e, &mut out);
            let Ghost(g2) = copy(x, a, z, &mut out);
            let v = x.at(a) == 0x20 || x.at(a) == 0x09;
            let ghost before = out@;
            let (j, Ghost(g3)) = more_lines(x, lit, v, n, z, &mut out);
            proof {
                let y = lfs(e as nat) + s.subrange(a as int, z as int);
                assert(before =~= y);
            }
            (Some(j), out, Ghost(g + g1 + g2 + g3))
        },
        None => (None, out, Ghost(g)),
    }
}

/// `kept` and `trail_end`: the empty lines from `p` on, and the comments after them.
fn finish(x: &Text, n: usize, c: Chomp, p: usize, out: &mut Vec<u32>) -> (r: (usize, Ghost<nat>))
    requires
        x.wf(),
        p <= x.s().len(),
        line_or_end(x.s(), p as int),
    ensures
        r.0 == trail_end(n as int, x.s(), after_empties(false, n as int, x.s(), p as int)),
        final(out)@ == old(out)@ + kept(n as int, c, x.s(), p as int),
        line_or_end(x.s(), r.0 as int),
        p + empties(false, n as int, x.s(), p as int) <= r.0 <= x.s().len(),
        final(out)@.len() <= old(out)@.len() + (r.0 - p),
        r.1@ <= 2 * (r.0 - p),
{
    let ghost s = x.s();
    let (f, e, Ghost(g)) = empty_lines(x, false, n, p);
    proof {
        lemma_trail_end(n as int, s, f as int);
        assert(out@ + Seq::<u32>::empty() =~= out@);
    }
    let Ghost(g1) = if matches!(c, Chomp::Keep) {
        feeds(e, out)
    } else {
        Ghost(0)
    };
    let k = x.spaces(f);
    let z = if k < n && x.is(f + k, 0x23) && x.rest_of_line(f).is_some() {
        x.skip_lines(f)
    } else {
        f
    };
    (z, Ghost(g + g1))
}

/// `scalar_start`, after the `|` or `>` before `i`.
fn start(x: &Text, m: usize, i: usize) -> (r: (Option<(Chomp, usize, usize)>, Ghost<nat>))
    requires
        x.wf(),
        m <= x.s().len(),
        i <= x.s().len(),
    ensures
        match r.0 {
            Some((c, q, n)) => scalar_start(m - 1, x.s(), i as int) == Some((c, q as int, n as int)) && i
                <= q <= x.s().len() && line_or_end(x.s(), q as int) && r.1@ <= empties(
                false,
                n as int,
                x.s(),
                q as int,
            ),
            None => scalar_start(m - 1, x.s(), i as int) is None,
        },
        r.1@ <= x.s().len() - i,
{
    let ghost s = x.s();
    let (k, c, h) = head(x, i);
    let q = match x.rest_of_line(h) {
        Some(q) => q,
        None => {
            return (None, Ghost(0));
        },
    };
    proof {
        lemma_before_break(s, h as int);
    }
    if k > 0 {
        return (Some((c, q, m + k - 1)), Ghost(0));
    }
    let (w, Ghost(g)) = detect(x, m, q);
    proof {
        lemma_passed(s, q as int, m - 1, 0);
        lemma_detected(s, q as int, m - 1, 0);
    }
    match w {
        Some(w) => (Some((c, q, w)), Ghost(g)),
        None => (None, Ghost(g)),
    }
}

/// `block_scalar_at` for the `|` or `>` at `i`, in a node at the indentation `m - 1`. The characters are as
/// the text has them.
pub fn block_scalar(x: &Text, m: usize, i: usize) -> (r: (Option<(usize, Vec<u32>)>, Ghost<nat>))
    requires
        x.wf(),
        m <= x.s().len(),
        i < x.s().len(),
    ensures
        match r.0 {
            Some((j, c)) => block_scalar_at(m - 1, x.s(), i as int) == Some((j as int, c@)) && i < j
                <= x.s().len() && line_or_end(x.s(), j as int) && c@.len() <= j - i && r.1@ <= 8 * (j - i),
            None => block_scalar_at(m - 1, x.s(), i as int) is None && r.1@ <= 8 * (x.s().len() - i),
        },
{
    hide(empties);
    hide(after_empties);
    hide(skip_lines);
    hide(spaces);
    hide(starts_line);
    hide(detected_indent);
    hide(with_end);
    let ghost s = x.s();
    let (h, Ghost(g)) = start(x, m, i + 1);
    let (c, q, n) = match h {
        Some(h) => h,
        None => {
            proof {
                lemma_whole(m - 1, s, i as int);
            }
            return (None, Ghost(g));
        },
    };
    let ghost n0 = n as int;
    let lit = x.at(i) == 0x7C;
    let (l, mut out, Ghost(g1)) = body(x, lit, n, q);
    let ghost text = out@;
    proof {
        lemma_after_empties(false, n0, s, q as int);
        lemma_text_after(n0, s, q as int, lit);
    }
    let p = match l {
        None => q,
        Some(j) => {
            let b = x.brk(j);
            if j < x.len() && b == 0 {
                proof {
                    lemma_whole(m - 1, s, i as int);
                    reveal(with_end);
                    assert(empties(false, n0, s, j as int) == 0) by {
                        reveal(empties);
                        reveal(spaces);
                    }
                }
                return (None, Ghost(g + g1));
            }
            if b > 0 {
                proof {
                    lemma_brk_starts(s, j as int);
                }
                if !matches!(c, Chomp::Strip) {
                    out.push(0x0A);
                    proof {
                        assert(out@ =~= text + lfs(1));
                    }
                }
            }
            j + b
        },
    };
    let ghost ended = out@;
    let (z, Ghost(g2)) = finish(x, n, c, p, &mut out);
    proof {
        lemma_whole(m - 1, s, i as int);
        lemma_end(
            n0,
            c,
            s,
            q as int,
            match l {
                Some(j) => Some((j as int, text)),
                None => None,
            },
            p as int,
            ended,
        );
    }
    (Some((z, out)), Ghost(g + g1 + g2 + 1))
}

/// How it ends, after its lines of text `r`: `ended` is the text up to `p`, and the empty lines are after it.
proof fn lemma_end(n: int, c: Chomp, t: Seq<u32>, q: int, r: Read, p: int, ended: Seq<u32>)
    requires
        match r {
            Some((j, x)) => p == j + brk(t, j) && (j == t.len() || brk(t, j) > 0) && ended == if j == t.len()
                || c is Strip {
                x
            } else {
                x + lfs(1)
            },
            None => p == q && ended == Seq::<u32>::empty(),
        },
    ensures
        with_end(r, n, c, t, q) == Some(
            (trail_end(n, t, after_empties(false, n, t, p)), ended + kept(n, c, t, p)),
        ),
{
    let k = kept(n, c, t, p);
    match r {
        Some((j, x)) => {
            assert(x + (lfs(1) + k) =~= x + lfs(1) + k);
            assert(x + (Seq::<u32>::empty() + k) =~= x + k);
        },
        None => {
            assert(ended + k =~= k);
        },
    }
}

proof fn lemma_whole(n: int, t: Seq<u32>, i: int)
    ensures
        block_scalar_at(n, t, i) == match scalar_start(n, t, i + 1) {
            Some((c, q, w)) => with_end(lines_of(t[i] == 0x7C, w, t, q), w, c, t, q),
            None => None,
        },
{
    reveal(lines_of);
}

/// The empty lines before the first line of text come before the end of the text.
pub proof fn lemma_text_after(n: int, t: Seq<u32>, q: int, lit: bool)
    requires
        line_or_end(t, q),
        n >= 0,
    ensures
        lines_of(lit, n, t, q) is Some ==> q + empties(false, n, t, q) <= (lines_of(lit, n, t, q)->0).0,
{
    reveal(lines_of);
    if text_line(n, t, q) is Some {
        lemma_text_line(n, t, q);
        let (c, s, j) = text_line(n, t, q)->0;
        lemma_more_end(lit, is_s_white(t[s]), n, t, j);
    }
}

proof fn lemma_more_end(lit: bool, w: bool, n: int, t: Seq<u32>, i: int)
    requires
        n >= 0,
        0 <= i <= t.len(),
    ensures
        more_of(lit, w, n, t, i).0 >= i,
    decreases t.len() - i,
{
    lemma_more_of(lit, w, n, t, i);
    if brk(t, i) > 0 {
        lemma_brk_starts(t, i);
        lemma_text_line(n, t, i + brk(t, i));
        if let Some((c, s, j)) = text_line(n, t, i + brk(t, i)) {
            lemma_more_end(lit, is_s_white(t[s]), n, t, j);
        }
    }
}

} // verus!
