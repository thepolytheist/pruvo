//! White space, newlines and comments: where each ends, as functions of the position.
//!
//! What may follow a value decides where it ends, so [`follows`] is here too.

#[cfg(verus_only)]
use pruvo_core::grammar::*;
#[cfg(verus_only)]
use pruvo_core::interp::pos::*;
#[cfg(verus_only)]
use pruvo_toml_spec::syntax::*;
use vstd::prelude::*;

verus! {

/// One character.
pub proof fn lemma_ch(c: u32, s: Seq<u32>, i: int, j: int)
    ensures
        at(ch(c), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && s[i] == c),
{
    if at(ch(c), s, i, j) {
        assert(s.subrange(i, j).len() == 1);
        assert(s.subrange(i, j)[0] == s[i]);
    }
    if 0 <= i < s.len() && j == i + 1 && s[i] == c {
        assert(s.subrange(i, j) =~= seq![c]);
    }
}

/// Two characters.
pub proof fn lemma_lit2(a: u32, b: u32, s: Seq<u32>, i: int, j: int)
    ensures
        at(lit(seq![a, b]), s, i, j) <==> (0 <= i && i + 2 <= s.len() && j == i + 2 && s[i] == a && s[i + 1] == b),
{
    if at(lit(seq![a, b]), s, i, j) {
        assert(s.subrange(i, j).len() == 2);
        assert(s.subrange(i, j)[0] == s[i] && s.subrange(i, j)[1] == s[i + 1]);
    }
    if 0 <= i && i + 2 <= s.len() && j == i + 2 && s[i] == a && s[i + 1] == b {
        assert(s.subrange(i, j) =~= seq![a, b]);
    }
}

/// Three characters.
pub proof fn lemma_lit3(a: u32, b: u32, c: u32, s: Seq<u32>, i: int, j: int)
    ensures
        at(lit(seq![a, b, c]), s, i, j) <==> (0 <= i && i + 3 <= s.len() && j == i + 3 && s[i] == a && s[i + 1] == b && s[i + 2] == c),
{
    if at(lit(seq![a, b, c]), s, i, j) {
        assert(s.subrange(i, j).len() == 3);
        assert(s.subrange(i, j)[0] == s[i] && s.subrange(i, j)[1] == s[i + 1] && s.subrange(i, j)[2] == s[i + 2]);
    }
    if 0 <= i && i + 3 <= s.len() && j == i + 3 && s[i] == a && s[i + 1] == b && s[i + 2] == c {
        assert(s.subrange(i, j) =~= seq![a, b, c]);
    }
}

// --- `ws` -----------------------------------------------------------------------------------------

/// `wschar`.
pub open spec fn is_ws(c: u32) -> bool {
    c == 0x20 || c == 0x09
}

/// Where the white space from `p` ends.
pub open spec fn ws_end(s: Seq<u32>, p: int) -> int
    decreases s.len() - p,
{
    if 0 <= p < s.len() && is_ws(s[p]) {
        ws_end(s, p + 1)
    } else {
        p
    }
}

pub proof fn lemma_wschar(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_wschar(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && is_ws(s[i])),
{
    lemma_ch(0x20, s, i, j);
    lemma_ch(0x09, s, i, j);
}

pub proof fn lemma_ws_end(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        p <= ws_end(s, p) <= s.len(),
        at(p_ws(), s, p, ws_end(s, p)),
        ws_end(s, p) < s.len() ==> !is_ws(s[ws_end(s, p)]),
        ws_end(s, ws_end(s, p)) == ws_end(s, p),
    decreases s.len() - p,
{
    if p < s.len() && is_ws(s[p]) {
        lemma_ws_end(s, p + 1);
        lemma_wschar(s, p, p + 1);
        lemma_star_cons(p_wschar(), s, p, p + 1, ws_end(s, p));
    } else {
        lemma_star_none(p_wschar(), s, p);
    }
}

/// `ws` from `p` to `m` stops short of where the white space ends, or there.
pub proof fn lemma_ws_to(s: Seq<u32>, p: int, m: int)
    requires
        at(p_ws(), s, p, m),
    ensures
        ws_end(s, m) == ws_end(s, p),
        m < s.len() && !is_ws(s[m]) ==> m == ws_end(s, p),
        m == s.len() ==> m == ws_end(s, p),
    decreases m - p,
{
    if p < m {
        let n = lemma_star_first(p_wschar(), s, p, m);
        lemma_wschar(s, p, n);
        lemma_ws_to(s, n, m);
    }
}

// --- `newline` and `comment` ----------------------------------------------------------------------

/// How long the `newline` at `p` is, 0 if there is none.
pub open spec fn nl(s: Seq<u32>, p: int) -> int {
    if 0 <= p < s.len() && s[p] == 0x0A {
        1
    } else if 0 <= p && p + 1 < s.len() && s[p] == 0x0D && s[p + 1] == 0x0A {
        2
    } else {
        0
    }
}

pub proof fn lemma_nl(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_newline(), s, i, j) <==> (nl(s, i) > 0 && j == i + nl(s, i)),
{
    lemma_ch(0x0A, s, i, j);
    lemma_lit2(0x0D, 0x0A, s, i, j);
}

/// A character of a comment.
pub open spec fn in_comment(c: u32) -> bool {
    c == 0x09 || 0x20 <= c <= 0x7E || non_ascii(c)
}

/// Where the characters of a comment from `p` end.
pub open spec fn line_end(s: Seq<u32>, p: int) -> int
    decreases s.len() - p,
{
    if 0 <= p < s.len() && in_comment(s[p]) {
        line_end(s, p + 1)
    } else {
        p
    }
}

proof fn lemma_non_eol(s: Seq<u32>, i: int, j: int)
    ensures
        at(p_non_eol(), s, i, j) <==> (0 <= i < s.len() && j == i + 1 && in_comment(s[i])),
{
    lemma_class_at(|c: u32| c == 0x09 || 0x20 <= c <= 0x7E || non_ascii(c), s, i, j);
}

pub proof fn lemma_line_end(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        p <= line_end(s, p) <= s.len(),
        at(star(p_non_eol()), s, p, line_end(s, p)),
        line_end(s, p) < s.len() ==> !in_comment(s[line_end(s, p)]),
    decreases s.len() - p,
{
    if p < s.len() && in_comment(s[p]) {
        lemma_line_end(s, p + 1);
        lemma_non_eol(s, p, p + 1);
        lemma_star_cons(p_non_eol(), s, p, p + 1, line_end(s, p));
    } else {
        lemma_star_none(p_non_eol(), s, p);
    }
}

proof fn lemma_line_to(s: Seq<u32>, p: int, m: int)
    requires
        at(star(p_non_eol()), s, p, m),
    ensures
        line_end(s, m) == line_end(s, p),
    decreases m - p,
{
    if p < m {
        let n = lemma_star_first(p_non_eol(), s, p, m);
        lemma_non_eol(s, p, n);
        lemma_line_to(s, n, m);
    }
}

/// `[ comment ]`: where the comment at `p` ends, or `p` if there is none.
pub open spec fn comment_end(s: Seq<u32>, p: int) -> int {
    if 0 <= p < s.len() && s[p] == 0x23 {
        line_end(s, p + 1)
    } else {
        p
    }
}

pub proof fn lemma_comment_end(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        p <= comment_end(s, p) <= s.len(),
        at(opt(p_comment()), s, p, comment_end(s, p)),
{
    if p < s.len() && s[p] == 0x23 {
        lemma_line_end(s, p + 1);
        lemma_ch(0x23, s, p, p + 1);
        lemma_glue(ch(0x23), star(p_non_eol()), s, p, p + 1, line_end(s, p + 1));
    }
}

/// The end of the text, or a newline.
pub open spec fn eol(s: Seq<u32>, p: int) -> bool {
    p == s.len() || nl(s, p) > 0
}

/// A comment before the end of a line ends there.
pub proof fn lemma_comment_to(s: Seq<u32>, p: int, m: int)
    requires
        at(opt(p_comment()), s, p, m),
        eol(s, m),
    ensures
        m == comment_end(s, p),
{
    if p < m {
        let a = lemma_cut(ch(0x23), star(p_non_eol()), s, p, m);
        lemma_ch(0x23, s, p, a);
        lemma_line_to(s, a, m);
    }
}

// --- `ws-comment-newline` -------------------------------------------------------------------------

/// Where `ws-comment-newline` from `p` ends, read as far as it goes.
pub open spec fn wcn_end(s: Seq<u32>, p: int) -> int
    decreases s.len() - p,
{
    if 0 <= p < s.len() && is_ws(s[p]) {
        wcn_end(s, p + 1)
    } else {
        let q = comment_end(s, p);
        if 0 <= p <= q && nl(s, q) > 0 {
            wcn_end(s, q + nl(s, q))
        } else {
            p
        }
    }
}

/// One step of `ws-comment-newline`.
spec fn p_piece() -> Lang {
    alt(p_wschar(), cat(opt(p_comment()), p_newline()))
}

pub proof fn lemma_wcn_end(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        p <= wcn_end(s, p) <= s.len(),
        at(p_ws_comment_newline(), s, p, wcn_end(s, p)),
        wcn_end(s, wcn_end(s, p)) == wcn_end(s, p),
    decreases s.len() - p,
{
    let e = wcn_end(s, p);
    if p < s.len() && is_ws(s[p]) {
        lemma_wcn_end(s, p + 1);
        lemma_wschar(s, p, p + 1);
        assert(at(p_piece(), s, p, p + 1));
        lemma_star_cons(p_piece(), s, p, p + 1, e);
    } else {
        lemma_comment_end(s, p);
        let q = comment_end(s, p);
        if nl(s, q) > 0 {
            let n = q + nl(s, q);
            lemma_wcn_end(s, n);
            lemma_nl(s, q, n);
            lemma_glue(opt(p_comment()), p_newline(), s, p, q, n);
            assert(at(p_piece(), s, p, n));
            lemma_star_cons(p_piece(), s, p, n, e);
        } else {
            lemma_star_none(p_piece(), s, p);
        }
    }
}

/// A character that ends white space, newlines and comments.
pub open spec fn solid(c: u32) -> bool {
    !is_ws(c) && c != 0x0A && c != 0x0D && c != 0x23
}

/// `ws-comment-newline` from `p` to `m` leaves the same rest to skip.
pub proof fn lemma_wcn_to(s: Seq<u32>, p: int, m: int)
    requires
        at(p_ws_comment_newline(), s, p, m),
    ensures
        wcn_end(s, m) == wcn_end(s, p),
        m < s.len() && solid(s[m]) ==> m == wcn_end(s, p),
    decreases m - p,
{
    if p < m {
        assert(at(star(p_piece()), s, p, m));
        let n = lemma_star_first(p_piece(), s, p, m);
        lemma_wschar(s, p, n);
        if !at(p_wschar(), s, p, n) {
            assert(at(cat(opt(p_comment()), p_newline()), s, p, n));
            let q = lemma_cut(opt(p_comment()), p_newline(), s, p, n);
            lemma_nl(s, q, n);
            lemma_comment_to(s, p, q);
            if q == p {
            } else {
                let a = lemma_cut(ch(0x23), star(p_non_eol()), s, p, q);
                lemma_ch(0x23, s, p, a);
            }
        }
        lemma_wcn_to(s, n, m);
    }
}

/// White space alone is part of what `ws-comment-newline` skips.
pub proof fn lemma_wcn_ws(s: Seq<u32>, p: int)
    requires
        0 <= p <= s.len(),
    ensures
        wcn_end(s, ws_end(s, p)) == wcn_end(s, p),
    decreases s.len() - p,
{
    if p < s.len() && is_ws(s[p]) {
        lemma_wcn_ws(s, p + 1);
    }
}

// --- What follows a value -------------------------------------------------------------------------

/// `c` can come after a value and white space.
pub open spec fn stop(c: u32) -> bool {
    c == 0x0A || c == 0x0D || c == 0x23 || c == 0x2C || c == 0x5D || c == 0x7D
}

/// After white space from `j`, the text ends or a character comes that can follow a value.
pub open spec fn follows(s: Seq<u32>, j: int) -> bool {
    let q = ws_end(s, j);
    q < s.len() ==> stop(s[q])
}

/// A value before a comma or closing bracket, comments and newlines aside, ends where one can.
pub proof fn lemma_follows(s: Seq<u32>, j: int)
    requires
        0 <= j <= s.len(),
        wcn_end(s, j) < s.len(),
        stop(s[wcn_end(s, j)]),
    ensures
        follows(s, j),
{
    lemma_wcn_ws(s, j);
    lemma_ws_end(s, j);
}

// --- The readers ----------------------------------------------------------------------------------

/// Skips white space. The cost is a step for each character.
pub fn skip_ws(s: &[u32], p: usize) -> (r: (usize, Ghost<nat>))
    requires
        p <= s@.len(),
    ensures
        r.0 == ws_end(s@, p as int),
        p <= r.0 <= s@.len(),
        r.1@ == r.0 - p,
{
    let mut q = p;
    while q < s.len() && (s[q] == 0x20 || s[q] == 0x09)
        invariant
            p <= q <= s@.len(),
            ws_end(s@, q as int) == ws_end(s@, p as int),
        decreases s@.len() - q,
    {
        q += 1;
    }
    (q, Ghost((q - p) as nat))
}

/// The length of the newline at `p`, 0 if there is none.
pub fn newline(s: &[u32], p: usize) -> (r: usize)
    requires
        p <= s@.len(),
    ensures
        r == nl(s@, p as int),
        p + r <= s@.len(),
{
    if p < s.len() && s[p] == 0x0A {
        1
    } else if s.len() - p >= 2 && s[p] == 0x0D && s[p + 1] == 0x0A {
        2
    } else {
        0
    }
}

/// Skips the comment at `p`, if there is one.
pub fn skip_comment(s: &[u32], p: usize) -> (r: (usize, Ghost<nat>))
    requires
        p <= s@.len(),
    ensures
        r.0 == comment_end(s@, p as int),
        p <= r.0 <= s@.len(),
        r.1@ == r.0 - p,
{
    if p >= s.len() || s[p] != 0x23 {
        return (p, Ghost(0));
    }
    let mut q = p + 1;
    while q < s.len() && (s[q] == 0x09 || (0x20 <= s[q] && s[q] <= 0x7E) || (0x80 <= s[q] && s[q] <= 0xD7FF) || (0xE000 <= s[q] && s[q]
        <= 0x10FFFF))
        invariant
            p < q <= s@.len(),
            line_end(s@, q as int) == line_end(s@, p + 1),
        decreases s@.len() - q,
    {
        q += 1;
    }
    (q, Ghost((q - p) as nat))
}

/// Skips `ws-comment-newline`. A comment that no newline ends is read and not skipped, so the cost is
/// within two steps for each character skipped and one for each left.
pub fn skip_wcn(s: &[u32], p: usize) -> (r: (usize, Ghost<nat>))
    requires
        p <= s@.len(),
    ensures
        r.0 == wcn_end(s@, p as int),
        p <= r.0 <= s@.len(),
        r.0 < s@.len() && s@[r.0 as int] != 0x23 ==> r.1@ <= 2 * (r.0 - p),
        r.1@ <= 2 * (r.0 - p) + (s@.len() - r.0),
{
    let mut q = p;
    let ghost mut cost: nat = 0;
    loop
        invariant
            p <= q <= s@.len(),
            wcn_end(s@, q as int) == wcn_end(s@, p as int),
            cost <= 2 * (q - p),
        decreases s@.len() - q,
    {
        if q < s.len() && (s[q] == 0x20 || s[q] == 0x09) {
            q += 1;
            proof {
                cost = cost + 1;
            }
        } else {
            let (c, Ghost(n)) = skip_comment(s, q);
            let l = newline(s, c);
            if l == 0 {
                return (q, Ghost(cost + n));
            }
            proof {
                cost = cost + n + 1;
            }
            q = c + l;
        }
    }
}

} // verus!
