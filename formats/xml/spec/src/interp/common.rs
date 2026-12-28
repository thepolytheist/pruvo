//! Checkers for XML 1.0 (Fifth Edition) §2.3 (except names).

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::common::*;
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, whole_fn};
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::names::{is_name_char, is_x20};
use crate::interp::references::{is_pe_reference, is_reference};
#[cfg(verus_only)]
use crate::interp::references::{lemma_pe_reference_shape, lemma_reference_shape, ref_shape};
use crate::interp::wends::{
    Ends, len_below_max, w_cat, w_class, w_matches, w_opt, w_plus_class, w_star, w_whole,
};
#[cfg(verus_only)]
use crate::names::{name_char, x20};
#[cfg(verus_only)]
use crate::references::{p_pe_reference, p_reference};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Executable check for the alternatives of production [3].
pub fn is_space(c: u32) -> (r: bool)
    ensures
        r == space()(c),
{
    c == 0x20 || c == 0x9 || c == 0xD || c == 0xA
}

/// Executable check for production [3] `S`.
pub fn is_s(s: &[u32]) -> (r: bool)
    ensures
        r == p_s()(s@),
{
    proof {
        lemma_plus_class(space(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> space()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_space(s[i]) {
            proof {
                lemma_plus_class(space(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(space(), s@);
    }
    true
}

/// Executable check for production [7] `Nmtoken`.
pub fn is_nmtoken(s: &[u32]) -> (r: bool)
    ensures
        r == p_nmtoken()(s@),
{
    proof {
        lemma_plus_class(name_char(), s@);
    }
    if s.is_empty() {
        return false;
    }
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            forall|j: int| 0 <= j < i ==> name_char()(#[trigger] s@[j]),
        decreases s@.len() - i,
    {
        if !is_name_char(s[i]) {
            proof {
                lemma_plus_class(name_char(), s@);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_plus_class(name_char(), s@);
    }
    true
}

/// A quote, then characters that are `Char`s other than that quote, then the same quote.
fn is_quoted_chars(s: &[u32], q: u32) -> (r: bool)
    ensures
        r == (s@.len() >= 2 && s@[0] == q && s@[s@.len() - 1] == q && forall|i: int|
            1 <= i < s@.len() - 1 ==> p_char(#[trigger] s@[i]) && s@[i] != q),
{
    let n = s.len();
    if n < 2 || s[0] != q || s[n - 1] != q {
        return false;
    }
    let mut i: usize = 1;
    while i < n - 1
        invariant
            2 <= n == s@.len(),
            1 <= i <= n - 1,
            forall|j: int| 1 <= j < i ==> p_char(#[trigger] s@[j]) && s@[j] != q,
        decreases n - 1 - i,
    {
        if !is_char(s[i]) || s[i] == q {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable check for production [11] `SystemLiteral`.
pub fn is_system_literal(s: &[u32]) -> (r: bool)
    ensures
        r == p_system_literal()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        lemma_quoted(0x22, not_dquote(), s@);
        lemma_quoted(0x27, not_squote(), s@);
    }
    is_quoted_chars(s, 0x22) || is_quoted_chars(s, 0x27)
}

/// Executable check for the alternatives of production [13] `PubidChar`.
pub fn is_pubid_char_code(c: u32) -> (r: bool)
    ensures
        r == pubid_char()(c),
{
    c == 0x20 || c == 0xD || c == 0xA || (0x61 <= c && c <= 0x7A) || (0x41 <= c && c <= 0x5A)
        || (0x30 <= c && c <= 0x39) || c == 0x2D || c == 0x27 || c == 0x28 || c == 0x29 || c
        == 0x2B || c == 0x2C || c == 0x2E || c == 0x2F || c == 0x3A || c == 0x3D || c == 0x3F
        || c == 0x3B || c == 0x21 || c == 0x2A || c == 0x23 || c == 0x40 || c == 0x24 || c
        == 0x5F || c == 0x25
}

/// Executable check for production [13] `PubidChar`.
pub fn is_pubid_char(s: &[u32]) -> (r: bool)
    ensures
        r == p_pubid_char()(s@),
{
    s.len() == 1 && is_pubid_char_code(s[0])
}

/// A quote, then `PubidChar`s other than that quote, then the same quote.
fn is_quoted_pubid(s: &[u32], q: u32) -> (r: bool)
    ensures
        r == (s@.len() >= 2 && s@[0] == q && s@[s@.len() - 1] == q && forall|i: int|
            1 <= i < s@.len() - 1 ==> pubid_char()(#[trigger] s@[i]) && s@[i] != q),
{
    let n = s.len();
    if n < 2 || s[0] != q || s[n - 1] != q {
        return false;
    }
    let mut i: usize = 1;
    while i < n - 1
        invariant
            2 <= n == s@.len(),
            1 <= i <= n - 1,
            forall|j: int| 1 <= j < i ==> pubid_char()(#[trigger] s@[j]) && s@[j] != q,
        decreases n - 1 - i,
    {
        if !is_pubid_char_code(s[i]) || s[i] == q {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable check for production [12] `PubidLiteral`.
pub fn is_pubid_literal(s: &[u32]) -> (r: bool)
    ensures
        r == p_pubid_literal()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        // '"' PubidChar* '"': PubidChar never includes '"', so "other than the quote" is free.
        let dq_class = |c: u32| pubid_char()(c) && c != 0x22;
        assert(pubid_char() =~= dq_class);
        lemma_quoted(0x22, dq_class, s@);
        // "'" (PubidChar - "'")* "'"
        lemma_minus_class_lit(pubid_char(), 0x27);
        lemma_quoted(0x27, |c: u32| pubid_char()(c) && c != 0x27, s@);
    }
    is_quoted_pubid(s, 0x22) || is_quoted_pubid(s, 0x27)
}

// --- [9] EntityValue and [10] AttValue -----------------------------------------------------
//
// Both are a quote, then a run of pieces, then the same quote. A piece is one ordinary
// character or a reference. A reference starts with a "starter" (`&`, and `%` in an entity
// value) that no ordinary character can be, and ends at its first `;` (`ref_shape`), so the
// run splits into pieces in exactly one way and a left-to-right scan finds it.

/// The ordinary-character class of [9] (`pe`) or [10] (`!pe`) for quote `q`.
pub open spec fn value_char(pe: bool, q: u32) -> spec_fn(u32) -> bool {
    if pe {
        |c: u32| p_char(c) && c != 0x25 && c != 0x26 && c != q
    } else {
        |c: u32| p_char(c) && c != 0x3C && c != 0x26 && c != q
    }
}

/// The repeated piece of [9] (`pe`) or [10] (`!pe`).
pub open spec fn value_piece(pe: bool, c: spec_fn(u32) -> bool) -> Lang {
    if pe {
        alt(class(c), alt(p_pe_reference(), p_reference()))
    } else {
        alt(class(c), p_reference())
    }
}

/// A character that starts a reference: `&`, or `%` where parameter-entity references are
/// allowed.
pub open spec fn starter(pe: bool, ch: u32) -> bool {
    ch == 0x26 || (pe && ch == 0x25)
}

/// The reference production for a piece starting with `ch`.
pub open spec fn reference_for(ch: u32) -> Lang {
    if ch == 0x25 {
        p_pe_reference()
    } else {
        p_reference()
    }
}

/// One step of the unique split of a run of pieces: either the first character is an
/// ordinary one, or it starts a reference that ends at the first `;` (index `k`).
pub proof fn lemma_value_token(pe: bool, c: spec_fn(u32) -> bool, s: Seq<u32>, k: int)
    requires
        forall|ch: u32| #[trigger] c(ch) ==> !starter(pe, ch),
        s.len() > 0,
        1 <= k <= s.len(),
        forall|j: int| 1 <= j < k ==> #[trigger] s[j] != 0x3B,
        k < s.len() ==> s[k] == 0x3B,
    ensures
        in_star(value_piece(pe, c), s) == if starter(pe, s[0]) {
            k < s.len() && reference_for(s[0])(s.subrange(0, k + 1)) && in_star(
                value_piece(pe, c),
                s.subrange(k + 1, s.len() as int),
            )
        } else {
            c(s[0]) && in_star(value_piece(pe, c), s.subrange(1, s.len() as int))
        },
{
    let p = value_piece(pe, c);
    if in_star(p, s) {
        let i = choose|i: int|
            1 <= i <= s.len() && #[trigger] p(s.subrange(0, i)) && in_star(
                p,
                s.subrange(i, s.len() as int),
            );
        let piece = s.subrange(0, i);
        assert(piece[0] == s[0]);
        if class(c)(piece) {
            assert(i == 1);
            assert(c(s[0]));
            assert(!starter(pe, s[0]));
            assert(s.subrange(1, s.len() as int) == s.subrange(i, s.len() as int));
        } else {
            // The piece is a reference, so it starts with a starter and ends at the first ';'.
            if p_reference()(piece) {
                lemma_reference_shape(piece);
            } else {
                assert(pe && p_pe_reference()(piece));
                lemma_pe_reference_shape(piece);
            }
            assert(piece[i - 1] == s[i - 1]);
            assert forall|j: int| 1 <= j < i - 1 implies s[j] != 0x3B by {
                assert(piece[j] == s[j]);
            }
            if k < i - 1 {
                assert(piece[k] == s[k]);
            }
            assert(k == i - 1);
            assert(starter(pe, s[0]));
            assert(s.subrange(0, k + 1) == piece);
            assert(reference_for(s[0])(piece));
        }
    }
    if pe {
        assert(p == alt(class(c), alt(p_pe_reference(), p_reference())));
    } else {
        assert(p == alt(class(c), p_reference()));
    }
    if starter(pe, s[0]) {
        if k < s.len() && reference_for(s[0])(s.subrange(0, k + 1)) && in_star(
            p,
            s.subrange(k + 1, s.len() as int),
        ) {
            assert(p(s.subrange(0, k + 1)));
            assert(in_star(p, s));
        }
    } else if c(s[0]) && in_star(p, s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
        assert(p(s.subrange(0, 1)));
        assert(in_star(p, s));
    }
}

/// The repeated piece of [9] (`pe`) or [10] (`!pe`) with every [66] `CharRef` to a legal
/// character (`expansion::reference_legal`; §4.1, WFC: Legal Character).
pub open spec fn value_piece_legal(pe: bool, c: spec_fn(u32) -> bool) -> Lang {
    if pe {
        alt(class(c), alt(p_pe_reference(), crate::expansion::reference_legal()))
    } else {
        alt(class(c), crate::expansion::reference_legal())
    }
}

/// The legal reference production for a piece starting with `ch`.
pub open spec fn reference_legal_for(ch: u32) -> Lang {
    if ch == 0x25 {
        p_pe_reference()
    } else {
        crate::expansion::reference_legal()
    }
}

/// `lemma_value_token` for `value_piece_legal`: a legal reference is a reference, so it too ends
/// at the first `;`.
pub proof fn lemma_value_token_legal(pe: bool, c: spec_fn(u32) -> bool, s: Seq<u32>, k: int)
    requires
        forall|ch: u32| #[trigger] c(ch) ==> !starter(pe, ch),
        s.len() > 0,
        1 <= k <= s.len(),
        forall|j: int| 1 <= j < k ==> #[trigger] s[j] != 0x3B,
        k < s.len() ==> s[k] == 0x3B,
    ensures
        in_star(value_piece_legal(pe, c), s) == if starter(pe, s[0]) {
            k < s.len() && reference_legal_for(s[0])(s.subrange(0, k + 1)) && in_star(
                value_piece_legal(pe, c),
                s.subrange(k + 1, s.len() as int),
            )
        } else {
            c(s[0]) && in_star(value_piece_legal(pe, c), s.subrange(1, s.len() as int))
        },
{
    let p = value_piece_legal(pe, c);
    let rl = crate::expansion::reference_legal();
    assert forall|u: Seq<u32>| #[trigger] rl(u) implies p_reference()(u) by {}
    if in_star(p, s) {
        let i = choose|i: int|
            1 <= i <= s.len() && #[trigger] p(s.subrange(0, i)) && in_star(
                p,
                s.subrange(i, s.len() as int),
            );
        let piece = s.subrange(0, i);
        assert(piece[0] == s[0]);
        if class(c)(piece) {
            assert(i == 1);
            assert(c(s[0]));
            assert(!starter(pe, s[0]));
            assert(s.subrange(1, s.len() as int) == s.subrange(i, s.len() as int));
        } else {
            if rl(piece) {
                assert(p_reference()(piece));
                lemma_reference_shape(piece);
            } else {
                assert(pe && p_pe_reference()(piece));
                lemma_pe_reference_shape(piece);
            }
            assert(piece[i - 1] == s[i - 1]);
            assert forall|j: int| 1 <= j < i - 1 implies s[j] != 0x3B by {
                assert(piece[j] == s[j]);
            }
            if k < i - 1 {
                assert(piece[k] == s[k]);
            }
            assert(k == i - 1);
            assert(starter(pe, s[0]));
            assert(s.subrange(0, k + 1) == piece);
            assert(reference_legal_for(s[0])(piece));
        }
    }
    if pe {
        assert(p == alt(class(c), alt(p_pe_reference(), rl)));
    } else {
        assert(p == alt(class(c), rl));
    }
    if starter(pe, s[0]) {
        if k < s.len() && reference_legal_for(s[0])(s.subrange(0, k + 1)) && in_star(
            p,
            s.subrange(k + 1, s.len() as int),
        ) {
            assert(p(s.subrange(0, k + 1)));
            assert(in_star(p, s));
        }
    } else if c(s[0]) && in_star(p, s.subrange(1, s.len() as int)) {
        assert(class(c)(s.subrange(0, 1)));
        assert(p(s.subrange(0, 1)));
        assert(in_star(p, s));
    }
}

/// Executable check for the class `value_char`.
fn is_value_char(ch: u32, pe: bool, q: u32) -> (r: bool)
    ensures
        r == value_char(pe, q)(ch),
{
    if pe {
        is_char(ch) && ch != 0x25 && ch != 0x26 && ch != q
    } else {
        is_char(ch) && ch != 0x3C && ch != 0x26 && ch != q
    }
}

/// Executable check that `body` is a run of `value_piece`s.
fn is_value_body(body: &[u32], pe: bool, q: u32) -> (r: bool)
    ensures
        r == in_star(value_piece(pe, value_char(pe, q)), body@),
{
    let n = body.len();
    let mut pos: usize = 0;
    proof {
        assert(body@.subrange(0, n as int) =~= body@);
    }
    while pos < n
        invariant
            n == body@.len(),
            0 <= pos <= n,
            in_star(value_piece(pe, value_char(pe, q)), body@) == in_star(
                value_piece(pe, value_char(pe, q)),
                body@.subrange(pos as int, n as int),
            ),
        decreases n - pos,
    {
        let ch = body[pos];
        // Find the first ';' after `pos` (or `n`).
        let mut k: usize = pos + 1;
        while k < n && body[k] != 0x3B
            invariant
                pos < k <= n,
                n == body@.len(),
                forall|j: int| pos < j < k ==> #[trigger] body@[j] != 0x3B,
            decreases n - k,
        {
            k += 1;
        }
        proof {
            let t = body@.subrange(pos as int, n as int);
            assert forall|j: int| 1 <= j < k - pos implies #[trigger] t[j] != 0x3B by {
                assert(t[j] == body@[pos + j]);
            }
            assert forall|x: u32| #[trigger] value_char(pe, q)(x) implies !starter(pe, x) by {}
            lemma_value_token(pe, value_char(pe, q), t, k - pos);
            assert(t[0] == ch);
            if k < n {
                assert(t[k - pos] == body@[k as int]);
                assert(t.subrange(0, k - pos + 1) =~= body@.subrange(pos as int, k + 1));
                assert(t.subrange(k - pos + 1, t.len() as int) =~= body@.subrange(
                    k + 1,
                    n as int,
                ));
            }
            assert(t.subrange(1, t.len() as int) =~= body@.subrange(pos + 1, n as int));
        }
        if ch == 0x26 || (pe && ch == 0x25) {
            if k == n {
                return false;
            }
            let piece = slice_subrange(body, pos, k + 1);
            let ok = if ch == 0x25 {
                is_pe_reference(piece)
            } else {
                is_reference(piece)
            };
            if !ok {
                return false;
            }
            pos = k + 1;
        } else {
            if !is_value_char(ch, pe, q) {
                return false;
            }
            pos += 1;
        }
    }
    proof {
        assert(body@.subrange(n as int, n as int).len() == 0);
    }
    true
}

/// `q (piece)* q` for one quote `q`.
fn is_quoted_value(s: &[u32], pe: bool, q: u32) -> (r: bool)
    ensures
        r == cat(lit(seq![q]), cat(star(value_piece(pe, value_char(pe, q))), lit(seq![q])))(s@),
{
    proof {
        lemma_delimited(seq![q], star(value_piece(pe, value_char(pe, q))), seq![q], s@);
    }
    let n = s.len();
    if n < 2 || s[0] != q || s[n - 1] != q {
        proof {
            if n >= 1 {
                assert(s@.subrange(0, 1)[0] == s@[0]);
                assert(s@.subrange(n - 1, n as int)[0] == s@[n - 1]);
            }
        }
        return false;
    }
    proof {
        assert(s@.subrange(0, 1) =~= seq![q]);
        assert(s@.subrange(n - 1, n as int) =~= seq![q]);
    }
    is_value_body(slice_subrange(s, 1, n - 1), pe, q)
}

/// Executable check for production [9] `EntityValue`.
pub fn is_entity_value(s: &[u32]) -> (r: bool)
    ensures
        r == p_entity_value()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        assert(entity_value_char_dquote() =~= value_char(true, 0x22));
        assert(entity_value_char_squote() =~= value_char(true, 0x27));
    }
    is_quoted_value(s, true, 0x22) || is_quoted_value(s, true, 0x27)
}

/// Executable check for production [10] `AttValue`.
pub fn is_att_value(s: &[u32]) -> (r: bool)
    ensures
        r == p_att_value()(s@),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        assert(att_value_char_dquote() =~= value_char(false, 0x22));
        assert(att_value_char_squote() =~= value_char(false, 0x27));
    }
    is_quoted_value(s, false, 0x22) || is_quoted_value(s, false, 0x27)
}


// --- Ends functions for the generic matcher (`interp::ends`) ------------------------------

/// Windowed ends of [3] `S`.
pub fn w_s(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_s(), r@),
{
    w_plus_class(s, k, &is_space, Ghost(space()))
}

/// Windowed ends of `p_system_literal()`: every string starts with a quote.
pub fn w_system_literal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_system_literal(), r@),
{
    proof {
        lemma_starts_quoted(cat(star(class(not_dquote())), lit(str("\""))), cat(star(class(not_squote())), lit(str("'"))));
    }
    w_quoted(s, k, &is_system_literal, Ghost(p_system_literal()))
}

/// Windowed ends of `p_pubid_literal()`: every string starts with a quote.
pub fn w_pubid_literal(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_pubid_literal(), r@),
{
    proof {
        lemma_starts_quoted(cat(star(p_pubid_char()), lit(str("\""))), cat(star(minus(p_pubid_char(), lit(str("'")))), lit(str("'"))));
    }
    w_quoted(s, k, &is_pubid_literal, Ghost(p_pubid_literal()))
}

/// Windowed ends of `p_entity_value()`: every string starts with a quote.
pub fn w_entity_value(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_entity_value(), r@),
{
    proof {
        lemma_starts_quoted(cat(star(alt(class(entity_value_char_dquote()), alt(p_pe_reference(), p_reference()))), lit(str("\""))), cat(star(alt(class(entity_value_char_squote()), alt(p_pe_reference(), p_reference()))), lit(str("'"))));
    }
    w_quoted(s, k, &is_entity_value, Ghost(p_entity_value()))
}

/// Windowed ends of `S?`.
pub fn w_opt_s(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, opt(p_s()), r@),
{
    w_opt(s, k, &w_s, Ghost(p_s()))
}

/// Windowed ends of [7] `Nmtoken`, in one scan.
pub fn w_nmtoken(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_nmtoken(), r@),
{
    w_plus_class(s, k, &is_name_char, Ghost(name_char()))
}

/// Every string of `'"' a | "'" b` starts with a quote.
pub proof fn lemma_starts_quoted(a: Lang, b: Lang)
    ensures
        forall|x: Seq<u32>| #[trigger] alt(cat(lit(str("\"")), a), cat(lit(str("'")), b))(x) ==> x.len() > 0 && (x[0] == 0x22 || x[0] == 0x27),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert forall|x: Seq<u32>| #[trigger] alt(cat(lit(str("\"")), a), cat(lit(str("'")), b))(x) implies x.len() > 0 && (x[0] == 0x22 || x[0] == 0x27) by {
        if cat(lit(str("\"")), a)(x) {
            let m = choose|m: int| 0 <= m <= x.len() && lit(str("\""))(x.subrange(0, m)) && a(x.subrange(m, x.len() as int));
            assert(x.subrange(0, m).len() == 1);
            assert(x.subrange(0, m)[0] == x[0]);
        } else {
            let m = choose|m: int| 0 <= m <= x.len() && lit(str("'"))(x.subrange(0, m)) && b(x.subrange(m, x.len() as int));
            assert(x.subrange(0, m).len() == 1);
            assert(x.subrange(0, m)[0] == x[0]);
        }
    }
}

/// Windowed ends of a language whose strings all start with a quote, decided by `f`: prefixes
/// are tried only from a quote, and elsewhere there are none.
pub fn w_quoted<F: Fn(&[u32]) -> bool>(s: &[u32], k: usize, f: &F, Ghost(l): Ghost<Lang>) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
        whole_fn(f, l),
        forall|x: Seq<u32>| #[trigger] l(x) ==> x.len() > 0 && (x[0] == 0x22 || x[0] == 0x27),
    ensures
        r.wf(),
        is_ends(s@, k as int, l, r@),
{
    if k < s.len() && (s[k] == 0x22 || s[k] == 0x27) {
        w_whole(s, k, f, Ghost(l))
    } else {
        let r = Ends::empty(s.len());
        assert forall|j: int| 0 <= j <= s@.len() implies (#[trigger] r@[j] <==> (k <= j && l(s@.subrange(k as int, j)))) by {
            if k <= j && l(s@.subrange(k as int, j)) {
                assert(s@.subrange(k as int, j)[0] == s@[k as int]);
            }
        }
        r
    }
}

/// Windowed ends of [10] `AttValue`: every value starts with a quote.
pub fn w_att_value(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_att_value(), r@),
{
    proof {
        lemma_starts_quoted(
            cat(star(alt(class(att_value_char_dquote()), p_reference())), lit(str("\""))),
            cat(star(alt(class(att_value_char_squote()), p_reference())), lit(str("'"))),
        );
    }
    w_quoted(s, k, &is_att_value, Ghost(p_att_value()))
}

/// Windowed ends of `class(x20())`.
fn w_nmtokens_part_4(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, class(x20()), r@),
{
    w_class(s, k, &is_x20, Ghost(x20()))
}

/// Windowed ends of `cat(class(x20()), p_nmtoken())`.
fn w_nmtokens_part_3(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(class(x20()), p_nmtoken()), r@),
{
    w_cat(s, k, &w_nmtokens_part_4, &w_nmtoken, Ghost(class(x20())), Ghost(p_nmtoken()))
}

/// Windowed ends of `star(cat(class(x20()), p_nmtoken()))`.
fn w_nmtokens_part_2(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, star(cat(class(x20()), p_nmtoken())), r@),
{
    w_star(s, k, &w_nmtokens_part_3, Ghost(cat(class(x20()), p_nmtoken())))
}

/// Windowed ends of `cat(p_nmtoken(), star(cat(class(x20()), p_nmtoken())))`.
fn w_nmtokens_part_1(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, cat(p_nmtoken(), star(cat(class(x20()), p_nmtoken()))), r@),
{
    w_cat(s, k, &w_nmtoken, &w_nmtokens_part_2, Ghost(p_nmtoken()), Ghost(star(cat(class(x20()), p_nmtoken()))))
}

/// Windowed ends of [8] `Nmtokens`.
pub fn w_nmtokens(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_nmtokens(), r@),
{
    w_nmtokens_part_1(s, k)
}

/// Executable check for production [8] `Nmtokens`.
pub fn is_nmtokens(s: &[u32]) -> (r: bool)
    ensures
        r == p_nmtokens()(s@),
{
    len_below_max(s);
    w_matches(s, &w_nmtokens, Ghost(p_nmtokens()))
}

} // verus!
