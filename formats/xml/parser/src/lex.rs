//! Leaf recognizers for the recognize stage (decision 0018, sections 2 and 7, step 3a): one
//! function per token-like production, each reading the text from a position and returning
//! where the production ends there, with a ghost cost linear in what it read.
//!
//! Two contracts cover the leaves:
//!
//! - **One end** (`one_end`): the production can end at most at one place from `i`, whatever
//!   follows. A delimited token (a comment, a reference) is like this. `Some(j)` is that place,
//!   and `None` means the production does not start at `i`.
//! - **Longest run** (`longest_run`): the production is a run of a character class, so it can
//!   end at many places. `Some(j)` is the longest, and the character at `j`, if any, is not in
//!   the class. A caller whose follower cannot start with a character of the class (the
//!   `excl` of `interp::unique`) can only continue from `j`.
//!
//! In both, a `None` costs at most the characters left to read: a parse that meets it fails.

#[cfg(verus_only)]
use pruvo_xml_spec::cdata::*;
#[cfg(verus_only)]
use pruvo_xml_spec::chardata::*;
#[cfg(verus_only)]
use pruvo_xml_spec::chars::p_char;
#[cfg(verus_only)]
use pruvo_xml_spec::comment::*;
#[cfg(verus_only)]
use pruvo_xml_spec::common::*;
#[cfg(verus_only)]
use pruvo_xml_spec::expansion::{entity_value_legal, legal_char_ref, reference_legal};
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::chars::is_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::comment::{comment_body_ok, lemma_comment_body};
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::common::{
    lemma_value_token, lemma_value_token_legal, reference_for, reference_legal_for, starter,
    value_char, value_piece, value_piece_legal,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::entities::lemma_ref_no_quote;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::contains;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::grammar::{
    lemma_delimited, lemma_minus_class_lit, lemma_plus_class, lemma_quoted, lemma_star_class,
    lemma_star_without,
};
use pruvo_xml_spec::interp::names::is_name_start_char;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::names::lemma_name_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::pi::{lemma_pi_content, lemma_pi_middle, lemma_xml_any_case};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::references::{
    lemma_pe_reference_shape, lemma_reference_shape, ref_shape,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{anything, det, det2, lemma_pi_det, lemma_pi_shape, starts};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::unique::{
    lemma_literals_det, lemma_nochar_alt, lemma_nochar_class, lemma_nochar_star, nochar,
};
#[cfg(verus_only)]
use pruvo_xml_spec::names::*;
#[cfg(verus_only)]
use pruvo_xml_spec::pi::*;
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::digit;
#[cfg(verus_only)]
use pruvo_xml_spec::references::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Contracts ----------------------------------------------------------------------------------

/// `l` ends at most at one place from `i` in `t`, and `r` says where: `Some(j)` when `l` matches
/// `t[i..j]`, `None` when it matches no `t[i..k]`.
pub open spec fn one_end(l: Lang, t: Seq<u32>, i: int, r: Option<usize>) -> bool {
    match r {
        Some(j) => i <= j <= t.len() && l(t.subrange(i, j as int)) && forall|k: int|
            i <= k <= t.len() && #[trigger] l(t.subrange(i, k)) ==> k == j,
        None => forall|k: int| i <= k <= t.len() ==> !#[trigger] l(t.subrange(i, k)),
    }
}

/// `t[i..j]` is the longest run of characters in `c` from `i`.
pub open spec fn longest_run(c: spec_fn(u32) -> bool, t: Seq<u32>, i: int, j: int) -> bool {
    &&& i <= j <= t.len()
    &&& forall|q: int| i <= q < j ==> c(#[trigger] t[q])
    &&& j < t.len() ==> !c(t[j])
}

/// The cost of a recognizer that read from `i`: when it found an end `j`, at most `k` steps per
/// character up to `j` plus `b`; when it found none, at most `k` per character left plus `b`.
pub open spec fn cost_ok(r: Option<usize>, c: nat, t: Seq<u32>, i: int, k: nat, b: nat) -> bool {
    match r {
        Some(j) => c <= k * (j - i) + b,
        None => c <= k * (t.len() - i) + b,
    }
}

// --- Runs of a character class ------------------------------------------------------------------

/// The end of the longest run of characters in `p` from `i`: one step per character in the run,
/// plus one for the character that stops it.
pub(crate) fn run_end<C: Fn(u32) -> bool>(t: &[u32], i: usize, c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: (usize, Ghost<nat>))
    requires
        i <= t@.len(),
        forall|x: u32| #[trigger] c.requires((x,)),
        forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x),
    ensures
        longest_run(p, t@, i as int, r.0 as int),
        r.1@ <= 2 * (r.0 - i) + 1,
{
    let mut j = i;
    let ghost mut cost: nat = 0;
    while j < t.len() && c(t[j])
        invariant
            i <= j <= t@.len(),
            forall|x: u32| #[trigger] c.requires((x,)),
            forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x),
            forall|q: int| i <= q < j ==> p(#[trigger] t@[q]),
            cost <= 2 * (j - i),
        decreases t@.len() - j,
    {
        proof {
            cost = cost + 2;
        }
        j += 1;
    }
    (j, Ghost(cost + 1))
}

/// Production [4a] `NameChar`, by `interp::names::is_name_char`, with the ASCII characters decided
/// first: the characters that end a name (`>`, `=`, `;`, a space) and the digits fail most of that
/// function's comparisons.
pub fn is_name_char(c: u32) -> (r: bool)
    ensures
        r == p_name_char(c),
{
    if c < 0x80 {
        (0x61 <= c && c <= 0x7A) || (0x30 <= c && c <= 0x3A) || (0x41 <= c && c <= 0x5A) || c == 0x2D || c == 0x2E || c == 0x5F
    } else {
        pruvo_xml_spec::interp::names::is_name_char(c)
    }
}

/// Production [3] `S` from `i`: the longest run of white space, if there is one.
pub fn rec_s(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        match r.0 {
            Some(j) => i < j && longest_run(space(), t@, i as int, j as int) && p_s()(
                t@.subrange(i as int, j as int),
            ),
            None => forall|k: int| i <= k <= t@.len() ==> !#[trigger] p_s()(t@.subrange(i as int, k)),
        },
        cost_ok(r.0, r.1@, t@, i as int, 2, 1),
{
    let (j, Ghost(c)) = run_end(t, i, &is_space, Ghost(space()));
    proof {
        let x = t@.subrange(i as int, j as int);
        lemma_plus_class(space(), x);
        assert forall|q: int| 0 <= q < x.len() implies space()(#[trigger] x[q]) by {
            assert(x[q] == t@[i + q]);
        }
    }
    if j == i {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_s()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                lemma_plus_class(space(), y);
                if y.len() > 0 {
                    assert(y[0] == t@[i as int]);
                }
            }
        }
        (None, Ghost(c))
    } else {
        (Some(j), Ghost(c))
    }
}

/// Production [5] `Name` from `i`: a name start character, then the longest run of name
/// characters.
pub fn rec_name(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        match r.0 {
            Some(j) => i < j && longest_run(name_char(), t@, i + 1, j as int) && p_name_grammar()(
                t@.subrange(i as int, j as int),
            ),
            None => forall|k: int|
                i <= k <= t@.len() ==> !#[trigger] p_name_grammar()(t@.subrange(i as int, k)),
        },
        cost_ok(r.0, r.1@, t@, i as int, 2, 2),
{
    if i >= t.len() || !is_name_start_char(t[i]) {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_name_grammar()(
                t@.subrange(i as int, k),
            ) by {
                let y = t@.subrange(i as int, k);
                lemma_name_grammar(y);
                if y.len() > 0 {
                    assert(y[0] == t@[i as int]);
                }
            }
        }
        return (None, Ghost(1));
    }
    let (j, Ghost(c)) = run_end(t, i + 1, &is_name_char, Ghost(name_char()));
    proof {
        let x = t@.subrange(i as int, j as int);
        lemma_name_grammar(x);
        assert(x[0] == t@[i as int]);
        assert forall|q: int| 1 <= q < x.len() implies #[trigger] p_name_char(x[q]) by {
            assert(x[q] == t@[i + q]);
            assert(name_char()(t@[i + q]));
        }
    }
    (Some(j), Ghost(c + 1))
}

// --- References ---------------------------------------------------------------------------------

/// Every character of `s` is in `p`, at a cost of two steps per character examined (the iteration
/// and the call of `c`) plus one.
fn all_in<C: Fn(u32) -> bool>(s: &[u32], c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: (bool, Ghost<nat>))
    requires
        forall|x: u32| #[trigger] c.requires((x,)),
        forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x),
    ensures
        r.0 == forall|q: int| 0 <= q < s@.len() ==> p(#[trigger] s@[q]),
        r.1@ <= 2 * s@.len() + 1,
{
    let mut k: usize = 0;
    while k < s.len()
        invariant
            k <= s@.len(),
            forall|x: u32| #[trigger] c.requires((x,)),
            forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x),
            forall|q: int| 0 <= q < k ==> p(#[trigger] s@[q]),
        decreases s@.len() - k,
    {
        if !c(s[k]) {
            return (false, Ghost((2 * k + 2) as nat));
        }
        k += 1;
    }
    (true, Ghost((2 * k + 1) as nat))
}

/// `[0-9]`.
fn is_digit_c(x: u32) -> (r: bool)
    ensures
        r == digit()(x),
{
    0x30 <= x && x <= 0x39
}

/// `[0-9a-fA-F]`.
fn is_hex_digit_c(x: u32) -> (r: bool)
    ensures
        r == hex_digit()(x),
{
    (0x30 <= x && x <= 0x39) || (0x61 <= x && x <= 0x66) || (0x41 <= x && x <= 0x46)
}

/// `[c]+` over a whole slice.
fn is_plus_class<C: Fn(u32) -> bool>(s: &[u32], c: &C, Ghost(p): Ghost<spec_fn(u32) -> bool>) -> (r: (bool, Ghost<nat>))
    requires
        forall|x: u32| #[trigger] c.requires((x,)),
        forall|x: u32, b: bool| #[trigger] c.ensures((x,), b) ==> b == p(x),
    ensures
        r.0 == plus(class(p))(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    proof {
        lemma_plus_class(p, s@);
    }
    if s.is_empty() {
        return (false, Ghost(1));
    }
    all_in(s, c, Ghost(p))
}

/// Production [5] `Name` over a whole slice.
fn is_name_c(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_name_grammar()(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    proof {
        lemma_name_grammar(s@);
    }
    if s.is_empty() || !is_name_start_char(s[0]) {
        return (false, Ghost(1));
    }
    let rest = slice_subrange(s, 1, s.len());
    let (ok, Ghost(c)) = all_in(rest, &is_name_char, Ghost(name_char()));
    proof {
        assert forall|q: int| 1 <= q < s@.len() implies (#[trigger] p_name_char(s@[q]) <==> name_char()(rest@[q - 1])) by {
            assert(rest@[q - 1] == s@[q]);
        }
        if !ok {
            let q = choose|q: int| 0 <= q < rest@.len() && !name_char()(#[trigger] rest@[q]);
            assert(rest@[q] == s@[q + 1]);
        }
    }
    // One step for the start character's check, as well as the rest.
    (ok, Ghost(c + 1))
}

/// `'open' Name ';'` over a whole slice, for [68] and [69].
fn is_named_ref_c(s: &[u32], open: u32) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == cat(lit(seq![open]), cat(p_name_grammar(), lit(seq![0x3Bu32])))(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    proof {
        lemma_delimited(seq![open], p_name_grammar(), seq![0x3Bu32], s@);
    }
    let n = s.len();
    if n < 3 || s[0] != open || s[n - 1] != 0x3B {
        proof {
            if n >= 1 {
                assert(s@.subrange(0, 1)[0] == s@[0]);
                assert(s@.subrange(n - 1, n as int)[0] == s@[n - 1]);
            }
            if n >= 2 {
                lemma_name_grammar(s@.subrange(1, n - 1));
            }
        }
        return (false, Ghost(1));
    }
    let name = slice_subrange(s, 1, n - 1);
    proof {
        assert(s@.subrange(0, 1) =~= seq![open]);
        assert(s@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
    }
    is_name_c(name)
}

/// Production [66] `CharRef` over a whole slice.
fn is_char_ref_c(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_char_ref()(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    proof {
        reveal_strlit("&#");
        reveal_strlit("&#x");
        reveal_strlit(";");
        assert(str("&#") =~= seq![0x26u32, 0x23]);
        assert(str("&#x") =~= seq![0x26u32, 0x23, 0x78]);
        assert(str(";") =~= seq![0x3Bu32]);
        lemma_delimited(str("&#"), plus(class(digit())), str(";"), s@);
        lemma_delimited(str("&#x"), plus(class(hex_digit())), str(";"), s@);
    }
    let n = s.len();
    if n < 4 || s[0] != 0x26 || s[1] != 0x23 || s[n - 1] != 0x3B {
        proof {
            if n >= 2 {
                assert(s@.subrange(0, 2)[0] == s@[0] && s@.subrange(0, 2)[1] == s@[1]);
            }
            if n >= 3 {
                assert(s@.subrange(0, 3)[0] == s@[0] && s@.subrange(0, 3)[1] == s@[1]);
            }
            if n >= 1 {
                assert(s@.subrange(n - 1, n as int)[0] == s@[n - 1]);
            }
        }
        return (false, Ghost(1));
    }
    proof {
        assert(s@.subrange(0, 2) =~= seq![0x26u32, 0x23]);
        assert(s@.subrange(n - 1, n as int) =~= seq![0x3Bu32]);
        if s@[2] == 0x78 {
            assert(s@.subrange(0, 3) =~= seq![0x26u32, 0x23, 0x78]);
        } else {
            assert(s@.subrange(0, 3)[2] == s@[2]);
        }
        lemma_plus_class(digit(), s@.subrange(2, n - 1));
        assert(s@.subrange(2, n - 1)[0] == s@[2]);
    }
    if s[2] == 0x78 {
        if n < 5 {
            proof {
                lemma_plus_class(hex_digit(), s@.subrange(3, n - 1));
            }
            return (false, Ghost(1));
        }
        is_plus_class(slice_subrange(s, 3, n - 1), &is_hex_digit_c, Ghost(hex_digit()))
    } else {
        is_plus_class(slice_subrange(s, 2, n - 1), &is_digit_c, Ghost(digit()))
    }
}

/// Production [67] `Reference` over a whole slice.
fn is_reference_c(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_reference()(s@),
        r.1@ <= 4 * s@.len() + 2,
{
    proof {
        reveal_strlit("&");
        reveal_strlit(";");
        assert(str("&") =~= seq![0x26u32]);
        assert(str(";") =~= seq![0x3Bu32]);
    }
    let (a, Ghost(c1)) = is_named_ref_c(s, 0x26);
    if a {
        return (true, Ghost(c1));
    }
    let (b, Ghost(c2)) = is_char_ref_c(s);
    (b, Ghost(c1 + c2))
}

/// The first `c` in `t` from `from`, or the end of `t`: one step per character passed, plus one.
pub(crate) fn first_of(t: &[u32], from: usize, c: u32) -> (r: (usize, Ghost<nat>))
    requires
        from <= t@.len(),
    ensures
        from <= r.0 <= t@.len(),
        forall|q: int| from <= q < r.0 ==> #[trigger] t@[q] != c,
        r.0 < t@.len() ==> t@[r.0 as int] == c,
        r.1@ <= r.0 - from + 1,
{
    let mut k = from;
    while k < t.len() && t[k] != c
        invariant
            from <= k <= t@.len(),
            forall|q: int| from <= q < k ==> #[trigger] t@[q] != c,
        decreases t@.len() - k,
    {
        k += 1;
    }
    (k, Ghost((k - from + 1) as nat))
}

/// A reference-shaped token from `i`: it starts with `open` and can only end just after the first
/// `;` that follows. `decide` is whether the token up to there is in `l`.
proof fn lemma_ref_end(l: Lang, t: Seq<u32>, i: int, p: int, open: u32)
    requires
        0 <= i < p <= t.len(),
        t[i] == open,
        open != 0x3B,
        forall|q: int| i < q < p ==> #[trigger] t[q] != 0x3B,
        p < t.len() ==> t[p] == 0x3B,
        forall|x: Seq<u32>| #[trigger] l(x) ==> ref_shape(x, open),
    ensures
        forall|k: int| i <= k <= t.len() && #[trigger] l(t.subrange(i, k)) ==> k == p + 1 && p < t.len(),
{
    assert forall|k: int| i <= k <= t.len() && #[trigger] l(t.subrange(i, k)) implies k == p + 1 && p < t.len() by {
        let y = t.subrange(i, k);
        assert(ref_shape(y, open));
        assert(y[y.len() - 1] == t[k - 1]);
        if k - 1 < p {
            assert(t[k - 1] != 0x3B);
        } else if k - 1 > p {
            assert(y[p - i] == t[p]);
            assert(t[p] == 0x3B);
        }
    }
}

/// Production [67] `Reference` from `i`: `&`, then up to the first `;`.
pub fn rec_reference(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_reference(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 5, 4),
{
    proof {
        assert forall|x: Seq<u32>| #[trigger] p_reference()(x) implies ref_shape(x, 0x26) by {
            lemma_reference_shape(x);
        }
    }
    if i >= t.len() || t[i] != 0x26 {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_reference()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                if p_reference()(y) {
                    assert(y[0] == t@[i as int]);
                }
            }
        }
        return (None, Ghost(1));
    }
    let (p, Ghost(c1)) = first_of(t, i + 1, 0x3B);
    proof {
        lemma_ref_end(p_reference(), t@, i as int, p as int, 0x26);
    }
    if p == t.len() {
        return (None, Ghost(c1 + 1));
    }
    let y = slice_subrange(t, i, p + 1);
    let (ok, Ghost(c2)) = is_reference_c(y);
    if ok {
        (Some(p + 1), Ghost(c1 + c2 + 1))
    } else {
        (None, Ghost(c1 + c2 + 1))
    }
}

/// Production [69] `PEReference` from `i`: `%`, then up to the first `;`.
pub fn rec_pe_reference(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_pe_reference(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 3, 3),
{
    proof {
        reveal_strlit("%");
        reveal_strlit(";");
        assert(str("%") =~= seq![0x25u32]);
        assert(str(";") =~= seq![0x3Bu32]);
        assert forall|x: Seq<u32>| #[trigger] p_pe_reference()(x) implies ref_shape(x, 0x25) by {
            lemma_pe_reference_shape(x);
        }
    }
    if i >= t.len() || t[i] != 0x25 {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_pe_reference()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                if p_pe_reference()(y) {
                    assert(y[0] == t@[i as int]);
                }
            }
        }
        return (None, Ghost(1));
    }
    let (p, Ghost(c1)) = first_of(t, i + 1, 0x3B);
    proof {
        lemma_ref_end(p_pe_reference(), t@, i as int, p as int, 0x25);
    }
    if p == t.len() {
        return (None, Ghost(c1 + 1));
    }
    let y = slice_subrange(t, i, p + 1);
    let (ok, Ghost(c2)) = is_named_ref_c(y, 0x25);
    if ok {
        (Some(p + 1), Ghost(c1 + c2 + 1))
    } else {
        (None, Ghost(c1 + c2 + 1))
    }
}

// --- Processing instructions --------------------------------------------------------------------

/// The first `a b` in `t` from `from`, or the end of `t`: one step per position passed, plus one.
fn first_pair(t: &[u32], from: usize, a: u32, b: u32) -> (r: (usize, Ghost<nat>))
    requires
        from <= t@.len(),
    ensures
        from <= r.0 <= t@.len(),
        forall|q: int| from <= q && q + 1 < t@.len() && q < r.0 ==> !(#[trigger] t@[q] == a && t@[q + 1] == b),
        r.0 < t@.len() ==> r.0 + 1 < t@.len() && t@[r.0 as int] == a && t@[r.0 + 1] == b,
        r.1@ <= r.0 - from + 1,
{
    let n = t.len();
    let mut k = from;
    while k < n
        invariant
            n == t@.len(),
            from <= k <= n,
            forall|q: int| from <= q && q + 1 < n && q < k ==> !(#[trigger] t@[q] == a && t@[q + 1] == b),
        decreases n - k,
    {
        if t[k] == a && k + 1 < n && t[k + 1] == b {
            return (k, Ghost((k - from + 1) as nat));
        }
        k += 1;
    }
    (n, Ghost((n - from + 1) as nat))
}

/// Production [16] `PI` over a whole slice `s` that ends at its first `?>` after `<?`: the middle
/// holds no `?>`, so only its target and its characters need checking.
fn is_pi_c(s: &[u32]) -> (r: (bool, Ghost<nat>))
    requires
        s@.len() >= 4,
        s@[0] == 0x3C && s@[1] == 0x3F,
        s@[s@.len() - 2] == 0x3F && s@[s@.len() - 1] == 0x3E,
        forall|q: int| 2 <= q && q + 1 < s@.len() - 2 ==> !(#[trigger] s@[q] == 0x3F && s@[q + 1] == 0x3E),
    ensures
        r.0 == p_pi()(s@),
        r.1@ <= 4 * s@.len() + 4,
{
    proof {
        reveal_strlit("<?");
        reveal_strlit("?>");
        assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
        assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
        assert(s@.subrange(0, 2) =~= str("<?"));
        assert(s@.subrange(s@.len() - 2, s@.len() as int) =~= str("?>"));
        lemma_delimited(str("<?"), cat(p_pi_target(), opt(cat(p_s(), pi_content()))), str("?>"), s@);
    }
    let m = slice_subrange(s, 2, s.len() - 2);
    // The target ends at the first white space character.
    let (k, Ghost(c1)) = run_end(m, 0, &|x: u32| -> (b: bool) ensures b == !space()(x) { !is_space(x) }, Ghost(|x: u32| !space()(x)));
    proof {
        assert forall|j: int| 0 <= j < k implies !space()(#[trigger] m@[j]) by {
            assert((|x: u32| !space()(x))(m@[j]));
        }
        lemma_pi_middle(m@, k as int);
    }
    let tg = slice_subrange(m, 0, k);
    let (nm, Ghost(c2)) = is_name_c(tg);
    let xml = tg.len() == 3 && (tg[0] == 0x58 || tg[0] == 0x78) && (tg[1] == 0x4D || tg[1] == 0x6D)
        && (tg[2] == 0x4C || tg[2] == 0x6C);
    proof {
        lemma_xml_any_case(tg@);
    }
    if !nm || xml {
        return (false, Ghost(c1 + c2 + 1));
    }
    if k == m.len() {
        return (true, Ghost(c1 + c2 + 1));
    }
    let body = slice_subrange(m, k + 1, m.len());
    let (ok, Ghost(c3)) = all_in(body, &is_char, Ghost(|x: u32| p_char(x)));
    proof {
        lemma_pi_content(body@);
        reveal_strlit("?>");
        assert(!contains(body@, str("?>"))) by {
            if contains(body@, str("?>")) {
                let q = choose|q: int| 0 <= q && q + 2 <= body@.len() && #[trigger] body@.subrange(q, q + 2) == str("?>");
                assert(body@.subrange(q, q + 2)[0] == body@[q]);
                assert(body@.subrange(q, q + 2)[1] == body@[q + 1]);
                assert(body@[q] == s@[q + k + 3]);
                assert(body@[q + 1] == s@[q + k + 4]);
            }
        }
        assert(ok == forall|q: int| 0 <= q < body@.len() ==> p_char(#[trigger] body@[q])) by {
            assert forall|q: int| 0 <= q < body@.len() implies ((|x: u32| p_char(x))(body@[q]) == p_char(#[trigger] body@[q])) by {}
        }
    }
    (ok, Ghost(c1 + c2 + c3 + 1))
}

/// Production [16] `PI` from `i`: `<?`, then up to the first `?>`.
pub fn rec_pi(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_pi(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 5, 6),
{
    proof {
        lemma_pi_det(anything());
        reveal(det2);
    }
    if t.len() - i < 4 || t[i] != 0x3C || t[i + 1] != 0x3F {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_pi()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                if p_pi()(y) {
                    let _ab = lemma_pi_shape(y);
                    reveal_strlit("<?");
                    assert(str("<?") =~= seq![0x3Cu32, 0x3F]);
                    lemma_delimited(str("<?"), cat(p_pi_target(), opt(cat(p_s(), pi_content()))), str("?>"), y);
                    assert(y.subrange(0, 2)[0] == y[0] && y.subrange(0, 2)[1] == y[1]);
                    assert(y[0] == t@[i as int]);
                    assert(y[1] == t@[i + 1]);
                }
            }
        }
        return (None, Ghost(1));
    }
    let (p, Ghost(c1)) = first_pair(t, i + 2, 0x3F, 0x3E);
    proof {
        // A PI from `i` ends just after the first `?>` from `i + 2`.
        assert forall|k: int| i <= k <= t@.len() && #[trigger] p_pi()(t@.subrange(i as int, k)) implies k == p + 2 by {
            let y = t@.subrange(i as int, k);
            let ab = lemma_pi_shape(y);
            assert(y[y.len() - 2] == t@[k - 2]);
            assert(y[y.len() - 1] == t@[k - 1]);
            if p < k - 2 {
                assert(y[p - i] == t@[p as int]);
                assert(y[p - i + 1] == t@[p + 1]);
                if p - i < ab.0 {
                    assert(p_name_char(y[p - i]));
                } else if p - i < ab.1 {
                    assert(space()(y[p - i]));
                }
            }
        }
    }
    if p == t.len() {
        return (None, Ghost(c1 + 1));
    }
    let e = p + 2;
    let y = slice_subrange(t, i, e);
    proof {
        assert forall|q: int| 2 <= q && q + 1 < y@.len() - 2 implies !(#[trigger] y@[q] == 0x3F && y@[q + 1] == 0x3E) by {
            assert(y@[q] == t@[i + q]);
            assert(y@[q + 1] == t@[i + q + 1]);
        }
    }
    let (ok, Ghost(c2)) = is_pi_c(y);
    if ok {
        (Some(e), Ghost(c1 + c2 + 1))
    } else {
        (None, Ghost(c1 + c2 + 1))
    }
}

// --- CDATA sections -----------------------------------------------------------------------------

/// The first `]]>` in `t` from `from`, or the end of `t`: one step per position passed, plus one.
fn first_cd_end(t: &[u32], from: usize) -> (r: (usize, Ghost<nat>))
    requires
        from <= t@.len(),
    ensures
        from <= r.0 <= t@.len(),
        forall|q: int| from <= q && q + 2 < t@.len() && q < r.0 ==> !(#[trigger] t@[q] == 0x5D && t@[q + 1] == 0x5D
            && t@[q + 2] == 0x3E),
        r.0 < t@.len() ==> r.0 + 2 < t@.len() && t@[r.0 as int] == 0x5D && t@[r.0 + 1] == 0x5D && t@[r.0 + 2] == 0x3E,
        r.1@ <= r.0 - from + 1,
{
    let n = t.len();
    let mut k = from;
    while k < n
        invariant
            n == t@.len(),
            from <= k <= n,
            forall|q: int| from <= q && q + 2 < n && q < k ==> !(#[trigger] t@[q] == 0x5D && t@[q + 1] == 0x5D && t@[q + 2] == 0x3E),
        decreases n - k,
    {
        if t[k] == 0x5D && n - k > 2 && t[k + 1] == 0x5D && t[k + 2] == 0x3E {
            return (k, Ghost((k - from + 1) as nat));
        }
        k += 1;
    }
    (n, Ghost((n - from + 1) as nat))
}

/// The delimiters of a CDATA section, as sequences.
proof fn lemma_cd_delims()
    ensures
        str("<![CDATA[") == seq![0x3Cu32, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B],
        str("]]>") == seq![0x5Du32, 0x5D, 0x3E],
{
    reveal_strlit("<![CDATA[");
    reveal_strlit("]]>");
    assert(str("<![CDATA[") =~= seq![0x3Cu32, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B]);
    assert(str("]]>") =~= seq![0x5Du32, 0x5D, 0x3E]);
}

/// What a CDATA section `t[i..e]` says about `t`: it opens at `i`, closes with `]]>` at `e - 3`,
/// and every character between is a `Char` with no `]]>` among them.
proof fn lemma_cd_at(t: Seq<u32>, i: int, e: int)
    requires
        0 <= i <= e <= t.len(),
        p_cd_sect()(t.subrange(i, e)),
    ensures
        i + 12 <= e,
        t.subrange(i, i + 9) == str("<![CDATA["),
        t[e - 3] == 0x5D && t[e - 2] == 0x5D && t[e - 1] == 0x3E,
        forall|q: int| i + 9 <= q < e - 3 ==> p_char(#[trigger] t[q]),
        forall|q: int| i + 9 <= q && q + 2 < e - 3 ==> !(#[trigger] t[q] == 0x5D && t[q + 1] == 0x5D && t[q + 2] == 0x3E),
{
    lemma_cd_delims();
    let y = t.subrange(i, e);
    lemma_delimited(str("<![CDATA["), p_cdata(), str("]]>"), y);
    assert(y.subrange(0, 9) =~= t.subrange(i, i + 9));
    let c = y.subrange(y.len() - 3, y.len() as int);
    assert(c[0] == y[y.len() - 3] && c[1] == y[y.len() - 2] && c[2] == y[y.len() - 1]);
    let body = y.subrange(9, y.len() - 3);
    lemma_star_without(|x: u32| p_char(x), str("]]>"), body);
    assert(p_cdata() == minus(star(class(any_char())), cat(star(class(any_char())), cat(lit(str("]]>")), star(class(any_char()))))));
    assert(any_char() == |x: u32| p_char(x));
    assert forall|q: int| i + 9 <= q < e - 3 implies p_char(#[trigger] t[q]) by {
        assert(body[q - i - 9] == t[q]);
    }
    assert forall|q: int| i + 9 <= q && q + 2 < e - 3 implies !(#[trigger] t[q] == 0x5D && t[q + 1] == 0x5D && t[q + 2] == 0x3E) by {
        if t[q] == 0x5D && t[q + 1] == 0x5D && t[q + 2] == 0x3E {
            let k = q - i - 9;
            assert(body.subrange(k, k + 3) =~= str("]]>"));
            assert(contains(body, str("]]>")));
        }
    }
}

/// Production [18] `CDSect` from `i`: `<![CDATA[`, then up to the first `]]>`.
pub fn rec_cd_sect(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_cd_sect(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 3, 12),
{
    let open: [u32; 9] = [0x3C, 0x21, 0x5B, 0x43, 0x44, 0x41, 0x54, 0x41, 0x5B];
    proof {
        lemma_cd_delims();
        assert(open@ =~= str("<![CDATA["));
    }
    let (found, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !found {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_cd_sect()(t@.subrange(i as int, k)) by {
                if p_cd_sect()(t@.subrange(i as int, k)) {
                    lemma_cd_at(t@, i as int, k);
                }
            }
        }
        return (None, Ghost(c0));
    }
    let n = t.len();
    proof {
        assert(i + 9 <= n);
    }
    let b = i + 9;
    let (p, Ghost(c1)) = first_cd_end(t, b);
    proof {
        // A CDATA section from `i` ends just after the first `]]>` from `i + 9`.
        assert forall|k: int| i <= k <= t@.len() && #[trigger] p_cd_sect()(t@.subrange(i as int, k)) implies k == p + 3 by {
            lemma_cd_at(t@, i as int, k);
            if p > k - 3 {
                assert(!(t@[k - 3] == 0x5D && t@[k - 2] == 0x5D && t@[k - 1] == 0x3E));
            } else if p < k - 3 {
                if p + 2 >= k - 3 {
                    // The found `]]>` would overlap the close: t[p+2] is `>` but the close
                    // starts with `]]`.
                    assert(t@[p + 2] == 0x3E);
                }
            }
        }
    }
    if p == n {
        return (None, Ghost(c0 + c1));
    }
    let body = slice_subrange(t, b, p);
    let (ok, Ghost(c2)) = all_in(body, &is_char, Ghost(|x: u32| p_char(x)));
    let e = p + 3;
    proof {
        let y = t@.subrange(i as int, e as int);
        lemma_delimited(str("<![CDATA["), p_cdata(), str("]]>"), y);
        assert(y.subrange(0, 9) =~= t@.subrange(i as int, b as int));
        assert(y.subrange(y.len() - 3, y.len() as int) =~= str("]]>"));
        assert(y.subrange(9, y.len() - 3) =~= body@);
        lemma_star_without(|x: u32| p_char(x), str("]]>"), body@);
        assert(any_char() == |x: u32| p_char(x));
        assert(!contains(body@, str("]]>"))) by {
            if contains(body@, str("]]>")) {
                let q = choose|q: int| 0 <= q && q + 3 <= body@.len() && #[trigger] body@.subrange(q, q + 3) == str("]]>");
                assert(body@.subrange(q, q + 3)[0] == t@[b + q]);
                assert(body@.subrange(q, q + 3)[1] == t@[b + q + 1]);
                assert(body@.subrange(q, q + 3)[2] == t@[b + q + 2]);
            }
        }
    }
    if ok {
        (Some(e), Ghost(c0 + c1 + c2))
    } else {
        (None, Ghost(c0 + c1 + c2))
    }
}

// --- Character data -----------------------------------------------------------------------------

/// Whether `c` is a character of `[^<&]`: most characters of a text are above `&` and `<` and below
/// the surrogates, which one range decides.
#[inline(always)]
fn char_data_char(c: u32) -> (r: bool)
    ensures
        r == not_lt_amp()(c),
{
    if 0x3D <= c && c <= 0xD7FF {
        true
    } else {
        is_char(c) && c != 0x3C && c != 0x26
    }
}

/// Production [14] `CharData` from `i`. In content it is followed by markup (`<` or `&`) or the
/// end, so only its longest run can be used: `Some(j)` when that run is character data, `None`
/// when it holds `]]>`.
pub fn rec_char_data(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        match r.0 {
            Some(j) => longest_run(not_lt_amp(), t@, i as int, j as int) && p_char_data()(
                t@.subrange(i as int, j as int),
            ),
            None => exists|j: int| longest_run(not_lt_amp(), t@, i as int, j) && !#[trigger] p_char_data()(
                t@.subrange(i as int, j),
            ),
        },
        cost_ok(r.0, r.1@, t@, i as int, 2, 1),
{
    let n = t.len();
    // Blocks of characters that neither end the run nor start a `]]>`, then one at a time.
    let (k0, Ghost(c0)) = crate::bulk::skip_plain(t, i);
    let mut k = k0;
    let mut found = false;
    let ghost mut at: int = 0;
    let ghost mut cost: nat = c0;
    while k < n && char_data_char(t[k])
        invariant
            n == t@.len(),
            i <= k <= n,
            forall|q: int| i <= q < k ==> not_lt_amp()(#[trigger] t@[q]),
            found ==> i <= at < k && at + 2 < n && t@[at] == 0x5D && t@[at + 1] == 0x5D && t@[at + 2] == 0x3E,
            !found ==> forall|q: int| i <= q < k && q + 2 < n ==> !(#[trigger] t@[q] == 0x5D && t@[q + 1] == 0x5D
                && t@[q + 2] == 0x3E),
            cost <= 2 * (k - i),
        decreases n - k,
    {
        if !found && t[k] == 0x5D && n - k > 2 && t[k + 1] == 0x5D && t[k + 2] == 0x3E {
            found = true;
            proof {
                at = k as int;
            }
        }
        proof {
            cost = cost + 2;
        }
        k += 1;
    }
    proof {
        reveal_strlit("]]>");
        assert(str("]]>") =~= seq![0x5Du32, 0x5D, 0x3E]);
        let y = t@.subrange(i as int, k as int);
        lemma_star_without(not_lt_amp(), str("]]>"), y);
        assert forall|q: int| 0 <= q < y.len() implies not_lt_amp()(#[trigger] y[q]) by {
            assert(y[q] == t@[i + q]);
        }
        if found {
            // The `]]>` at `at` lies inside the run: its characters are all in the class.
            if at + 2 >= k {
                if at + 1 >= k {
                    assert(not_lt_amp()(t@[at + 1]));
                } else {
                    assert(not_lt_amp()(t@[at + 2]));
                }
            }
            assert(y.subrange(at - i, at - i + 3) =~= str("]]>"));
            assert(contains(y, str("]]>")));
        } else {
            assert(!contains(y, str("]]>"))) by {
                if contains(y, str("]]>")) {
                    let q = choose|q: int| 0 <= q && q + 3 <= y.len() && #[trigger] y.subrange(q, q + 3) == str("]]>");
                    assert(y.subrange(q, q + 3)[0] == t@[i + q]);
                    assert(y.subrange(q, q + 3)[1] == t@[i + q + 1]);
                    assert(y.subrange(q, q + 3)[2] == t@[i + q + 2]);
                }
            }
        }
    }
    proof {
        assert(k < n ==> !not_lt_amp()(t@[k as int]));
        assert(longest_run(not_lt_amp(), t@, i as int, k as int));
        assert(p_char_data()(t@.subrange(i as int, k as int)) == !found);
    }
    if found {
        (None, Ghost(cost + 1))
    } else {
        (Some(k), Ghost(cost + 1))
    }
}

// --- Quoted values: AttValue and EntityValue ----------------------------------------------------

/// The first `;` in `s` from `j`, or the end.
pub open spec fn semi_from(s: Seq<u32>, j: int) -> int
    decreases s.len() - j,
{
    if j >= s.len() || j < 0 {
        s.len() as int
    } else if s[j] == 0x3B {
        j
    } else {
        semi_from(s, j + 1)
    }
}

proof fn lemma_semi_from(s: Seq<u32>, j: int)
    requires
        0 <= j <= s.len(),
    ensures
        j <= semi_from(s, j) <= s.len(),
        forall|q: int| j <= q < semi_from(s, j) ==> #[trigger] s[q] != 0x3B,
        semi_from(s, j) < s.len() ==> s[semi_from(s, j)] == 0x3B,
    decreases s.len() - j,
{
    if j < s.len() && s[j] != 0x3B {
        lemma_semi_from(s, j + 1);
    }
}

/// A run of value pieces that starts with an ordinary character.
proof fn lemma_value_plain(pe: bool, q: u32, s: Seq<u32>)
    requires
        s.len() > 0,
        !starter(pe, s[0]),
    ensures
        in_star(value_piece(pe, value_char(pe, q)), s) == (value_char(pe, q)(s[0]) && in_star(
            value_piece(pe, value_char(pe, q)),
            s.subrange(1, s.len() as int),
        )),
{
    lemma_semi_from(s, 1);
    assert forall|x: u32| #[trigger] value_char(pe, q)(x) implies !starter(pe, x) by {}
    lemma_value_token(pe, value_char(pe, q), s, semi_from(s, 1));
}

/// `value_char` as an executable check.
fn is_value_char_c(ch: u32, pe: bool, q: u32) -> (r: bool)
    ensures
        r == value_char(pe, q)(ch),
{
    if pe {
        is_char(ch) && ch != 0x25 && ch != 0x26 && ch != q
    } else {
        is_char(ch) && ch != 0x3C && ch != 0x26 && ch != q
    }
}

/// A whole slice is a run of value pieces: ordinary characters and references, each reference
/// ending at its first `;`. At most six steps per character plus one.
pub(crate) fn value_body_c(body: &[u32], pe: bool, q: u32) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == in_star(value_piece(pe, value_char(pe, q)), body@),
        r.1@ <= 6 * body@.len() + 1,
{
    let n = body.len();
    let mut pos: usize = 0;
    let ghost mut cost: nat = 0;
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
            cost <= 6 * pos,
        decreases n - pos,
    {
        let ch = body[pos];
        let ghost t = body@.subrange(pos as int, n as int);
        proof {
            assert(t[0] == ch);
        }
        if ch == 0x26 || (pe && ch == 0x25) {
            let (k, Ghost(c1)) = first_of(body, pos + 1, 0x3B);
            proof {
                assert forall|j: int| 1 <= j < k - pos implies #[trigger] t[j] != 0x3B by {
                    assert(t[j] == body@[pos + j]);
                }
                assert forall|x: u32| #[trigger] value_char(pe, q)(x) implies !starter(pe, x) by {}
                lemma_value_token(pe, value_char(pe, q), t, k - pos);
                if k < n {
                    assert(t[k - pos] == body@[k as int]);
                    assert(t.subrange(0, k - pos + 1) =~= body@.subrange(pos as int, k + 1));
                    assert(t.subrange(k - pos + 1, t.len() as int) =~= body@.subrange(k + 1, n as int));
                }
            }
            if k == n {
                return (false, Ghost(cost + c1 + 1));
            }
            let piece = slice_subrange(body, pos, k + 1);
            let (ok, Ghost(c2)) = if ch == 0x25 {
                proof {
                    reveal_strlit("%");
                    reveal_strlit(";");
                    assert(str("%") =~= seq![0x25u32]);
                    assert(str(";") =~= seq![0x3Bu32]);
                }
                is_named_ref_c(piece, 0x25)
            } else {
                is_reference_c(piece)
            };
            if !ok {
                return (false, Ghost(cost + c1 + c2 + 1));
            }
            // The iteration, the scan for `;` and the reference's check.
            proof {
                cost = cost + c1 + c2 + 1;
            }
            pos = k + 1;
        } else {
            proof {
                lemma_value_plain(pe, q, t);
                assert(t.subrange(1, t.len() as int) =~= body@.subrange(pos + 1, n as int));
            }
            if !is_value_char_c(ch, pe, q) {
                return (false, Ghost(cost + 2));
            }
            proof {
                cost = cost + 2;
            }
            pos += 1;
        }
    }
    proof {
        assert(body@.subrange(n as int, n as int).len() == 0);
    }
    (true, Ghost(cost + 1))
}

/// The quoted form of a value: `q (piece)* q`.
pub open spec fn quoted_value(pe: bool, q: u32) -> Lang {
    cat(lit(seq![q]), cat(star(value_piece(pe, value_char(pe, q))), lit(seq![q])))
}

/// [10] `AttValue` (`!pe`) and [9] `EntityValue` (`pe`) are the two quoted forms.
proof fn lemma_value_forms(pe: bool)
    ensures
        (if pe { p_entity_value() } else { p_att_value() }) == alt(quoted_value(pe, 0x22), quoted_value(pe, 0x27)),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    if pe {
        assert(entity_value_char_dquote() =~= value_char(true, 0x22));
        assert(entity_value_char_squote() =~= value_char(true, 0x27));
    } else {
        assert(att_value_char_dquote() =~= value_char(false, 0x22));
        assert(att_value_char_squote() =~= value_char(false, 0x27));
    }
}

/// A quoted value `t[i..e]` opens with the quote `t[i]` and holds no other one before `e - 1`.
pub proof fn lemma_quoted_at(pe: bool, t: Seq<u32>, i: int, e: int)
    requires
        0 <= i <= e <= t.len(),
        (if pe { p_entity_value() } else { p_att_value() })(t.subrange(i, e)),
    ensures
        i + 2 <= e,
        t[i] == 0x22 || t[i] == 0x27,
        t[e - 1] == t[i],
        forall|k: int| i < k < e - 1 ==> #[trigger] t[k] != t[i],
        quoted_value(pe, t[i])(t.subrange(i, e)),
{
    lemma_value_forms(pe);
    let y = t.subrange(i, e);
    let q: u32 = if quoted_value(pe, 0x22)(y) { 0x22 } else { 0x27 };
    assert(quoted_value(pe, q)(y));
    lemma_delimited(seq![q], star(value_piece(pe, value_char(pe, q))), seq![q], y);
    assert(y.subrange(0, 1)[0] == y[0]);
    assert(y.subrange(y.len() - 1, y.len() as int)[0] == y[y.len() - 1]);
    lemma_nochar_class(value_char(pe, q), q);
    assert(nochar(p_reference(), q)) by {
        assert forall|u: Seq<u32>, j: int| p_reference()(u) && 0 <= j < u.len() implies u[j] != q by {
            lemma_ref_no_quote(u, j);
        }
    }
    if pe {
        assert(nochar(p_pe_reference(), q)) by {
            assert forall|u: Seq<u32>, j: int| p_pe_reference()(u) && 0 <= j < u.len() implies u[j] != q by {
                lemma_ref_no_quote(u, j);
            }
        }
        lemma_nochar_alt(p_pe_reference(), p_reference(), q);
        lemma_nochar_alt(class(value_char(pe, q)), alt(p_pe_reference(), p_reference()), q);
    } else {
        lemma_nochar_alt(class(value_char(pe, q)), p_reference(), q);
    }
    lemma_nochar_star(value_piece(pe, value_char(pe, q)), q);
    let w = y.subrange(1, y.len() - 1);
    assert forall|k: int| i < k < e - 1 implies #[trigger] t[k] != t[i] by {
        assert(w[k - i - 1] == t[k]);
    }
}

/// [10] `AttValue` (`!pe`) or [9] `EntityValue` (`pe`) from `i`: a quote, then up to the next
/// one.
fn rec_quoted_value(t: &[u32], i: usize, pe: bool) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(if pe { p_entity_value() } else { p_att_value() }, t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 7, 4),
{
    let ghost l = if pe { p_entity_value() } else { p_att_value() };
    proof {
        lemma_literals_det(anything());
        reveal(det2);
        assert(det(l, anything()));
    }
    if i >= t.len() || (t[i] != 0x22 && t[i] != 0x27) {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] l(t@.subrange(i as int, k)) by {
                if l(t@.subrange(i as int, k)) {
                    lemma_quoted_at(pe, t@, i as int, k);
                }
            }
        }
        return (None, Ghost(1));
    }
    let q = t[i];
    let (p, Ghost(c1)) = first_of(t, i + 1, q);
    proof {
        assert forall|k: int| i <= k <= t@.len() && #[trigger] l(t@.subrange(i as int, k)) implies k == p + 1 by {
            lemma_quoted_at(pe, t@, i as int, k);
            if p < k - 1 {
                assert(t@[p as int] == q);
            }
        }
    }
    if p == t.len() {
        return (None, Ghost(c1 + 1));
    }
    let body = slice_subrange(t, i + 1, p);
    let (ok, Ghost(c2)) = value_body_c(body, pe, q);
    proof {
        let y = t@.subrange(i as int, p + 1);
        lemma_value_forms(pe);
        lemma_delimited(seq![q], star(value_piece(pe, value_char(pe, q))), seq![q], y);
        assert(y.subrange(0, 1) =~= seq![q]);
        assert(y.subrange(y.len() - 1, y.len() as int) =~= seq![q]);
        assert(y.subrange(1, y.len() - 1) =~= body@);
        // Only the form with this quote can match.
        let other: u32 = if q == 0x22 { 0x27 } else { 0x22 };
        lemma_delimited(seq![other], star(value_piece(pe, value_char(pe, other))), seq![other], y);
        assert(y.subrange(0, 1)[0] == y[0]);
        assert(l(y) == quoted_value(pe, q)(y));
    }
    if ok {
        (Some(p + 1), Ghost(c1 + c2 + 1))
    } else {
        (None, Ghost(c1 + c2 + 1))
    }
}

/// Production [10] `AttValue` from `i`.
pub fn rec_att_value(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_att_value(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 7, 4),
{
    rec_quoted_value(t, i, false)
}

/// Production [9] `EntityValue` from `i`.
pub fn rec_entity_value(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_entity_value(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 7, 4),
{
    rec_quoted_value(t, i, true)
}

/// [9] `EntityValue` with every [66] `CharRef` to a legal character
/// (`expansion::entity_value_legal`): the quoted form of `quoted_value` with legal pieces.
pub open spec fn quoted_legal(q: u32) -> Lang {
    cat(lit(seq![q]), cat(star(value_piece_legal(true, value_char(true, q))), lit(seq![q])))
}

proof fn lemma_ev_legal_forms()
    ensures
        entity_value_legal() == alt(quoted_legal(0x22), quoted_legal(0x27)),
{
    reveal_strlit("\"");
    reveal_strlit("'");
    assert(str("\"") =~= seq![0x22u32]);
    assert(str("'") =~= seq![0x27u32]);
    assert(entity_value_char_dquote() =~= value_char(true, 0x22));
    assert(entity_value_char_squote() =~= value_char(true, 0x27));
}

/// **The entity value `t[i..e]` is in `entity_value_legal`**: its pieces, each reference that
/// starts with `&` either a legal character reference (`charref::char_ref`) or an entity
/// reference. At most `7 * (e - i) + 4` steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub fn ev_legal(t: &[u32], i: usize, e: usize) -> (r: (bool, Ghost<nat>))
    requires
        i <= e <= t@.len(),
        p_entity_value()(t@.subrange(i as int, e as int)),
    ensures
        r.0 == entity_value_legal()(t@.subrange(i as int, e as int)),
        r.1@ <= 7 * (e - i) + 4,
{
    let ghost y = t@.subrange(i as int, e as int);
    proof {
        lemma_quoted_at(true, t@, i as int, e as int);
    }
    let ghost q = t@[i as int];
    let body = slice_subrange(t, i + 1, e - 1);
    let ghost vc = value_char(true, q);
    let ghost pl = value_piece(true, vc);
    let ghost pg = value_piece_legal(true, vc);
    proof {
        lemma_delimited(seq![q], star(pl), seq![q], y);
        assert(y.subrange(0, 1) =~= seq![q]);
        assert(y.subrange(y.len() - 1, y.len() as int) =~= seq![q]);
        assert(y.subrange(1, y.len() - 1) =~= body@);
        assert(in_star(pl, body@));
        lemma_ev_legal_forms();
        lemma_delimited(seq![q], star(pg), seq![q], y);
        let other: u32 = if q == 0x22 { 0x27 } else { 0x22 };
        lemma_delimited(seq![other], star(value_piece_legal(true, value_char(true, other))), seq![other], y);
        assert(y.subrange(0, 1)[0] == y[0]);
        assert(entity_value_legal()(y) == quoted_legal(q)(y));
        assert(quoted_legal(q)(y) == in_star(pg, body@));
        assert forall|x: u32| #[trigger] vc(x) implies !starter(true, x) by {}
    }
    let n = body.len();
    let mut pos: usize = 0;
    let ghost mut cost: nat = 0;
    proof {
        assert(body@.subrange(0, n as int) =~= body@);
    }
    while pos < n
        invariant
            n == body@.len(),
            n + 2 == e - i,
            entity_value_legal()(t@.subrange(i as int, e as int)) == in_star(pg, body@),
            0 <= pos <= n,
            vc == value_char(true, q),
            pl == value_piece(true, vc),
            pg == value_piece_legal(true, vc),
            forall|x: u32| #[trigger] vc(x) ==> !starter(true, x),
            in_star(pl, body@.subrange(pos as int, n as int)),
            in_star(pg, body@) == in_star(pg, body@.subrange(pos as int, n as int)),
            cost <= 7 * pos,
        decreases n - pos,
    {
        let ch = body[pos];
        let ghost s = body@.subrange(pos as int, n as int);
        proof {
            assert(s[0] == ch);
        }
        if ch == 0x26 || ch == 0x25 {
            let (k, Ghost(c1)) = first_of(body, pos + 1, 0x3B);
            proof {
                assert forall|j: int| 1 <= j < k - pos implies #[trigger] s[j] != 0x3B by {
                    assert(s[j] == body@[pos + j]);
                }
                if k < n {
                    assert(s[k - pos] == body@[k as int]);
                    assert(s.subrange(0, k - pos + 1) =~= body@.subrange(pos as int, k + 1));
                    assert(s.subrange(k - pos + 1, s.len() as int) =~= body@.subrange(k + 1, n as int));
                }
                lemma_value_token(true, vc, s, k - pos);
                lemma_value_token_legal(true, vc, s, k - pos);
                assert(k < n);
            }
            if ch == 0x26 {
                let piece = slice_subrange(body, pos, k + 1);
                let (_, v, Ghost(c2)) = crate::charref::char_ref(piece);
                let (er, Ghost(c3)) = if v.is_some() {
                    (true, Ghost(0nat))
                } else {
                    is_named_ref_c(piece, 0x26)
                };
                proof {
                    reveal_strlit("&");
                    reveal_strlit(";");
                    assert(str("&") =~= seq![0x26u32]);
                    assert(str(";") =~= seq![0x3Bu32]);
                    assert(reference_legal_for(ch) == reference_legal());
                    assert(reference_legal()(piece@) == (p_entity_ref()(piece@) || legal_char_ref()(piece@)));
                    assert(legal_char_ref()(piece@) == (p_char_ref()(piece@) && wfc_legal_character(piece@)));
                    assert(er == reference_legal()(piece@));
                    assert(piece@.len() == k + 1 - pos);
                    assert(piece@ == s.subrange(0, k - pos + 1));
                    assert(c1 + c2 + c3 + 1 <= 7 * (k + 1 - pos));
                    assert(starter(true, s[0]));
                    assert(reference_legal_for(s[0]) == reference_legal());
                    assert(reference_legal_for(s[0])(s.subrange(0, k - pos + 1)) == er);
                    if !er {
                        lemma_value_token_legal(true, vc, s, k - pos);
                        assert(in_star(value_piece_legal(true, vc), s) == (k - pos < s.len() && reference_legal_for(s[0])(s.subrange(0, k - pos + 1)) && in_star(
                            value_piece_legal(true, vc),
                            s.subrange(k - pos + 1, s.len() as int),
                        )));
                        assert(!in_star(pg, s));
                        assert(!in_star(pg, body@));
                        assert(cost + c1 + c2 + c3 + 1 <= 7 * (e - i) + 4);
                    }
                }
                if !er {
                    return (false, Ghost(cost + c1 + c2 + c3 + 1));
                }
                proof {
                    cost = cost + c1 + c2 + c3 + 1;
                }
            } else {
                proof {
                    assert(reference_legal_for(ch) == reference_for(ch));
                    cost = cost + c1 + 1;
                }
            }
            pos = k + 1;
        } else {
            proof {
                lemma_semi_from(s, 1);
                lemma_value_token(true, vc, s, semi_from(s, 1));
                lemma_value_token_legal(true, vc, s, semi_from(s, 1));
                assert(s.subrange(1, s.len() as int) =~= body@.subrange(pos + 1, n as int));
                cost = cost + 1;
            }
            pos += 1;
        }
    }
    proof {
        assert(body@.subrange(n as int, n as int).len() == 0);
    }
    (true, Ghost(cost + 1))
}

// --- Quoted literals: SystemLiteral and PubidLiteral --------------------------------------------

/// `"[cd]*" | '[cs]*'`: a literal quoted with either quote, its characters in a class that
/// excludes that quote.
pub open spec fn quoted_class(cd: spec_fn(u32) -> bool, cs: spec_fn(u32) -> bool) -> Lang {
    alt(
        cat(lit(seq![0x22u32]), cat(star(class(cd)), lit(seq![0x22u32]))),
        cat(lit(seq![0x27u32]), cat(star(class(cs)), lit(seq![0x27u32]))),
    )
}

/// What a quoted literal `t[i..e]` says about `t`.
proof fn lemma_quoted_class_at(cd: spec_fn(u32) -> bool, cs: spec_fn(u32) -> bool, t: Seq<u32>, i: int, e: int)
    requires
        0 <= i <= e <= t.len(),
        quoted_class(cd, cs)(t.subrange(i, e)),
        !cd(0x22),
        !cs(0x27),
    ensures
        i + 2 <= e,
        t[i] == 0x22 || t[i] == 0x27,
        t[e - 1] == t[i],
        forall|k: int| i < k < e - 1 ==> #[trigger] t[k] != t[i],
{
    let y = t.subrange(i, e);
    lemma_quoted(0x22, cd, y);
    lemma_quoted(0x27, cs, y);
    assert forall|k: int| i < k < e - 1 implies #[trigger] t[k] != t[i] by {
        assert(y[k - i] == t[k]);
    }
}

/// A quoted literal from `i`: a quote, then up to the next one, every character between in the
/// class for that quote.
fn rec_quoted_class<D: Fn(u32) -> bool, S: Fn(u32) -> bool>(
    t: &[u32],
    i: usize,
    d: &D,
    Ghost(cd): Ghost<spec_fn(u32) -> bool>,
    s: &S,
    Ghost(cs): Ghost<spec_fn(u32) -> bool>,
) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
        !cd(0x22),
        !cs(0x27),
        forall|x: u32| #[trigger] d.requires((x,)),
        forall|x: u32, b: bool| #[trigger] d.ensures((x,), b) ==> b == cd(x),
        forall|x: u32| #[trigger] s.requires((x,)),
        forall|x: u32, b: bool| #[trigger] s.ensures((x,), b) ==> b == cs(x),
    ensures
        match r.0 {
            Some(j) => i <= j <= t@.len() && quoted_class(cd, cs)(t@.subrange(i as int, j as int)) && forall|k: int|
                i <= k <= t@.len() && #[trigger] quoted_class(cd, cs)(t@.subrange(i as int, k)) ==> k == j,
            None => forall|k: int| i <= k <= t@.len() ==> !#[trigger] quoted_class(cd, cs)(t@.subrange(i as int, k)),
        },
        cost_ok(r.0, r.1@, t@, i as int, 3, 3),
{
    if i >= t.len() || (t[i] != 0x22 && t[i] != 0x27) {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] quoted_class(cd, cs)(t@.subrange(i as int, k)) by {
                if quoted_class(cd, cs)(t@.subrange(i as int, k)) {
                    lemma_quoted_class_at(cd, cs, t@, i as int, k);
                }
            }
        }
        return (None, Ghost(1));
    }
    let q = t[i];
    let (p, Ghost(c1)) = first_of(t, i + 1, q);
    proof {
        assert forall|k: int| i <= k <= t@.len() && #[trigger] quoted_class(cd, cs)(t@.subrange(i as int, k)) implies k == p + 1 by {
            lemma_quoted_class_at(cd, cs, t@, i as int, k);
            if p < k - 1 {
                assert(t@[p as int] == q);
            }
        }
    }
    if p == t.len() {
        return (None, Ghost(c1 + 1));
    }
    let body = slice_subrange(t, i + 1, p);
    let (ok, Ghost(c2)) = if q == 0x22 {
        all_in(body, d, Ghost(cd))
    } else {
        all_in(body, s, Ghost(cs))
    };
    proof {
        let y = t@.subrange(i as int, p + 1);
        lemma_quoted(0x22, cd, y);
        lemma_quoted(0x27, cs, y);
        assert(y[0] == q);
        assert(y[y.len() - 1] == q);
        let c = if q == 0x22 { cd } else { cs };
        assert(ok == forall|k: int| 0 <= k < body@.len() ==> c(#[trigger] body@[k]));
        assert((forall|k: int| 1 <= k < y.len() - 1 ==> c(#[trigger] y[k])) == (forall|k: int|
            0 <= k < body@.len() ==> c(#[trigger] body@[k]))) by {
            if forall|k: int| 1 <= k < y.len() - 1 ==> c(#[trigger] y[k]) {
                assert forall|k: int| 0 <= k < body@.len() implies c(#[trigger] body@[k]) by {
                    assert(y[k + 1] == body@[k]);
                }
            }
            if forall|k: int| 0 <= k < body@.len() ==> c(#[trigger] body@[k]) {
                assert forall|k: int| 1 <= k < y.len() - 1 implies c(#[trigger] y[k]) by {
                    assert(y[k] == body@[k - 1]);
                }
            }
        }
    }
    if ok {
        (Some(p + 1), Ghost(c1 + c2 + 1))
    } else {
        (None, Ghost(c1 + c2 + 1))
    }
}

/// `[^"]`.
fn not_dquote_c(x: u32) -> (r: bool)
    ensures
        r == not_dquote()(x),
{
    is_char(x) && x != 0x22
}

/// `[^']`.
fn not_squote_c(x: u32) -> (r: bool)
    ensures
        r == not_squote()(x),
{
    is_char(x) && x != 0x27
}

/// [13] `PubidChar`.
fn pubid_char_c(c: u32) -> (r: bool)
    ensures
        r == pubid_char()(c),
{
    c == 0x20 || c == 0xD || c == 0xA || (0x61 <= c && c <= 0x7A) || (0x41 <= c && c <= 0x5A) || (0x30 <= c
        && c <= 0x39) || c == 0x2D || c == 0x27 || c == 0x28 || c == 0x29 || c == 0x2B || c == 0x2C || c == 0x2E
        || c == 0x2F || c == 0x3A || c == 0x3D || c == 0x3F || c == 0x3B || c == 0x21 || c == 0x2A || c == 0x23
        || c == 0x40 || c == 0x24 || c == 0x5F || c == 0x25
}

/// [13] `PubidChar` other than `'`.
fn pubid_char_sq_c(c: u32) -> (r: bool)
    ensures
        r == (pubid_char()(c) && c != 0x27),
{
    pubid_char_c(c) && c != 0x27
}

/// Production [11] `SystemLiteral` from `i`.
pub fn rec_system_literal(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_system_literal(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 3, 3),
{
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        assert(p_system_literal() == quoted_class(not_dquote(), not_squote()));
    }
    rec_quoted_class(t, i, &not_dquote_c, Ghost(not_dquote()), &not_squote_c, Ghost(not_squote()))
}

/// Production [12] `PubidLiteral` from `i`.
pub fn rec_pubid_literal(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_pubid_literal(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 3, 3),
{
    let ghost sq = |c: u32| pubid_char()(c) && c != 0x27;
    proof {
        reveal_strlit("\"");
        reveal_strlit("'");
        assert(str("\"") =~= seq![0x22u32]);
        assert(str("'") =~= seq![0x27u32]);
        lemma_minus_class_lit(pubid_char(), 0x27);
        assert(minus(p_pubid_char(), lit(str("'"))) == class(sq));
        assert(p_pubid_literal() == quoted_class(pubid_char(), sq));
    }
    rec_quoted_class(t, i, &pubid_char_c, Ghost(pubid_char()), &pubid_char_sq_c, Ghost(sq))
}

// --- Delimited tokens ---------------------------------------------------------------------------

/// `t` has `u` at `i`, at a cost of one step per character compared plus one.
pub(crate) fn has_at(t: &[u32], i: usize, u: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (i + u@.len() <= t@.len() && t@.subrange(i as int, i + u@.len()) == u@),
        r.1@ <= u@.len() + 1,
{
    if u.len() > t.len() || i > t.len() - u.len() {
        return (false, Ghost(1));
    }
    let end = i + u.len();
    let mut p: usize = i;
    while p < end
        invariant
            end == i + u@.len(),
            end <= t@.len(),
            i <= p <= end,
            forall|q: int| 0 <= q < p - i ==> t@[i + q] == u@[q],
        decreases end - p,
    {
        if t[p] != u[p - i] {
            proof {
                assert(t@.subrange(i as int, i + u@.len())[p - i] == t@[p as int]);
            }
            return (false, Ghost((p - i + 1) as nat));
        }
        p += 1;
    }
    proof {
        assert(t@.subrange(i as int, i + u@.len()) =~= u@);
    }
    (true, Ghost((p - i + 1) as nat))
}

/// Production [15] `Comment` from `i`. After `<!--`, the scan stops at the first `--`, which
/// must be the close `-->`: a comment's body holds no `--` and does not end with `-`.
pub fn rec_comment(t: &[u32], i: usize) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= t@.len(),
    ensures
        one_end(p_comment(), t@, i as int, r.0),
        cost_ok(r.0, r.1@, t@, i as int, 2, 6),
{
    let open: [u32; 4] = [0x3C, 0x21, 0x2D, 0x2D];
    proof {
        reveal_strlit("<!--");
        reveal_strlit("-->");
        assert(open@ =~= str("<!--"));
        assert(open@.len() == 4);
    }
    let (found, Ghost(c0)) = has_at(t, i, open.as_slice());
    if !found {
        proof {
            assert forall|k: int| i <= k <= t@.len() implies !#[trigger] p_comment()(t@.subrange(i as int, k)) by {
                let y = t@.subrange(i as int, k);
                lemma_delimited(str("<!--"), star(comment_piece()), str("-->"), y);
                if p_comment()(y) {
                    assert(y.subrange(0, 4) =~= t@.subrange(i as int, i + 4));
                }
            }
        }
        return (None, Ghost(c0));
    }
    let n = t.len();
    proof {
        assert(i + 4 <= n);
    }
    let b = i + 4;
    let mut k = b;
    let ghost mut cost: nat = c0;
    // The body read so far, t[b..k], is a well-formed comment body.
    while k < n
        invariant_except_break
            cost <= 2 * (k - b) + 5,
        invariant
            n == t@.len(),
            b == i + 4,
            b <= k <= t@.len(),
            t@.subrange(i as int, b as int) == str("<!--"),
            comment_body_ok(t@.subrange(b as int, k as int)),
            cost <= 2 * (k - b) + 8,
        ensures
            b <= k <= t@.len(),
            t@.subrange(i as int, b as int) == str("<!--"),
            comment_body_ok(t@.subrange(b as int, k as int)),
            cost <= 2 * (k - b) + 8,
            k == t@.len() || !p_char(t@[k as int]) || (t@[k as int] == 0x2D && (k + 1 == t@.len()
                || t@[k + 1] == 0x2D || !p_char(t@[k + 1]))),
        decreases t@.len() - k,
    {
        // The iteration and the `is_char` call on `ch`, charged before any `break`.
        proof {
            cost = cost + 2;
        }
        let ch = t[k];
        if !is_char(ch) {
            break;
        }
        if ch == 0x2D {
            if k + 1 >= t.len() {
                break;
            }
            let nx = t[k + 1];
            if nx == 0x2D {
                break;
            }
            // The `is_char` call on `nx`.
            proof {
                cost = cost + 1;
            }
            if !is_char(nx) {
                break;
            }
            proof {
                let o = t@.subrange(b as int, k as int);
                let n = t@.subrange(b as int, k + 2);
                assert forall|q: int| 0 <= q < n.len() implies p_char(#[trigger] n[q]) by {
                    if q < o.len() {
                        assert(n[q] == o[q]);
                    }
                }
                assert forall|q: int| 0 <= q < n.len() && #[trigger] n[q] == 0x2D implies q + 1 < n.len()
                    && n[q + 1] != 0x2D by {
                    if q < o.len() {
                        assert(n[q] == o[q]);
                        if q + 1 < o.len() {
                            assert(n[q + 1] == o[q + 1]);
                        }
                    }
                }
                cost = cost + 1;
            }
            k += 2;
        } else {
            proof {
                let o = t@.subrange(b as int, k as int);
                let n = t@.subrange(b as int, k + 1);
                assert forall|q: int| 0 <= q < n.len() implies p_char(#[trigger] n[q]) by {
                    if q < o.len() {
                        assert(n[q] == o[q]);
                    }
                }
                assert forall|q: int| 0 <= q < n.len() && #[trigger] n[q] == 0x2D implies q + 1 < n.len()
                    && n[q + 1] != 0x2D by {
                    if q < o.len() {
                        assert(n[q] == o[q]);
                        if q + 1 < o.len() {
                            assert(n[q + 1] == o[q + 1]);
                        }
                    }
                }
            }
            k += 1;
        }
    }
    // The scan stopped at k: the end of the text, a character that is not a `Char`, a `-` at the
    // end, a `-` before something not a `Char`, or `--`. Only `-->` there closes the comment.
    let ghost body = t@.subrange(b as int, k as int);
    if t.len() - k > 2 && t[k] == 0x2D && t[k + 1] == 0x2D && t[k + 2] == 0x3E {
        let j = k + 3;
        proof {
            let y = t@.subrange(i as int, j as int);
            lemma_comment_body(body);
            assert(y.subrange(0, 4) =~= t@.subrange(i as int, b as int));
            assert(y.subrange(y.len() - 3, y.len() as int) =~= str("-->"));
            assert(y.subrange(4, y.len() - 3) =~= body);
            lemma_delimited(str("<!--"), star(comment_piece()), str("-->"), y);
            lemma_comment_unique(t@, i as int, b as int, k as int);
        }
        (Some(j), Ghost(cost + 1))
    } else {
        proof {
            lemma_comment_none(t@, i as int, b as int, k as int);
        }
        (None, Ghost(cost + 1))
    }
}

/// The delimiters of a comment, as sequences.
proof fn lemma_comment_delims()
    ensures
        str("<!--") == seq![0x3Cu32, 0x21u32, 0x2Du32, 0x2Du32],
        str("-->") == seq![0x2Du32, 0x2Du32, 0x3Eu32],
{
    reveal_strlit("<!--");
    reveal_strlit("-->");
    assert(str("<!--") =~= seq![0x3Cu32, 0x21u32, 0x2Du32, 0x2Du32]);
    assert(str("-->") =~= seq![0x2Du32, 0x2Du32, 0x3Eu32]);
}

/// What a comment `t[i..e]` says about `t`: it is at least 7 long, it closes with `-->` at
/// `e - 3`, and its body `t[i + 4..e - 3]` is a well-formed comment body.
proof fn lemma_comment_at(t: Seq<u32>, i: int, e: int)
    requires
        0 <= i <= e <= t.len(),
        p_comment()(t.subrange(i, e)),
    ensures
        i + 7 <= e,
        t[e - 3] == 0x2D && t[e - 2] == 0x2D && t[e - 1] == 0x3E,
        comment_body_ok(t.subrange(i + 4, e - 3)),
{
    lemma_comment_delims();
    let y = t.subrange(i, e);
    lemma_delimited(str("<!--"), star(comment_piece()), str("-->"), y);
    let c = y.subrange(y.len() - 3, y.len() as int);
    assert(c[0] == y[y.len() - 3] && c[1] == y[y.len() - 2] && c[2] == y[y.len() - 1]);
    assert(y[y.len() - 3] == t[e - 3]);
    assert(y[y.len() - 2] == t[e - 2]);
    assert(y[y.len() - 1] == t[e - 1]);
    let body2 = y.subrange(4, y.len() - 3);
    lemma_comment_body(body2);
    assert(body2 =~= t.subrange(i + 4, e - 3));
}

/// A comment from `i` whose body is a prefix-closed scan up to `k`, followed by `--`, can only end
/// at `k + 3`.
proof fn lemma_comment_unique(t: Seq<u32>, i: int, b: int, k: int)
    requires
        0 <= i,
        b == i + 4,
        b <= k,
        k + 3 <= t.len(),
        t[k] == 0x2D,
        t[k + 1] == 0x2D,
        comment_body_ok(t.subrange(b, k)),
    ensures
        forall|e: int| i <= e <= t.len() && #[trigger] p_comment()(t.subrange(i, e)) ==> e == k + 3,
{
    assert forall|e: int| i <= e <= t.len() && #[trigger] p_comment()(t.subrange(i, e)) implies e == k + 3 by {
        lemma_comment_at(t, i, e);
        let body2 = t.subrange(b, e - 3);
        let o = t.subrange(b, k);
        if e - 3 > k {
            // t[k] is in body2 and is `-`, so t[k+1] is in body2 and not `-`.
            assert(body2[k - b] == t[k]);
            assert(body2[k - b] == 0x2D);
            if k - b + 1 < body2.len() {
                assert(body2[k - b + 1] == t[k + 1]);
            }
        } else if e - 3 < k {
            // The close `--` of the comment at e - 3 lies inside the scanned body t[b..k].
            assert(o[e - 3 - b] == t[e - 3]);
            assert(o[e - 3 - b] == 0x2D);
            if e - 2 < k {
                assert(o[e - 2 - b] == t[e - 2]);
            }
        }
    }
}

/// No comment from `i` when the scan stopped at `k` without `-->` there.
proof fn lemma_comment_none(t: Seq<u32>, i: int, b: int, k: int)
    requires
        0 <= i,
        b == i + 4,
        b <= k <= t.len(),
        comment_body_ok(t.subrange(b, k)),
        k == t.len() || !p_char(t[k]) || (t[k] == 0x2D && (k + 1 == t.len() || t[k + 1] == 0x2D
            || !p_char(t[k + 1]))),
        !(k + 2 < t.len() && t[k] == 0x2D && t[k + 1] == 0x2D && t[k + 2] == 0x3E),
    ensures
        forall|e: int| i <= e <= t.len() ==> !#[trigger] p_comment()(t.subrange(i, e)),
{
    assert forall|e: int| i <= e <= t.len() implies !#[trigger] p_comment()(t.subrange(i, e)) by {
        if p_comment()(t.subrange(i, e)) {
            lemma_comment_at(t, i, e);
            let body2 = t.subrange(b, e - 3);
            let o = t.subrange(b, k);
            if e - 3 > k {
                // t[k] lies in body2: it is a `Char`, and a `-` there is followed by a `Char`
                // other than `-` inside body2.
                assert(body2[k - b] == t[k]);
                if t[k] == 0x2D && k - b + 1 < body2.len() {
                    assert(body2[k - b + 1] == t[k + 1]);
                }
            } else if e - 3 < k {
                assert(o[e - 3 - b] == t[e - 3]);
                assert(o[e - 3 - b] == 0x2D);
                if e - 2 < k {
                    assert(o[e - 2 - b] == t[e - 2]);
                }
            }
        }
    }
}

} // verus!
