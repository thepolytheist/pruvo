//! Checker for XML 1.0 (Fifth Edition) §2.5.

#[cfg(verus_only)]
use crate::chars::p_char;
#[cfg(verus_only)]
use crate::comment::*;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::chars::is_char;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit};
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::grammar::{has_prefix, has_suffix};
use crate::interp::wends::{Ends, dense_of_fn, w_whole_from};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// Plain reading of the repeated part of a comment: every character is a `Char`, and every
/// `-` is followed by a `Char` other than `-`.
pub open spec fn comment_body_ok(s: Seq<u32>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> p_char(#[trigger] s[i])
    &&& forall|i: int|
        0 <= i < s.len() && #[trigger] s[i] == 0x2D ==> i + 1 < s.len() && s[i + 1] != 0x2D
}

/// `((Char - '-') | ('-' (Char - '-')))*` means `comment_body_ok`.
pub proof fn lemma_comment_body(s: Seq<u32>)
    ensures
        in_star(comment_piece(), s) == comment_body_ok(s),
    decreases s.len(),
{
    reveal_strlit("-");
    assert(str("-") =~= seq![0x2Du32]);
    if s.len() > 0 {
        if in_star(comment_piece(), s) {
            let i = choose|i: int|
                1 <= i <= s.len() && #[trigger] comment_piece()(s.subrange(0, i)) && in_star(
                    comment_piece(),
                    s.subrange(i, s.len() as int),
                );
            let head = s.subrange(0, i);
            let rest = s.subrange(i, s.len() as int);
            lemma_comment_body(rest);
            if class(char_not_dash())(head) {
                assert(i == 1);
            } else {
                lemma_cat_lit_left(str("-"), class(char_not_dash()), head);
                assert(i == 2);
                assert(head.subrange(0, 1) == seq![0x2Du32]);
                assert(head.subrange(0, 1)[0] == head[0]);
                assert(class(char_not_dash())(head.subrange(1, 2)));
                assert(head.subrange(1, 2)[0] == head[1]);
                assert(char_not_dash()(head[1]));
            }
            assert forall|j: int| 0 <= j < s.len() implies p_char(#[trigger] s[j]) by {
                if j < i {
                    assert(s[j] == head[j]);
                } else {
                    assert(s[j] == rest[j - i]);
                }
            }
            assert forall|j: int| 0 <= j < s.len() && #[trigger] s[j] == 0x2D implies j + 1
                < s.len() && s[j + 1] != 0x2D by {
                if j < i {
                    assert(s[j] == head[j]);
                    assert(s[j + 1] == head[j + 1]);
                } else {
                    assert(s[j] == rest[j - i]);
                    assert(s[j + 1] == rest[j + 1 - i]);
                }
            }
        }
        if comment_body_ok(s) {
            let i: int = if s[0] == 0x2D {
                2
            } else {
                1
            };
            let head = s.subrange(0, i);
            let rest = s.subrange(i, s.len() as int);
            assert forall|j: int| 0 <= j < rest.len() implies p_char(#[trigger] rest[j]) by {
                assert(rest[j] == s[j + i]);
            }
            assert forall|j: int| 0 <= j < rest.len() && #[trigger] rest[j] == 0x2D implies j + 1
                < rest.len() && rest[j + 1] != 0x2D by {
                assert(rest[j] == s[j + i]);
                assert(s[j + i] == 0x2D);
                assert(rest[j + 1] == s[j + i + 1]);
            }
            lemma_comment_body(rest);
            if i == 1 {
                assert(class(char_not_dash())(head));
            } else {
                assert(head.subrange(0, 1) =~= seq![0x2Du32]);
                assert(class(char_not_dash())(head.subrange(1, 2)));
                lemma_cat_lit_left(str("-"), class(char_not_dash()), head);
            }
            assert(comment_piece()(head));
        }
    }
}

/// Executable check of `comment_body_ok`.
fn is_comment_body(s: &[u32]) -> (r: bool)
    ensures
        r == comment_body_ok(s@),
{
    let n = s.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == s@.len(),
            0 <= i <= n,
            forall|j: int| 0 <= j < i ==> p_char(#[trigger] s@[j]),
            forall|j: int| 0 <= j < i && #[trigger] s@[j] == 0x2D ==> j + 1 < n && s@[j + 1] != 0x2D,
        decreases n - i,
    {
        let c = s[i];
        if !is_char(c) {
            return false;
        }
        if c == 0x2D && (i + 1 >= n || s[i + 1] == 0x2D) {
            return false;
        }
        i += 1;
    }
    true
}

/// Executable check for production [15] `Comment`.
pub fn is_comment(s: &[u32]) -> (r: bool)
    ensures
        r == p_comment()(s@),
{
    let open: [u32; 4] = [0x3C, 0x21, 0x2D, 0x2D];
    let close: [u32; 3] = [0x2D, 0x2D, 0x3E];
    proof {
        reveal_strlit("<!--");
        reveal_strlit("-->");
        assert(open@ =~= str("<!--"));
        assert(close@ =~= str("-->"));
        lemma_delimited(str("<!--"), star(comment_piece()), str("-->"), s@);
    }
    if s.len() < 7 || !has_prefix(s, open.as_slice()) || !has_suffix(s, close.as_slice()) {
        return false;
    }
    let body = slice_subrange(s, 4, s.len() - 3);
    proof {
        lemma_comment_body(body@);
    }
    is_comment_body(body)
}

/// Ends of [15] `Comment`.
pub fn ends_comment(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_comment(), r@),
{
    dense_of_fn(s, k, &w_comment, Ghost(p_comment()))
}

/// Windowed ends of [15] `Comment`.
pub fn w_comment(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_comment(), r@),
{
    proof {
        reveal_strlit("<!--");
        lemma_starts_with_lit(str("<!--"), cat(star(comment_piece()), lit(str("-->"))));
    }
    w_whole_from(s, k, &is_comment, Ghost(p_comment()), 0x3C)
}

} // verus!
