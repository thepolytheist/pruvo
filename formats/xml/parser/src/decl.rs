//! The encoding declaration and the decode stage as a whole (decision 0018, section 1; decision
//! 0014, points 4 to 7): the name an XML declaration declares (`declares_encoding`), whether it
//! agrees with the detected encoding (`name_verdict`), and `bytes_chars`, each proven equal to
//! its definition in `pruvo_xml_spec::encoding`, with a cost linear in the characters or bytes read
//! (decision 0018, section 5).
//!
//! The code follows `pruvo_xml_spec::interp::encoding` and `interp::xml_decl`, whose looping
//! functions report no cost (decision 0018, section 6), and reuses their lemmas. Every scan here
//! reads a part of the characters once, so each function's cost is a constant times the length
//! of what it is given, plus a constant for its straight-line calls of leaf functions.

#[cfg(verus_only)]
use crate::decode::no_cr;
use crate::decode::{detect_bytes, utf8_decode_bytes, utf16_decode_bytes};
#[cfg(verus_only)]
use pruvo_xml_spec::common::{p_s, space};
use pruvo_xml_spec::encoding::Detected;
#[cfg(verus_only)]
use pruvo_xml_spec::encoding::{
    ascii_upper, bytes_chars, declares_encoding, decode_as, detect, enc_name_rest, is_ascii_letter,
    name_is, name_verdict, p_enc_name, p_encoding_decl, quoted_text,
};
use pruvo_xml_spec::grammar::Lang;
#[cfg(verus_only)]
use pruvo_xml_spec::grammar::*;
use pruvo_xml_spec::interp::common::is_space;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::encoding::{
    lemma_declares_witness, lemma_enc_name_grammar, lemma_quoted_text_unique,
    lemma_tail_forced_plain, lemma_tail_forced_sd, lemma_tail_sd_quotes,
};
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog::lemma_version_num_grammar;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::prolog_layout::*;
#[cfg(verus_only)]
use pruvo_xml_spec::interp::xml_decl::{
    decl_end, decl_tail_sd, lemma_decl_end, lemma_decl_end_first, lemma_encoding_decl_is_kv,
    lemma_keywords, lemma_parts_shape, lemma_sd_decl_is_kv, lemma_version_info_is_kv,
};
use pruvo_xml_spec::prolog::{DIGIT_0, DIGIT_9, DOT, ONE};
#[cfg(verus_only)]
use pruvo_xml_spec::prolog::{
    p_sd_decl, p_version_info, p_version_num, p_version_num_grammar, yes_no,
};
use pruvo_xml_spec::rules::Rule;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- Scans --------------------------------------------------------------------------------------

/// The index of the first non-whitespace character of `s` (or `s.len()`).
pub(crate) fn first_nonspace_at(s: &[u32]) -> (r: (usize, Ghost<nat>))
    ensures
        first_nonspace(s@, r.0 as int),
        r.0 as int == fns_index(s@),
        r.1@ <= 2 * s@.len() + 1,
{
    let ghost mut cost: nat = 1;
    let mut f: usize = 0;
    while f < s.len() && is_space(s[f])
        invariant
            0 <= f <= s@.len(),
            forall|j: int| 0 <= j < f ==> space()(#[trigger] s@[j]),
            cost <= 2 * f + 1,
        decreases s@.len() - f,
    {
        f += 1;
        proof {
            cost = cost + 2;
        }
    }
    proof {
        lemma_fns_index(s@);
        lemma_fns_unique(s@, f as int, fns_index(s@));
    }
    (f, Ghost(cost))
}

/// The index of the second quote character in `s`, if there is one.
pub(crate) fn second_quote(s: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(k) => k < s@.len() && quote_shape(s@.subrange(0, k + 1)),
            None => qcount(s@) < 2,
        },
        r.1@ <= s@.len() + 1,
{
    let ghost mut cost: nat = 1;
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            count < 2,
            count as nat == qcount(s@.subrange(0, i as int)),
            cost <= i + 1,
        decreases s@.len() - i,
    {
        let c = s[i];
        proof {
            let next = s@.subrange(0, i + 1);
            assert(next.drop_last() =~= s@.subrange(0, i as int));
            assert(next.last() == c);
            cost = cost + 1;
        }
        if c == 0x27 || c == 0x22 {
            if count == 1 {
                return (Some(i), Ghost(cost));
            }
            count += 1;
        }
        i += 1;
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    (None, Ghost(cost))
}

/// `s` starts with `t`.
fn has_prefix(s: &[u32], t: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (t@.len() <= s@.len() && s@.subrange(0, t@.len() as int) == t@),
        r.1@ <= t@.len() + 1,
{
    let ghost mut cost: nat = 1;
    if t.len() > s.len() {
        return (false, Ghost(cost));
    }
    let mut i: usize = 0;
    while i < t.len()
        invariant
            0 <= i <= t@.len() <= s@.len(),
            forall|j: int| 0 <= j < i ==> s@[j] == t@[j],
            cost <= i + 1,
        decreases t@.len() - i,
    {
        proof {
            cost = cost + 1;
        }
        if s[i] != t[i] {
            assert(s@.subrange(0, t@.len() as int)[i as int] == s@[i as int]);
            return (false, Ghost(cost));
        }
        i += 1;
    }
    assert(s@.subrange(0, t@.len() as int) =~= t@);
    (true, Ghost(cost))
}

/// The index of the first quote of `e`, which has the `kv` quote shape.
fn first_quote(e: &[u32]) -> (r: (usize, Ghost<nat>))
    requires
        quote_shape(e@),
    ensures
        r.0 < e@.len() - 1,
        e@[r.0 as int] == 0x22 || e@[r.0 as int] == 0x27,
        forall|j: int| 0 <= j < r.0 ==> e@[j] != 0x22 && e@[j] != 0x27,
        r.1@ <= e@.len() + 1,
{
    let ghost mut cost: nat = 1;
    let mut q: usize = 0;
    while q < e.len() && e[q] != 0x22 && e[q] != 0x27
        invariant
            q <= e@.len(),
            forall|j: int| 0 <= j < q ==> e@[j] != 0x22 && e@[j] != 0x27,
            cost <= q + 1,
        decreases e@.len() - q,
    {
        q += 1;
        proof {
            cost = cost + 1;
        }
    }
    proof {
        let n = e@.len() as int;
        if q as int >= n - 1 {
            let pre = e@.subrange(0, n - 1);
            assert forall|j: int| 0 <= j < pre.len() implies !is_quote(#[trigger] pre[j]) by {
                assert(pre[j] == e@[j]);
            }
            lemma_qcount_none(pre);
            lemma_qcount_one(e@[n - 1]);
            lemma_qcount_append(pre, seq![e@[n - 1]]);
            assert(pre + seq![e@[n - 1]] =~= e@);
        }
    }
    (q, Ghost(cost))
}

// --- The parts of an XML declaration ------------------------------------------------------------

fn ascii_letter(c: u32) -> (r: bool)
    ensures
        r == is_ascii_letter(c),
{
    (0x41 <= c && c <= 0x5A) || (0x61 <= c && c <= 0x7A)
}

/// Production [81] `EncName`.
pub(crate) fn is_enc_name(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_enc_name(s@),
        r.1@ <= 2 * s@.len() + 2,
{
    let ghost mut cost: nat = 2;
    if s.is_empty() || !ascii_letter(s[0]) {
        return (false, Ghost(cost));
    }
    let mut i: usize = 1;
    while i < s.len()
        invariant
            1 <= i <= s@.len(),
            is_ascii_letter(s@[0]),
            forall|j: int| 1 <= j < i ==> {
                let c = #[trigger] s@[j];
                is_ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F
                    || c == 0x2D
            },
            cost <= 2 * i,
        decreases s@.len() - i,
    {
        let c = s[i];
        proof {
            cost = cost + 2;
        }
        if !(ascii_letter(c) || (0x30 <= c && c <= 0x39) || c == 0x2E || c == 0x5F || c == 0x2D) {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

/// Production [26] `VersionNum`.
pub(crate) fn is_version_num(s: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_version_num(s@),
        r.1@ <= s@.len() + 1,
{
    let ghost mut cost: nat = 1;
    if s.len() < 3 || s[0] != ONE || s[1] != DOT {
        return (false, Ghost(cost));
    }
    let mut i: usize = 2;
    while i < s.len()
        invariant
            2 <= i <= s@.len(),
            s@[0] == ONE && s@[1] == DOT,
            forall|j: int| 2 <= j < i ==> DIGIT_0 <= #[trigger] s@[j] && s@[j] <= DIGIT_9,
            cost <= i - 1,
        decreases s@.len() - i,
    {
        proof {
            cost = cost + 1;
        }
        if s[i] < DIGIT_0 || s[i] > DIGIT_9 {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

/// The structure `S kw Eq quoted` of a keyword and its quoted value; returns the bounds of the
/// value between the quotes, which the caller checks against `v`.
fn check_kv(x: &[u32], kw: &[u32], Ghost(v): Ghost<Lang>) -> (r: (
    Option<(usize, usize)>,
    Ghost<nat>,
))
    requires
        plain_keyword(kw@),
    ensures
        match r.0 {
            None => !kv(kw@, v)(x@),
            Some((a, b)) => a <= b <= x@.len() && kv(kw@, v)(x@) == v(
                x@.subrange(a as int, b as int),
            ),
        },
        r.1@ <= 7 * x@.len() + 16,
{
    let n = x.len();
    let (f1, Ghost(c1)) = first_nonspace_at(x);
    let ghost mut cost: nat = c1 + 4;
    if f1 == 0 || kw.len() > n - f1 {
        proof {
            let e = f1 + kw@.len();
            let w1 = x@.subrange(e, n as int);
            lemma_fns_index(w1);
            let g1 = fns_index(w1);
            let w2 = x@.subrange(e + g1 + 1, n as int);
            lemma_fns_index(w2);
            lemma_kv(kw@, v, x@, f1 as int, g1, fns_index(w2));
        }
        return (None, Ghost(cost));
    }
    let e = f1 + kw.len();
    let w1 = slice_subrange(x, e, n);
    let (g1, Ghost(c2)) = first_nonspace_at(w1);
    proof {
        cost = cost + c2;
    }
    if g1 >= w1.len() || w1[g1] != 0x3D {
        proof {
            assert(w1@ =~= x@.subrange(e as int, n as int));
            let w2 = x@.subrange(e + g1 + 1, n as int);
            lemma_fns_index(w2);
            lemma_kv(kw@, v, x@, f1 as int, g1 as int, fns_index(w2));
        }
        return (None, Ghost(cost));
    }
    let w2 = slice_subrange(x, e + g1 + 1, n);
    let (g2, Ghost(c3)) = first_nonspace_at(w2);
    let c = e + g1 + 1 + g2;
    let z = slice_subrange(x, c, n);
    let (kw_ok, Ghost(c4)) = has_prefix(slice_subrange(x, f1, n), kw);
    proof {
        cost = cost + c3 + c4;
        assert(w1@ =~= x@.subrange(e as int, n as int));
        assert(w2@ =~= x@.subrange(e + g1 + 1, n as int));
        assert(w1@[g1 as int] == x@[e + g1]);
        assert(x@.subrange(f1 as int, n as int).subrange(0, kw@.len() as int) =~= x@.subrange(
            f1 as int,
            e as int,
        ));
        lemma_kv(kw@, v, x@, f1 as int, g1 as int, g2 as int);
        lemma_quoted_value(v, z@);
        if z@.len() >= 2 {
            assert(z@.subrange(1, z@.len() - 1) =~= x@.subrange(c + 1, n - 1));
        }
    }
    if !kw_ok || z.len() < 2 || !(z[0] == 0x27 || z[0] == 0x22) || z[z.len() - 1] != z[0] {
        return (None, Ghost(cost));
    }
    (Some((c + 1, n - 1)), Ghost(cost))
}

pub(crate) fn is_yes_no(s: &[u32]) -> (r: bool)
    ensures
        r == yes_no()(s@),
{
    proof {
        reveal_strlit("yes");
        reveal_strlit("no");
        assert(str("yes") =~= seq![0x79u32, 0x65, 0x73]);
        assert(str("no") =~= seq![0x6Eu32, 0x6F]);
    }
    let r = (s.len() == 3 && s[0] == 0x79 && s[1] == 0x65 && s[2] == 0x73) || (s.len() == 2 && s[0]
        == 0x6E && s[1] == 0x6F);
    proof {
        if s@.len() == 3 && s@[0] == 0x79 && s@[1] == 0x65 && s@[2] == 0x73 {
            assert(s@ =~= seq![0x79u32, 0x65, 0x73]);
        }
        if s@.len() == 2 && s@[0] == 0x6E && s@[1] == 0x6F {
            assert(s@ =~= seq![0x6Eu32, 0x6F]);
        }
    }
    r
}

/// Production [24] `VersionInfo`.
fn is_version_info(x: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_version_info()(x@),
        r.1@ <= 9 * x@.len() + 20,
{
    let kw: [u32; 7] = [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E];
    proof {
        lemma_keywords();
        lemma_version_info_is_kv();
        assert(kw@ =~= str("version"));
    }
    let (kvr, Ghost(c)) = check_kv(x, kw.as_slice(), Ghost(p_version_num_grammar()));
    match kvr {
        None => (false, Ghost(c + 1)),
        Some((a, b)) => {
            let val = slice_subrange(x, a, b);
            proof {
                lemma_version_num_grammar(val@);
            }
            let (ok, Ghost(c2)) = is_version_num(val);
            (ok, Ghost(c + c2 + 1))
        },
    }
}

/// Production [80] `EncodingDecl`.
fn is_encoding_decl(x: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_encoding_decl()(x@),
        r.1@ <= 9 * x@.len() + 20,
{
    let kw: [u32; 8] = [0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67];
    proof {
        lemma_keywords();
        lemma_encoding_decl_is_kv();
        assert(kw@ =~= str("encoding"));
    }
    let (kvr, Ghost(c)) = check_kv(x, kw.as_slice(), Ghost(pruvo_xml_spec::encoding::p_enc_name_grammar()));
    match kvr {
        None => (false, Ghost(c + 1)),
        Some((a, b)) => {
            let val = slice_subrange(x, a, b);
            proof {
                lemma_enc_name_grammar(val@);
            }
            let (ok, Ghost(c2)) = is_enc_name(val);
            (ok, Ghost(c + c2 + 1))
        },
    }
}

/// Production [32] `SDDecl`.
fn is_sd_decl(x: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == p_sd_decl()(x@),
        r.1@ <= 9 * x@.len() + 20,
{
    let kw: [u32; 10] = [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    proof {
        lemma_keywords();
        lemma_sd_decl_is_kv();
        assert(kw@ =~= str("standalone"));
    }
    let (kvr, Ghost(c)) = check_kv(x, kw.as_slice(), Ghost(yes_no()));
    match kvr {
        None => (false, Ghost(c + 1)),
        Some((a, b)) => (is_yes_no(slice_subrange(x, a, b)), Ghost(c + 2)),
    }
}

/// `S? '?>'`.
fn is_decl_end(y: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == decl_end()(y@),
        r.1@ <= 2 * y@.len() + 1,
{
    proof {
        lemma_decl_end(y@);
    }
    let ghost mut cost: nat = 1;
    let n = y.len();
    if n < 2 || y[n - 2] != 0x3F || y[n - 1] != 0x3E {
        return (false, Ghost(cost));
    }
    let mut j: usize = 0;
    while j < n - 2
        invariant
            2 <= n == y@.len(),
            0 <= j <= n - 2,
            forall|i: int| 0 <= i < j ==> space()(#[trigger] y@[i]),
            cost <= 2 * j + 1,
        decreases n - 2 - j,
    {
        proof {
            cost = cost + 2;
        }
        if !is_space(y[j]) {
            proof {
                lemma_decl_end(y@);
            }
            return (false, Ghost(cost));
        }
        j += 1;
    }
    (true, Ghost(cost))
}

/// `SDDecl? S? '?>'`.
fn is_decl_tail_sd(y: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == decl_tail_sd()(y@),
        r.1@ <= 14 * y@.len() + 30,
{
    proof {
        lemma_parts_shape();
        assert forall|z: Seq<u32>| #[trigger] decl_end()(z) implies !fns_char_is(z, 0x73) by {
            lemma_decl_end_first(z, 0x73);
        }
        lemma_opt_by_first(p_sd_decl(), decl_end(), y@, 0x73);
    }
    let (f, Ghost(c1)) = first_nonspace_at(y);
    if f < y.len() && y[f] == 0x73 {
        let (sq, Ghost(c2)) = second_quote(y);
        match sq {
            None => {
                proof {
                    lemma_cat_quoted_none(p_sd_decl(), decl_end(), y@);
                }
                (false, Ghost(c1 + c2 + 1))
            },
            Some(k) => {
                proof {
                    lemma_cat_quoted_prefix(p_sd_decl(), decl_end(), y@, k as int);
                }
                let (a, Ghost(c3)) = is_sd_decl(slice_subrange(y, 0, k + 1));
                if !a {
                    return (false, Ghost(c1 + c2 + c3 + 2));
                }
                let (b, Ghost(c4)) = is_decl_end(slice_subrange(y, k + 1, y.len()));
                (b, Ghost(c1 + c2 + c3 + c4 + 3))
            },
        }
    } else {
        let (b, Ghost(c2)) = is_decl_end(y);
        (b, Ghost(c1 + c2 + 1))
    }
}

/// The end of the match of `SDDecl? S? '?>'` at the start of `z`, if there is one; there is at
/// most one.
fn tail_end(z: &[u32]) -> (r: (Option<usize>, Ghost<nat>))
    ensures
        match r.0 {
            Some(l) => l <= z@.len() && decl_tail_sd()(z@.subrange(0, l as int)),
            None => forall|i: int|
                0 <= i <= z@.len() ==> !#[trigger] decl_tail_sd()(z@.subrange(0, i)),
        },
        r.1@ <= 19 * z@.len() + 40,
{
    let (f, Ghost(c1)) = first_nonspace_at(z);
    if f < z.len() && z[f] == 0x73 {
        let (sq, Ghost(c2)) = second_quote(z);
        match sq {
            None => {
                proof {
                    assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                        z@.subrange(0, i),
                    ) by {
                        if decl_tail_sd()(z@.subrange(0, i)) {
                            lemma_tail_sd_quotes(z@, i);
                        }
                    }
                }
                (None, Ghost(c1 + c2 + 1))
            },
            Some(k3) => {
                let w = slice_subrange(z, k3 + 1, z.len());
                let (g, Ghost(c3)) = first_nonspace_at(w);
                proof {
                    assert(w@ =~= z@.subrange(k3 + 1, z@.len() as int));
                }
                if g < w.len() && w.len() - g >= 2 && w[g] == 0x3F && w[g + 1] == 0x3E {
                    let l = k3 + 1 + g + 2;
                    let (ok, Ghost(c4)) = is_decl_tail_sd(slice_subrange(z, 0, l));
                    proof {
                        assert forall|i: int| 0 <= i <= z@.len() && #[trigger] decl_tail_sd()(
                            z@.subrange(0, i),
                        ) implies i == l by {
                            lemma_tail_forced_sd(z@, i, k3 as int);
                        }
                    }
                    if ok {
                        (Some(l), Ghost(c1 + c2 + c3 + c4 + 3))
                    } else {
                        (None, Ghost(c1 + c2 + c3 + c4 + 3))
                    }
                } else {
                    proof {
                        assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                            z@.subrange(0, i),
                        ) by {
                            if decl_tail_sd()(z@.subrange(0, i)) {
                                lemma_tail_forced_sd(z@, i, k3 as int);
                            }
                        }
                    }
                    (None, Ghost(c1 + c2 + c3 + 2))
                }
            },
        }
    } else {
        if f < z.len() && z.len() - f >= 2 && z[f] == 0x3F && z[f + 1] == 0x3E {
            let l = f + 2;
            let (ok, Ghost(c2)) = is_decl_tail_sd(slice_subrange(z, 0, l));
            proof {
                assert forall|i: int| 0 <= i <= z@.len() && #[trigger] decl_tail_sd()(
                    z@.subrange(0, i),
                ) implies i == l by {
                    lemma_tail_forced_plain(z@, i);
                }
            }
            if ok {
                (Some(l), Ghost(c1 + c2 + 2))
            } else {
                (None, Ghost(c1 + c2 + 2))
            }
        } else {
            proof {
                assert forall|i: int| 0 <= i <= z@.len() implies !#[trigger] decl_tail_sd()(
                    z@.subrange(0, i),
                ) by {
                    if decl_tail_sd()(z@.subrange(0, i)) {
                        lemma_tail_forced_plain(z@, i);
                    }
                }
            }
            (None, Ghost(c1 + 1))
        }
    }
}

// --- The declared name --------------------------------------------------------------------------

/// The bounds of the one encoding name that the XML declaration at the start of `c` declares,
/// or `None` if it declares none: `declares_encoding`.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub fn declared_name(c: &[u32]) -> (r: (Option<(usize, usize)>, Ghost<nat>))
    ensures
        match r.0 {
            Some((i, j)) => i <= j <= c@.len() && declares_encoding(
                c@,
                c@.subrange(i as int, j as int),
            ) && forall|n: Seq<u32>|
                #[trigger] declares_encoding(c@, n) ==> n == c@.subrange(i as int, j as int),
            None => forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n),
        },
        r.1@ <= 21 * c@.len() + 100,
{
    let open: [u32; 5] = [0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("<?xml");
        assert(open@ =~= str("<?xml"));
        lemma_parts_shape();
    }
    let (pre, Ghost(c0)) = has_prefix(c, open.as_slice());
    if !pre {
        return (None, Ghost(c0 + 1));
    }
    let rest = slice_subrange(c, 5, c.len());
    proof {
        assert(rest@ =~= c@.subrange(5, c@.len() as int));
    }
    // Any declaration: its VersionInfo and EncodingDecl end at second quotes.
    let (q1, Ghost(c1)) = second_quote(rest);
    let k1 = match q1 {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a, b, k) = lemma_declares_witness(c@, n);
                        assert(rest@.subrange(0, a - 5) =~= c@.subrange(5, a));
                        lemma_qcount_prefix(rest@, a - 5);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + 2));
        },
        Some(k1) => k1,
    };
    let a = 5 + k1 + 1;
    proof {
        assert(rest@.subrange(0, k1 + 1) =~= c@.subrange(5, a as int));
    }
    proof {
        assert forall|a2: int| 5 <= a2 <= c@.len() && #[trigger] p_version_info()(
            c@.subrange(5, a2),
        ) implies a2 == a by {
            assert(rest@.subrange(0, a2 - 5) =~= c@.subrange(5, a2));
            lemma_quote_shape_unique(rest@, a2 - 5, k1 + 1);
        }
    }
    let (vi, Ghost(c2)) = is_version_info(slice_subrange(c, 5, a));
    if !vi {
        return (None, Ghost(c0 + c1 + c2 + 3));
    }
    let y = slice_subrange(c, a, c.len());
    proof {
        assert(y@ =~= c@.subrange(a as int, c@.len() as int));
    }
    let (q2, Ghost(c3)) = second_quote(y);
    let k2 = match q2 {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a2, b, k) = lemma_declares_witness(c@, n);
                        assert(a2 == a);
                        assert(y@.subrange(0, b - a) =~= c@.subrange(a as int, b));
                        lemma_qcount_prefix(y@, b - a);
                    }
                }
            }
            return (None, Ghost(c0 + c1 + c2 + c3 + 4));
        },
        Some(k2) => k2,
    };
    let b = a + k2 + 1;
    proof {
        assert(y@.subrange(0, k2 + 1) =~= c@.subrange(a as int, b as int));
        assert forall|b2: int| a <= b2 <= c@.len() && #[trigger] p_encoding_decl()(
            c@.subrange(a as int, b2),
        ) implies b2 == b by {
            assert(y@.subrange(0, b2 - a) =~= c@.subrange(a as int, b2));
            lemma_quote_shape_unique(y@, b2 - a, k2 + 1);
        }
    }
    let e = slice_subrange(c, a, b);
    let (ed, Ghost(c4)) = is_encoding_decl(e);
    if !ed {
        return (None, Ghost(c0 + c1 + c2 + c3 + c4 + 5));
    }
    let (q, Ghost(c5)) = first_quote(e);
    let ni = a + q + 1;
    let nj = b - 1;
    proof {
        assert(e@.subrange(q + 1, e@.len() - 1) =~= c@.subrange(ni as int, nj as int));
        assert(quoted_text(e@, c@.subrange(ni as int, nj as int)));
    }
    let z = slice_subrange(c, b, c.len());
    proof {
        assert(z@ =~= c@.subrange(b as int, c@.len() as int));
    }
    let (t, Ghost(c6)) = tail_end(z);
    let ghost cost = c0 + c1 + c2 + c3 + c4 + c5 + c6 + 8;
    match t {
        None => {
            proof {
                assert forall|n: Seq<u32>| !#[trigger] declares_encoding(c@, n) by {
                    if declares_encoding(c@, n) {
                        let (a2, b2, k) = lemma_declares_witness(c@, n);
                        assert(a2 == a && b2 == b);
                        assert(z@.subrange(0, k - b) =~= c@.subrange(b as int, k));
                    }
                }
            }
            (None, Ghost(cost))
        },
        Some(_l) => {
            proof {
                let k = b + _l;
                assert(z@.subrange(0, _l as int) =~= c@.subrange(b as int, k as int));
                assert(declares_encoding(c@, c@.subrange(ni as int, nj as int))) by {
                    assert(p_version_info()(c@.subrange(5, a as int)));
                    assert(p_encoding_decl()(c@.subrange(a as int, b as int)));
                    assert(decl_tail_sd()(c@.subrange(b as int, k as int)));
                }
                assert forall|n: Seq<u32>| #[trigger] declares_encoding(c@, n) implies n
                    == c@.subrange(ni as int, nj as int) by {
                    let (a2, b2, k2) = lemma_declares_witness(c@, n);
                    assert(a2 == a && b2 == b);
                    lemma_quoted_text_unique(e@, q as int, n);
                }
            }
            (Some((ni, nj)), Ghost(cost))
        },
    }
}

// --- Agreement (decision 0014, points 5 to 7) --------------------------------------------------

fn ascii_upper_c(c: u32) -> (r: u32)
    ensures
        r == ascii_upper(c),
{
    if 0x61 <= c && c <= 0x7A {
        c - 0x20
    } else {
        c
    }
}

/// `name_is`: `n` is `t`, ASCII letters compared without case.
fn name_is_c(n: &[u32], t: &[u32]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == name_is(n@, t@),
        r.1@ <= 2 * t@.len() + 1,
{
    let ghost mut cost: nat = 1;
    if n.len() != t.len() {
        return (false, Ghost(cost));
    }
    let mut i: usize = 0;
    while i < n.len()
        invariant
            i <= n@.len() == t@.len(),
            forall|j: int| 0 <= j < i ==> ascii_upper(#[trigger] n@[j]) == t@[j],
            cost <= 2 * i + 1,
        decreases n@.len() - i,
    {
        proof {
            cost = cost + 2;
        }
        if ascii_upper_c(n[i]) != t[i] {
            return (false, Ghost(cost));
        }
        i += 1;
    }
    (true, Ghost(cost))
}

/// `name_verdict`: whether the declared name `n` agrees with the detected encoding.
fn name_verdict_c(d: Detected, mark: bool, n: &[u32]) -> (r: (Option<Rule>, Ghost<nat>))
    ensures
        r.0 == name_verdict(d, mark, n@),
        r.1@ <= 70,
{
    let t8: [u32; 5] = [0x55, 0x54, 0x46, 0x2D, 0x38];
    let t16: [u32; 6] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36];
    let tbe: [u32; 8] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36, 0x42, 0x45];
    let tle: [u32; 8] = [0x55, 0x54, 0x46, 0x2D, 0x31, 0x36, 0x4C, 0x45];
    proof {
        reveal_strlit("UTF-8");
        reveal_strlit("UTF-16");
        reveal_strlit("UTF-16BE");
        reveal_strlit("UTF-16LE");
        assert(t8@ =~= str("UTF-8"));
        assert(t16@ =~= str("UTF-16"));
        assert(tbe@ =~= str("UTF-16BE"));
        assert(tle@ =~= str("UTF-16LE"));
    }
    let (u8n, Ghost(c1)) = name_is_c(n, t8.as_slice());
    let (u16n, Ghost(c2)) = name_is_c(n, t16.as_slice());
    let (ben, Ghost(c3)) = name_is_c(n, tbe.as_slice());
    let (len, Ghost(c4)) = name_is_c(n, tle.as_slice());
    let ghost cost = c1 + c2 + c3 + c4 + 1;
    let v = match d {
        Detected::Utf16BeNoMark => if ben {
            None
        } else if u8n || u16n || len {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
        Detected::Utf16LeNoMark => if len {
            None
        } else if u8n || u16n || ben {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
        _ => if u8n {
            if matches!(d, Detected::Utf8) {
                None
            } else {
                Some(Rule::EncDeclarationMismatch)
            }
        } else if u16n {
            if matches!(d, Detected::Utf16Be | Detected::Utf16Le) {
                None
            } else {
                Some(Rule::EncDeclarationMismatch)
            }
        } else if ben || len || mark {
            Some(Rule::EncDeclarationMismatch)
        } else {
            Some(Rule::OutOfScopeEncoding)
        },
    };
    (v, Ghost(cost))
}

// --- The decode stage ---------------------------------------------------------------------------

/// The bytes of `x` from `m` decoded in the detected encoding: `decode_as`, and whether the text may
/// have a carriage return.
fn decode_as_c(d: Detected, x: &[u8], m: usize) -> (r: (Vec<u32>, bool, bool, Ghost<nat>))
    requires
        m <= x@.len(),
    ensures
        (r.0@, r.1) == decode_as(d, x@.subrange(m as int, x@.len() as int)),
        !r.2 ==> no_cr(r.0@),
        r.3@ <= 6 * x@.len() + 4,
{
    match d {
        Detected::Utf8 => {
            let (s, ok, cr, Ghost(c)) = utf8_decode_bytes(x, m);
            (s, ok, cr, Ghost(c + 1))
        },
        Detected::Utf16Be | Detected::Utf16BeNoMark => {
            let (s, ok, cr, Ghost(c)) = utf16_decode_bytes(x, m, true);
            (s, ok, cr, Ghost(c + 1))
        },
        Detected::Utf16Le | Detected::Utf16LeNoMark => {
            let (s, ok, cr, Ghost(c)) = utf16_decode_bytes(x, m, false);
            (s, ok, cr, Ghost(c + 1))
        },
        Detected::Unread => (Vec::new(), false, false, Ghost(1)),
    }
}

/// The decode stage: the characters of a document given as bytes, or the rule of §4.3.3 it
/// breaks, `bytes_chars` (decision 0014), with whether they may have a carriage return, at a cost of at most 26 steps per byte plus 200.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
#[allow(clippy::type_complexity)]
pub fn decode(x: &[u8]) -> (r: (Result<(Vec<u32>, bool), Rule>, Ghost<nat>))
    ensures
        match r.0 {
            Ok((v, cr)) => bytes_chars(x@) == Ok::<Seq<u32>, Rule>(v@) && (!cr ==> no_cr(v@)),
            Err(e) => bytes_chars(x@) == Err::<Seq<u32>, Rule>(e),
        },
        r.0 matches Ok(p) ==> p.0@.len() <= x@.len(),
        r.1@ <= 27 * x@.len() + 200,
{
    let (d, m) = detect_bytes(x);
    if matches!(d, Detected::Unread) {
        return (Err(Rule::OutOfScopeEncoding), Ghost(1));
    }
    let (s, ok, cr, Ghost(c1)) = decode_as_c(d, x, m);
    let ghost sv = s@;
    proof {
        // Each character comes from at least one byte.
        lemma_decode_len(d, x@.subrange(m as int, x@.len() as int));
    }
    let no_mark = matches!(d, Detected::Utf16BeNoMark | Detected::Utf16LeNoMark);
    let (dn, Ghost(c2)) = declared_name(s.as_slice());
    let ghost base = c1 + c2 + 2;
    proof {
        let k = sv.len();
        let n = x@.len();
        assert(k <= n);
        assert(21 * k <= 21 * n) by (nonlinear_arith)
            requires
                k <= n,
        ;
        assert(base <= 27 * n + 106);
    }
    match dn {
        Some((i, j)) => {
            let n = slice_subrange(s.as_slice(), i, j);
            let (v, Ghost(c3)) = name_verdict_c(d, m > 0, n);
            let ghost cost = base + c3 + 2;
            proof {
                assert(n@ =~= sv.subrange(i as int, j as int));
            }
            match v {
                Some(Rule::OutOfScopeEncoding) => (Err(Rule::OutOfScopeEncoding), Ghost(cost)),
                Some(Rule::EncDeclarationMismatch) => {
                    proof {
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::OutOfScopeEncoding,
                            ));
                    }
                    (Err(Rule::EncDeclarationMismatch), Ghost(cost))
                },
                _ => {
                    proof {
                        assert(v is None) by {
                            assert(name_verdict(d, m > 0, n@) is None || name_verdict(d, m > 0, n@)
                                == Some(Rule::OutOfScopeEncoding) || name_verdict(d, m > 0, n@)
                                == Some(Rule::EncDeclarationMismatch));
                        }
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::OutOfScopeEncoding,
                            ));
                        assert(!exists|n2: Seq<u32>|
                            #![trigger declares_encoding(sv, n2)]
                            declares_encoding(sv, n2) && name_verdict(d, m > 0, n2) == Some(
                                Rule::EncDeclarationMismatch,
                            ));
                        assert(declares_encoding(sv, n@));
                    }
                    if !ok {
                        (Err(Rule::EncIllegalByteSequence), Ghost(cost))
                    } else {
                        (Ok((s, cr)), Ghost(cost))
                    }
                },
            }
        },
        None => {
            if no_mark {
                (Err(Rule::EncDeclarationMismatch), Ghost(base))
            } else if !ok {
                (Err(Rule::EncIllegalByteSequence), Ghost(base))
            } else {
                (Ok((s, cr)), Ghost(base))
            }
        },
    }
}

/// A decoding has at most one character per byte.
proof fn lemma_decode_len(d: Detected, x: Seq<u8>)
    ensures
        decode_as(d, x).0.len() <= x.len(),
{
    if d == Detected::Utf8 {
        lemma_utf8_len(x);
    } else if d == Detected::Utf16Be || d == Detected::Utf16BeNoMark {
        lemma_utf16_len(x, true);
    } else if d == Detected::Utf16Le || d == Detected::Utf16LeNoMark {
        lemma_utf16_len(x, false);
    }
}

proof fn lemma_utf8_len(x: Seq<u8>)
    ensures
        pruvo_xml_spec::encoding::utf8_decode(x).0.len() <= x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        if let Some((c, n)) = pruvo_xml_spec::encoding::utf8_first(x) {
            if 1 <= n <= x.len() {
                lemma_utf8_len(x.subrange(n, x.len() as int));
            }
        }
    }
}

proof fn lemma_utf16_len(x: Seq<u8>, be: bool)
    ensures
        pruvo_xml_spec::encoding::utf16_decode(x, be).0.len() <= x.len(),
    decreases x.len(),
{
    if x.len() > 0 {
        if let Some((c, n)) = pruvo_xml_spec::encoding::utf16_first(x, be) {
            if 1 <= n <= x.len() {
                lemma_utf16_len(x.subrange(n, x.len() as int), be);
            }
        }
    }
}

} // verus!
