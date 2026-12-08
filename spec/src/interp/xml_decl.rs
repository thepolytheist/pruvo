//! Checkers for the XML declaration: XML 1.0 (Fifth Edition) §2.8 [23]–[25] and [27], [32]
//! from §2.9, and [80] from §4.3.3. The layout lemmas they rely on are in [`crate::interp::prolog_layout`].

#[cfg(verus_only)]
use crate::comment::p_comment;
#[cfg(verus_only)]
use crate::common::{p_s, space};
#[cfg(verus_only)]
use crate::encoding::{p_enc_name, p_enc_name_grammar, p_encoding_decl};
use crate::grammar::Lang;
#[cfg(verus_only)]
use crate::grammar::*;
use crate::interp::comment::is_comment;
use crate::interp::comment::w_comment;
use crate::interp::common::{is_s, is_space};
use crate::interp::common::{w_opt_s, w_s};
use crate::interp::encoding::is_enc_name;
#[cfg(verus_only)]
use crate::interp::encoding::lemma_enc_name_grammar;
#[cfg(verus_only)]
use crate::interp::ends::{is_ends, lemma_starts_with_lit};
use crate::interp::grammar::has_prefix;
#[cfg(verus_only)]
use crate::interp::grammar::*;
use crate::interp::pi::is_pi;
use crate::interp::pi::w_pi;
use crate::interp::prolog::is_version_num;
#[cfg(verus_only)]
use crate::interp::prolog::lemma_version_num_grammar;
#[cfg(verus_only)]
use crate::interp::prolog_layout::*;
use crate::interp::wends::{Ends, dense_of_fn, w_alt, w_cat3, w_lit, w_whole_from};
#[cfg(verus_only)]
use crate::pi::p_pi;
#[cfg(verus_only)]
use crate::prolog::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// --- The productions as instances of `kv` ------------------------------------------------

proof fn lemma_quote_lits()
    ensures
        str("'") == seq![0x27u32],
        str("\"") == seq![0x22u32],
{
    reveal_strlit("'");
    reveal_strlit("\"");
    assert(str("'") =~= seq![0x27u32]);
    assert(str("\"") =~= seq![0x22u32]);
}

pub proof fn lemma_version_info_is_kv()
    ensures
        p_version_info() == kv(str("version"), p_version_num_grammar()),
{
    lemma_quote_lits();
}

pub proof fn lemma_sd_decl_is_kv()
    ensures
        p_sd_decl() == kv(str("standalone"), yes_no()),
{
    lemma_quote_lits();
}

pub proof fn lemma_encoding_decl_is_kv()
    ensures
        p_encoding_decl() == kv(str("encoding"), p_enc_name_grammar()),
{
    lemma_quote_lits();
    let v = p_enc_name_grammar();
    let a = cat(lit(seq![0x22u32]), cat(v, lit(seq![0x22u32])));
    let b = cat(lit(seq![0x27u32]), cat(v, lit(seq![0x27u32])));
    assert(alt(a, b) =~= alt(b, a));
}

proof fn lemma_keywords()
    ensures
        str("version") =~= seq![0x76u32, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E],
        str("encoding") =~= seq![0x65u32, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67],
        str("standalone") =~= seq![0x73u32, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65],
        plain_keyword(str("version")),
        plain_keyword(str("encoding")),
        plain_keyword(str("standalone")),
{
    reveal_strlit("version");
    reveal_strlit("encoding");
    reveal_strlit("standalone");
}

proof fn lemma_values_have_no_quotes()
    ensures
        no_quotes(p_version_num_grammar()),
        no_quotes(p_enc_name_grammar()),
        no_quotes(yes_no()),
{
    assert forall|y: Seq<u32>| #[trigger] p_version_num_grammar()(y) implies forall|j: int|
        0 <= j < y.len() ==> !is_quote(y[j]) by {
        lemma_version_num_grammar(y);
    }
    assert forall|y: Seq<u32>| #[trigger] p_enc_name_grammar()(y) implies forall|j: int|
        0 <= j < y.len() ==> !is_quote(y[j]) by {
        lemma_enc_name_grammar(y);
    }
    reveal_strlit("yes");
    reveal_strlit("no");
    assert(str("yes") =~= seq![0x79u32, 0x65, 0x73]);
    assert(str("no") =~= seq![0x6Eu32, 0x6F]);
}

/// The three `kv` productions have the quote shape and start with their keyword.
pub(crate) proof fn lemma_parts_shape()
    ensures
        forall|z: Seq<u32>| #[trigger] p_version_info()(z) ==> quote_shape(z),
        forall|z: Seq<u32>| #[trigger] p_encoding_decl()(z) ==> quote_shape(z) && fns_char_is(
            z,
            0x65,
        ),
        forall|z: Seq<u32>| #[trigger] p_sd_decl()(z) ==> quote_shape(z) && fns_char_is(z, 0x73),
{
    lemma_version_info_is_kv();
    lemma_encoding_decl_is_kv();
    lemma_sd_decl_is_kv();
    lemma_keywords();
    lemma_values_have_no_quotes();
    assert forall|z: Seq<u32>| #[trigger] p_version_info()(z) implies quote_shape(z) by {
        lemma_kv_shape(str("version"), p_version_num_grammar(), z);
    }
    assert forall|z: Seq<u32>| #[trigger] p_encoding_decl()(z) implies quote_shape(z)
        && fns_char_is(z, 0x65) by {
        lemma_kv_shape(str("encoding"), p_enc_name_grammar(), z);
    }
    assert forall|z: Seq<u32>| #[trigger] p_sd_decl()(z) implies quote_shape(z) && fns_char_is(
        z,
        0x73,
    ) by {
        lemma_kv_shape(str("standalone"), yes_no(), z);
    }
}

// --- The tail of an XMLDecl ---------------------------------------------------------------

/// `S? '?>'`, the end of [23].
pub open spec fn decl_end() -> Lang {
    cat(opt(p_s()), lit(str("?>")))
}

/// `SDDecl? S? '?>'`.
pub open spec fn decl_tail_sd() -> Lang {
    cat(opt(p_sd_decl()), decl_end())
}

/// `EncodingDecl? SDDecl? S? '?>'`.
pub open spec fn decl_tail_enc() -> Lang {
    cat(opt(p_encoding_decl()), decl_tail_sd())
}

/// `S? '?>'` is whitespace followed by `?>`.
pub(crate) proof fn lemma_decl_end(y: Seq<u32>)
    ensures
        decl_end()(y) == (y.len() >= 2 && y[y.len() - 2] == 0x3F && y[y.len() - 1] == 0x3E
            && forall|j: int| 0 <= j < y.len() - 2 ==> space()(#[trigger] y[j])),
{
    reveal_strlit("?>");
    assert(str("?>") =~= seq![0x3Fu32, 0x3E]);
    lemma_cat_lit_right(opt(p_s()), str("?>"), y);
    if y.len() >= 2 {
        let sp = y.subrange(0, y.len() - 2);
        lemma_plus_class(space(), sp);
        let t = y.subrange(y.len() - 2, y.len() as int);
        assert(t[0] == y[y.len() - 2] && t[1] == y[y.len() - 1]);
        if y[y.len() - 2] == 0x3F && y[y.len() - 1] == 0x3E {
            assert(t =~= seq![0x3Fu32, 0x3E]);
        }
        assert((forall|j: int| 0 <= j < sp.len() ==> space()(#[trigger] sp[j])) == (forall|j: int|
            0 <= j < y.len() - 2 ==> space()(#[trigger] y[j]))) by {
            assert forall|j: int| 0 <= j < y.len() - 2 implies sp[j] == y[j] by {}
        }
    }
}

/// No `S? '?>'` string starts (after whitespace) with a letter.
pub(crate) proof fn lemma_decl_end_first(y: Seq<u32>, ch: u32)
    requires
        decl_end()(y),
        ch != 0x3F,
    ensures
        !fns_char_is(y, ch),
{
    lemma_decl_end(y);
    lemma_fns_index(y);
    let f = y.len() - 2;
    assert(first_nonspace(y, f));
    lemma_fns_unique(y, f, fns_index(y));
}

/// No `SDDecl? S? '?>'` string starts (after whitespace) with `e`.
pub(crate) proof fn lemma_decl_tail_sd_first(y: Seq<u32>)
    requires
        decl_tail_sd()(y),
    ensures
        !fns_char_is(y, 0x65),
{
    lemma_parts_shape();
    let i = choose|i: int|
        0 <= i <= y.len() && opt(p_sd_decl())(y.subrange(0, i)) && decl_end()(
            y.subrange(i, y.len() as int),
        );
    if i == 0 {
        assert(y.subrange(0, y.len() as int) =~= y);
        lemma_decl_end_first(y, 0x65);
    } else {
        lemma_fns_prefix(y, i, 0x73);
    }
}

// --- Executable pieces --------------------------------------------------------------------

/// The index of the first non-whitespace character of `s` (or `s.len()`).
pub(crate) fn first_nonspace_exec(s: &[u32]) -> (f: usize)
    ensures
        first_nonspace(s@, f as int),
        f as int == fns_index(s@),
{
    let mut f: usize = 0;
    while f < s.len() && is_space(s[f])
        invariant
            0 <= f <= s@.len(),
            forall|j: int| 0 <= j < f ==> space()(#[trigger] s@[j]),
        decreases s@.len() - f,
    {
        f += 1;
    }
    proof {
        lemma_fns_index(s@);
        lemma_fns_unique(s@, f as int, fns_index(s@));
    }
    f
}

/// The index of the second quote character in `s`, if there is one.
pub(crate) fn second_quote(s: &[u32]) -> (r: Option<usize>)
    ensures
        match r {
            Some(k) => k < s@.len() && quote_shape(s@.subrange(0, k + 1)),
            None => qcount(s@) < 2,
        },
{
    let mut count: usize = 0;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            0 <= i <= s@.len(),
            count < 2,
            count as nat == qcount(s@.subrange(0, i as int)),
        decreases s@.len() - i,
    {
        let c = s[i];
        proof {
            let next = s@.subrange(0, i + 1);
            assert(next.drop_last() =~= s@.subrange(0, i as int));
            assert(next.last() == c);
        }
        if c == 0x27 || c == 0x22 {
            if count == 1 {
                return Some(i);
            }
            count += 1;
        }
        i += 1;
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    None
}

/// Checks the structure of a `kv` string for keyword `kw`; returns the bounds of the value
/// between the quotes, which the caller checks against `v`.
fn check_kv(x: &[u32], kw: &[u32], Ghost(v): Ghost<Lang>) -> (r: Option<(usize, usize)>)
    requires
        plain_keyword(kw@),
    ensures
        match r {
            None => !kv(kw@, v)(x@),
            Some((a, b)) => a <= b <= x@.len() && kv(kw@, v)(x@) == v(x@.subrange(a as int, b as int)),
        },
{
    let n = x.len();
    let f1 = first_nonspace_exec(x);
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
        return None;
    }
    let e = f1 + kw.len();
    let w1 = slice_subrange(x, e, n);
    let g1 = first_nonspace_exec(w1);
    if g1 >= w1.len() || w1[g1] != 0x3D {
        proof {
            assert(w1@ =~= x@.subrange(e as int, n as int));
            let w2 = x@.subrange(e + g1 + 1, n as int);
            lemma_fns_index(w2);
            lemma_kv(kw@, v, x@, f1 as int, g1 as int, fns_index(w2));
        }
        return None;
    }
    let w2 = slice_subrange(x, e + g1 + 1, n);
    let g2 = first_nonspace_exec(w2);
    let c = e + g1 + 1 + g2;
    let z = slice_subrange(x, c, n);
    let kw_ok = has_prefix(slice_subrange(x, f1, n), kw);
    proof {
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
        return None;
    }
    Some((c + 1, n - 1))
}

fn is_yes_no(s: &[u32]) -> (r: bool)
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

/// Executable check for production [24] `VersionInfo`.
pub fn is_version_info(x: &[u32]) -> (r: bool)
    ensures
        r == p_version_info()(x@),
{
    let kw: [u32; 7] = [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E];
    proof {
        lemma_keywords();
        lemma_version_info_is_kv();
        assert(kw@ =~= str("version"));
    }
    match check_kv(x, kw.as_slice(), Ghost(p_version_num_grammar())) {
        None => false,
        Some((a, b)) => {
            let val = slice_subrange(x, a, b);
            proof {
                lemma_version_num_grammar(val@);
            }
            is_version_num(val)
        },
    }
}

/// Executable check for production [80] `EncodingDecl`.
pub fn is_encoding_decl(x: &[u32]) -> (r: bool)
    ensures
        r == p_encoding_decl()(x@),
{
    let kw: [u32; 8] = [0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67];
    proof {
        lemma_keywords();
        lemma_encoding_decl_is_kv();
        assert(kw@ =~= str("encoding"));
    }
    match check_kv(x, kw.as_slice(), Ghost(p_enc_name_grammar())) {
        None => false,
        Some((a, b)) => {
            let val = slice_subrange(x, a, b);
            proof {
                lemma_enc_name_grammar(val@);
            }
            is_enc_name(val)
        },
    }
}

/// Executable check for production [32] `SDDecl`.
pub fn is_sd_decl(x: &[u32]) -> (r: bool)
    ensures
        r == p_sd_decl()(x@),
{
    let kw: [u32; 10] = [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x6C, 0x6F, 0x6E, 0x65];
    proof {
        lemma_keywords();
        lemma_sd_decl_is_kv();
        assert(kw@ =~= str("standalone"));
    }
    match check_kv(x, kw.as_slice(), Ghost(yes_no())) {
        None => false,
        Some((a, b)) => is_yes_no(slice_subrange(x, a, b)),
    }
}

/// Executable check for production [25] `Eq`.
pub fn is_eq(x: &[u32]) -> (r: bool)
    ensures
        r == p_eq()(x@),
{
    // `S? '=' S?`: `=` at the first non-whitespace position, whitespace after it.
    proof {
        reveal_strlit("=");
        assert(str("=") =~= seq![0x3Du32]);
    }
    let n = x.len();
    let g1 = first_nonspace_exec(x);
    let ok = if g1 < n && x[g1] == 0x3D {
        let rest = slice_subrange(x, g1 + 1, n);
        rest.is_empty() || is_s(rest)
    } else {
        false
    };
    proof {
        // Every `S?` string is whitespace; then `=` is fixed and what follows is `S?`.
        let mid = cat(lit(str("=")), opt(p_s()));
        assert forall|z: Seq<u32>| #[trigger] mid(z) implies z.len() > 0 && !space()(z[0]) by {
            lemma_cat_lit_left(str("="), opt(p_s()), z);
            assert(z.subrange(0, 1)[0] == z[0]);
        }
        lemma_opt_s_then(mid, x@, g1 as int);
        let z = x@.subrange(g1 as int, n as int);
        lemma_cat_lit_left(str("="), opt(p_s()), z);
        if g1 < n {
            assert(z.subrange(0, 1)[0] == x@[g1 as int]);
            if x@[g1 as int] == 0x3D {
                assert(z.subrange(0, 1) =~= seq![0x3Du32]);
            }
            assert(z.subrange(1, z.len() as int) =~= x@.subrange(g1 + 1, n as int));
        }
    }
    ok
}

/// Executable check of `S? '?>'`.
fn is_decl_end(y: &[u32]) -> (r: bool)
    ensures
        r == decl_end()(y@),
{
    proof {
        lemma_decl_end(y@);
    }
    let n = y.len();
    if n < 2 || y[n - 2] != 0x3F || y[n - 1] != 0x3E {
        return false;
    }
    let mut j: usize = 0;
    while j < n - 2
        invariant
            2 <= n == y@.len(),
            0 <= j <= n - 2,
            forall|i: int| 0 <= i < j ==> space()(#[trigger] y@[i]),
        decreases n - 2 - j,
    {
        if !is_space(y[j]) {
            proof {
                lemma_decl_end(y@);
            }
            return false;
        }
        j += 1;
    }
    true
}

/// Executable check of `SDDecl? S? '?>'`.
pub(crate) fn is_decl_tail_sd(y: &[u32]) -> (r: bool)
    ensures
        r == decl_tail_sd()(y@),
{
    proof {
        lemma_parts_shape();
        assert forall|z: Seq<u32>| #[trigger] decl_end()(z) implies !fns_char_is(z, 0x73) by {
            lemma_decl_end_first(z, 0x73);
        }
        lemma_opt_by_first(p_sd_decl(), decl_end(), y@, 0x73);
    }
    let f = first_nonspace_exec(y);
    if f < y.len() && y[f] == 0x73 {
        match second_quote(y) {
            None => {
                proof {
                    lemma_cat_quoted_none(p_sd_decl(), decl_end(), y@);
                }
                false
            },
            Some(k) => {
                proof {
                    lemma_cat_quoted_prefix(p_sd_decl(), decl_end(), y@, k as int);
                }
                is_sd_decl(slice_subrange(y, 0, k + 1)) && is_decl_end(
                    slice_subrange(y, k + 1, y.len()),
                )
            },
        }
    } else {
        is_decl_end(y)
    }
}

/// Executable check of `EncodingDecl? SDDecl? S? '?>'`.
fn is_decl_tail_enc(y: &[u32]) -> (r: bool)
    ensures
        r == decl_tail_enc()(y@),
{
    proof {
        lemma_parts_shape();
        assert forall|z: Seq<u32>| #[trigger] decl_tail_sd()(z) implies !fns_char_is(z, 0x65) by {
            lemma_decl_tail_sd_first(z);
        }
        lemma_opt_by_first(p_encoding_decl(), decl_tail_sd(), y@, 0x65);
    }
    let f = first_nonspace_exec(y);
    if f < y.len() && y[f] == 0x65 {
        match second_quote(y) {
            None => {
                proof {
                    lemma_cat_quoted_none(p_encoding_decl(), decl_tail_sd(), y@);
                }
                false
            },
            Some(k) => {
                proof {
                    lemma_cat_quoted_prefix(p_encoding_decl(), decl_tail_sd(), y@, k as int);
                }
                is_encoding_decl(slice_subrange(y, 0, k + 1)) && is_decl_tail_sd(
                    slice_subrange(y, k + 1, y.len()),
                )
            },
        }
    } else {
        is_decl_tail_sd(y)
    }
}

/// Executable check for production [23] `XMLDecl`.
pub fn is_xml_decl(s: &[u32]) -> (r: bool)
    ensures
        r == p_xml_decl()(s@),
{
    let open: [u32; 5] = [0x3C, 0x3F, 0x78, 0x6D, 0x6C];
    proof {
        reveal_strlit("<?xml");
        assert(open@ =~= str("<?xml"));
        lemma_cat_lit_left(str("<?xml"), cat(p_version_info(), decl_tail_enc()), s@);
        lemma_parts_shape();
    }
    if !has_prefix(s, open.as_slice()) {
        return false;
    }
    let rest = slice_subrange(s, 5, s.len());
    match second_quote(rest) {
        None => {
            proof {
                lemma_cat_quoted_none(p_version_info(), decl_tail_enc(), rest@);
            }
            false
        },
        Some(k) => {
            proof {
                lemma_cat_quoted_prefix(p_version_info(), decl_tail_enc(), rest@, k as int);
            }
            is_version_info(slice_subrange(rest, 0, k + 1)) && is_decl_tail_enc(
                slice_subrange(rest, k + 1, rest.len()),
            )
        },
    }
}

/// Executable check for production [27] `Misc`.
pub fn is_misc(s: &[u32]) -> (r: bool)
    ensures
        r == p_misc()(s@),
{
    is_comment(s) || is_pi(s) || is_s(s)
}

/// Ends of [23] `XMLDecl`.
pub fn ends_xml_decl(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_xml_decl(), r@),
{
    dense_of_fn(s, k, &w_xml_decl, Ghost(p_xml_decl()))
}

/// Windowed ends of [23] `XMLDecl`: prefixes are tried only from a `<`.
pub fn w_xml_decl(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_xml_decl(), r@),
{
    proof {
        reveal_strlit("<?xml");
        lemma_starts_with_lit(
            str("<?xml"),
            cat(p_version_info(), cat(opt(p_encoding_decl()), cat(opt(p_sd_decl()), cat(opt(p_s()), lit(str("?>")))))),
        );
    }
    w_whole_from(s, k, &is_xml_decl, Ghost(p_xml_decl()), 0x3C)
}

/// Ends of [27] `Misc`.
pub fn ends_misc(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_misc(), r@),
{
    dense_of_fn(s, k, &w_misc, Ghost(p_misc()))
}

/// Windowed ends of [27] `Misc`, transcribed: `Comment | PI | S`.
pub fn w_misc(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_misc(), r@),
{
    let pi_or_s = |s: &[u32], k: usize| -> (r: Ends)
        requires
            k <= s@.len() < usize::MAX,
        ensures
            r.wf(),
            is_ends(s@, k as int, alt(p_pi(), p_s()), r@),
        { w_alt(s, k, &w_pi, &w_s, Ghost(p_pi()), Ghost(p_s())) };
    w_alt(s, k, &w_comment, &pi_or_s, Ghost(p_comment()), Ghost(alt(p_pi(), p_s())))
}

/// Ends of [25] `Eq`.
pub fn ends_eq(s: &[u32], k: usize) -> (r: Vec<bool>)
    requires
        k <= s@.len(),
    ensures
        is_ends(s@, k as int, p_eq(), r@),
{
    dense_of_fn(s, k, &w_eq, Ghost(p_eq()))
}

/// Windowed ends of `'='`.
fn w_lit_eq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, lit(str("=")), r@),
{
    let t: &[u32] = &[0x3D];
    proof {
        reveal_strlit("=");
        assert(t@ =~= str("="));
    }
    w_lit(s, k, t)
}

/// Windowed ends of [25] `Eq`, transcribed: `S? '=' S?`.
pub fn w_eq(s: &[u32], k: usize) -> (r: Ends)
    requires
        k <= s@.len() < usize::MAX,
    ensures
        r.wf(),
        is_ends(s@, k as int, p_eq(), r@),
{
    w_cat3(s, k, &w_opt_s, &w_lit_eq, &w_opt_s, Ghost(opt(p_s())), Ghost(lit(str("="))), Ghost(opt(p_s())))
}

} // verus!
